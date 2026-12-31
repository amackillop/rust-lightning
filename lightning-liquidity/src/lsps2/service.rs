// This file is Copyright its original authors, visible in version control
// history.
//
// This file is licensed under the Apache License, Version 2.0 <LICENSE-APACHE
// or http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your option.
// You may not use this file except in accordance with one or both of these
// licenses.

//! Contains the main bLIP-52 / LSPS2 server-side object, [`LSPS2ServiceHandler`].

use alloc::string::{String, ToString};
use alloc::vec::Vec;
use lightning::util::persist::KVStore;

use core::cmp::Ordering as CmpOrdering;
use core::future::Future as StdFuture;
use core::ops::Deref;
use core::pin::pin;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::task;

use crate::events::EventQueue;
use crate::lsps0::ser::{
	LSPSDateTime, LSPSMessage, LSPSProtocolMessageHandler, LSPSRequestId, LSPSResponseError,
	JSONRPC_INTERNAL_ERROR_ERROR_CODE, JSONRPC_INTERNAL_ERROR_ERROR_MESSAGE,
	LSPS0_CLIENT_REJECTED_ERROR_CODE,
};
use crate::lsps2::event::LSPS2ServiceEvent;
use crate::lsps2::payment_queue::{InterceptedHTLC, PaymentQueue, PaymentQueueEntry};
use crate::lsps2::utils::{
	compute_opening_fee, is_expired_opening_fee_params, is_valid_opening_fee_params,
};
use crate::message_queue::{MessageQueue, MessageQueueNotifierGuard};
use crate::persist::{
	LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE, LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
};
use crate::prelude::hash_map::Entry;
use crate::prelude::{new_hash_map, new_hash_set, HashMap, HashSet};
use crate::sync::{Arc, Mutex, MutexGuard, RwLock};
use crate::utils::async_poll::dummy_waker;

use lightning::chain::chaininterface::{BroadcasterInterface, TransactionType};
use lightning::events::{HTLCHandlingFailureType, InboundHTLCLocator};
use lightning::ln::channel_state::{SpliceCandidateStatus, SpliceDetails};
use lightning::ln::channelmanager::{AChannelManager, InterceptId, InterceptedHTLCFailureReason};
use lightning::ln::msgs::{ErrorAction, LightningError};
use lightning::ln::types::ChannelId;
use lightning::util::errors::APIError;
use lightning::util::logger::Level;
use lightning::util::ser::Writeable;
use lightning::{impl_writeable_tlv_based, impl_writeable_tlv_based_enum};

use lightning_types::payment::PaymentHash;

use bitcoin::secp256k1::PublicKey;
use bitcoin::Transaction;

use crate::lsps2::msgs::{
	LSPS2BuyRequest, LSPS2BuyResponse, LSPS2GetInfoRequest, LSPS2GetInfoResponse, LSPS2Message,
	LSPS2OpeningFeeParams, LSPS2RawOpeningFeeParams, LSPS2Request, LSPS2Response,
	LSPS2_BUY_REQUEST_INVALID_OPENING_FEE_PARAMS_ERROR_CODE,
	LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_LARGE_ERROR_CODE,
	LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_SMALL_ERROR_CODE,
	LSPS2_GET_INFO_REQUEST_UNRECOGNIZED_OR_STALE_TOKEN_ERROR_CODE,
};

const MAX_PENDING_REQUESTS_PER_PEER: usize = 10;
const MAX_TOTAL_PENDING_REQUESTS: usize = 1000;
const MAX_TOTAL_PEERS: usize = 100000;
/// The maximum number of intercepted HTLCs we hold for a single JIT channel while waiting for a
/// payment to complete. HTLCs beyond this bound are failed back.
const MAX_PENDING_HTLCS_PER_JIT_CHANNEL: usize = 50;

/// Server-side configuration options for JIT channels.
#[derive(Clone, Debug)]
pub struct LSPS2ServiceConfig {
	/// Used to calculate the promise for channel parameters supplied to clients.
	///
	/// Note: If this changes then old promises given out will be considered invalid.
	pub promise_secret: [u8; 32],
}

fn channel_blocks_splice_initiation(splice_details: Option<&SpliceDetails>) -> bool {
	// Allow queueing behind a counterparty-only round under negotiation, but refuse any
	// negotiated candidate or round carrying our own contribution.
	splice_details.map_or(false, |details| {
		details.candidates.iter().any(|candidate| {
			matches!(candidate.status, SpliceCandidateStatus::Negotiated { .. })
				|| candidate.contribution.is_some()
		})
	})
}

/// Errors returned by [`LSPS2ServiceHandler`] event-fed and state-mutating handlers.
#[derive(Debug)]
pub enum LSPS2ServiceError {
	/// The operation could not be applied in the current JIT channel state, or a downstream
	/// channel manager call failed.
	InvalidState(String),
	/// Persisting updated peer state to the [`KVStore`] failed. In-memory state was left
	/// unchanged so the caller may replay the event once persistence recovers.
	PersistenceFailed(lightning::io::Error),
}

impl core::fmt::Display for LSPS2ServiceError {
	fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
		match self {
			LSPS2ServiceError::InvalidState(err) => write!(f, "invalid LSPS2 state: {err}"),
			LSPS2ServiceError::PersistenceFailed(err) => {
				write!(f, "failed to persist LSPS2 peer state: {err}")
			},
		}
	}
}

#[cfg(feature = "std")]
impl std::error::Error for LSPS2ServiceError {
	fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
		match self {
			LSPS2ServiceError::InvalidState(_) => None,
			LSPS2ServiceError::PersistenceFailed(err) => Some(err),
		}
	}
}

fn api_err_to_invalid_state(err: APIError) -> LSPS2ServiceError {
	match err {
		APIError::APIMisuseError { err }
		| APIError::ChannelUnavailable { err }
		| APIError::InvalidRoute { err } => LSPS2ServiceError::InvalidState(err),
		other => LSPS2ServiceError::InvalidState(format!("{other:?}")),
	}
}

enum PeerStateUpdate<T> {
	Unchanged(T),
	Changed(T),
}

/// Information about the initial payment size and JIT channel opening fee.
/// This will be provided in the `OpenChannel` event.
#[derive(Clone, Debug, PartialEq)]
struct OpenChannelParams {
	opening_fee_msat: u64,
	amt_to_forward_msat: u64,
}

/// A payment that will be forwarded while skimming the given JIT channel opening fee.
#[derive(Clone, Debug, PartialEq)]
struct FeePayment {
	htlcs: Vec<InterceptedHTLC>,
	opening_fee_msat: u64,
}

#[derive(Debug)]
struct ChannelStateError(String);

impl From<ChannelStateError> for LightningError {
	fn from(value: ChannelStateError) -> Self {
		LightningError { err: value.0, action: ErrorAction::IgnoreAndLog(Level::Info) }
	}
}

/// Per-HTLC skimmed forward amount recorded alongside [`OutboundJITChannelState::PendingPaymentForward`]
/// so a regenerated `HTLCIntercepted` after a crash before forwarding uses the exact same split.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct FeePaymentForward {
	intercept_id: InterceptId,
	amount_to_forward_msat: u64,
}

impl_writeable_tlv_based!(FeePaymentForward, {
	(0, intercept_id, required),
	(2, amount_to_forward_msat, required),
});

/// Result of attempting to pop a complete fee payment whose HTLCs are all still pending.
struct PopFeePaymentOutcome {
	selected: Option<PaymentQueueEntry>,
	orphaned_htlcs: Vec<InterceptId>,
}

fn pop_complete_pending_payment(
	payment_queue: &mut PaymentQueue, required_payment_size_msat: u64,
	mut is_pending: impl FnMut(InterceptId) -> bool,
) -> PopFeePaymentOutcome {
	let mut orphaned_htlcs = Vec::new();
	while let Some(entry) = payment_queue.pop_greater_than_msat(required_payment_size_msat) {
		if entry.htlcs.iter().all(|h| is_pending(h.intercept_id)) {
			return PopFeePaymentOutcome { selected: Some(entry), orphaned_htlcs };
		}
		for htlc in entry.htlcs {
			if is_pending(htlc.intercept_id) {
				orphaned_htlcs.push(htlc.intercept_id);
			}
		}
	}
	PopFeePaymentOutcome { selected: None, orphaned_htlcs }
}

/// Side effects produced when transitioning into `PendingPaymentForward` or `PendingPayment`.
#[derive(Debug, PartialEq)]
struct FeePaymentTransition {
	forward: Option<ForwardPaymentAction>,
	orphaned_htlcs: Vec<InterceptId>,
}

fn transition_to_forward_or_pending(
	payment_queue: &mut PaymentQueue, channel_id: ChannelId, opening_fee_msat: u64,
	payment_size_msat: &Option<u64>, is_pending: impl FnMut(InterceptId) -> bool,
) -> (OutboundJITChannelState, FeePaymentTransition) {
	let required_payment_size_msat = (*payment_size_msat).unwrap_or(opening_fee_msat);
	let PopFeePaymentOutcome { selected, orphaned_htlcs } =
		pop_complete_pending_payment(payment_queue, required_payment_size_msat, is_pending);
	if let Some(entry) = selected {
		let outstanding_fee_msat =
			opening_fee_msat.saturating_sub(payment_queue.collected_fee_msat());
		let fee_payment_htlcs = entry.intercept_ids();
		let fee_payment_forwards =
			calculate_amount_to_forward_per_htlc(&entry.htlcs, outstanding_fee_msat)
				.into_iter()
				.map(|(intercept_id, amount_to_forward_msat)| FeePaymentForward {
					intercept_id,
					amount_to_forward_msat,
				})
				.collect();
		let forward_payment = ForwardPaymentAction(
			channel_id,
			FeePayment { htlcs: entry.htlcs, opening_fee_msat: outstanding_fee_msat },
		);
		let next_state = OutboundJITChannelState::PendingPaymentForward {
			payment_queue: core::mem::take(payment_queue),
			opening_fee_msat,
			channel_id,
			fee_payment_htlcs,
			settled_fee_payment_htlcs: Vec::new(),
			fee_payment_forwards,
		};
		(next_state, FeePaymentTransition { forward: Some(forward_payment), orphaned_htlcs })
	} else {
		let next_state = OutboundJITChannelState::PendingPayment {
			payment_queue: core::mem::take(payment_queue),
			opening_fee_msat,
			channel_id,
		};
		(next_state, FeePaymentTransition { forward: None, orphaned_htlcs })
	}
}

/// Possible actions that need to be taken when an HTLC is intercepted.
#[derive(Debug, PartialEq)]
enum HTLCInterceptedAction {
	/// Failed surviving parts of incomplete MPP(s) dropped while remaining in `PendingPayment`.
	FailOrphanedHTLCs(Vec<InterceptId>),
	/// Re-drive an intercepted HTLC already committed to `PendingPaymentForward` with its recorded
	/// skimmed amount.
	ForwardFeeHTLC(ChannelId, u64),
	/// The forwarding of the intercepted HTLC without skimming (after fee collection).
	ForwardHTLC(ChannelId),
	/// Forward a newly selected fee payment, failing any orphaned parts from skipped incomplete
	/// MPPs first.
	ForwardPayment(ChannelId, FeePayment, Vec<InterceptId>),
	/// The opening of the JIT channel.
	OpenChannel(OpenChannelParams),
}

/// The buy, by intercept SCID, that an event about a fee payment's HTLCs names.
#[derive(Clone, Copy, Debug, PartialEq)]
enum FeePaymentMatch {
	/// An HTLC forwarded for a fee payment that has since failed, which may still be claimed.
	AwaitingClaim(u64),
	/// The buy's fee payment in flight.
	Current(u64),
}

/// Outcome of handling a `PaymentForwarded` event on a JIT channel.
#[derive(Debug, PartialEq)]
enum PaymentForwardedOutcome {
	/// All opening fee shares have been collected; forward any held HTLCs.
	Completed(ForwardHTLCsAction),
	/// Duplicate or already-completed event; no state change.
	NoOp,
	/// A new partial fee share was recorded; still awaiting remaining parts.
	Partial,
}

/// The forwarding of a payment while skimming the JIT channel opening fee.
#[derive(Debug, PartialEq)]
struct ForwardPaymentAction(ChannelId, FeePayment);

/// The forwarding of previously intercepted HTLCs without skimming any further fees.
#[derive(Debug, PartialEq)]
struct ForwardHTLCsAction(ChannelId, Vec<InterceptedHTLC>);

#[derive(Debug, Clone)]
enum TrustModel {
	ClientTrustsLsp { funding_tx_broadcast_safe: bool, funding_tx: Option<Transaction> },
	LspTrustsClient,
}

impl TrustModel {
	fn should_manually_broadcast(&self, state_is_payment_forward: bool) -> bool {
		match self {
			TrustModel::ClientTrustsLsp { funding_tx_broadcast_safe, funding_tx } => {
				*funding_tx_broadcast_safe && state_is_payment_forward && funding_tx.is_some()
			},
			// in lsp-trusts-client, the broadcast is automatic, so we never need to manually broadcast.
			TrustModel::LspTrustsClient => false,
		}
	}

	fn new(client_trusts_lsp: bool) -> Self {
		if client_trusts_lsp {
			TrustModel::ClientTrustsLsp { funding_tx_broadcast_safe: false, funding_tx: None }
		} else {
			TrustModel::LspTrustsClient
		}
	}

	fn set_funding_tx(&mut self, funding_tx: Transaction) {
		match self {
			TrustModel::ClientTrustsLsp { funding_tx: tx, .. } => {
				*tx = Some(funding_tx);
			},
			TrustModel::LspTrustsClient => {
				// No-op
			},
		}
	}

	fn set_funding_tx_broadcast_safe(&mut self, funding_tx_broadcast_safe: bool) {
		match self {
			TrustModel::ClientTrustsLsp { funding_tx_broadcast_safe: safe, .. } => {
				*safe = funding_tx_broadcast_safe;
			},
			TrustModel::LspTrustsClient => {
				// No-op
			},
		}
	}

	fn get_funding_tx(&self) -> Option<&Transaction> {
		match self {
			TrustModel::ClientTrustsLsp { funding_tx, .. } => funding_tx.as_ref(),
			_ => None,
		}
	}

	fn is_client_trusts_lsp(&self) -> bool {
		match self {
			TrustModel::ClientTrustsLsp { .. } => true,
			TrustModel::LspTrustsClient => false,
		}
	}
}

impl_writeable_tlv_based_enum!(TrustModel,
	(0, ClientTrustsLsp) => {
		(0, funding_tx_broadcast_safe, required),
		(2, funding_tx, option),
	},
	(2, LspTrustsClient) => {
	},
);

/// The different states a requested JIT channel can be in.
#[derive(Clone, Debug)]
enum OutboundJITChannelState {
	/// The JIT channel SCID was created after a buy request, and we are awaiting an initial payment
	/// of sufficient size to open the channel.
	PendingInitialPayment { payment_queue: PaymentQueue },
	/// An initial payment of sufficient size was intercepted to the JIT channel SCID, triggering the
	/// opening of the channel. We are awaiting the completion of the channel establishment.
	PendingChannelOpen {
		payment_queue: PaymentQueue,
		opening_fee_msat: u64,
		/// The amount the [`LSPS2ServiceEvent::OpenChannel`] event named, or `None` for state
		/// persisted before it was recorded.
		///
		/// [`LSPS2ServiceEvent::OpenChannel`]: crate::lsps2::event::LSPS2ServiceEvent::OpenChannel
		amt_to_forward_msat: Option<u64>,
		/// The channel ID of the active open attempt, if one has been recorded via
		/// [`LSPS2ServiceHandler::channel_open_initiated`].
		opening_channel_id: Option<ChannelId>,
	},
	/// An existing channel with the counterparty is being spliced to serve this buy.
	PendingSplice {
		payment_queue: PaymentQueue,
		opening_fee_msat: u64,
		amt_to_forward_msat: Option<u64>,
		channel_id: ChannelId,
		splice_id: u128,
		negotiated: bool,
	},
	/// The channel is open and a payment was forwarded while skimming the JIT channel fee.
	/// No further payments can be forwarded until the pending payment succeeds or fails, as we need
	/// to know whether the JIT channel fee needs to be skimmed from a next payment or not.
	PendingPaymentForward {
		payment_queue: PaymentQueue,
		opening_fee_msat: u64,
		channel_id: ChannelId,
		/// The HTLCs of the pending payment, by which its forwarding events are told from those of
		/// other HTLCs over the channel. Empty for state persisted before they were recorded.
		fee_payment_htlcs: Vec<InterceptId>,
		/// The HTLCs of the pending payment whose `PaymentForwarded` events have been seen.
		settled_fee_payment_htlcs: Vec<InterceptId>,
		/// Recorded skimmed forward amounts for each HTLC in `fee_payment_htlcs`, used to re-drive
		/// regenerated `HTLCIntercepted` events after a crash between persist and forward.
		fee_payment_forwards: Vec<FeePaymentForward>,
	},
	/// The channel is open, no payment is currently being forwarded, and the JIT channel fee still
	/// needs to be paid. This state can occur when the initial payment fails, e.g. due to a
	/// prepayment probe. We are awaiting a next payment of sufficient size to forward and skim the
	/// JIT channel fee.
	PendingPayment { payment_queue: PaymentQueue, opening_fee_msat: u64, channel_id: ChannelId },
	/// The channel is open and a payment was successfully forwarded while skimming the JIT channel
	/// fee. Any subsequent HTLCs can be forwarded without additional logic.
	PaymentForwarded { channel_id: ChannelId },
}

impl OutboundJITChannelState {
	fn new() -> Self {
		OutboundJITChannelState::PendingInitialPayment { payment_queue: PaymentQueue::new() }
	}

	fn htlc_intercepted(
		&mut self, opening_fee_params: &LSPS2OpeningFeeParams, payment_size_msat: &Option<u64>,
		htlc: InterceptedHTLC, is_pending: impl FnMut(InterceptId) -> bool,
	) -> Result<(bool, Option<HTLCInterceptedAction>), ChannelStateError> {
		match self {
			OutboundJITChannelState::PendingInitialPayment { payment_queue } => {
				let (total_expected_outbound_amount_msat, num_htlcs) = payment_queue.add_htlc(htlc);

				let (expected_payment_size_msat, mpp_mode) =
					if let Some(payment_size_msat) = payment_size_msat {
						(*payment_size_msat, true)
					} else {
						debug_assert_eq!(num_htlcs, 1);
						if num_htlcs != 1 {
							return Err(ChannelStateError(
								"Paying via multiple HTLCs is disallowed in \"no-MPP+var-invoice\" mode.".to_string()
							));
						}
						(total_expected_outbound_amount_msat, false)
					};

				if expected_payment_size_msat < opening_fee_params.min_payment_size_msat
					|| expected_payment_size_msat > opening_fee_params.max_payment_size_msat
				{
					return Err(ChannelStateError(
							format!("Payment size violates our limits: expected_payment_size_msat = {}, min_payment_size_msat = {}, max_payment_size_msat = {}",
									expected_payment_size_msat,
									opening_fee_params.min_payment_size_msat,
									opening_fee_params.max_payment_size_msat
							)));
				}

				let opening_fee_msat = compute_opening_fee(
					expected_payment_size_msat,
					opening_fee_params.min_fee_msat,
					opening_fee_params.proportional.into(),
				).ok_or(ChannelStateError(
					format!("Could not compute valid opening fee with min_fee_msat = {}, proportional = {}, and expected_payment_size_msat = {}",
						opening_fee_params.min_fee_msat,
						opening_fee_params.proportional,
						expected_payment_size_msat
					))
				)?;

				let amt_to_forward_msat =
					expected_payment_size_msat.saturating_sub(opening_fee_msat);

				// Go ahead and open the channel if we intercepted sufficient HTLCs.
				if total_expected_outbound_amount_msat >= expected_payment_size_msat
					&& amt_to_forward_msat > 0
				{
					*self = OutboundJITChannelState::PendingChannelOpen {
						payment_queue: core::mem::take(payment_queue),
						opening_fee_msat,
						amt_to_forward_msat: Some(amt_to_forward_msat),
						opening_channel_id: None,
					};
					let open_channel = HTLCInterceptedAction::OpenChannel(OpenChannelParams {
						opening_fee_msat,
						amt_to_forward_msat,
					});
					Ok((true, Some(open_channel)))
				} else {
					if mpp_mode {
						*self = OutboundJITChannelState::PendingInitialPayment {
							payment_queue: core::mem::take(payment_queue),
						};
						Ok((true, None))
					} else {
						Err(ChannelStateError(
							"Intercepted HTLC is too small to pay opening fee".to_string(),
						))
					}
				}
			},
			OutboundJITChannelState::PendingChannelOpen {
				payment_queue,
				opening_fee_msat,
				amt_to_forward_msat,
				opening_channel_id,
			} => {
				let mut payment_queue = core::mem::take(payment_queue);
				payment_queue.add_htlc(htlc);
				*self = OutboundJITChannelState::PendingChannelOpen {
					payment_queue,
					opening_fee_msat: *opening_fee_msat,
					amt_to_forward_msat: *amt_to_forward_msat,
					opening_channel_id: *opening_channel_id,
				};
				Ok((true, None))
			},
			OutboundJITChannelState::PendingSplice { payment_queue, .. } => {
				payment_queue.add_htlc(htlc);
				Ok((true, None))
			},
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue,
				opening_fee_msat,
				channel_id,
				fee_payment_htlcs,
				settled_fee_payment_htlcs,
				fee_payment_forwards,
				..
			} => {
				if fee_payment_htlcs.contains(&htlc.intercept_id) {
					if settled_fee_payment_htlcs.contains(&htlc.intercept_id) {
						return Ok((false, None));
					}
					let amount_to_forward_msat = fee_payment_forwards
						.iter()
						.find_map(|f| {
							(f.intercept_id == htlc.intercept_id)
								.then_some(f.amount_to_forward_msat)
						})
						.unwrap_or_else(|| {
							// Fallback for state persisted before per-HTLC amounts were recorded.
							htlc.expected_outbound_amount_msat.saturating_sub(*opening_fee_msat)
						});
					return Ok((
						false,
						Some(HTLCInterceptedAction::ForwardFeeHTLC(
							*channel_id,
							amount_to_forward_msat,
						)),
					));
				}
				payment_queue.add_htlc(htlc);
				Ok((true, None))
			},
			OutboundJITChannelState::PendingPayment {
				payment_queue,
				opening_fee_msat,
				channel_id,
			} => {
				let mut payment_queue = core::mem::take(payment_queue);
				payment_queue.add_htlc(htlc);
				let (next_state, transition) = transition_to_forward_or_pending(
					&mut payment_queue,
					*channel_id,
					*opening_fee_msat,
					payment_size_msat,
					is_pending,
				);
				*self = next_state;
				let action = match (transition.forward, transition.orphaned_htlcs) {
					(Some(ForwardPaymentAction(cid, fp)), orphaned) => {
						Some(HTLCInterceptedAction::ForwardPayment(cid, fp, orphaned))
					},
					(None, orphaned) if !orphaned.is_empty() => {
						Some(HTLCInterceptedAction::FailOrphanedHTLCs(orphaned))
					},
					(None, _) => None,
				};
				Ok((true, action))
			},
			OutboundJITChannelState::PaymentForwarded { channel_id } => {
				let forward = HTLCInterceptedAction::ForwardHTLC(*channel_id);
				Ok((false, Some(forward)))
			},
		}
	}

	fn channel_open_initiated(
		&mut self, channel_id: ChannelId,
	) -> Result<bool, ChannelStateError> {
		match self {
			OutboundJITChannelState::PendingChannelOpen { opening_channel_id, .. } => {
				if *opening_channel_id == Some(channel_id) {
					Ok(false)
				} else {
					*opening_channel_id = Some(channel_id);
					Ok(true)
				}
			},
			state => Err(ChannelStateError(format!(
				"Channel open initiated when JIT channel was in state: {:?}",
				state
			))),
		}
	}

	fn splice_initiated(
		&mut self, channel_id: ChannelId, splice_id: u128,
	) -> Result<(), ChannelStateError> {
		match self {
			OutboundJITChannelState::PendingChannelOpen {
				payment_queue,
				opening_fee_msat,
				amt_to_forward_msat,
				opening_channel_id: None,
			} => {
				*self = OutboundJITChannelState::PendingSplice {
					payment_queue: core::mem::take(payment_queue),
					opening_fee_msat: *opening_fee_msat,
					amt_to_forward_msat: *amt_to_forward_msat,
					channel_id,
					splice_id,
					negotiated: false,
				};
				Ok(())
			},
			state => Err(ChannelStateError(format!(
				"Splice initiated when JIT channel was in state: {:?}",
				state
			))),
		}
	}

	fn splice_negotiated(&mut self, channel_id: ChannelId, user_splice_id: u128) -> bool {
		if let OutboundJITChannelState::PendingSplice {
			channel_id: bound_channel_id,
			splice_id,
			negotiated,
			..
		} = self
		{
			if *bound_channel_id == channel_id && *splice_id == user_splice_id && !*negotiated {
				*negotiated = true;
				return true;
			}
		}
		false
	}

	fn splice_abandoned(&mut self, channel_id: ChannelId, user_splice_id: u128) -> bool {
		if let OutboundJITChannelState::PendingSplice {
			payment_queue,
			opening_fee_msat,
			amt_to_forward_msat,
			channel_id: bound_channel_id,
			splice_id,
			negotiated,
		} = self
		{
			if *bound_channel_id == channel_id && *splice_id == user_splice_id && !*negotiated {
				*self = OutboundJITChannelState::PendingChannelOpen {
					payment_queue: core::mem::take(payment_queue),
					opening_fee_msat: *opening_fee_msat,
					amt_to_forward_msat: *amt_to_forward_msat,
					opening_channel_id: None,
				};
				return true;
			}
		}
		false
	}

	fn splice_failed(
		&mut self, channel_id: ChannelId, user_splice_id: u128,
	) -> Option<Vec<InterceptedHTLC>> {
		if let OutboundJITChannelState::PendingSplice {
			payment_queue,
			channel_id: bound_channel_id,
			splice_id,
			negotiated,
			..
		} = self
		{
			if *bound_channel_id == channel_id && *splice_id == user_splice_id && !*negotiated {
				let htlcs = payment_queue.clear();
				*self = OutboundJITChannelState::PendingInitialPayment {
					payment_queue: PaymentQueue::new(),
				};
				return Some(htlcs);
			}
		}
		None
	}

	fn channel_ready(
		&mut self, channel_id: ChannelId, user_splice_id: Option<u128>,
		payment_size_msat: &Option<u64>, is_pending: impl FnMut(InterceptId) -> bool,
	) -> Result<FeePaymentTransition, ChannelStateError> {
		match self {
			OutboundJITChannelState::PendingChannelOpen {
				payment_queue, opening_fee_msat, ..
			} if user_splice_id.is_none() => {
				let (next_state, transition) = transition_to_forward_or_pending(
					payment_queue,
					channel_id,
					*opening_fee_msat,
					payment_size_msat,
					is_pending,
				);
				*self = next_state;
				Ok(transition)
			},
			OutboundJITChannelState::PendingSplice {
				payment_queue,
				opening_fee_msat,
				channel_id: bound_channel_id,
				splice_id,
				..
			} if *bound_channel_id == channel_id && user_splice_id == Some(*splice_id) => {
				let (next_state, transition) = transition_to_forward_or_pending(
					payment_queue,
					channel_id,
					*opening_fee_msat,
					payment_size_msat,
					is_pending,
				);
				*self = next_state;
				Ok(transition)
			},
			state => Err(ChannelStateError(format!(
				"Channel ready received when JIT Channel was in state: {:?}",
				state
			))),
		}
	}

	fn htlc_handling_failed(
		&mut self, payment_size_msat: &Option<u64>, failed_htlcs: &[InterceptId],
		mut is_pending: impl FnMut(InterceptId) -> bool,
	) -> Result<FeePaymentTransition, ChannelStateError> {
		match self {
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue,
				opening_fee_msat,
				channel_id,
				fee_payment_htlcs,
				..
			} => {
				// An HTLC still held was never forwarded, so it can't be claimed.
				payment_queue.await_claims(
					fee_payment_htlcs
						.iter()
						.copied()
						.filter(|id| !failed_htlcs.contains(id) && !is_pending(*id)),
				);
				let (next_state, transition) = transition_to_forward_or_pending(
					payment_queue,
					*channel_id,
					*opening_fee_msat,
					payment_size_msat,
					is_pending,
				);
				*self = next_state;
				Ok(transition)
			},
			OutboundJITChannelState::PendingPayment { .. }
			| OutboundJITChannelState::PaymentForwarded { .. } => {
				Ok(FeePaymentTransition { forward: None, orphaned_htlcs: Vec::new() })
			},
			state => Err(ChannelStateError(format!(
				"HTLC handling failed when JIT Channel was in state: {:?}",
				state
			))),
		}
	}

	fn payment_forwarded(
		&mut self, prev_htlcs: &[InboundHTLCLocator], skimmed_fee_msat: u64,
	) -> Result<PaymentForwardedOutcome, ChannelStateError> {
		match self {
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue,
				channel_id,
				opening_fee_msat,
				fee_payment_htlcs,
				settled_fee_payment_htlcs,
				..
			} => {
				let intercept_ids: Vec<InterceptId> =
					prev_htlcs.iter().filter_map(InboundHTLCLocator::intercept_id).collect();
				// A report without the fee may be followed by one with it.
				let mut changed =
					skimmed_fee_msat > 0 && payment_queue.forget_awaited(&intercept_ids);
				for id in intercept_ids {
					if fee_payment_htlcs.contains(&id) && !settled_fee_payment_htlcs.contains(&id) {
						settled_fee_payment_htlcs.push(id);
						changed = true;
					}
				}
				// The fee is skimmed across all parts of the payment, each of which is reported
				// as forwarded on its own.
				let collected_before_msat = payment_queue.collected_fee_msat();
				payment_queue.credit_forward(skimmed_fee_msat, prev_htlcs);
				let collected_fee_msat = payment_queue.collected_fee_msat();
				changed |= collected_fee_msat != collected_before_msat;
				if collected_fee_msat >= *opening_fee_msat {
					let forward_htlcs = ForwardHTLCsAction(*channel_id, payment_queue.clear());
					*self = OutboundJITChannelState::PaymentForwarded { channel_id: *channel_id };
					Ok(PaymentForwardedOutcome::Completed(forward_htlcs))
				} else if changed {
					Ok(PaymentForwardedOutcome::Partial)
				} else {
					Ok(PaymentForwardedOutcome::NoOp)
				}
			},
			// Parts of a payment may still be claimed after another one of its parts failed.
			OutboundJITChannelState::PendingPayment {
				payment_queue,
				channel_id,
				opening_fee_msat,
			} => {
				let intercept_ids: Vec<InterceptId> =
					prev_htlcs.iter().filter_map(InboundHTLCLocator::intercept_id).collect();
				let forgotten =
					skimmed_fee_msat > 0 && payment_queue.forget_awaited(&intercept_ids);
				let collected_before_msat = payment_queue.collected_fee_msat();
				payment_queue.credit_forward(skimmed_fee_msat, prev_htlcs);
				let collected_fee_msat = payment_queue.collected_fee_msat();
				if collected_fee_msat >= *opening_fee_msat {
					let forward_htlcs = ForwardHTLCsAction(*channel_id, payment_queue.clear());
					*self = OutboundJITChannelState::PaymentForwarded { channel_id: *channel_id };
					Ok(PaymentForwardedOutcome::Completed(forward_htlcs))
				} else if forgotten || collected_fee_msat != collected_before_msat {
					Ok(PaymentForwardedOutcome::Partial)
				} else {
					Ok(PaymentForwardedOutcome::NoOp)
				}
			},
			OutboundJITChannelState::PaymentForwarded { .. } => Ok(PaymentForwardedOutcome::NoOp),
			state => Err(ChannelStateError(format!(
				"Payment forwarded when JIT Channel was in state: {:?}",
				state
			))),
		}
	}
}

/// Outcome of reconciling a persisted `PendingSplice` buy against `ChannelManager` on startup.
#[derive(Debug, PartialEq)]
enum ReconcilePendingSpliceAction {
	/// Keep the state unchanged (not a `PendingSplice`, or splice/event is still pending in LDK).
	Keep,
	/// Channel closed before splice settled; reset to `PendingInitialPayment` and fail HTLCs.
	ResolvedClosed(Vec<InterceptId>),
	/// Channel exists but LDK has no live splice or queued event; reverted to `PendingChannelOpen`.
	RevertedToPendingChannelOpen,
}

/// Summary of a buy currently bound to a pending splice, as returned by
/// [`LSPS2ServiceHandler::pending_splices`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingSplice {
	/// The counterparty node ID of the channel being spliced.
	pub counterparty_node_id: PublicKey,
	/// The channel being spliced.
	pub channel_id: ChannelId,
	/// The caller-chosen splice request identifier bound to this buy.
	pub user_splice_id: u128,
	/// The `user_channel_id` of the buy.
	pub user_channel_id: u128,
	/// The intercept SCID of the buy.
	pub intercept_scid: u64,
	/// Whether [`Event::SpliceNegotiated`] has already been recorded for this splice.
	///
	/// [`Event::SpliceNegotiated`]: lightning::events::Event::SpliceNegotiated
	pub negotiated: bool,
	/// The `valid_until` of the buy's `opening_fee_params`, past which an unnegotiated splice
	/// (e.g., one waiting behind a counterparty splice to lock) may be canceled before HTLC expiry.
	pub valid_until: LSPSDateTime,
}

/// Outcome of cleaning up a closed channel across all buys referencing it.
#[derive(Debug, PartialEq)]
struct ChannelClosedOutcome {
	htlcs_to_fail: Vec<InterceptId>,
	removed_scids: Vec<u64>,
}

impl OutboundJITChannelState {
	/// Reconciles a persisted `PendingSplice` against `ChannelManager` at startup.
	fn reconcile_pending_splice(
		&mut self, mut channel_exists: impl FnMut(ChannelId) -> bool,
		mut splice_request_pending: impl FnMut(ChannelId, u128) -> bool,
	) -> ReconcilePendingSpliceAction {
		match self {
			OutboundJITChannelState::PendingSplice {
				payment_queue,
				opening_fee_msat,
				amt_to_forward_msat,
				channel_id,
				splice_id,
				..
			} => {
				let cid = *channel_id;
				let sid = *splice_id;
				if !channel_exists(cid) {
					let htlcs: Vec<InterceptId> =
						payment_queue.clear().into_iter().map(|h| h.intercept_id).collect();
					*self = OutboundJITChannelState::PendingInitialPayment {
						payment_queue: PaymentQueue::new(),
					};
					ReconcilePendingSpliceAction::ResolvedClosed(htlcs)
				} else if splice_request_pending(cid, sid) {
					ReconcilePendingSpliceAction::Keep
				} else {
					*self = OutboundJITChannelState::PendingChannelOpen {
						payment_queue: core::mem::take(payment_queue),
						opening_fee_msat: *opening_fee_msat,
						amt_to_forward_msat: *amt_to_forward_msat,
						opening_channel_id: None,
					};
					ReconcilePendingSpliceAction::RevertedToPendingChannelOpen
				}
			},
			_ => ReconcilePendingSpliceAction::Keep,
		}
	}

	/// The recorded HTLCs of the fee payment in flight over `channel_id`, empty for state persisted
	/// before they were recorded, or `None` if no fee payment is in flight over it.
	fn fee_payment_over(&self, channel_id: ChannelId) -> Option<&[InterceptId]> {
		match self {
			OutboundJITChannelState::PendingPaymentForward {
				channel_id: forwarded_over,
				fee_payment_htlcs,
				..
			} if *forwarded_over == channel_id => Some(fee_payment_htlcs),
			_ => None,
		}
	}

	/// HTLCs forwarded over `channel_id` for fee payments that have since failed, which may still
	/// be claimed.
	fn awaiting_claim_htlcs_over(&self, channel_id: ChannelId) -> &[InterceptId] {
		match self {
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue,
				channel_id: forwarded_over,
				..
			}
			| OutboundJITChannelState::PendingPayment {
				payment_queue,
				channel_id: forwarded_over,
				..
			} if *forwarded_over == channel_id => payment_queue.awaiting_claim_htlcs(),
			_ => &[],
		}
	}

	/// Stops awaiting claims of `htlcs` over `channel_id`, as they failed. Returns whether any was
	/// awaited.
	fn forget_awaited_over(&mut self, channel_id: ChannelId, htlcs: &[InterceptId]) -> bool {
		match self {
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue,
				channel_id: forwarded_over,
				..
			}
			| OutboundJITChannelState::PendingPayment {
				payment_queue,
				channel_id: forwarded_over,
				..
			} if *forwarded_over == channel_id => payment_queue.forget_awaited(htlcs),
			_ => false,
		}
	}

	/// The channel currently associated with this buy, if any.
	fn associated_channel_id(&self) -> Option<ChannelId> {
		match self {
			OutboundJITChannelState::PendingInitialPayment { .. } => None,
			OutboundJITChannelState::PendingChannelOpen { opening_channel_id, .. } => {
				*opening_channel_id
			},
			OutboundJITChannelState::PendingSplice { channel_id, .. }
			| OutboundJITChannelState::PendingPaymentForward { channel_id, .. }
			| OutboundJITChannelState::PendingPayment { channel_id, .. }
			| OutboundJITChannelState::PaymentForwarded { channel_id } => Some(*channel_id),
		}
	}
}

/// The only item of `items`, if there is exactly one.
fn only<T>(mut items: impl Iterator<Item = T>) -> Option<T> {
	let item = items.next()?;
	items.next().is_none().then_some(item)
}

impl_writeable_tlv_based_enum!(OutboundJITChannelState,
	(0, PendingInitialPayment) => {
		(0, payment_queue, required),
	},
	(2, PendingChannelOpen) => {
		(0, payment_queue, required),
		(1, amt_to_forward_msat, option),
		(2, opening_fee_msat, required),
		(1_000_001, opening_channel_id, option),
	},
	(4, PendingPaymentForward) => {
		(0, payment_queue, required),
		(2, opening_fee_msat, required),
		(4, channel_id, required),
		(7, fee_payment_htlcs, optional_vec),
		(1_000_001, settled_fee_payment_htlcs, optional_vec),
		(1_000_003, fee_payment_forwards, optional_vec),
	},
	(6, PendingPayment) => {
		(0, payment_queue, required),
		(2, opening_fee_msat, required),
		(4, channel_id, required),
	},
	(8, PaymentForwarded) => {
		(0, channel_id, required),
	},
	(253, PendingSplice) => {
		(0, payment_queue, required),
		(1, amt_to_forward_msat, option),
		(2, opening_fee_msat, required),
		(4, channel_id, required),
		(6, splice_id, required),
		(8, negotiated, (default_value, false)),
	},
);

#[derive(Clone)]
struct OutboundJITChannel {
	state: OutboundJITChannelState,
	user_channel_id: u128,
	opening_fee_params: LSPS2OpeningFeeParams,
	payment_size_msat: Option<u64>,
	trust_model: TrustModel,
	/// Opening channel IDs whose close has already been applied, keeping replayed `ChannelClosed`
	/// events from failing a later retry of the same buy.
	closed_opening_channel_ids: Vec<ChannelId>,
}

impl_writeable_tlv_based!(OutboundJITChannel, {
	(0, state, required),
	(2, user_channel_id, required),
	(4, opening_fee_params, required),
	(6, payment_size_msat, option),
	(8, trust_model, required),
	(1_000_001, closed_opening_channel_ids, optional_vec),
});

impl OutboundJITChannel {
	/// The buy's [`BuyAwaitingChannel`] view while it awaits its channel and still holds a
	/// complete payment whose HTLCs satisfy `is_pending`.
	fn awaiting_channel(
		&self, intercept_scid: u64, is_pending: impl FnMut(InterceptId) -> bool,
	) -> Option<BuyAwaitingChannel> {
		let OutboundJITChannelState::PendingChannelOpen {
			payment_queue,
			opening_fee_msat,
			amt_to_forward_msat,
			..
		} = &self.state
		else {
			return None;
		};
		// Listed only while its channel, once ready, would find a complete live payment to forward.
		let required_payment_size_msat = self.payment_size_msat.unwrap_or(*opening_fee_msat);
		let forwardable_msat =
			payment_queue.peek_complete_pending_msat(required_payment_size_msat, is_pending)?;
		// Recomputed as on interception, from the payment that would be forwarded, for state that
		// did not record it.
		let amt_to_forward_msat = amt_to_forward_msat.unwrap_or_else(|| {
			self.payment_size_msat.unwrap_or(forwardable_msat).saturating_sub(*opening_fee_msat)
		});
		Some(BuyAwaitingChannel {
			user_channel_id: self.user_channel_id,
			intercept_scid,
			amt_to_forward_msat,
			opening_fee_msat: *opening_fee_msat,
			valid_until: self.opening_fee_params.valid_until,
		})
	}

	fn new(
		payment_size_msat: Option<u64>, opening_fee_params: LSPS2OpeningFeeParams,
		user_channel_id: u128, client_trusts_lsp: bool,
	) -> Self {
		Self {
			user_channel_id,
			state: OutboundJITChannelState::new(),
			opening_fee_params,
			payment_size_msat,
			trust_model: TrustModel::new(client_trusts_lsp),
			closed_opening_channel_ids: Vec::new(),
		}
	}

	fn record_closed_opening_channel_id(&mut self, channel_id: ChannelId) {
		if !self.closed_opening_channel_ids.contains(&channel_id) {
			self.closed_opening_channel_ids.push(channel_id);
		}
	}

	fn channel_open_initiated(&mut self, channel_id: ChannelId) -> Result<bool, LightningError> {
		let changed = self.state.channel_open_initiated(channel_id)?;
		Ok(changed)
	}

	fn htlc_intercepted(
		&mut self, htlc: InterceptedHTLC, is_pending: impl FnMut(InterceptId) -> bool,
	) -> Result<(bool, Option<HTLCInterceptedAction>), LightningError> {
		if self.is_prunable() {
			return Err(ChannelStateError("Opening fee parameters have expired.".to_string()).into());
		}
		let action = self.state.htlc_intercepted(
			&self.opening_fee_params,
			&self.payment_size_msat,
			htlc,
			is_pending,
		)?;
		Ok(action)
	}

	fn clear_payment_queue(&mut self) -> Vec<InterceptedHTLC> {
		match &mut self.state {
			OutboundJITChannelState::PendingInitialPayment { payment_queue }
			| OutboundJITChannelState::PendingChannelOpen { payment_queue, .. }
			| OutboundJITChannelState::PendingSplice { payment_queue, .. }
			| OutboundJITChannelState::PendingPaymentForward { payment_queue, .. }
			| OutboundJITChannelState::PendingPayment { payment_queue, .. } => {
				payment_queue.clear()
			},
			OutboundJITChannelState::PaymentForwarded { .. } => Vec::new(),
		}
	}

	fn htlc_handling_failed(
		&mut self, failed_htlcs: &[InterceptId], is_pending: impl FnMut(InterceptId) -> bool,
	) -> Result<FeePaymentTransition, LightningError> {
		let action =
			self.state.htlc_handling_failed(&self.payment_size_msat, failed_htlcs, is_pending)?;
		Ok(action)
	}

	fn splice_initiated(
		&mut self, channel_id: ChannelId, splice_id: u128,
	) -> Result<(), LightningError> {
		self.state.splice_initiated(channel_id, splice_id)?;
		Ok(())
	}

	fn splice_negotiated(&mut self, channel_id: ChannelId, user_splice_id: u128) -> bool {
		self.state.splice_negotiated(channel_id, user_splice_id)
	}

	fn splice_abandoned(&mut self, channel_id: ChannelId, user_splice_id: u128) -> bool {
		self.state.splice_abandoned(channel_id, user_splice_id)
	}

	fn splice_failed(
		&mut self, channel_id: ChannelId, user_splice_id: u128,
	) -> Option<Vec<InterceptedHTLC>> {
		self.state.splice_failed(channel_id, user_splice_id)
	}

	fn channel_ready(
		&mut self, channel_id: ChannelId, user_splice_id: Option<u128>,
		is_pending: impl FnMut(InterceptId) -> bool,
	) -> Result<FeePaymentTransition, LightningError> {
		let action = self.state.channel_ready(
			channel_id,
			user_splice_id,
			&self.payment_size_msat,
			is_pending,
		)?;
		self.closed_opening_channel_ids.clear();
		Ok(action)
	}

	fn payment_forwarded(
		&mut self, prev_htlcs: &[InboundHTLCLocator], skimmed_fee_msat: u64,
	) -> Result<PaymentForwardedOutcome, LightningError> {
		let action = self.state.payment_forwarded(prev_htlcs, skimmed_fee_msat)?;
		Ok(action)
	}

	/// Drops the queued HTLCs for which `keep` returns `false`, keeping the current state.
	/// Returns whether anything was dropped.
	fn retain_htlcs(&mut self, keep: impl FnMut(&InterceptedHTLC) -> bool) -> bool {
		match &mut self.state {
			OutboundJITChannelState::PendingInitialPayment { payment_queue }
			| OutboundJITChannelState::PendingChannelOpen { payment_queue, .. }
			| OutboundJITChannelState::PendingSplice { payment_queue, .. }
			| OutboundJITChannelState::PendingPaymentForward { payment_queue, .. }
			| OutboundJITChannelState::PendingPayment { payment_queue, .. } => {
				payment_queue.retain_htlcs(keep)
			},
			OutboundJITChannelState::PaymentForwarded { .. } => false,
		}
	}

	/// Returns whether the HTLC with the given ID can be held for this channel. An HTLC that is
	/// already held or committed to `PendingPaymentForward` can always be presented again.
	fn can_queue_htlc(&self, intercept_id: InterceptId) -> bool {
		match &self.state {
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue,
				fee_payment_htlcs,
				..
			} => {
				fee_payment_htlcs.contains(&intercept_id)
					|| payment_queue.num_htlcs() < MAX_PENDING_HTLCS_PER_JIT_CHANNEL
					|| payment_queue.contains_htlc(intercept_id)
			},
			OutboundJITChannelState::PendingInitialPayment { payment_queue }
			| OutboundJITChannelState::PendingChannelOpen { payment_queue, .. }
			| OutboundJITChannelState::PendingSplice { payment_queue, .. }
			| OutboundJITChannelState::PendingPayment { payment_queue, .. } => {
				payment_queue.num_htlcs() < MAX_PENDING_HTLCS_PER_JIT_CHANNEL
					|| payment_queue.contains_htlc(intercept_id)
			},
			OutboundJITChannelState::PaymentForwarded { .. } => true,
		}
	}

	fn is_pending_initial_payment(&self) -> bool {
		matches!(self.state, OutboundJITChannelState::PendingInitialPayment { .. })
	}

	fn is_prunable(&self) -> bool {
		// We deem an OutboundJITChannel prunable if our offer expired and we haven't intercepted
		// any HTLCs initiating the flow yet.
		let is_expired = is_expired_opening_fee_params(&self.opening_fee_params);
		self.is_pending_initial_payment() && is_expired
	}

	fn set_funding_tx(&mut self, funding_tx: Transaction) {
		self.trust_model.set_funding_tx(funding_tx);
	}

	fn set_funding_tx_broadcast_safe(&mut self, funding_tx_broadcast_safe: bool) {
		self.trust_model.set_funding_tx_broadcast_safe(funding_tx_broadcast_safe);
	}

	fn should_broadcast_funding_transaction(&self) -> bool {
		self.trust_model.should_manually_broadcast(matches!(
			self.state,
			OutboundJITChannelState::PaymentForwarded { .. }
		))
	}

	fn get_channel_id(&self) -> Option<ChannelId> {
		match self.state {
			OutboundJITChannelState::PaymentForwarded { channel_id } => Some(channel_id),
			_ => None,
		}
	}

	fn get_funding_tx(&self) -> Option<&Transaction> {
		self.trust_model.get_funding_tx()
	}

	fn is_client_trusts_lsp(&self) -> bool {
		self.trust_model.is_client_trusts_lsp()
	}
}

/// Reason for rejecting a pending [`LSPS2ServiceEvent::BuyRequest`] via
/// [`LSPS2ServiceHandler::reject_buy_request`].
///
/// [`LSPS2ServiceEvent::BuyRequest`]: crate::lsps2::event::LSPS2ServiceEvent::BuyRequest
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LSPS2BuyRejectionReason {
	/// bLIP-50 `client_rejected_error` (code `1`). Valid for fixed and variable-amount buys.
	ClientRejected {
		/// Human-readable description of the rejection.
		message: String,
	},
	/// bLIP-52 `payment_size_too_small` (code `202`). Valid only when `payment_size_msat.is_some()`.
	PaymentSizeTooSmall {
		/// Human-readable description of the rejection.
		message: String,
	},
	/// bLIP-52 `payment_size_too_large` (code `203`). Valid only when `payment_size_msat.is_some()`.
	PaymentSizeTooLarge {
		/// Human-readable description of the rejection.
		message: String,
	},
}

/// Snapshot of live paid buy `user_channel_id`s across all peers (atomic per peer), as returned by
/// [`LSPS2ServiceHandler::live_paid_buy_ids`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LSPS2LivePaidBuyIds {
	/// Buys in `PendingChannelOpen` holding a complete pending payment (`awaiting_channel`).
	pub awaiting_channel: HashSet<u128>,
	/// Buys in `PendingSplice { negotiated: false }`.
	pub unnegotiated_splices: HashSet<u128>,
}

/// A buy whose [`LSPS2ServiceEvent::OpenChannel`] event was emitted but which does not yet have a
/// channel, and which holds a payment to forward once it has, as returned by
/// [`LSPS2ServiceHandler::buys_awaiting_channel`].
///
/// [`LSPS2ServiceEvent::OpenChannel`]: crate::lsps2::event::LSPS2ServiceEvent::OpenChannel
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuyAwaitingChannel {
	/// The `user_channel_id` of the buy's [`LSPS2ServiceEvent::OpenChannel`] event.
	///
	/// [`LSPS2ServiceEvent::OpenChannel`]: crate::lsps2::event::LSPS2ServiceEvent::OpenChannel
	pub user_channel_id: u128,
	/// The intercept SCID of the buy.
	pub intercept_scid: u64,
	/// The amount to forward to the client once its channel is ready.
	pub amt_to_forward_msat: u64,
	/// The fee to skim from the forwarded payment.
	pub opening_fee_msat: u64,
	/// The `valid_until` of the buy's `opening_fee_params`, past which a buy still awaiting its
	/// channel may be failed back, or served by a new channel rather than a splice.
	pub valid_until: LSPSDateTime,
}
pub(crate) struct PeerState {
	outbound_channels_by_intercept_scid: HashMap<u64, OutboundJITChannel>,
	intercept_scid_by_user_channel_id: HashMap<u128, u64>,
	pending_requests: HashMap<LSPSRequestId, LSPS2Request>,
	needs_persist: bool,
	/// Monotonic counter bumped on every committed mutation of persisted fields so optimistic
	/// persist-before-swap updates detect concurrent writers.
	version: u64,
}

impl PeerState {
	fn new() -> Self {
		let outbound_channels_by_intercept_scid = new_hash_map();
		let pending_requests = new_hash_map();
		let intercept_scid_by_user_channel_id = new_hash_map();
		let needs_persist = false;
		Self {
			outbound_channels_by_intercept_scid,
			pending_requests,
			intercept_scid_by_user_channel_id,
			needs_persist,
			version: 0,
		}
	}

	fn clone_persistable(&self) -> Self {
		Self {
			outbound_channels_by_intercept_scid: self.outbound_channels_by_intercept_scid.clone(),
			intercept_scid_by_user_channel_id: self.intercept_scid_by_user_channel_id.clone(),
			pending_requests: new_hash_map(),
			needs_persist: false,
			version: self.version,
		}
	}

	fn legacy_intercept_scid_by_channel_id(&self) -> HashMap<ChannelId, u64> {
		let mut map = new_hash_map();
		for (&intercept_scid, entry) in &self.outbound_channels_by_intercept_scid {
			if let Some(channel_id) = entry.state.associated_channel_id() {
				map.insert(channel_id, intercept_scid);
			}
		}
		map
	}

	fn insert_outbound_channel(&mut self, intercept_scid: u64, channel: OutboundJITChannel) {
		self.outbound_channels_by_intercept_scid.insert(intercept_scid, channel);
		self.needs_persist |= true;
		self.version = self.version.wrapping_add(1);
	}

	fn prune_pending_requests(&mut self) -> usize {
		let num_requests_before_prune = self.pending_requests.len();
		self.pending_requests.retain(|_, entry| {
			match entry {
				LSPS2Request::GetInfo(_) => false,
				LSPS2Request::Buy(request) => {
					// Prune any expired buy requests.
					!is_expired_opening_fee_params(&request.opening_fee_params)
				},
			}
		});
		num_requests_before_prune - self.pending_requests.len()
	}

	fn prune_expired_request_state(&mut self) -> (Vec<u64>, Vec<InterceptId>) {
		let mut pruned_scids = Vec::new();
		let mut htlcs_to_fail = Vec::new();
		self.outbound_channels_by_intercept_scid.retain(|intercept_scid, entry| {
			if entry.is_prunable() {
				// Drain any partial-MPP HTLCs held before expiry so the caller fails them back.
				htlcs_to_fail
					.extend(entry.clear_payment_queue().into_iter().map(|htlc| htlc.intercept_id));
				pruned_scids.push(*intercept_scid);
				self.intercept_scid_by_user_channel_id.retain(|_, iscid| intercept_scid != iscid);
				self.needs_persist |= true;
				self.version = self.version.wrapping_add(1);
				return false;
			}
			true
		});
		(pruned_scids, htlcs_to_fail)
	}

	fn handle_channel_closed(&mut self, channel_id: ChannelId) -> Option<ChannelClosedOutcome> {
		let mut changed = false;
		let mut htlcs_to_fail = Vec::new();
		let mut removed_scids = Vec::new();

		self.outbound_channels_by_intercept_scid.retain(|intercept_scid, entry| {
			match &mut entry.state {
				OutboundJITChannelState::PendingInitialPayment { .. } => true,
				OutboundJITChannelState::PendingChannelOpen {
					payment_queue,
					opening_channel_id,
					..
				} if *opening_channel_id == Some(channel_id) => {
					htlcs_to_fail
						.extend(payment_queue.clear().into_iter().map(|h| h.intercept_id));
					entry.record_closed_opening_channel_id(channel_id);
					entry.state = OutboundJITChannelState::PendingInitialPayment {
						payment_queue: PaymentQueue::new(),
					};
					changed = true;
					true
				},
				OutboundJITChannelState::PendingChannelOpen { .. } => true,
				OutboundJITChannelState::PendingSplice {
					payment_queue,
					channel_id: bound_channel_id,
					..
				} if *bound_channel_id == channel_id => {
					htlcs_to_fail
						.extend(payment_queue.clear().into_iter().map(|h| h.intercept_id));
					entry.state = OutboundJITChannelState::PendingInitialPayment {
						payment_queue: PaymentQueue::new(),
					};
					changed = true;
					true
				},
				OutboundJITChannelState::PendingSplice { .. } => true,
				OutboundJITChannelState::PendingPaymentForward {
					payment_queue,
					channel_id: bound_channel_id,
					fee_payment_htlcs,
					settled_fee_payment_htlcs,
					..
				} if *bound_channel_id == channel_id => {
					htlcs_to_fail
						.extend(payment_queue.clear().into_iter().map(|h| h.intercept_id));
					for id in fee_payment_htlcs.iter().copied() {
						if !settled_fee_payment_htlcs.contains(&id) && !htlcs_to_fail.contains(&id)
						{
							htlcs_to_fail.push(id);
						}
					}
					removed_scids.push(*intercept_scid);
					changed = true;
					false
				},
				OutboundJITChannelState::PendingPaymentForward { .. } => true,
				OutboundJITChannelState::PendingPayment {
					payment_queue,
					channel_id: bound_channel_id,
					..
				} if *bound_channel_id == channel_id => {
					htlcs_to_fail
						.extend(payment_queue.clear().into_iter().map(|h| h.intercept_id));
					removed_scids.push(*intercept_scid);
					changed = true;
					false
				},
				OutboundJITChannelState::PendingPayment { .. } => true,
				OutboundJITChannelState::PaymentForwarded { channel_id: bound_channel_id }
					if *bound_channel_id == channel_id =>
				{
					removed_scids.push(*intercept_scid);
					changed = true;
					false
				},
				OutboundJITChannelState::PaymentForwarded { .. } => true,
			}
		});

		if !removed_scids.is_empty() {
			self.intercept_scid_by_user_channel_id
				.retain(|_, iscid| !removed_scids.contains(iscid));
		}

		if changed {
			self.needs_persist = true;
			self.version = self.version.wrapping_add(1);
			Some(ChannelClosedOutcome { htlcs_to_fail, removed_scids })
		} else {
			None
		}
	}

	fn references_channel(&self, channel_id: ChannelId) -> bool {
		self.outbound_channels_by_intercept_scid
			.values()
			.any(|entry| entry.state.associated_channel_id() == Some(channel_id))
	}

	/// Returns the buy whose fee payment over `channel_id` an event about `prev_htlcs` reports on.
	///
	/// Any number of buys can await their fee payment over one channel once it is spliced for later
	/// buys, and other HTLCs over it are none of theirs. A buy whose HTLCs were not recorded, or an
	/// event that names none, is matched by channel, but only while that leaves a single buy.
	fn match_fee_payment(
		&self, channel_id: ChannelId, prev_htlcs: &[InboundHTLCLocator],
	) -> Option<FeePaymentMatch> {
		let candidates: Vec<(u64, &[InterceptId])> = self
			.outbound_channels_by_intercept_scid
			.iter()
			.filter_map(|(scid, entry)| Some((*scid, entry.state.fee_payment_over(channel_id)?)))
			.collect();
		let intercept_ids: Vec<InterceptId> =
			prev_htlcs.iter().filter_map(InboundHTLCLocator::intercept_id).collect();
		if intercept_ids.is_empty() {
			return only(candidates.iter()).map(|(scid, _)| FeePaymentMatch::Current(*scid));
		}
		let names = |recorded: &[InterceptId]| intercept_ids.iter().any(|id| recorded.contains(id));
		if let Some((scid, _)) = candidates.iter().find(|(_, recorded)| names(recorded)) {
			return Some(FeePaymentMatch::Current(*scid));
		}
		let awaiting = self
			.outbound_channels_by_intercept_scid
			.iter()
			.find(|(_, entry)| names(entry.state.awaiting_claim_htlcs_over(channel_id)));
		if let Some((scid, _)) = awaiting {
			return Some(FeePaymentMatch::AwaitingClaim(*scid));
		}
		only(candidates.iter().filter(|(_, recorded)| recorded.is_empty()))
			.map(|(scid, _)| FeePaymentMatch::Current(*scid))
	}

	/// Returns the intercept SCID of the buy whose current fee payment over `channel_id` an event
	/// about `prev_htlcs` reports on.
	fn fee_payment_buy_scid(
		&self, channel_id: ChannelId, prev_htlcs: &[InboundHTLCLocator],
	) -> Option<u64> {
		match self.match_fee_payment(channel_id, prev_htlcs)? {
			FeePaymentMatch::Current(scid) => Some(scid),
			FeePaymentMatch::AwaitingClaim(_) => None,
		}
	}

	/// Returns the buy whose fee payment over `channel_id` an event about `prev_htlcs` reports on,
	/// including a late claim of a fee payment that has failed.
	fn fee_payment_buy(
		&mut self, channel_id: ChannelId, prev_htlcs: &[InboundHTLCLocator],
	) -> Option<&mut OutboundJITChannel> {
		let intercept_scid = match self.match_fee_payment(channel_id, prev_htlcs)? {
			FeePaymentMatch::Current(scid) | FeePaymentMatch::AwaitingClaim(scid) => scid,
		};
		self.outbound_channels_by_intercept_scid.get_mut(&intercept_scid)
	}

	/// Whether a buy forwards its fee payment over `channel_id` from before its HTLCs were recorded,
	/// so that the channel's events can only be matched to it by channel.
	fn carries_unrecorded_fee_payment(&self, channel_id: ChannelId) -> bool {
		self.outbound_channels_by_intercept_scid
			.values()
			.any(|entry| entry.state.fee_payment_over(channel_id).is_some_and(<[_]>::is_empty))
	}

	/// Whether the channel was opened for a client-trusts-LSP buy whose funding transaction we have
	/// not broadcast yet. A channel ready before [`LSPS2ServiceHandler::channel_ready`] ran for it
	/// is found by its `user_channel_id`.
	fn withholds_funding(&self, channel_id: &ChannelId, user_channel_id: u128) -> bool {
		self.outbound_channels_by_intercept_scid.values().any(|entry| {
			let matches_channel = match entry.state.associated_channel_id() {
				Some(cid) => cid == *channel_id,
				None => entry.user_channel_id == user_channel_id,
			};
			matches_channel
				&& entry.is_client_trusts_lsp()
				&& !entry.should_broadcast_funding_transaction()
		})
	}

	/// Whether any buy is currently bound to a pending splice on `channel_id`.
	fn has_pending_splice_for_channel(&self, channel_id: ChannelId) -> bool {
		self.outbound_channels_by_intercept_scid.values().any(|entry| {
			matches!(
				entry.state,
				OutboundJITChannelState::PendingSplice { channel_id: c, .. } if c == channel_id
			)
		})
	}

	/// Whether any buy is currently bound to `splice_id`.
	fn has_pending_splice_id(&self, splice_id: u128) -> bool {
		self.outbound_channels_by_intercept_scid.values().any(|entry| {
			matches!(
				entry.state,
				OutboundJITChannelState::PendingSplice { splice_id: s, .. } if s == splice_id
			)
		})
	}

	/// Returns the intercept SCID of the buy awaiting a splice on `channel_id` with
	/// `user_splice_id`, if any.
	fn pending_splice_buy_scid(&self, channel_id: ChannelId, user_splice_id: u128) -> Option<u64> {
		self.outbound_channels_by_intercept_scid.iter().find_map(|(scid, entry)| match entry.state {
			OutboundJITChannelState::PendingSplice {
				channel_id: c,
				splice_id,
				..
			} if c == channel_id && splice_id == user_splice_id => Some(*scid),
			_ => None,
		})
	}

	fn pending_requests_and_channels(&self) -> usize {
		let pending_requests = self.pending_requests.len();
		let pending_outbound_channels = self
			.outbound_channels_by_intercept_scid
			.iter()
			.filter(|(_, v)| v.is_pending_initial_payment())
			.count();
		pending_requests + pending_outbound_channels
	}

	fn is_prunable(&self) -> bool {
		// Return whether the entire state is empty.
		self.pending_requests.is_empty() && self.outbound_channels_by_intercept_scid.is_empty()
	}
}

impl_writeable_tlv_based!(PeerState, {
	(0, outbound_channels_by_intercept_scid, required),
	(2, intercept_scid_by_user_channel_id, required),
	(4, _intercept_scid_by_channel_id, (legacy, HashMap<ChannelId, u64>, |_| Ok(()), |us: &PeerState| Some(us.legacy_intercept_scid_by_channel_id()))),
	(_unused, pending_requests, (static_value, new_hash_map())),
	(_unused, needs_persist, (static_value, false)),
	(_unused, version, (static_value, 0)),
});

macro_rules! get_or_insert_peer_state_entry {
	($self: ident, $outer_state_lock: expr, $message_queue_notifier: expr, $counterparty_node_id: expr) => {{
		// Return an internal error and abort if we hit the maximum allowed number of total peers.
		let is_limited_by_max_total_peers = $outer_state_lock.len() >= MAX_TOTAL_PEERS;
		match $outer_state_lock.entry(*$counterparty_node_id) {
			Entry::Vacant(e) => {
				if is_limited_by_max_total_peers {
					let error_response = LSPSResponseError {
						code: JSONRPC_INTERNAL_ERROR_ERROR_CODE,
						message: JSONRPC_INTERNAL_ERROR_ERROR_MESSAGE.to_string(), data: None,
					};

					let msg = LSPSMessage::Invalid(error_response);
					$message_queue_notifier.enqueue($counterparty_node_id, msg);

					let err = format!(
						"Dropping request from peer {} due to reaching maximally allowed number of total peers: {}",
						$counterparty_node_id, MAX_TOTAL_PEERS
					);

					return Err(LightningError { err, action: ErrorAction::IgnoreAndLog(Level::Error) });
				} else {
					e.insert(Mutex::new(PeerState::new()))
				}
			}
			Entry::Occupied(e) => {
				e.into_mut()
			}
		}

	}}
}

/// The main object allowing to send and receive bLIP-52 / LSPS2 messages.
pub struct LSPS2ServiceHandler<CM: Deref, K: KVStore + Clone, T: BroadcasterInterface>
where
	CM::Target: AChannelManager,
{
	channel_manager: CM,
	kv_store: K,
	tx_broadcaster: T,
	pending_messages: Arc<MessageQueue>,
	pending_events: Arc<EventQueue<K>>,
	per_peer_state: RwLock<HashMap<PublicKey, Mutex<PeerState>>>,
	peer_by_intercept_scid: RwLock<HashMap<u64, PublicKey>>,
	peer_by_channel_id: RwLock<HashMap<ChannelId, PublicKey>>,
	total_pending_requests: AtomicUsize,
	config: LSPS2ServiceConfig,
	persistence_in_flight: AtomicUsize,
}

impl<CM: Deref, K: KVStore + Clone, T: BroadcasterInterface + Clone> LSPS2ServiceHandler<CM, K, T>
where
	CM::Target: AChannelManager,
{
	/// Constructs a `LSPS2ServiceHandler`.
	pub(crate) fn new(
		per_peer_state: HashMap<PublicKey, Mutex<PeerState>>, pending_messages: Arc<MessageQueue>,
		pending_events: Arc<EventQueue<K>>, channel_manager: CM, kv_store: K, tx_broadcaster: T,
		config: LSPS2ServiceConfig,
	) -> Result<Self, lightning::io::Error> {
		let mut peer_by_intercept_scid = new_hash_map();
		let mut peer_by_channel_id = new_hash_map();
		for (node_id, peer_state) in per_peer_state.iter() {
			let peer_state_lock = peer_state.lock().unwrap();
			for (intercept_scid, entry) in
				peer_state_lock.outbound_channels_by_intercept_scid.iter()
			{
				let res = peer_by_intercept_scid.insert(*intercept_scid, *node_id);
				debug_assert!(res.is_none(), "Intercept SCIDs should never collide");
				if res.is_some() {
					return Err(lightning::io::Error::new(
						lightning::io::ErrorKind::InvalidData,
						"Failed to read LSPS2 peer state due to data inconsistencies: Intercept SCIDs should never collide",
					));
				}
				if let Some(channel_id) = entry.state.associated_channel_id() {
					if let Some(prev) = peer_by_channel_id.insert(channel_id, *node_id) {
						if prev != *node_id {
							debug_assert!(false, "Channel IDs should never collide across peers");
							return Err(lightning::io::Error::new(
								lightning::io::ErrorKind::InvalidData,
								"Failed to read LSPS2 peer state due to data inconsistencies: Channel IDs should never collide",
							));
						}
					}
				}
			}
		}

		Ok(Self {
			pending_messages,
			pending_events,
			per_peer_state: RwLock::new(per_peer_state),
			peer_by_intercept_scid: RwLock::new(peer_by_intercept_scid),
			peer_by_channel_id: RwLock::new(peer_by_channel_id),
			total_pending_requests: AtomicUsize::new(0),
			persistence_in_flight: AtomicUsize::new(0),
			channel_manager,
			kv_store,
			tx_broadcaster,
			config,
		})
	}

	/// Returns a reference to the used config.
	pub fn config(&self) -> &LSPS2ServiceConfig {
		&self.config
	}

	/// Returns whether the peer has any active LSPS2 requests.
	pub(crate) fn has_active_requests(&self, counterparty_node_id: &PublicKey) -> bool {
		let outer_state_lock = self.per_peer_state.read().unwrap();
		outer_state_lock.get(counterparty_node_id).is_some_and(|inner| {
			let peer_state = inner.lock().unwrap();
			!peer_state.outbound_channels_by_intercept_scid.is_empty()
		})
	}

	/// Used by LSP to inform a client requesting a JIT Channel the token they used is invalid.
	///
	/// Should be called in response to receiving a [`LSPS2ServiceEvent::GetInfo`] event.
	///
	/// [`LSPS2ServiceEvent::GetInfo`]: crate::lsps2::event::LSPS2ServiceEvent::GetInfo
	pub fn invalid_token_provided(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId,
	) -> Result<(), APIError> {
		let mut message_queue_notifier = self.pending_messages.notifier();

		let outer_state_lock = self.per_peer_state.read().unwrap();

		match outer_state_lock.get(counterparty_node_id) {
			Some(inner_state_lock) => {
				let mut peer_state_lock = inner_state_lock.lock().unwrap();

				match self.remove_pending_request(&mut peer_state_lock, &request_id) {
					Some(LSPS2Request::GetInfo(_)) => {
						let response = LSPS2Response::GetInfoError(LSPSResponseError {
							code: LSPS2_GET_INFO_REQUEST_UNRECOGNIZED_OR_STALE_TOKEN_ERROR_CODE,
							message: "an unrecognized or stale token was provided".to_string(),
							data: None,
						});
						let msg = LSPS2Message::Response(request_id, response).into();
						message_queue_notifier.enqueue(counterparty_node_id, msg);
						Ok(())
					},
					_ => Err(APIError::APIMisuseError {
						err: format!(
							"No pending get_info request for request_id: {:?}",
							request_id
						),
					}),
				}
			},
			None => Err(APIError::APIMisuseError {
				err: format!("No state for the counterparty exists: {}", counterparty_node_id),
			}),
		}
	}

	/// Used by LSP to reject a client's pending buy request with a bLIP-50/bLIP-52 error response.
	///
	/// Should be called in response to receiving a [`LSPS2ServiceEvent::BuyRequest`] event.
	///
	/// Returns [`APIError::APIMisuseError`] without removing the pending request if `reason` is
	/// [`LSPS2BuyRejectionReason::PaymentSizeTooSmall`] or
	/// [`LSPS2BuyRejectionReason::PaymentSizeTooLarge`] for a variable-amount buy
	/// (`payment_size_msat.is_none()`), or if no matching pending buy request exists.
	///
	/// [`LSPS2ServiceEvent::BuyRequest`]: crate::lsps2::event::LSPS2ServiceEvent::BuyRequest
	pub fn reject_buy_request(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId,
		reason: LSPS2BuyRejectionReason,
	) -> Result<(), APIError> {
		let mut message_queue_notifier = self.pending_messages.notifier();

		let outer_state_lock = self.per_peer_state.read().unwrap();

		match outer_state_lock.get(counterparty_node_id) {
			Some(inner_state_lock) => {
				let mut peer_state_lock = inner_state_lock.lock().unwrap();

				match peer_state_lock.pending_requests.get(&request_id) {
					Some(LSPS2Request::Buy(buy_request)) => {
						let (code, message) = match reason {
							LSPS2BuyRejectionReason::ClientRejected { message } => {
								(LSPS0_CLIENT_REJECTED_ERROR_CODE, message)
							},
							LSPS2BuyRejectionReason::PaymentSizeTooSmall { message } => {
								if buy_request.payment_size_msat.is_none() {
									return Err(APIError::APIMisuseError {
										err: "payment_size_too_small (202) is only valid when payment_size_msat is specified"
											.to_string(),
									});
								}
								(LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_SMALL_ERROR_CODE, message)
							},
							LSPS2BuyRejectionReason::PaymentSizeTooLarge { message } => {
								if buy_request.payment_size_msat.is_none() {
									return Err(APIError::APIMisuseError {
										err: "payment_size_too_large (203) is only valid when payment_size_msat is specified"
											.to_string(),
									});
								}
								(LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_LARGE_ERROR_CODE, message)
							},
						};

						let removed = self.remove_pending_request(&mut peer_state_lock, &request_id);
						debug_assert!(matches!(removed, Some(LSPS2Request::Buy(_))));

						let response = LSPS2Response::BuyError(LSPSResponseError {
							code,
							message,
							data: None,
						});
						let msg = LSPS2Message::Response(request_id, response).into();
						message_queue_notifier.enqueue(counterparty_node_id, msg);
						Ok(())
					},
					_ => Err(APIError::APIMisuseError {
						err: format!("No pending buy request for request_id: {:?}", request_id),
					}),
				}
			},
			None => Err(APIError::APIMisuseError {
				err: format!("No state for the counterparty exists: {}", counterparty_node_id),
			}),
		}
	}

	/// Used by LSP to provide fee parameters to a client requesting a JIT Channel.
	///
	/// Should be called in response to receiving a [`LSPS2ServiceEvent::GetInfo`] event.
	///
	/// [`LSPS2ServiceEvent::GetInfo`]: crate::lsps2::event::LSPS2ServiceEvent::GetInfo
	pub fn opening_fee_params_generated(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId,
		opening_fee_params_menu: Vec<LSPS2RawOpeningFeeParams>,
	) -> Result<(), APIError> {
		let mut message_queue_notifier = self.pending_messages.notifier();

		let outer_state_lock = self.per_peer_state.read().unwrap();

		match outer_state_lock.get(counterparty_node_id) {
			Some(inner_state_lock) => {
				let mut peer_state_lock = inner_state_lock.lock().unwrap();

				match self.remove_pending_request(&mut peer_state_lock, &request_id) {
					Some(LSPS2Request::GetInfo(_)) => {
						let mut opening_fee_params_menu: Vec<LSPS2OpeningFeeParams> =
							opening_fee_params_menu
								.into_iter()
								.map(|param| {
									param.into_opening_fee_params(
										&self.config.promise_secret,
										counterparty_node_id,
									)
								})
								.collect();
						opening_fee_params_menu.sort_by(|a, b| {
							match a.min_fee_msat.cmp(&b.min_fee_msat) {
								CmpOrdering::Equal => a.proportional.cmp(&b.proportional),
								other => other,
							}
						});
						let response = LSPS2Response::GetInfo(LSPS2GetInfoResponse {
							opening_fee_params_menu,
						});
						let msg = LSPS2Message::Response(request_id, response).into();
						message_queue_notifier.enqueue(counterparty_node_id, msg);
						Ok(())
					},
					_ => Err(APIError::APIMisuseError {
						err: format!(
							"No pending get_info request for request_id: {:?}",
							request_id
						),
					}),
				}
			},
			None => Err(APIError::APIMisuseError {
				err: format!("No state for the counterparty exists: {}", counterparty_node_id),
			}),
		}
	}

	/// Used by LSP to provide the client with the intercept scid, a unique `user_channel_id`, and
	/// `cltv_expiry_delta` to include in their invoice.
	///
	/// The intercept scid must be retrieved from [`ChannelManager::get_intercept_scid`]. The given
	/// `user_channel_id` must be locally unique and will eventually be returned via events to be
	/// used when opening the channel via [`ChannelManager::create_channel`]. Note implementors
	/// will need to ensure their calls to [`ChannelManager::create_channel`] are idempotent based
	/// on this identifier.
	///
	/// Should be called in response to receiving a [`LSPS2ServiceEvent::BuyRequest`] event.
	///
	/// `client_trusts_lsp`:
	/// * false (default) => "LSP trusts client": LSP broadcasts the funding
	///   transaction as soon as it is safe and forwards the payment normally.
	/// * true => "Client trusts LSP": LSP may defer broadcasting the funding
	///   transaction until after the client claims the forwarded HTLC(s).
	///
	/// [`ChannelManager::create_channel`]: lightning::ln::channelmanager::ChannelManager::create_channel
	/// [`ChannelManager::get_intercept_scid`]: lightning::ln::channelmanager::ChannelManager::get_intercept_scid
	/// [`LSPS2ServiceEvent::BuyRequest`]: crate::lsps2::event::LSPS2ServiceEvent::BuyRequest
	pub async fn invoice_parameters_generated(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId, intercept_scid: u64,
		cltv_expiry_delta: u32, client_trusts_lsp: bool, user_channel_id: u128,
	) -> Result<(), APIError> {
		let mut message_queue_notifier = self.pending_messages.notifier();
		let mut should_persist = false;

		match self.per_peer_state.read().unwrap().get(counterparty_node_id) {
			Some(inner_state_lock) => {
				let mut peer_state_lock = inner_state_lock.lock().unwrap();

				match self.remove_pending_request(&mut peer_state_lock, &request_id) {
					Some(LSPS2Request::Buy(buy_request)) => {
						{
							let mut peer_by_intercept_scid =
								self.peer_by_intercept_scid.write().unwrap();
							peer_by_intercept_scid.insert(intercept_scid, *counterparty_node_id);
						}

						let outbound_jit_channel = OutboundJITChannel::new(
							buy_request.payment_size_msat,
							buy_request.opening_fee_params,
							user_channel_id,
							client_trusts_lsp,
						);

						peer_state_lock
							.intercept_scid_by_user_channel_id
							.insert(user_channel_id, intercept_scid);
						peer_state_lock
							.insert_outbound_channel(intercept_scid, outbound_jit_channel);
						should_persist |= peer_state_lock.needs_persist;

						let response = LSPS2Response::Buy(LSPS2BuyResponse {
							jit_channel_scid: intercept_scid.into(),
							lsp_cltv_expiry_delta: cltv_expiry_delta,
							client_trusts_lsp,
						});
						let msg = LSPS2Message::Response(request_id, response).into();
						message_queue_notifier.enqueue(counterparty_node_id, msg);
					},
					_ => {
						return Err(APIError::APIMisuseError {
							err: format!("No pending buy request for request_id: {:?}", request_id),
						})
					},
				}
			},
			None => {
				return Err(APIError::APIMisuseError {
					err: format!("No state for the counterparty exists: {}", counterparty_node_id),
				})
			},
		};

		if should_persist {
			self.persist_peer_state(*counterparty_node_id).await.map_err(|e| {
				APIError::APIMisuseError {
					err: format!(
						"Failed to persist peer state for {}: {}",
						counterparty_node_id, e
					),
				}
			})?;
		}

		Ok(())
	}

	/// Forward [`Event::HTLCIntercepted`] event parameters into this function.
	///
	/// Will fail the intercepted HTLC if the intercept scid matches a payment we are expecting
	/// but the payment amount is incorrect or the expiry has passed.
	///
	/// Will generate a [`LSPS2ServiceEvent::OpenChannel`] event if the intercept scid matches a payment we are expected
	/// and the payment amount is correct and the offer has not expired.
	///
	/// Will return an error if the intercept scid does not match any of the ones we gave out.
	///
	/// Will fail the intercepted HTLC if its `expected_outbound_amount_msat` exceeds
	/// `inbound_amount_msat`, i.e., if the payer asked us to forward more than it delivered, if it
	/// declares a zero amount to forward, or if we already hold the maximum number of HTLCs for the
	/// JIT channel.
	///
	/// [`Event::HTLCIntercepted`]: lightning::events::Event::HTLCIntercepted
	/// [`LSPS2ServiceEvent::OpenChannel`]: crate::lsps2::event::LSPS2ServiceEvent::OpenChannel
	pub async fn htlc_intercepted(
		&self, intercept_scid: u64, intercept_id: InterceptId, expected_outbound_amount_msat: u64,
		payment_hash: PaymentHash, inbound_amount_msat: u64,
	) -> Result<(), LSPS2ServiceError> {
		let event_queue_notifier = self.pending_events.notifier();

		let counterparty_node_id = self
			.peer_by_intercept_scid
			.read()
			.unwrap()
			.get(&intercept_scid)
			.copied()
			.ok_or_else(|| {
				LSPS2ServiceError::InvalidState(format!("Unknown scid provided: {intercept_scid}"))
			})?;

		// `expected_outbound_amount_msat` is the `amt_to_forward` of the payer's own onion, so it
		// says nothing about what actually arrived. Everything below sizes channel opens and
		// forwards from it, which would let a payer have us spend our own funds, and a zero-value
		// HTLC would break the proportional fee split further down. Reject before mutating state.
		if expected_outbound_amount_msat == 0 || expected_outbound_amount_msat > inbound_amount_msat
		{
			self.channel_manager
				.get_cm()
				.fail_intercepted_htlc_with_reason(
					intercept_id,
					InterceptedHTLCFailureReason::UnknownNextPeer,
				)
				.map_err(api_err_to_invalid_state)?;
			return Err(LSPS2ServiceError::InvalidState(format!(
				"Intercepted HTLC {} declares {}msat to forward but delivered {}msat; failed back",
				intercept_id, expected_outbound_amount_msat, inbound_amount_msat
			)));
		}

		enum InterceptOutcome {
			Applied {
				action: Option<HTLCInterceptedAction>,
				user_channel_id: u128,
				max_client_to_self_delay: u32,
			},
			LimitExceeded,
			MissingChannel,
			Rejected {
				err: String,
				to_fail: Vec<InterceptId>,
			},
		}

		let htlc = InterceptedHTLC { intercept_id, expected_outbound_amount_msat, payment_hash };
		let channel_manager = self.channel_manager.get_cm();
		let outcome = self
			.persist_peer_state_update(counterparty_node_id, |peer_state| {
				let Some(jit_channel) =
					peer_state.outbound_channels_by_intercept_scid.get_mut(&intercept_scid)
				else {
					return Ok(PeerStateUpdate::Unchanged(InterceptOutcome::MissingChannel));
				};
				// Bound how many HTLCs a single JIT channel may hold without disturbing those
				// already queued.
				if !jit_channel.can_queue_htlc(intercept_id) {
					return Ok(PeerStateUpdate::Unchanged(InterceptOutcome::LimitExceeded));
				}
				let user_channel_id = jit_channel.user_channel_id;
				let max_client_to_self_delay =
					jit_channel.opening_fee_params.max_client_to_self_delay;
				match jit_channel
					.htlc_intercepted(htlc, |id| channel_manager.is_intercepted_htlc_pending(id))
				{
					Ok((changed, action)) => {
						let applied = InterceptOutcome::Applied {
							action,
							user_channel_id,
							max_client_to_self_delay,
						};
						if changed {
							Ok(PeerStateUpdate::Changed(applied))
						} else {
							Ok(PeerStateUpdate::Unchanged(applied))
						}
					},
					Err(e) => {
						let mut to_fail: Vec<InterceptId> = jit_channel
							.clear_payment_queue()
							.into_iter()
							.map(|h| h.intercept_id)
							.collect();
						if !to_fail.contains(&intercept_id) {
							to_fail.push(intercept_id);
						}
						peer_state.outbound_channels_by_intercept_scid.remove(&intercept_scid);
						peer_state
							.intercept_scid_by_user_channel_id
							.retain(|_, iscid| *iscid != intercept_scid);
						Ok(PeerStateUpdate::Changed(InterceptOutcome::Rejected {
							err: e.err,
							to_fail,
						}))
					},
				}
			})
			.await?
			.ok_or_else(|| {
				LSPS2ServiceError::InvalidState(format!(
					"No counterparty found for scid: {intercept_scid}"
				))
			})?;

		match outcome {
			InterceptOutcome::MissingChannel => Ok(()),
			InterceptOutcome::LimitExceeded => {
				self.channel_manager
					.get_cm()
					.fail_intercepted_htlc_with_reason(
						intercept_id,
						InterceptedHTLCFailureReason::TemporaryChannelFailure,
					)
					.map_err(api_err_to_invalid_state)?;
				Err(LSPS2ServiceError::InvalidState(format!(
					"Intercepted HTLC {} exceeds the limit of {} HTLCs held for intercept scid {}; failed back",
					intercept_id, MAX_PENDING_HTLCS_PER_JIT_CHANNEL, intercept_scid
				)))
			},
			InterceptOutcome::Rejected { err, to_fail } => {
				self.peer_by_intercept_scid.write().unwrap().remove(&intercept_scid);
				let channel_manager = self.channel_manager.get_cm();
				for id in to_fail {
					let _ = channel_manager.fail_intercepted_htlc_with_reason(
						id,
						InterceptedHTLCFailureReason::UnknownNextPeer,
					);
				}
				Err(LSPS2ServiceError::InvalidState(err))
			},
			InterceptOutcome::Applied { action, user_channel_id, max_client_to_self_delay } => {
				match action {
					Some(HTLCInterceptedAction::FailOrphanedHTLCs(orphaned)) => {
						self.fail_orphaned_htlcs(orphaned);
						Ok(())
					},
					Some(HTLCInterceptedAction::ForwardFeeHTLC(
						channel_id,
						amount_to_forward_msat,
					)) => self
						.forward_htlcs(
							&counterparty_node_id,
							&channel_id,
							[(intercept_id, amount_to_forward_msat)],
						)
						.map_err(|(e, _)| api_err_to_invalid_state(e)),
					Some(HTLCInterceptedAction::ForwardHTLC(channel_id)) => self
						.forward_htlcs(
							&counterparty_node_id,
							&channel_id,
							[(intercept_id, expected_outbound_amount_msat)],
						)
						.map_err(|(e, _)| api_err_to_invalid_state(e)),
					Some(HTLCInterceptedAction::ForwardPayment(
						channel_id,
						fee_payment,
						orphaned,
					)) => {
						self.fail_orphaned_htlcs(orphaned);
						self.forward_fee_payment(
							&counterparty_node_id,
							intercept_scid,
							ForwardPaymentAction(channel_id, fee_payment),
						)
						.await
					},
					Some(HTLCInterceptedAction::OpenChannel(open_channel_params)) => {
						let event = LSPS2ServiceEvent::OpenChannel {
							their_network_key: counterparty_node_id,
							amt_to_forward_msat: open_channel_params.amt_to_forward_msat,
							opening_fee_msat: open_channel_params.opening_fee_msat,
							user_channel_id,
							intercept_scid,
							max_client_to_self_delay: Some(max_client_to_self_delay),
						};
						event_queue_notifier.enqueue(event);
						Ok(())
					},
					None => Ok(()),
				}
			},
		}
	}

	/// Forward [`Event::HTLCHandlingFailed`] event parameter into this function.
	///
	/// Will drop any HTLC that failed from the payment it belongs to, leaving the other HTLCs of
	/// that payment, and any other payment queued on the same intercept scid, in place.
	///
	/// For a failed forward of a JIT channel's fee payment, named by the event's `prev_htlcs`,
	/// will attempt to forward the next payment in the queue if one is present. Will do nothing
	/// for any other HTLC that failed over the channel, or if the payment queue is empty. A fee
	/// payment from before its HTLCs were recorded, or an event naming none, is matched by channel
	/// while that leaves a single JIT channel.
	///
	/// [`Event::HTLCHandlingFailed`]: lightning::events::Event::HTLCHandlingFailed
	pub async fn htlc_handling_failed(
		&self, failure_type: HTLCHandlingFailureType, prev_htlcs: &[InboundHTLCLocator],
	) -> Result<(), LSPS2ServiceError> {
		// The failure names the intercept scid but not the HTLC, so only the HTLCs the channel
		// manager no longer holds are dropped. Several payments, each split over several HTLCs,
		// share one intercept scid, and a failure on that scid says nothing about the rest of them.
		// The HTLC is already failed back by the time we see this, so there is nothing left for us
		// to fail.
		if let HTLCHandlingFailureType::InvalidForward { requested_forward_scid } = &failure_type {
			let counterparty_node_id = self
				.peer_by_intercept_scid
				.read()
				.unwrap()
				.get(requested_forward_scid)
				.copied();
			if let Some(counterparty_node_id) = counterparty_node_id {
				let channel_manager = self.channel_manager.get_cm();
				self.persist_peer_state_update(counterparty_node_id, |peer_state| {
					let changed = peer_state
						.outbound_channels_by_intercept_scid
						.get_mut(requested_forward_scid)
						.is_some_and(|jit_channel| {
							jit_channel.retain_htlcs(|htlc| {
								channel_manager.is_intercepted_htlc_pending(htlc.intercept_id)
							})
						});
					if changed {
						Ok(PeerStateUpdate::Changed(()))
					} else {
						Ok(PeerStateUpdate::Unchanged(()))
					}
				})
				.await?;
			}
		}
		if let HTLCHandlingFailureType::Forward { channel_id, .. } = failure_type {
			let counterparty_node_id =
				self.peer_by_channel_id.read().unwrap().get(&channel_id).copied();
			if let Some(counterparty_node_id) = counterparty_node_id {
				let channel_manager = self.channel_manager.get_cm();
				let next_transition = self
					.persist_peer_state_update(counterparty_node_id, |peer_state| {
						let failed_htlcs: Vec<InterceptId> = prev_htlcs
							.iter()
							.filter_map(InboundHTLCLocator::intercept_id)
							.collect();
						let intercept_scid = match peer_state
							.match_fee_payment(channel_id, prev_htlcs)
						{
							Some(FeePaymentMatch::Current(intercept_scid)) => intercept_scid,
							Some(FeePaymentMatch::AwaitingClaim(intercept_scid)) => {
								let jit_channel = peer_state
									.outbound_channels_by_intercept_scid
									.get_mut(&intercept_scid)
									.expect(
										"match_fee_payment returned an existing intercept_scid",
									);
								jit_channel.state.forget_awaited_over(channel_id, &failed_htlcs);
								return Ok(PeerStateUpdate::Changed(None));
							},
							None => return Ok(PeerStateUpdate::Unchanged(None)),
						};
						let jit_channel = peer_state
							.outbound_channels_by_intercept_scid
							.get_mut(&intercept_scid)
							.expect("match_fee_payment returned an existing intercept_scid");
						let transition = jit_channel
							.htlc_handling_failed(&failed_htlcs, |id| {
								channel_manager.is_intercepted_htlc_pending(id)
							})
							.map_err(|e| {
								LSPS2ServiceError::InvalidState(format!(
									"Unable to fail HTLC: {}.",
									e.err
								))
							})?;
						Ok(PeerStateUpdate::Changed(Some((intercept_scid, transition))))
					})
					.await?
					.flatten();
				if let Some((intercept_scid, transition)) = next_transition {
					self.fail_orphaned_htlcs(transition.orphaned_htlcs);
					if let Some(forward_payment) = transition.forward {
						self.forward_fee_payment(
							&counterparty_node_id,
							intercept_scid,
							forward_payment,
						)
						.await?;
					}
				}
			}
		}

		Ok(())
	}

	/// Forward [`Event::PaymentForwarded`] event parameter into this function.
	///
	/// Will register the forwarded payment as having paid the JIT channel fee, and forward any held
	/// and future HTLCs for the SCID of the initial invoice.
	///
	/// A payment made of several HTLCs is reported by one [`Event::PaymentForwarded`] per HTLC,
	/// each carrying the part of the opening fee skimmed from that HTLC, so every one of these
	/// events needs to be forwarded. Once the skimmed fees add up to the promised opening fee, any
	/// HTLCs that were being held for that JIT channel are forwarded. In a `client_trusts_lsp`
	/// flow, once the fee has been fully paid, the channel's funding transaction will be
	/// broadcasted.
	///
	/// The event's `prev_htlcs` tell the fee payment from any other payment forwarded over the
	/// channel, which may carry several JIT channels' buys once spliced for later ones. Events and
	/// state from before HTLCs were recorded are matched by channel alone.
	///
	/// `prev_htlcs` is also used to recognize events that report a forward that was already
	/// accounted for, e.g., as they are replayed, so it is safe to call this repeatedly for the
	/// same event. Events serialized by LDK versions prior to 0.3 don't provide HTLC IDs, so the
	/// fees skimmed from the forwards they report aren't counted towards the opening fee.
	///
	/// Note that `next_channel_id` and `skimmed_fee_msat` are required to be provided.
	/// Therefore, the corresponding [`Event::PaymentForwarded`] events need to be generated and
	/// serialized by LDK versions greater or equal to 0.0.122.
	///
	/// [`Event::PaymentForwarded`]: lightning::events::Event::PaymentForwarded
	pub async fn payment_forwarded(
		&self, next_channel_id: ChannelId, prev_htlcs: &[InboundHTLCLocator], skimmed_fee_msat: u64,
	) -> Result<(), LSPS2ServiceError> {
		let counterparty_node_id =
			self.peer_by_channel_id.read().unwrap().get(&next_channel_id).copied();
		let Some(counterparty_node_id) = counterparty_node_id else {
			return Ok(());
		};

		let forward_htlcs_action = self
			.persist_peer_state_update(counterparty_node_id, |peer_state| {
				if let Some(jit_channel) = peer_state.fee_payment_buy(next_channel_id, prev_htlcs) {
					let outcome = jit_channel
						.payment_forwarded(prev_htlcs, skimmed_fee_msat)
						.map_err(|e| {
							LSPS2ServiceError::InvalidState(format!(
								"Forwarded payment was not applicable for JIT channel: {}",
								e.err
							))
						})?;
					match outcome {
						PaymentForwardedOutcome::Completed(action) => {
							Ok(PeerStateUpdate::Changed(Some(action)))
						},
						PaymentForwardedOutcome::NoOp => Ok(PeerStateUpdate::Unchanged(None)),
						PaymentForwardedOutcome::Partial => Ok(PeerStateUpdate::Changed(None)),
					}
				} else {
					Ok(PeerStateUpdate::Unchanged(None))
				}
			})
			.await?
			.flatten();

		// Retried on every forward over the channel, e.g. after the client reconnects.
		{
			let outer_state_lock = self.per_peer_state.read().unwrap();
			if let Some(inner_state_lock) = outer_state_lock.get(&counterparty_node_id) {
				let peer_state = inner_state_lock.lock().unwrap();
				for jit_channel in peer_state.outbound_channels_by_intercept_scid.values() {
					if jit_channel.get_channel_id() == Some(next_channel_id) {
						self.broadcast_funding_transaction_if_applies(jit_channel);
					}
				}
			}
		}

		let mut forward_err = None;
		if let Some(ForwardHTLCsAction(channel_id, htlcs)) = forward_htlcs_action {
			// The fee is paid, so a failed forward must not block finalizing.
			for htlc in htlcs {
				if let Err(e) = self.channel_manager.get_cm().forward_intercepted_htlc(
					htlc.intercept_id,
					&channel_id,
					counterparty_node_id,
					htlc.expected_outbound_amount_msat,
				) {
					forward_err.get_or_insert(e);
				}
			}
		}

		match forward_err {
			Some(e) => Err(api_err_to_invalid_state(e)),
			None => Ok(()),
		}
	}

	/// Forward [`Event::ChannelClosed`] event parameter into this function.
	///
	/// Cleans up all JIT channel state referencing `channel_id` across opening, pending splice,
	/// pending fee forward, pending payment, and completed states, persisting before failing any
	/// held HTLCs back with [`InterceptedHTLCFailureReason::TemporaryChannelFailure`]. Replaying
	/// this method for an already-closed or unknown channel is a no-op returning `Ok(())`.
	///
	/// [`Event::ChannelClosed`]: lightning::events::Event::ChannelClosed
	pub async fn channel_closed(&self, channel_id: ChannelId) -> Result<(), LSPS2ServiceError> {
		let counterparty_node_id =
			self.peer_by_channel_id.read().unwrap().get(&channel_id).copied();
		let Some(counterparty_node_id) = counterparty_node_id else {
			return Ok(());
		};

		let outcome = self
			.persist_peer_state_update(counterparty_node_id, |peer_state| {
				match peer_state.handle_channel_closed(channel_id) {
					Some(outcome) => Ok(PeerStateUpdate::Changed(Some(outcome))),
					None => Ok(PeerStateUpdate::Unchanged(None)),
				}
			})
			.await?
			.flatten();

		if let Some(ChannelClosedOutcome { htlcs_to_fail, removed_scids }) = outcome {
			if !removed_scids.is_empty() {
				let mut peer_by_scid = self.peer_by_intercept_scid.write().unwrap();
				for scid in removed_scids {
					peer_by_scid.remove(&scid);
				}
			}
			self.peer_by_channel_id.write().unwrap().remove(&channel_id);
			let channel_manager = self.channel_manager.get_cm();
			for intercept_id in htlcs_to_fail {
				let _ = channel_manager.fail_intercepted_htlc_with_reason(
					intercept_id,
					InterceptedHTLCFailureReason::TemporaryChannelFailure,
				);
			}
		}

		Ok(())
	}

	/// Records the `channel_id` of an active channel open attempt for `user_channel_id`.
	///
	/// Call this after `ChannelManager::create_channel` (and again if `channel_id` updates from
	/// the temporary channel ID to the final funding channel ID) so [`Self::channel_closed`] and
	/// [`Self::channel_open_failed_for_channel`] can cleanly distinguish this open from a later
	/// retry of the same buy.
	pub async fn channel_open_initiated(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128, channel_id: &ChannelId,
	) -> Result<(), LSPS2ServiceError> {
		let updated = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let intercept_scid = peer_state
					.intercept_scid_by_user_channel_id
					.get(&user_channel_id)
					.copied()
					.ok_or_else(|| {
						LSPS2ServiceError::InvalidState(format!(
							"Could not find a channel with user_channel_id {}",
							user_channel_id
						))
					})?;
				let jit_channel = peer_state
					.outbound_channels_by_intercept_scid
					.get_mut(&intercept_scid)
					.ok_or_else(|| {
						LSPS2ServiceError::InvalidState(format!(
							"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
							intercept_scid, user_channel_id,
						))
					})?;
				let changed = jit_channel.channel_open_initiated(*channel_id).map_err(|e| {
					LSPS2ServiceError::InvalidState(format!(
						"Unable to record opening channel id: {}",
						e.err
					))
				})?;
				if changed {
					Ok(PeerStateUpdate::Changed(true))
				} else {
					Ok(PeerStateUpdate::Unchanged(false))
				}
			})
			.await?
			.ok_or_else(|| {
				LSPS2ServiceError::InvalidState(format!(
					"No counterparty state for: {}",
					counterparty_node_id
				))
			})?;

		if updated {
			self.peer_by_channel_id.write().unwrap().insert(*channel_id, *counterparty_node_id);
		}
		Ok(())
	}

	/// Replay-safe counterpart to [`Self::channel_open_failed_with_reason`] scoped to `channel_id`.
	///
	/// Designed to be called from [`Event::ChannelClosed`] before emitting user events: if
	/// `channel_id` was already closed or belongs to an earlier open attempt superseded by a
	/// live retry, this returns `Ok(())` without disturbing the retried buy. Otherwise it records
	/// `channel_id` as closed, resets `PendingChannelOpen` to `PendingInitialPayment`, persists,
	/// and then fails held HTLCs back with `failure_reason`.
	///
	/// [`Event::ChannelClosed`]: lightning::events::Event::ChannelClosed
	pub async fn channel_open_failed_for_channel(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128, channel_id: &ChannelId,
		failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let live_channels =
			self.channel_manager.get_cm().list_channels_with_counterparty(counterparty_node_id);
		let outcome = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let Some(intercept_scid) =
					peer_state.intercept_scid_by_user_channel_id.get(&user_channel_id).copied()
				else {
					return Ok(PeerStateUpdate::Unchanged(None));
				};
				let Some(jit_channel) =
					peer_state.outbound_channels_by_intercept_scid.get_mut(&intercept_scid)
				else {
					return Ok(PeerStateUpdate::Unchanged(None));
				};
				if jit_channel.closed_opening_channel_ids.contains(channel_id) {
					return Ok(PeerStateUpdate::Unchanged(None));
				}
				let (htlcs, prev_opening_id) = match &mut jit_channel.state {
					OutboundJITChannelState::PendingChannelOpen {
						payment_queue,
						opening_channel_id,
						..
					} => {
						if let Some(active_id) = *opening_channel_id {
							if active_id != *channel_id
								&& live_channels.iter().any(|c| c.channel_id == active_id)
							{
								// A newer retry open is live; ignore this replayed close of an old channel.
								return Ok(PeerStateUpdate::Unchanged(None));
							}
						}
						let prev_id = *opening_channel_id;
						let htlcs: Vec<InterceptId> =
							payment_queue.clear().into_iter().map(|h| h.intercept_id).collect();
						(htlcs, prev_id)
					},
					_ => return Ok(PeerStateUpdate::Unchanged(None)),
				};
				jit_channel.record_closed_opening_channel_id(*channel_id);
				if let Some(prev_id) = prev_opening_id {
					jit_channel.record_closed_opening_channel_id(prev_id);
				}
				jit_channel.state = OutboundJITChannelState::PendingInitialPayment {
					payment_queue: PaymentQueue::new(),
				};
				let drop_channel_id = !peer_state.references_channel(*channel_id);
				let drop_prev_id =
					prev_opening_id.filter(|id| !peer_state.references_channel(*id));
				Ok(PeerStateUpdate::Changed(Some((htlcs, drop_channel_id, drop_prev_id))))
			})
			.await?
			.flatten();

		if let Some((htlcs, drop_channel_id, drop_prev_id)) = outcome {
			if drop_channel_id || drop_prev_id.is_some() {
				let mut peer_by_chan = self.peer_by_channel_id.write().unwrap();
				if drop_channel_id {
					peer_by_chan.remove(channel_id);
				}
				if let Some(prev_id) = drop_prev_id {
					peer_by_chan.remove(&prev_id);
				}
			}
			let channel_manager = self.channel_manager.get_cm();
			for intercept_id in htlcs {
				let _ = channel_manager
					.fail_intercepted_htlc_with_reason(intercept_id, failure_reason);
			}
		}

		Ok(())
	}

	/// Returns all buys currently in `PendingSplice`, optionally filtered to `counterparty_node_id`.
	pub fn pending_splices(&self, counterparty_node_id: Option<&PublicKey>) -> Vec<PendingSplice> {
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let mut res = Vec::new();
		let collect_peer = |peer: PublicKey, peer_state: &PeerState, out: &mut Vec<PendingSplice>| {
			for (&intercept_scid, entry) in &peer_state.outbound_channels_by_intercept_scid {
				if let OutboundJITChannelState::PendingSplice {
					channel_id,
					splice_id,
					negotiated,
					..
				} = entry.state
				{
					out.push(PendingSplice {
						counterparty_node_id: peer,
						channel_id,
						user_splice_id: splice_id,
						user_channel_id: entry.user_channel_id,
						intercept_scid,
						negotiated,
						valid_until: entry.opening_fee_params.valid_until.clone(),
					});
				}
			}
		};
		match counterparty_node_id {
			Some(peer) => {
				if let Some(inner_lock) = outer_state_lock.get(peer) {
					collect_peer(*peer, &inner_lock.lock().unwrap(), &mut res);
				}
			},
			None => {
				for (&peer, inner_lock) in outer_state_lock.iter() {
					collect_peer(peer, &inner_lock.lock().unwrap(), &mut res);
				}
			},
		}
		res
	}

	/// Reconciles persisted `PendingSplice` buys against `ChannelManager` at node startup, before
	/// peers connect or background tasks begin handling events.
	///
	/// For each `PendingSplice`:
	/// - if its channel no longer exists in `ChannelManager`, resets the buy to
	///   `PendingInitialPayment`, persists, and fails held HTLCs back with
	///   [`InterceptedHTLCFailureReason::TemporaryChannelFailure`];
	/// - else if [`ChannelManager::splice_request_pending`] returns `true` (live splice or queued
	///   `ChannelReady`/`SpliceNegotiationFailed` event), keeps the binding;
	/// - else reverts the buy to `PendingChannelOpen` and persists so the buy can be served again.
	///
	/// [`ChannelManager::splice_request_pending`]: lightning::ln::channelmanager::ChannelManager::splice_request_pending
	pub async fn reconcile_on_startup(&self) -> Result<(), LSPS2ServiceError> {
		let peers: Vec<PublicKey> =
			self.per_peer_state.read().unwrap().keys().copied().collect();
		let channel_manager = self.channel_manager.get_cm();

		for peer in peers {
			let live_channel_ids: Vec<ChannelId> = channel_manager
				.list_channels_with_counterparty(&peer)
				.into_iter()
				.map(|c| c.channel_id)
				.collect();
			let outcome = self
				.persist_peer_state_update(peer, |peer_state| {
					let mut changed = false;
					let mut htlcs_to_fail = Vec::new();
					let mut touched_channels = Vec::new();

					for entry in peer_state.outbound_channels_by_intercept_scid.values_mut() {
						let channel_id = match entry.state {
							OutboundJITChannelState::PendingSplice { channel_id, .. } => channel_id,
							_ => continue,
						};
						match entry.state.reconcile_pending_splice(
							|cid| live_channel_ids.contains(&cid),
							|cid, sid| channel_manager.splice_request_pending(&cid, &peer, sid),
						) {
							ReconcilePendingSpliceAction::Keep => {},
							ReconcilePendingSpliceAction::ResolvedClosed(htlcs) => {
								changed = true;
								htlcs_to_fail.extend(htlcs);
								touched_channels.push(channel_id);
							},
							ReconcilePendingSpliceAction::RevertedToPendingChannelOpen => {
								changed = true;
								touched_channels.push(channel_id);
							},
						}
					}

					if changed {
						let drop_channels: Vec<ChannelId> = touched_channels
							.into_iter()
							.filter(|cid| !peer_state.references_channel(*cid))
							.collect();
						Ok(PeerStateUpdate::Changed(Some((htlcs_to_fail, drop_channels))))
					} else {
						Ok(PeerStateUpdate::Unchanged(None))
					}
				})
				.await?
				.flatten();

			if let Some((htlcs_to_fail, drop_channels)) = outcome {
				if !drop_channels.is_empty() {
					let mut peer_by_chan = self.peer_by_channel_id.write().unwrap();
					for cid in drop_channels {
						peer_by_chan.remove(&cid);
					}
				}
				for intercept_id in htlcs_to_fail {
					let _ = channel_manager.fail_intercepted_htlc_with_reason(
						intercept_id,
						InterceptedHTLCFailureReason::TemporaryChannelFailure,
					);
				}
			}
		}

		Ok(())
	}

	/// Abandons a pending JIT‐open flow for `user_channel_id`, removing all local state.
	///
	/// This removes the intercept SCID, any outbound channel state, and associated
	/// channel‐ID mappings for the specified `user_channel_id`, but only while no payment
	/// has been forwarded yet and no channel has been opened on-chain.
	/// Any held HTLCs for the pending flow are failed backwards before the local state
	/// is removed.
	///
	/// Returns an error if:
	///  - there is no channel matching `user_channel_id`, or
	///  - a payment has already been forwarded or a channel has already been opened
	///
	/// Note: this does *not* close or roll back any on‐chain channel which may already
	/// have been opened. The caller must call this before or instead of initiating the channel
	/// open, as it only affects the local LSPS2 state and doesn't affect any channels that
	/// might already exist on-chain. Any pending channel open attempts must be managed
	/// separately.
	pub async fn channel_open_abandoned(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
	) -> Result<(), LSPS2ServiceError> {
		self.channel_open_abandoned_with_reason(
			counterparty_node_id,
			user_channel_id,
			InterceptedHTLCFailureReason::TemporaryChannelFailure,
		)
		.await
	}

	/// Abandons a pending JIT‐open flow for `user_channel_id`, removing all local state and
	/// failing any held HTLCs back with `failure_reason`.
	///
	/// See [`Self::channel_open_abandoned`].
	pub async fn channel_open_abandoned_with_reason(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
		failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let (intercept_scid, intercepted_htlcs) = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let intercept_scid = peer_state
					.intercept_scid_by_user_channel_id
					.get(&user_channel_id)
					.copied()
					.ok_or_else(|| {
						LSPS2ServiceError::InvalidState(format!(
							"Could not find a channel with user_channel_id {}",
							user_channel_id
						))
					})?;

				let jit_channel = peer_state
					.outbound_channels_by_intercept_scid
					.get_mut(&intercept_scid)
					.ok_or_else(|| {
						LSPS2ServiceError::InvalidState(format!(
							"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
							intercept_scid, user_channel_id,
						))
					})?;

				let intercepted_htlcs = match &mut jit_channel.state {
					OutboundJITChannelState::PendingInitialPayment { payment_queue }
					| OutboundJITChannelState::PendingChannelOpen { payment_queue, .. } => {
						payment_queue.clear()
					},
					_ => {
						return Err(LSPS2ServiceError::InvalidState(
							"Cannot abandon channel open after channel creation or payment forwarding"
								.to_string(),
						));
					},
				};

				peer_state.intercept_scid_by_user_channel_id.remove(&user_channel_id);
				peer_state.outbound_channels_by_intercept_scid.remove(&intercept_scid);
				Ok(PeerStateUpdate::Changed((intercept_scid, intercepted_htlcs)))
			})
			.await?
			.ok_or_else(|| {
				LSPS2ServiceError::InvalidState(format!(
					"No counterparty state for: {}",
					counterparty_node_id
				))
			})?;

		self.peer_by_intercept_scid.write().unwrap().remove(&intercept_scid);
		for htlc in intercepted_htlcs {
			let _ = self
				.channel_manager
				.get_cm()
				.fail_intercepted_htlc_with_reason(htlc.intercept_id, failure_reason);
		}

		Ok(())
	}

	/// Used to fail intercepted HTLCs backwards when a channel open attempt ultimately fails.
	///
	/// This function should be called after receiving an [`LSPS2ServiceEvent::OpenChannel`] event
	/// but only if the channel could not be successfully established. It resets the JIT channel
	/// state so that the payer may try the payment again, failing held HTLCs with
	/// [`InterceptedHTLCFailureReason::TemporaryChannelFailure`].
	///
	/// [`LSPS2ServiceEvent::OpenChannel`]: crate::lsps2::event::LSPS2ServiceEvent::OpenChannel
	pub async fn channel_open_failed(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
	) -> Result<(), LSPS2ServiceError> {
		self.channel_open_failed_with_reason(
			counterparty_node_id,
			user_channel_id,
			InterceptedHTLCFailureReason::TemporaryChannelFailure,
		)
		.await
	}

	/// Fails intercepted HTLCs backwards with `failure_reason` when a channel open attempt
	/// fails or expires, resetting the JIT channel state to `PendingInitialPayment`.
	///
	/// Use [`InterceptedHTLCFailureReason::TemporaryChannelFailure`] for transient open or
	/// disconnect failures and [`InterceptedHTLCFailureReason::UnknownNextPeer`] for an expired
	/// `valid_until` or explicit client rejection.
	pub async fn channel_open_failed_with_reason(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
		failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let intercepted_htlcs = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let intercept_scid = peer_state
					.intercept_scid_by_user_channel_id
					.get(&user_channel_id)
					.copied()
					.ok_or_else(|| {
						LSPS2ServiceError::InvalidState(format!(
							"Could not find a channel with user_channel_id {}",
							user_channel_id
						))
					})?;

				let jit_channel = peer_state
					.outbound_channels_by_intercept_scid
					.get_mut(&intercept_scid)
					.ok_or_else(|| {
						LSPS2ServiceError::InvalidState(format!(
							"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
							intercept_scid, user_channel_id,
						))
					})?;

				if let OutboundJITChannelState::PendingChannelOpen { payment_queue, .. } =
					&mut jit_channel.state
				{
					let intercepted_htlcs = payment_queue.clear();
					jit_channel.state = OutboundJITChannelState::PendingInitialPayment {
						payment_queue: PaymentQueue::new(),
					};
					Ok(PeerStateUpdate::Changed(intercepted_htlcs))
				} else {
					Err(LSPS2ServiceError::InvalidState(
						"Channel is not in the PendingChannelOpen state.".to_string(),
					))
				}
			})
			.await?
			.ok_or_else(|| {
				LSPS2ServiceError::InvalidState(format!(
					"No counterparty state for: {}",
					counterparty_node_id
				))
			})?;

		for htlc in intercepted_htlcs {
			// A missing intercept has already been released; still reset this LSPS2 state.
			let _ = self
				.channel_manager
				.get_cm()
				.fail_intercepted_htlc_with_reason(htlc.intercept_id, failure_reason);
		}

		Ok(())
	}

	/// Returns the buys of `counterparty_node_id` whose [`LSPS2ServiceEvent::OpenChannel`] event
	/// was emitted but which do not yet have a channel, and which hold a payment to forward once
	/// they have: a whole one if the buy set `payment_size_msat`, one covering the opening fee if
	/// not.
	///
	/// A buy drops a held HTLC once [`Self::htlc_handling_failed`] reports it failed back, e.g., as
	/// it neared its expiry, and is listed again once such a payment arrives, a retry or any other
	/// payment to its intercept SCID.
	///
	/// [`LSPS2ServiceEvent::OpenChannel`] events are not replayed once handled, so use this to
	/// resume buys you deferred, e.g., to wait for an existing channel with the client to become
	/// usable, after a restart or when the client reconnects. A buy whose channel you are already
	/// opening is listed too, until [`Self::channel_ready`] is called for it, and so is a buy whose
	/// event is still queued, so handling a listed buy must be idempotent with handling its event,
	/// as a replayed event's must be.
	///
	/// [`LSPS2ServiceEvent::OpenChannel`]: crate::lsps2::event::LSPS2ServiceEvent::OpenChannel
	pub fn buys_awaiting_channel(
		&self, counterparty_node_id: &PublicKey,
	) -> Vec<BuyAwaitingChannel> {
		let channel_manager = self.channel_manager.get_cm();
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let Some(inner_state_lock) = outer_state_lock.get(counterparty_node_id) else {
			return Vec::new();
		};
		let peer_state = inner_state_lock.lock().unwrap();
		peer_state
			.outbound_channels_by_intercept_scid
			.iter()
			.filter_map(|(intercept_scid, entry)| {
				entry.awaiting_channel(*intercept_scid, |id| {
					channel_manager.is_intercepted_htlc_pending(id)
				})
			})
			.collect()
	}

	/// Reads `PendingChannelOpen` (holding a complete pending payment) and unnegotiated
	/// `PendingSplice` states under one per-peer lock so concurrent `splice_initiated` or
	/// `splice_abandoned` transitions cannot drop a buy between two separate lock acquisitions.
	pub fn live_paid_buy_ids(&self) -> LSPS2LivePaidBuyIds {
		let channel_manager = self.channel_manager.get_cm();
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let mut awaiting_channel = new_hash_set();
		let mut unnegotiated_splices = new_hash_set();
		for inner_state_lock in outer_state_lock.values() {
			let peer_state = inner_state_lock.lock().unwrap();
			for (&intercept_scid, entry) in &peer_state.outbound_channels_by_intercept_scid {
				match entry.state {
					OutboundJITChannelState::PendingChannelOpen { .. } => {
						if entry
							.awaiting_channel(intercept_scid, |id| {
								channel_manager.is_intercepted_htlc_pending(id)
							})
							.is_some()
						{
							awaiting_channel.insert(entry.user_channel_id);
						}
					},
					OutboundJITChannelState::PendingSplice { negotiated: false, .. } => {
						unnegotiated_splices.insert(entry.user_channel_id);
					},
					OutboundJITChannelState::PendingInitialPayment { .. }
					| OutboundJITChannelState::PendingSplice { negotiated: true, .. }
					| OutboundJITChannelState::PendingPaymentForward { .. }
					| OutboundJITChannelState::PendingPayment { .. }
					| OutboundJITChannelState::PaymentForwarded { .. } => {},
				}
			}
		}
		LSPS2LivePaidBuyIds { awaiting_channel, unnegotiated_splices }
	}

	/// Returns the counterparty whose buy with `intercept_scid` awaits a channel, i.e. is listed
	/// by [`Self::buys_awaiting_channel`].
	///
	/// [`Event::HTLCIntercepted`] and [`Event::HTLCHandlingFailed`] name the intercept SCID but not
	/// the counterparty, so use this to find whose buys to list once a payment to a buy arrives or
	/// fails back.
	///
	/// [`Event::HTLCIntercepted`]: lightning::events::Event::HTLCIntercepted
	/// [`Event::HTLCHandlingFailed`]: lightning::events::Event::HTLCHandlingFailed
	pub fn counterparty_awaiting_channel(&self, intercept_scid: u64) -> Option<PublicKey> {
		let channel_manager = self.channel_manager.get_cm();
		let counterparty_node_id =
			*self.peer_by_intercept_scid.read().unwrap().get(&intercept_scid)?;
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let peer_state = outer_state_lock.get(&counterparty_node_id)?.lock().unwrap();
		let awaiting = peer_state
			.outbound_channels_by_intercept_scid
			.get(&intercept_scid)?
			.awaiting_channel(intercept_scid, |id| channel_manager.is_intercepted_htlc_pending(id))
			.is_some();
		awaiting.then_some(counterparty_node_id)
	}

	/// Returns every counterparty that has at least one buy listed by
	/// [`Self::buys_awaiting_channel`].
	///
	/// Unlike scanning `ChannelManager::list_channels`, this also finds counterparties with a
	/// deferred buy whose channel has since closed or was never opened, e.g., after a restart.
	pub fn counterparties_awaiting_channel(&self) -> Vec<PublicKey> {
		let channel_manager = self.channel_manager.get_cm();
		let outer_state_lock = self.per_peer_state.read().unwrap();
		outer_state_lock
			.iter()
			.filter_map(|(counterparty_node_id, inner_state_lock)| {
				let peer_state = inner_state_lock.lock().unwrap();
				let awaiting =
					peer_state.outbound_channels_by_intercept_scid.iter().any(|(scid, entry)| {
						entry
							.awaiting_channel(*scid, |id| {
								channel_manager.is_intercepted_htlc_pending(id)
							})
							.is_some()
					});
				awaiting.then_some(*counterparty_node_id)
			})
			.collect()
	}

	/// Records that an existing ready channel `channel_id` with `counterparty_node_id` is being
	/// spliced with caller-chosen `user_splice_id` to serve the buy identified by
	/// `user_channel_id`.
	///
	/// Refuses buys under the `client_trusts_lsp` model, channels that are not ready, channels
	/// whose funding transaction is still withheld, channels carrying a legacy unrecorded fee
	/// payment, channels with a negotiated splice candidate or a local splice contribution in
	/// flight, and channels already bound to another buy's pending splice. Allows queueing behind
	/// a counterparty-only splice round under negotiation.
	pub async fn splice_initiated(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128, channel_id: &ChannelId,
		user_splice_id: u128,
	) -> Result<(), LSPS2ServiceError> {
		let channel_manager = self.channel_manager.get_cm();
		let channel = channel_manager
			.list_channels_with_counterparty(counterparty_node_id)
			.into_iter()
			.find(|channel| channel.channel_id == *channel_id && channel.is_channel_ready)
			.ok_or_else(|| {
				LSPS2ServiceError::InvalidState(format!(
					"Channel {} with counterparty {} is not ready",
					channel_id, counterparty_node_id
				))
			})?;

		if channel_blocks_splice_initiation(channel.splice_details.as_ref()) {
			return Err(LSPS2ServiceError::InvalidState(format!(
				"Channel {} already has a negotiated splice or local splice contribution",
				channel_id
			)));
		}

		self.persist_peer_state_update(*counterparty_node_id, |peer_state| {
			if peer_state.withholds_funding(channel_id, channel.user_channel_id) {
				return Err(LSPS2ServiceError::InvalidState(format!(
					"Channel {} has a withheld funding transaction",
					channel_id
				)));
			}
			if peer_state.carries_unrecorded_fee_payment(*channel_id) {
				return Err(LSPS2ServiceError::InvalidState(format!(
					"Channel {} carries an unrecorded fee payment",
					channel_id
				)));
			}
			if peer_state.has_pending_splice_for_channel(*channel_id) {
				return Err(LSPS2ServiceError::InvalidState(format!(
					"Channel {} already has a buy awaiting a splice",
					channel_id
				)));
			}
			if peer_state.has_pending_splice_id(user_splice_id) {
				return Err(LSPS2ServiceError::InvalidState(format!(
					"Splice id {} is already bound to a buy",
					user_splice_id
				)));
			}
			let intercept_scid = peer_state
				.intercept_scid_by_user_channel_id
				.get(&user_channel_id)
				.copied()
				.ok_or_else(|| {
					LSPS2ServiceError::InvalidState(format!(
						"Could not find a channel with user_channel_id {}",
						user_channel_id
					))
				})?;
			let jit_channel = peer_state
				.outbound_channels_by_intercept_scid
				.get_mut(&intercept_scid)
				.ok_or_else(|| {
					LSPS2ServiceError::InvalidState(format!(
						"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
						intercept_scid, user_channel_id,
					))
				})?;
			if jit_channel.is_client_trusts_lsp() {
				return Err(LSPS2ServiceError::InvalidState(
					"Cannot serve a client_trusts_lsp buy with a splice".to_string(),
				));
			}
			if matches!(jit_channel.state, OutboundJITChannelState::PendingChannelOpen { .. })
				&& jit_channel
					.awaiting_channel(intercept_scid, |id| {
						channel_manager.is_intercepted_htlc_pending(id)
					})
					.is_none()
			{
				return Err(LSPS2ServiceError::InvalidState(format!(
					"Buy {} has no complete pending intercepted payment in ChannelManager",
					user_channel_id
				)));
			}
			jit_channel.splice_initiated(*channel_id, user_splice_id).map_err(|e| {
				LSPS2ServiceError::InvalidState(format!("Unable to bind buy to splice: {}", e.err))
			})?;
			Ok(PeerStateUpdate::Changed(()))
		})
		.await?
		.ok_or_else(|| {
			LSPS2ServiceError::InvalidState(format!(
				"No counterparty state for: {}",
				counterparty_node_id
			))
		})?;

		self.peer_by_channel_id.write().unwrap().insert(*channel_id, *counterparty_node_id);
		Ok(())
	}

	/// Forward [`Event::SpliceNegotiated`] event parameters into this function.
	///
	/// Marks the matching pending splice as negotiated so a later failure cannot fail back HTLCs
	/// for a transaction that has already been signed. Foreign or already-recorded events are
	/// ignored.
	///
	/// [`Event::SpliceNegotiated`]: lightning::events::Event::SpliceNegotiated
	pub async fn splice_negotiated(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		user_splice_id: Option<u128>,
	) -> Result<(), LSPS2ServiceError> {
		let Some(user_splice_id) = user_splice_id else {
			return Ok(());
		};
		self.persist_peer_state_update(*counterparty_node_id, |peer_state| {
			let Some(intercept_scid) =
				peer_state.pending_splice_buy_scid(*channel_id, user_splice_id)
			else {
				return Ok(PeerStateUpdate::Unchanged(()));
			};
			let jit_channel = peer_state
				.outbound_channels_by_intercept_scid
				.get_mut(&intercept_scid)
				.expect("pending_splice_buy_scid returned an existing intercept_scid");
			if jit_channel.splice_negotiated(*channel_id, user_splice_id) {
				Ok(PeerStateUpdate::Changed(()))
			} else {
				Ok(PeerStateUpdate::Unchanged(()))
			}
		})
		.await?;
		Ok(())
	}

	/// Reverts a matching unnegotiated pending splice back to `PendingChannelOpen` while keeping
	/// its held HTLCs intact, so the buy is listed by [`Self::buys_awaiting_channel`] again and
	/// can be deferred or re-planned.
	///
	/// Call this instead of [`Self::splice_failed`] when a splice attempt could not start or was
	/// abandoned before negotiation without invalidating the buy itself (for example, a
	/// synchronous `Busy` error from `funding_contributed`, a queued contribution dropped on lock
	/// because its inputs or outputs conflicted with the promoted splice, or a disconnect before
	/// negotiation). Foreign, already-abandoned, or already-negotiated splices are ignored and
	/// return `Ok(())`.
	pub async fn splice_abandoned(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		user_splice_id: Option<u128>,
	) -> Result<(), LSPS2ServiceError> {
		let Some(user_splice_id) = user_splice_id else {
			return Ok(());
		};
		let drop_channel_id = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let Some(intercept_scid) =
					peer_state.pending_splice_buy_scid(*channel_id, user_splice_id)
				else {
					return Ok(PeerStateUpdate::Unchanged(false));
				};
				let jit_channel = peer_state
					.outbound_channels_by_intercept_scid
					.get_mut(&intercept_scid)
					.expect("pending_splice_buy_scid returned an existing intercept_scid");
				if jit_channel.splice_abandoned(*channel_id, user_splice_id) {
					let drop_channel_id = !peer_state.references_channel(*channel_id);
					Ok(PeerStateUpdate::Changed(drop_channel_id))
				} else {
					Ok(PeerStateUpdate::Unchanged(false))
				}
			})
			.await?
			.unwrap_or(false);

		if drop_channel_id {
			self.peer_by_channel_id.write().unwrap().remove(channel_id);
		}

		Ok(())
	}

	/// Forward [`Event::SpliceNegotiationFailed`] event parameters into this function.
	///
	/// Resets a matching unnegotiated pending splice back to `PendingInitialPayment`, persisting
	/// the reset before failing its held HTLCs back with `failure_reason`. Foreign, already-failed,
	/// or already-negotiated splices are ignored.
	///
	/// [`Event::SpliceNegotiationFailed`]: lightning::events::Event::SpliceNegotiationFailed
	pub async fn splice_failed(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		user_splice_id: Option<u128>, failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let Some(user_splice_id) = user_splice_id else {
			return Ok(());
		};
		let outcome = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let Some(intercept_scid) =
					peer_state.pending_splice_buy_scid(*channel_id, user_splice_id)
				else {
					return Ok(PeerStateUpdate::Unchanged(None));
				};
				let jit_channel = peer_state
					.outbound_channels_by_intercept_scid
					.get_mut(&intercept_scid)
					.expect("pending_splice_buy_scid returned an existing intercept_scid");
				match jit_channel.splice_failed(*channel_id, user_splice_id) {
					Some(htlcs) => {
						let drop_channel_id = !peer_state.references_channel(*channel_id);
						Ok(PeerStateUpdate::Changed(Some((htlcs, drop_channel_id))))
					},
					None => Ok(PeerStateUpdate::Unchanged(None)),
				}
			})
			.await?
			.flatten();

		if let Some((htlcs, drop_channel_id)) = outcome {
			if drop_channel_id {
				self.peer_by_channel_id.write().unwrap().remove(channel_id);
			}
			let channel_manager = self.channel_manager.get_cm();
			for htlc in htlcs {
				let _ = channel_manager
					.fail_intercepted_htlc_with_reason(htlc.intercept_id, failure_reason);
			}
		}

		Ok(())
	}

	/// Forward [`Event::ChannelReady`] event parameters into this function.
	///
	/// When `user_splice_id` is `Some`, matches strictly a buy awaiting that splice on
	/// `channel_id`. When `None`, matches a buy awaiting an initial channel open by
	/// `user_channel_id`. Non-matching or already-applied events are ignored and return `Ok(())`.
	///
	/// [`Event::ChannelReady`]: lightning::events::Event::ChannelReady
	pub async fn channel_ready(
		&self, user_channel_id: u128, channel_id: &ChannelId, counterparty_node_id: &PublicKey,
		user_splice_id: Option<u128>,
	) -> Result<(), LSPS2ServiceError> {
		let channel_manager = self.channel_manager.get_cm();
		let outcome = self
			.persist_peer_state_update(*counterparty_node_id, |peer_state| {
				let intercept_scid = match user_splice_id {
					Some(splice_id) => {
						let Some(scid) = peer_state.pending_splice_buy_scid(*channel_id, splice_id)
						else {
							return Ok(PeerStateUpdate::Unchanged(None));
						};
						scid
					},
					None => {
						let Some(scid) = peer_state
							.intercept_scid_by_user_channel_id
							.get(&user_channel_id)
							.copied()
						else {
							return Ok(PeerStateUpdate::Unchanged(None));
						};
						scid
					},
				};
				let Some(jit_channel) =
					peer_state.outbound_channels_by_intercept_scid.get_mut(&intercept_scid)
				else {
					return Ok(PeerStateUpdate::Unchanged(None));
				};
				if user_splice_id.is_none()
					&& matches!(
						jit_channel.state,
						OutboundJITChannelState::PendingSplice { .. }
							| OutboundJITChannelState::PendingPaymentForward { .. }
							| OutboundJITChannelState::PendingPayment { .. }
							| OutboundJITChannelState::PaymentForwarded { .. }
					)
				{
					return Ok(PeerStateUpdate::Unchanged(None));
				}
				let transition = jit_channel
					.channel_ready(*channel_id, user_splice_id, |id| {
						channel_manager.is_intercepted_htlc_pending(id)
					})
					.map_err(|e| {
						LSPS2ServiceError::InvalidState(format!(
							"Failed to transition to channel ready: {}",
							e.err
						))
					})?;
				Ok(PeerStateUpdate::Changed(Some((intercept_scid, transition))))
			})
			.await?
			.flatten();

		if let Some((intercept_scid, transition)) = outcome {
			self.peer_by_channel_id.write().unwrap().insert(*channel_id, *counterparty_node_id);
			self.fail_orphaned_htlcs(transition.orphaned_htlcs);
			if let Some(forward_payment) = transition.forward {
				self.forward_fee_payment(counterparty_node_id, intercept_scid, forward_payment)
					.await?;
			}
		}

		Ok(())
	}

	fn fail_orphaned_htlcs(&self, orphaned_htlcs: Vec<InterceptId>) {
		if orphaned_htlcs.is_empty() {
			return;
		}
		let channel_manager = self.channel_manager.get_cm();
		for intercept_id in orphaned_htlcs {
			let _ = channel_manager.fail_intercepted_htlc_with_reason(
				intercept_id,
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			);
		}
	}

	/// Forwards the given intercepted HTLCs over `channel_id`, in order. If one of them cannot be
	/// forwarded, it and all the ones after it are failed back right away instead of being held
	/// until they time out, and are returned with the error.
	fn forward_htlcs(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		htlcs: impl IntoIterator<Item = (InterceptId, u64)>,
	) -> Result<(), (APIError, Vec<InterceptId>)> {
		let channel_manager = self.channel_manager.get_cm();
		let mut htlcs = htlcs.into_iter();
		while let Some((intercept_id, amount_to_forward_msat)) = htlcs.next() {
			if let Err(e) = channel_manager.forward_intercepted_htlc(
				intercept_id,
				channel_id,
				*counterparty_node_id,
				amount_to_forward_msat,
			) {
				// An HTLC that is no longer held has already been failed back.
				let failed: Vec<InterceptId> =
					core::iter::once(intercept_id).chain(htlcs.map(|(id, _)| id)).collect();
				for intercept_id in &failed {
					let _ = channel_manager.fail_intercepted_htlc_with_reason(
						*intercept_id,
						InterceptedHTLCFailureReason::TemporaryChannelFailure,
					);
				}
				return Err((e, failed));
			}
		}
		Ok(())
	}

	/// Forwards a payment while skimming the opening fee from it. A payment that cannot be
	/// forwarded will never resolve, so it is treated as having failed and the next payment that
	/// is ready to pay the fee is forwarded in its place. Returns the first forwarding error.
	async fn forward_fee_payment(
		&self, counterparty_node_id: &PublicKey, intercept_scid: u64,
		forward_payment: ForwardPaymentAction,
	) -> Result<(), LSPS2ServiceError> {
		let mut first_err: Option<LSPS2ServiceError> = None;
		let mut next_payment = Some(forward_payment);
		while let Some(ForwardPaymentAction(channel_id, FeePayment { opening_fee_msat, htlcs })) =
			next_payment.take()
		{
			let amounts_to_forward_msat =
				calculate_amount_to_forward_per_htlc(&htlcs, opening_fee_msat);
			if let Err((e, unforwarded_htlcs)) =
				self.forward_htlcs(counterparty_node_id, &channel_id, amounts_to_forward_msat)
			{
				if first_err.is_none() {
					first_err = Some(api_err_to_invalid_state(e));
				}
				let channel_manager = self.channel_manager.get_cm();
				let next_transition = self
					.persist_peer_state_update(*counterparty_node_id, |peer_state| {
						let Some(jit_channel) =
							peer_state.outbound_channels_by_intercept_scid.get_mut(&intercept_scid)
						else {
							return Ok(PeerStateUpdate::Unchanged(None));
						};
						let transition = jit_channel
							.htlc_handling_failed(&unforwarded_htlcs, |id| {
								channel_manager.is_intercepted_htlc_pending(id)
							})
							.map_err(|e| {
								LSPS2ServiceError::InvalidState(format!(
									"Unable to fail unforwardable payment: {}",
									e.err
								))
							})?;
						Ok(PeerStateUpdate::Changed(Some(transition)))
					})
					.await?
					.flatten();
				if let Some(transition) = next_transition {
					self.fail_orphaned_htlcs(transition.orphaned_htlcs);
					next_payment = transition.forward;
				}
			}
		}
		match first_err {
			Some(e) => Err(e),
			None => Ok(()),
		}
	}

	async fn persist_peer_state_update<O>(
		&self, counterparty_node_id: PublicKey,
		mut mutate: impl FnMut(&mut PeerState) -> Result<PeerStateUpdate<O>, LSPS2ServiceError>,
	) -> Result<Option<O>, LSPS2ServiceError> {
		loop {
			let (base_version, mut next_state, outcome, fut) = {
				let outer_state_lock = self.per_peer_state.read().unwrap();
				let Some(inner_state_lock) = outer_state_lock.get(&counterparty_node_id) else {
					return Ok(None);
				};
				let peer_state = inner_state_lock.lock().unwrap();
				let base_version = peer_state.version;
				let mut next_state = peer_state.clone_persistable();
				match mutate(&mut next_state)? {
					PeerStateUpdate::Unchanged(val) => return Ok(Some(val)),
					PeerStateUpdate::Changed(val) => {
						let key = counterparty_node_id.to_string();
						let encoded = next_state.encode();
						let fut = self.kv_store.write(
							LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
							LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
							&key,
							encoded,
						);
						(base_version, next_state, val, fut)
					},
				}
			};

			fut.await.map_err(LSPS2ServiceError::PersistenceFailed)?;

			let outer_state_lock = self.per_peer_state.read().unwrap();
			let Some(inner_state_lock) = outer_state_lock.get(&counterparty_node_id) else {
				return Ok(Some(outcome));
			};
			let mut peer_state = inner_state_lock.lock().unwrap();
			if peer_state.version == base_version {
				next_state.pending_requests = core::mem::take(&mut peer_state.pending_requests);
				next_state.version = base_version.wrapping_add(1);
				next_state.needs_persist = false;
				*peer_state = next_state;
				return Ok(Some(outcome));
			}
			// Retry against the latest snapshot if a concurrent writer mutated this peer's state.
		}
	}

	fn handle_get_info_request(
		&self, request_id: LSPSRequestId, counterparty_node_id: &PublicKey,
		params: LSPS2GetInfoRequest,
	) -> Result<(), LightningError> {
		let mut message_queue_notifier = self.pending_messages.notifier();
		let event_queue_notifier = self.pending_events.notifier();

		let mut outer_state_lock = self.per_peer_state.write().unwrap();
		let inner_state_lock = get_or_insert_peer_state_entry!(
			self,
			outer_state_lock,
			message_queue_notifier,
			counterparty_node_id
		);
		let mut peer_state_lock = inner_state_lock.lock().unwrap();
		let request = LSPS2Request::GetInfo(params.clone());
		self.insert_pending_request(
			&mut peer_state_lock,
			&mut message_queue_notifier,
			request_id.clone(),
			*counterparty_node_id,
			request,
		)?;

		let event = LSPS2ServiceEvent::GetInfo {
			request_id,
			counterparty_node_id: *counterparty_node_id,
			token: params.token,
		};
		event_queue_notifier.enqueue(event);

		Ok(())
	}

	fn handle_buy_request(
		&self, request_id: LSPSRequestId, counterparty_node_id: &PublicKey, params: LSPS2BuyRequest,
	) -> Result<(), LightningError> {
		let mut message_queue_notifier = self.pending_messages.notifier();
		let event_queue_notifier = self.pending_events.notifier();
		if let Some(payment_size_msat) = params.payment_size_msat {
			if payment_size_msat < params.opening_fee_params.min_payment_size_msat {
				let response = LSPS2Response::BuyError(LSPSResponseError {
					code: LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_SMALL_ERROR_CODE,
					message: "payment size is below our minimum supported payment size".to_string(),
					data: None,
				});
				let msg = LSPS2Message::Response(request_id, response).into();
				message_queue_notifier.enqueue(counterparty_node_id, msg);

				return Err(LightningError {
					err: "payment size is below our minimum supported payment size".to_string(),
					action: ErrorAction::IgnoreAndLog(Level::Info),
				});
			}

			if payment_size_msat > params.opening_fee_params.max_payment_size_msat {
				let response = LSPS2Response::BuyError(LSPSResponseError {
					code: LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_LARGE_ERROR_CODE,
					message: "payment size is above our maximum supported payment size".to_string(),
					data: None,
				});
				let msg = LSPS2Message::Response(request_id, response).into();
				message_queue_notifier.enqueue(counterparty_node_id, msg);
				return Err(LightningError {
					err: "payment size is above our maximum supported payment size".to_string(),
					action: ErrorAction::IgnoreAndLog(Level::Info),
				});
			}

			match compute_opening_fee(
				payment_size_msat,
				params.opening_fee_params.min_fee_msat,
				params.opening_fee_params.proportional.into(),
			) {
				Some(opening_fee) => {
					if opening_fee >= payment_size_msat {
						let response = LSPS2Response::BuyError(LSPSResponseError {
							code: LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_SMALL_ERROR_CODE,
							message: "payment size is too small to cover the opening fee"
								.to_string(),
							data: None,
						});
						let msg = LSPS2Message::Response(request_id, response).into();
						message_queue_notifier.enqueue(counterparty_node_id, msg);
						return Err(LightningError {
							err: "payment size is too small to cover the opening fee".to_string(),
							action: ErrorAction::IgnoreAndLog(Level::Info),
						});
					}
				},
				None => {
					let response = LSPS2Response::BuyError(LSPSResponseError {
						code: LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_LARGE_ERROR_CODE,
						message: "overflow error when calculating opening_fee".to_string(),
						data: None,
					});
					let msg = LSPS2Message::Response(request_id, response).into();
					message_queue_notifier.enqueue(counterparty_node_id, msg);
					return Err(LightningError {
						err: "overflow error when calculating opening_fee".to_string(),
						action: ErrorAction::IgnoreAndLog(Level::Info),
					});
				},
			}
		}

		// TODO: if payment_size_msat is specified, make sure our node has sufficient incoming liquidity from public network to receive it.
		if !is_valid_opening_fee_params(
			&params.opening_fee_params,
			&self.config.promise_secret,
			counterparty_node_id,
		) {
			let response = LSPS2Response::BuyError(LSPSResponseError {
				code: LSPS2_BUY_REQUEST_INVALID_OPENING_FEE_PARAMS_ERROR_CODE,
				message: "valid_until is already past OR the promise did not match the provided parameters".to_string(),
				data: None,
			});
			let msg = LSPS2Message::Response(request_id, response).into();
			message_queue_notifier.enqueue(counterparty_node_id, msg);
			return Err(LightningError {
				err: "invalid opening fee parameters were supplied by client".to_string(),
				action: ErrorAction::IgnoreAndLog(Level::Info),
			});
		}

		let mut outer_state_lock = self.per_peer_state.write().unwrap();
		let inner_state_lock = get_or_insert_peer_state_entry!(
			self,
			outer_state_lock,
			message_queue_notifier,
			counterparty_node_id
		);
		let mut peer_state_lock = inner_state_lock.lock().unwrap();

		let request = LSPS2Request::Buy(params.clone());

		self.insert_pending_request(
			&mut peer_state_lock,
			&mut message_queue_notifier,
			request_id.clone(),
			*counterparty_node_id,
			request,
		)?;

		let event = LSPS2ServiceEvent::BuyRequest {
			request_id,
			counterparty_node_id: *counterparty_node_id,
			opening_fee_params: params.opening_fee_params,
			payment_size_msat: params.payment_size_msat,
		};
		event_queue_notifier.enqueue(event);

		Ok(())
	}

	fn insert_pending_request<'a>(
		&self, peer_state_lock: &mut MutexGuard<'a, PeerState>,
		message_queue_notifier: &mut MessageQueueNotifierGuard, request_id: LSPSRequestId,
		counterparty_node_id: PublicKey, request: LSPS2Request,
	) -> Result<(), LightningError> {
		let create_pending_request_limit_exceeded_response =
			|message_queue_notifier: &mut MessageQueueNotifierGuard, error_message: String| {
				let error_details = LSPSResponseError {
					code: LSPS0_CLIENT_REJECTED_ERROR_CODE,
					message: "Reached maximum number of pending requests. Please try again later."
						.to_string(),
					data: None,
				};
				let response = match &request {
					LSPS2Request::GetInfo(_) => LSPS2Response::GetInfoError(error_details),
					LSPS2Request::Buy(_) => LSPS2Response::BuyError(error_details),
				};
				let msg = LSPS2Message::Response(request_id.clone(), response).into();
				message_queue_notifier.enqueue(&counterparty_node_id, msg);

				Err(LightningError {
					err: error_message,
					action: ErrorAction::IgnoreAndLog(Level::Debug),
				})
			};

		if self.total_pending_requests.load(Ordering::Relaxed) >= MAX_TOTAL_PENDING_REQUESTS {
			let error_message = format!(
				"Reached maximum number of total pending requests: {}",
				MAX_TOTAL_PENDING_REQUESTS
			);
			return create_pending_request_limit_exceeded_response(
				message_queue_notifier,
				error_message,
			);
		}

		if peer_state_lock.pending_requests_and_channels() < MAX_PENDING_REQUESTS_PER_PEER {
			peer_state_lock.pending_requests.insert(request_id, request);
			self.total_pending_requests.fetch_add(1, Ordering::Relaxed);
			Ok(())
		} else {
			let error_message = format!(
				"Peer {} reached maximum number of pending requests: {}",
				counterparty_node_id, MAX_PENDING_REQUESTS_PER_PEER
			);
			create_pending_request_limit_exceeded_response(message_queue_notifier, error_message)
		}
	}

	fn remove_pending_request<'a>(
		&self, peer_state_lock: &mut MutexGuard<'a, PeerState>, request_id: &LSPSRequestId,
	) -> Option<LSPS2Request> {
		match peer_state_lock.pending_requests.remove(request_id) {
			Some(req) => {
				let res = self.total_pending_requests.fetch_update(
					Ordering::Relaxed,
					Ordering::Relaxed,
					|x| Some(x.saturating_sub(1)),
				);
				match res {
					Ok(previous_value) if previous_value == 0 => debug_assert!(
						false,
						"total_pending_requests counter out-of-sync! This should never happen!"
					),
					Err(previous_value) if previous_value == 0 => debug_assert!(
						false,
						"total_pending_requests counter out-of-sync! This should never happen!"
					),
					_ => {},
				}
				Some(req)
			},
			res => res,
		}
	}

	#[cfg(debug_assertions)]
	fn verify_pending_request_counter(&self) {
		let mut num_requests = 0;
		let outer_state_lock = self.per_peer_state.read().unwrap();
		for (_, inner) in outer_state_lock.iter() {
			let inner_state_lock = inner.lock().unwrap();
			num_requests += inner_state_lock.pending_requests.len();
		}
		debug_assert_eq!(
			num_requests,
			self.total_pending_requests.load(Ordering::Relaxed),
			"total_pending_requests counter out-of-sync! This should never happen!"
		);
	}

	async fn persist_peer_state(
		&self, counterparty_node_id: PublicKey,
	) -> Result<(), lightning::io::Error> {
		let fut = {
			let outer_state_lock = self.per_peer_state.read().unwrap();
			match outer_state_lock.get(&counterparty_node_id) {
				None => {
					// We dropped the peer state by now.
					return Ok(());
				},
				Some(entry) => {
					let mut peer_state_lock = entry.lock().unwrap();
					if !peer_state_lock.needs_persist {
						// We already have persisted otherwise by now.
						return Ok(());
					} else {
						peer_state_lock.needs_persist = false;
						let key = counterparty_node_id.to_string();
						let encoded = peer_state_lock.encode();
						// Begin the write with the entry lock held. This avoids racing with
						// potentially-in-flight `persist` calls writing state for the same peer.
						self.kv_store.write(
							LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
							LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
							&key,
							encoded,
						)
					}
				},
			}
		};

		fut.await.map_err(|e| {
			self.per_peer_state
				.read()
				.unwrap()
				.get(&counterparty_node_id)
				.map(|p| p.lock().unwrap().needs_persist = true);
			e
		})
	}

	pub(crate) async fn persist(&self) -> Result<bool, lightning::io::Error> {
		// TODO: We should eventually persist in parallel, however, when we do, we probably want to
		// introduce some batching to upper-bound the number of requests inflight at any given
		// time.

		if self.persistence_in_flight.fetch_add(1, Ordering::AcqRel) > 0 {
			// If we're not the first event processor to get here, just return early, the increment
			// we just did will be treated as "go around again" at the end.
			return Ok(false);
		}

		let res = self.do_persist().await;
		debug_assert!(res.is_err() || self.persistence_in_flight.load(Ordering::Acquire) == 0);
		self.persistence_in_flight.store(0, Ordering::Release);
		res
	}

	async fn do_persist(&self) -> Result<bool, lightning::io::Error> {
		let mut did_persist = false;

		loop {
			let mut need_remove = Vec::new();
			let mut need_persist = Vec::new();
			let mut pruned_scids = Vec::new();
			let mut expired_htlcs_to_fail = Vec::new();

			{
				// First build a list of peers to persist and prune with the read lock. This allows
				// us to avoid the write lock unless we actually need to remove a node.
				let outer_state_lock = self.per_peer_state.read().unwrap();
				for (counterparty_node_id, inner_state_lock) in outer_state_lock.iter() {
					let mut peer_state_lock = inner_state_lock.lock().unwrap();
					let (scids, htlcs) = peer_state_lock.prune_expired_request_state();
					pruned_scids.extend(scids);
					expired_htlcs_to_fail.extend(htlcs);
					let is_prunable = peer_state_lock.is_prunable();
					if is_prunable {
						need_remove.push(*counterparty_node_id);
					} else if peer_state_lock.needs_persist {
						need_persist.push(*counterparty_node_id);
					}
				}
			}

			for counterparty_node_id in need_persist.into_iter() {
				debug_assert!(!need_remove.contains(&counterparty_node_id));
				self.persist_peer_state(counterparty_node_id).await?;
				did_persist = true;
			}

			for counterparty_node_id in need_remove {
				let mut future_opt = None;
				{
					// We need to take the `per_peer_state` write lock to remove an entry, but also
					// have to hold it until after the `remove` call returns (but not through
					// future completion) to ensure that writes for the peer's state are
					// well-ordered with other `persist_peer_state` calls even across the removal
					// itself.
					let mut per_peer_state = self.per_peer_state.write().unwrap();
					if let Entry::Occupied(mut entry) = per_peer_state.entry(counterparty_node_id) {
						let state = entry.get_mut().get_mut().unwrap();
						if state.is_prunable() {
							entry.remove();
							let key = counterparty_node_id.to_string();
							future_opt = Some(self.kv_store.remove(
								LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
								LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
								&key,
								true,
							));
						} else {
							// If the peer got new state, force a re-persist of the current state.
							state.needs_persist = true;
						}
					} else {
						// This should never happen, we can only have one `persist` call
						// in-progress at once and map entries are only removed by it.
						debug_assert!(false);
					}
				}
				if let Some(future) = future_opt {
					future.await?;
					did_persist = true;
				} else {
					self.persist_peer_state(counterparty_node_id).await?;
					did_persist = true;
				}
			}

			if !pruned_scids.is_empty() {
				let mut peer_by_scid = self.peer_by_intercept_scid.write().unwrap();
				for scid in pruned_scids {
					peer_by_scid.remove(&scid);
				}
			}
			if !expired_htlcs_to_fail.is_empty() {
				let channel_manager = self.channel_manager.get_cm();
				for intercept_id in expired_htlcs_to_fail {
					let _ = channel_manager.fail_intercepted_htlc_with_reason(
						intercept_id,
						InterceptedHTLCFailureReason::UnknownNextPeer,
					);
				}
			}

			if self.persistence_in_flight.fetch_sub(1, Ordering::AcqRel) != 1 {
				// If another thread incremented the state while we were running we should go
				// around again, but only once.
				self.persistence_in_flight.store(1, Ordering::Release);
				continue;
			}
			break;
		}

		Ok(did_persist)
	}

	pub(crate) fn peer_disconnected(&self, counterparty_node_id: PublicKey) {
		let (pruned_scids, expired_htlcs_to_fail) = {
			let outer_state_lock = self.per_peer_state.read().unwrap();
			if let Some(inner_state_lock) = outer_state_lock.get(&counterparty_node_id) {
				let mut peer_state_lock = inner_state_lock.lock().unwrap();
				// We clean up the peer state, but leave removing the peer entry to the prune logic in
				// `persist` which removes it from the store.
				let num_pruned = peer_state_lock.prune_pending_requests();
				// The pruned requests will never be answered, so we need to release their slots in
				// the global counter, too.
				let res = self.total_pending_requests.fetch_update(
					Ordering::Relaxed,
					Ordering::Relaxed,
					|x| Some(x.saturating_sub(num_pruned)),
				);
				debug_assert!(
					res.is_ok_and(|previous_value| previous_value >= num_pruned),
					"total_pending_requests counter out-of-sync! This should never happen!"
				);
				peer_state_lock.prune_expired_request_state()
			} else {
				(Vec::new(), Vec::new())
			}
		};
		if !pruned_scids.is_empty() {
			let mut peer_by_scid = self.peer_by_intercept_scid.write().unwrap();
			for scid in pruned_scids {
				peer_by_scid.remove(&scid);
			}
		}
		if !expired_htlcs_to_fail.is_empty() {
			let channel_manager = self.channel_manager.get_cm();
			for intercept_id in expired_htlcs_to_fail {
				let _ = channel_manager.fail_intercepted_htlc_with_reason(
					intercept_id,
					InterceptedHTLCFailureReason::UnknownNextPeer,
				);
			}
		}
	}

	/// Checks if the JIT channel with the given `user_channel_id` needs manual broadcast.
	///
	/// Will be `true` if `client_trusts_lsp` is set to `true`.
	pub fn channel_needs_manual_broadcast(
		&self, user_channel_id: u128, counterparty_node_id: &PublicKey,
	) -> Result<bool, APIError> {
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let inner_state_lock =
			outer_state_lock.get(counterparty_node_id).ok_or_else(|| APIError::APIMisuseError {
				err: format!("No counterparty state for: {}", counterparty_node_id),
			})?;
		let peer_state = inner_state_lock.lock().unwrap();

		let intercept_scid = peer_state
			.intercept_scid_by_user_channel_id
			.get(&user_channel_id)
			.copied()
			.ok_or_else(|| APIError::APIMisuseError {
				err: format!("Could not find a channel with user_channel_id {}", user_channel_id),
			})?;

		let jit_channel = peer_state
			.outbound_channels_by_intercept_scid
			.get(&intercept_scid)
			.ok_or_else(|| APIError::APIMisuseError {
				err: format!(
					"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
					intercept_scid, user_channel_id,
				),
			})?;

		Ok(jit_channel.is_client_trusts_lsp())
	}

	/// Stores the funding transaction for a JIT channel.
	///
	/// Call this when the funding transaction is created.
	///
	/// In `client_trusts_lsp` the broadcasting of the funding transaction will be handled internally
	/// after you also mark it as broadcast-safe via
	/// [`set_funding_tx_broadcast_safe`] and once the opening fee has been collected. You do not need
	/// to broadcast the funding transaction yourself in this flow.
	///
	/// [`set_funding_tx_broadcast_safe`]: Self::set_funding_tx_broadcast_safe
	pub fn store_funding_transaction(
		&self, user_channel_id: u128, counterparty_node_id: &PublicKey, funding_tx: Transaction,
	) -> Result<(), APIError> {
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let inner_state_lock =
			outer_state_lock.get(counterparty_node_id).ok_or_else(|| APIError::APIMisuseError {
				err: format!("No counterparty state for: {}", counterparty_node_id),
			})?;
		let mut peer_state = inner_state_lock.lock().unwrap();

		let intercept_scid = peer_state
			.intercept_scid_by_user_channel_id
			.get(&user_channel_id)
			.copied()
			.ok_or_else(|| APIError::APIMisuseError {
				err: format!("Could not find a channel with user_channel_id {}", user_channel_id),
			})?;

		let jit_channel = peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&intercept_scid)
			.ok_or_else(|| APIError::APIMisuseError {
			err: format!(
				"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
				intercept_scid, user_channel_id,
			),
		})?;

		jit_channel.set_funding_tx(funding_tx);

		self.broadcast_funding_transaction_if_applies(jit_channel);
		peer_state.needs_persist = true;
		peer_state.version = peer_state.version.wrapping_add(1);
		Ok(())
	}

	/// Marks that the funding transaction for the JIT channel identified by `user_channel_id`
	/// is now safe to broadcast.
	///
	/// In LDK call this when you receive [`Event::FundingTxBroadcastSafe`]. In other Lightning
	/// backends call it once the funding transaction is fully negotiated and signed (all
	/// signatures verified), your channel state machine will now proceed assuming the funding
	/// transaction will confirm, and you are intentionally deferring the actual broadcast so
	/// the LSPS2 flow (when `client_trusts_lsp = true`) can first collect the opening fee from
	/// the intercepted payment.
	///
	/// In a `client_trusts_lsp` flow, after this is set and the opening fee has been fully skimmed,
	/// the channel's funding transaction will be broadcasted if the channel is still usable.
	/// If the channel has been closed or force-closed before this point, the funding transaction will not be broadcasted.
	///
	/// [`Event::FundingTxBroadcastSafe`]: lightning::events::Event::FundingTxBroadcastSafe
	pub fn set_funding_tx_broadcast_safe(
		&self, user_channel_id: u128, counterparty_node_id: &PublicKey,
	) -> Result<(), APIError> {
		let outer_state_lock = self.per_peer_state.read().unwrap();
		let inner_state_lock =
			outer_state_lock.get(counterparty_node_id).ok_or_else(|| APIError::APIMisuseError {
				err: format!("No counterparty state for: {}", counterparty_node_id),
			})?;
		let mut peer_state = inner_state_lock.lock().unwrap();

		let intercept_scid = peer_state
			.intercept_scid_by_user_channel_id
			.get(&user_channel_id)
			.copied()
			.ok_or_else(|| APIError::APIMisuseError {
				err: format!("Could not find a channel with user_channel_id {}", user_channel_id),
			})?;

		let jit_channel = peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&intercept_scid)
			.ok_or_else(|| APIError::APIMisuseError {
			err: format!(
				"Failed to map intercept_scid {} for user_channel_id {} to a channel.",
				intercept_scid, user_channel_id,
			),
		})?;

		jit_channel.set_funding_tx_broadcast_safe(true);

		self.broadcast_funding_transaction_if_applies(jit_channel);
		peer_state.needs_persist = true;
		peer_state.version = peer_state.version.wrapping_add(1);
		Ok(())
	}

	fn broadcast_funding_transaction_if_applies(&self, jit_channel: &OutboundJITChannel) {
		if !jit_channel.should_broadcast_funding_transaction() {
			return;
		}

		// Broadcast the funding transaction only if the LDK channel is still usable. In
		// the `client_trusts_lsp` flow we delay funding broadcast until the opening fee is
		// collected. Before that happens, LDK may force-close the not‑yet‑funded channel
		// (for example when a forwarded HTLC nears expiry). Broadcasting funding after a
		// close could then confirm the commitment and trigger unintended on‑chain handling.
		// To avoid this, we check ChannelManager’s view (`is_channel_ready`) before broadcasting.
		if let Some(ch_id) = jit_channel.get_channel_id() {
			let channel_details = self
				.channel_manager
				.get_cm()
				.list_channels()
				.into_iter()
				.find(|cd| cd.channel_id == ch_id && cd.is_channel_ready);

			let counterparty_node_id = match channel_details {
				Some(cd) => cd.counterparty.node_id,
				None => return,
			};

			if let Some(funding_tx) = jit_channel.get_funding_tx() {
				self.tx_broadcaster.broadcast_transactions(&[(
					funding_tx,
					TransactionType::Funding { channels: vec![(counterparty_node_id, ch_id)] },
				)]);
			}
		}
	}
}

impl<CM: Deref, K: KVStore + Clone, T: BroadcasterInterface + Clone> LSPSProtocolMessageHandler
	for LSPS2ServiceHandler<CM, K, T>
where
	CM::Target: AChannelManager,
{
	type ProtocolMessage = LSPS2Message;
	const PROTOCOL_NUMBER: Option<u16> = Some(2);

	fn handle_message(
		&self, message: Self::ProtocolMessage, counterparty_node_id: &PublicKey,
	) -> Result<(), LightningError> {
		match message {
			LSPS2Message::Request(request_id, request) => {
				let res = match request {
					LSPS2Request::GetInfo(params) => {
						self.handle_get_info_request(request_id, counterparty_node_id, params)
					},
					LSPS2Request::Buy(params) => {
						self.handle_buy_request(request_id, counterparty_node_id, params)
					},
				};
				#[cfg(debug_assertions)]
				self.verify_pending_request_counter();
				res
			},
			_ => {
				debug_assert!(
					false,
					"Service handler received LSPS2 response message. This should never happen."
				);
				Err(LightningError { err: format!("Service handler received LSPS2 response message from node {}. This should never happen.", counterparty_node_id), action: ErrorAction::IgnoreAndLog(Level::Info)})
			},
		}
	}
}

fn calculate_amount_to_forward_per_htlc(
	htlcs: &[InterceptedHTLC], total_fee_msat: u64,
) -> Vec<(InterceptId, u64)> {
	// TODO: we should eventually make sure the HTLCs are all above ChannelDetails::next_outbound_minimum_msat
	let total_expected_outbound_msat: u64 =
		htlcs.iter().map(|htlc| htlc.expected_outbound_amount_msat).sum();
	if total_fee_msat > total_expected_outbound_msat {
		debug_assert!(false, "Fee is larger than the total expected outbound amount.");
		return Vec::new();
	}

	let mut fee_remaining_msat = total_fee_msat;
	let mut per_htlc_forwards = vec![];
	for (index, htlc) in htlcs.iter().enumerate() {
		// A zero total cannot proportion the fee, but a positive fee was already rejected
		// above, so there is nothing to skim anyway. Zero-value HTLCs can only be queued from
		// state persisted by versions that admitted them, and forwarding them unskimmed makes
		// the channel manager fail them back.
		let proportional_fee_amt_msat = if total_expected_outbound_msat == 0 {
			0
		} else {
			(total_fee_msat as u128 * htlc.expected_outbound_amount_msat as u128
				/ total_expected_outbound_msat as u128) as u64
		};

		let mut actual_fee_amt_msat = core::cmp::min(fee_remaining_msat, proportional_fee_amt_msat);
		actual_fee_amt_msat =
			core::cmp::min(actual_fee_amt_msat, htlc.expected_outbound_amount_msat);
		fee_remaining_msat -= actual_fee_amt_msat;

		if index == htlcs.len() - 1 {
			actual_fee_amt_msat += fee_remaining_msat;
		}

		let amount_to_forward_msat =
			htlc.expected_outbound_amount_msat.saturating_sub(actual_fee_amt_msat);

		per_htlc_forwards.push((htlc.intercept_id, amount_to_forward_msat))
	}
	per_htlc_forwards
}

/// A synchroneous wrapper around [`LSPS2ServiceHandler`] to be used in contexts where async is not
/// available.
pub struct LSPS2ServiceHandlerSync<
	'a,
	CM: Deref,
	K: KVStore + Clone,
	T: BroadcasterInterface + Clone,
> where
	CM::Target: AChannelManager,
{
	inner: &'a LSPS2ServiceHandler<CM, K, T>,
}

impl<'a, CM: Deref, K: KVStore + Clone, T: BroadcasterInterface + Clone>
	LSPS2ServiceHandlerSync<'a, CM, K, T>
where
	CM::Target: AChannelManager,
{
	pub(crate) fn from_inner(inner: &'a LSPS2ServiceHandler<CM, K, T>) -> Self {
		Self { inner }
	}

	/// Returns a reference to the used config.
	///
	/// Wraps [`LSPS2ServiceHandler::config`].
	pub fn config(&self) -> &LSPS2ServiceConfig {
		&self.inner.config
	}

	/// Used by LSP to inform a client requesting a JIT Channel the token they used is invalid.
	///
	/// Wraps [`LSPS2ServiceHandler::invalid_token_provided`].
	pub fn invalid_token_provided(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId,
	) -> Result<(), APIError> {
		self.inner.invalid_token_provided(counterparty_node_id, request_id)
	}

	/// Used by LSP to reject a client's pending buy request with a bLIP-50/bLIP-52 error response.
	///
	/// Wraps [`LSPS2ServiceHandler::reject_buy_request`].
	pub fn reject_buy_request(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId,
		reason: LSPS2BuyRejectionReason,
	) -> Result<(), APIError> {
		self.inner.reject_buy_request(counterparty_node_id, request_id, reason)
	}

	/// Used by LSP to provide fee parameters to a client requesting a JIT Channel.
	///
	/// Wraps [`LSPS2ServiceHandler::opening_fee_params_generated`].
	pub fn opening_fee_params_generated(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId,
		opening_fee_params_menu: Vec<LSPS2RawOpeningFeeParams>,
	) -> Result<(), APIError> {
		self.inner.opening_fee_params_generated(
			counterparty_node_id,
			request_id,
			opening_fee_params_menu,
		)
	}

	/// Used by LSP to provide the client with the intercept scid, a unique `user_channel_id`, and
	/// `cltv_expiry_delta` to include in their invoice.
	///
	/// Wraps [`LSPS2ServiceHandler::invoice_parameters_generated`].
	pub fn invoice_parameters_generated(
		&self, counterparty_node_id: &PublicKey, request_id: LSPSRequestId, intercept_scid: u64,
		cltv_expiry_delta: u32, client_trusts_lsp: bool, user_channel_id: u128,
	) -> Result<(), APIError> {
		let mut fut = pin!(self.inner.invoice_parameters_generated(
			counterparty_node_id,
			request_id,
			intercept_scid,
			cltv_expiry_delta,
			client_trusts_lsp,
			user_channel_id,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::HTLCIntercepted`] event parameters into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::htlc_intercepted`].
	///
	/// [`Event::HTLCIntercepted`]: lightning::events::Event::HTLCIntercepted
	pub fn htlc_intercepted(
		&self, intercept_scid: u64, intercept_id: InterceptId, expected_outbound_amount_msat: u64,
		payment_hash: PaymentHash, inbound_amount_msat: u64,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.htlc_intercepted(
			intercept_scid,
			intercept_id,
			expected_outbound_amount_msat,
			payment_hash,
			inbound_amount_msat,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::HTLCHandlingFailed`] event parameter into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::htlc_handling_failed`].
	///
	/// [`Event::HTLCHandlingFailed`]: lightning::events::Event::HTLCHandlingFailed
	pub fn htlc_handling_failed(
		&self, failure_type: HTLCHandlingFailureType, prev_htlcs: &[InboundHTLCLocator],
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.htlc_handling_failed(failure_type, prev_htlcs));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::PaymentForwarded`] event parameter into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::payment_forwarded`].
	///
	/// [`Event::PaymentForwarded`]: lightning::events::Event::PaymentForwarded
	pub fn payment_forwarded(
		&self, next_channel_id: ChannelId, prev_htlcs: &[InboundHTLCLocator], skimmed_fee_msat: u64,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut =
			pin!(self.inner.payment_forwarded(next_channel_id, prev_htlcs, skimmed_fee_msat));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::ChannelClosed`] event parameter into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_closed`].
	///
	/// [`Event::ChannelClosed`]: lightning::events::Event::ChannelClosed
	pub fn channel_closed(&self, channel_id: ChannelId) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_closed(channel_id));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Wraps [`LSPS2ServiceHandler::channel_needs_manual_broadcast`].
	pub fn channel_needs_manual_broadcast(
		&self, user_channel_id: u128, counterparty_node_id: &PublicKey,
	) -> Result<bool, APIError> {
		self.inner.channel_needs_manual_broadcast(user_channel_id, counterparty_node_id)
	}

	/// Wraps [`LSPS2ServiceHandler::store_funding_transaction`].
	pub fn store_funding_transaction(
		&self, user_channel_id: u128, counterparty_node_id: &PublicKey, funding_tx: Transaction,
	) -> Result<(), APIError> {
		self.inner.store_funding_transaction(user_channel_id, counterparty_node_id, funding_tx)
	}

	/// Wraps [`LSPS2ServiceHandler::set_funding_tx_broadcast_safe`].
	pub fn set_funding_tx_broadcast_safe(
		&self, user_channel_id: u128, counterparty_node_id: &PublicKey,
	) -> Result<(), APIError> {
		self.inner.set_funding_tx_broadcast_safe(user_channel_id, counterparty_node_id)
	}

	/// Abandons a pending JIT‐open flow for `user_channel_id`, removing all local state.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_open_abandoned`].
	pub fn channel_open_abandoned(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut =
			pin!(self.inner.channel_open_abandoned(counterparty_node_id, user_channel_id));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Abandons a pending JIT‐open flow for `user_channel_id`, failing any held HTLCs back with
	/// `failure_reason`.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_open_abandoned_with_reason`].
	pub fn channel_open_abandoned_with_reason(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
		failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_open_abandoned_with_reason(
			counterparty_node_id,
			user_channel_id,
			failure_reason,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Used to fail intercepted HTLCs backwards when a channel open attempt ultimately fails.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_open_failed`].
	pub fn channel_open_failed(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_open_failed(counterparty_node_id, user_channel_id));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Fails intercepted HTLCs backwards with `failure_reason` when a channel open attempt fails
	/// or expires.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_open_failed_with_reason`].
	pub fn channel_open_failed_with_reason(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128,
		failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_open_failed_with_reason(
			counterparty_node_id,
			user_channel_id,
			failure_reason,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Returns the buys of `counterparty_node_id` awaiting a channel.
	///
	/// Wraps [`LSPS2ServiceHandler::buys_awaiting_channel`].
	pub fn buys_awaiting_channel(
		&self, counterparty_node_id: &PublicKey,
	) -> Vec<BuyAwaitingChannel> {
		self.inner.buys_awaiting_channel(counterparty_node_id)
	}

	/// Wraps [`LSPS2ServiceHandler::live_paid_buy_ids`].
	pub fn live_paid_buy_ids(&self) -> LSPS2LivePaidBuyIds {
		self.inner.live_paid_buy_ids()
	}

	/// Returns the counterparty whose buy with `intercept_scid` awaits a channel.
	///
	/// Wraps [`LSPS2ServiceHandler::counterparty_awaiting_channel`].
	pub fn counterparty_awaiting_channel(&self, intercept_scid: u64) -> Option<PublicKey> {
		self.inner.counterparty_awaiting_channel(intercept_scid)
	}

	/// Returns every counterparty that has at least one buy listed by
	/// [`Self::buys_awaiting_channel`].
	///
	/// Wraps [`LSPS2ServiceHandler::counterparties_awaiting_channel`].
	pub fn counterparties_awaiting_channel(&self) -> Vec<PublicKey> {
		self.inner.counterparties_awaiting_channel()
	}
	/// Records that an existing ready channel is being spliced to serve a buy.
	///
	/// Wraps [`LSPS2ServiceHandler::splice_initiated`].
	pub fn splice_initiated(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128, channel_id: &ChannelId,
		user_splice_id: u128,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.splice_initiated(
			counterparty_node_id,
			user_channel_id,
			channel_id,
			user_splice_id,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::SpliceNegotiated`] event parameters into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::splice_negotiated`].
	///
	/// [`Event::SpliceNegotiated`]: lightning::events::Event::SpliceNegotiated
	pub fn splice_negotiated(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		user_splice_id: Option<u128>,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut =
			pin!(self.inner.splice_negotiated(counterparty_node_id, channel_id, user_splice_id));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Reverts a matching unnegotiated pending splice back to `PendingChannelOpen` while keeping
	/// its held HTLCs intact.
	///
	/// Wraps [`LSPS2ServiceHandler::splice_abandoned`].
	pub fn splice_abandoned(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		user_splice_id: Option<u128>,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut =
			pin!(self.inner.splice_abandoned(counterparty_node_id, channel_id, user_splice_id));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::SpliceNegotiationFailed`] event parameters into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::splice_failed`].
	///
	/// [`Event::SpliceNegotiationFailed`]: lightning::events::Event::SpliceNegotiationFailed
	pub fn splice_failed(
		&self, counterparty_node_id: &PublicKey, channel_id: &ChannelId,
		user_splice_id: Option<u128>, failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.splice_failed(
			counterparty_node_id,
			channel_id,
			user_splice_id,
			failure_reason,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Records the `channel_id` of an active channel open attempt for `user_channel_id`.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_open_initiated`].
	pub fn channel_open_initiated(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128, channel_id: &ChannelId,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_open_initiated(
			counterparty_node_id,
			user_channel_id,
			channel_id,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Replay-safe counterpart to [`Self::channel_open_failed_with_reason`] scoped to `channel_id`.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_open_failed_for_channel`].
	pub fn channel_open_failed_for_channel(
		&self, counterparty_node_id: &PublicKey, user_channel_id: u128, channel_id: &ChannelId,
		failure_reason: InterceptedHTLCFailureReason,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_open_failed_for_channel(
			counterparty_node_id,
			user_channel_id,
			channel_id,
			failure_reason,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Returns all buys currently in `PendingSplice`, optionally filtered to `counterparty_node_id`.
	///
	/// Wraps [`LSPS2ServiceHandler::pending_splices`].
	pub fn pending_splices(&self, counterparty_node_id: Option<&PublicKey>) -> Vec<PendingSplice> {
		self.inner.pending_splices(counterparty_node_id)
	}

	/// Reconciles persisted `PendingSplice` buys against `ChannelManager` at node startup.
	///
	/// Wraps [`LSPS2ServiceHandler::reconcile_on_startup`].
	pub fn reconcile_on_startup(&self) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.reconcile_on_startup());

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				unreachable!("Should not be pending in a sync context");
			},
		}
	}

	/// Forward [`Event::ChannelReady`] event parameters into this function.
	///
	/// Wraps [`LSPS2ServiceHandler::channel_ready`].
	///
	/// [`Event::ChannelReady`]: lightning::events::Event::ChannelReady
	pub fn channel_ready(
		&self, user_channel_id: u128, channel_id: &ChannelId, counterparty_node_id: &PublicKey,
		user_splice_id: Option<u128>,
	) -> Result<(), LSPS2ServiceError> {
		let mut fut = pin!(self.inner.channel_ready(
			user_channel_id,
			channel_id,
			counterparty_node_id,
			user_splice_id,
		));

		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("Should not be pending in a sync context");
			},
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	use bitcoin::{absolute::LockTime, transaction::Version};
	use core::str::FromStr;
	use lightning::io::Cursor;
	use lightning::util::ser::{Readable, Writeable};

	const MAX_VALUE_MSAT: u64 = 21_000_000_0000_0000_000;

	#[test]
	fn rand_test_calculate_amount_to_forward() {
		use std::collections::hash_map::RandomState;
		use std::hash::{BuildHasher, Hasher};

		let total_fee_msat = RandomState::new().build_hasher().finish() % MAX_VALUE_MSAT;
		let htlc_count = (RandomState::new().build_hasher().finish() % 10) as u8;

		let mut htlcs = Vec::new();
		let mut total_received_msat = 0;
		let mut htlc_values = Vec::new();
		for i in 0..htlc_count {
			let expected_outbound_amount_msat =
				RandomState::new().build_hasher().finish() % MAX_VALUE_MSAT;
			if total_received_msat + expected_outbound_amount_msat > MAX_VALUE_MSAT {
				break;
			}
			total_received_msat += expected_outbound_amount_msat;
			htlc_values.push(total_received_msat);
			htlcs.push(InterceptedHTLC {
				intercept_id: InterceptId([i; 32]),
				expected_outbound_amount_msat,
				payment_hash: PaymentHash([i; 32]),
			});
		}

		if total_fee_msat > total_received_msat {
			return;
		}

		let result = calculate_amount_to_forward_per_htlc(&htlcs, total_fee_msat);

		if total_received_msat < total_fee_msat {
			assert_eq!(result.len(), 0);
		} else {
			assert_eq!(result.len(), htlcs.len());
			let result_sum = result.iter().map(|(_, f)| f).sum::<u64>();
			assert_eq!(total_received_msat - result_sum, total_fee_msat);
			let five_pct = result_sum as f32 * 0.05;

			for ((htlc, htlc_value), res) in htlcs.iter().zip(htlc_values).zip(result.iter()) {
				assert_eq!(res.0, htlc.intercept_id);
				assert!(res.1 <= htlc_value);

				let fair_share =
					(htlc_value as f32 / total_received_msat as f32) * result_sum as f32;
				assert!(res.1 as f32 <= fair_share + five_pct);
			}
		}
	}

	#[test]
	fn test_calculate_amount_to_forward() {
		let htlcs = vec![
			InterceptedHTLC {
				intercept_id: InterceptId([0; 32]),
				expected_outbound_amount_msat: 2,
				payment_hash: PaymentHash([0; 32]),
			},
			InterceptedHTLC {
				intercept_id: InterceptId([1; 32]),
				expected_outbound_amount_msat: 6,
				payment_hash: PaymentHash([0; 32]),
			},
			InterceptedHTLC {
				intercept_id: InterceptId([2; 32]),
				expected_outbound_amount_msat: 2,
				payment_hash: PaymentHash([0; 32]),
			},
		];
		let result = calculate_amount_to_forward_per_htlc(&htlcs, 5);
		assert_eq!(
			result,
			vec![
				(htlcs[0].intercept_id, 1),
				(htlcs[1].intercept_id, 3),
				(htlcs[2].intercept_id, 1),
			]
		);
	}

	#[test]
	fn test_calculate_amount_to_forward_zero_total() {
		// A nonempty set of HTLCs with a zero total cannot proportion the fee, but with a zero
		// fee there is nothing to skim either. The HTLCs are forwarded unskimmed instead of
		// dividing by zero; the channel manager fails the resulting zero-value forwards back.
		let zero_total_htlcs = vec![InterceptedHTLC {
			intercept_id: InterceptId([0; 32]),
			expected_outbound_amount_msat: 0,
			payment_hash: PaymentHash([0; 32]),
		}];
		assert_eq!(
			calculate_amount_to_forward_per_htlc(&zero_total_htlcs, 0),
			vec![(zero_total_htlcs[0].intercept_id, 0)]
		);
		assert_eq!(calculate_amount_to_forward_per_htlc(&[], 0), vec![]);
	}

	#[test]
	fn test_jit_channel_state_mpp() {
		let payment_size_msat = Some(500_000_000);
		let opening_fee_params = LSPS2OpeningFeeParams {
			min_fee_msat: 10_000_000,
			proportional: 10_000,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 4032,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 10_000_000,
			max_payment_size_msat: 1_000_000_000,
			promise: "ignore".to_string(),
		};
		let mut state = OutboundJITChannelState::new();
		// Intercepts the first HTLC of a multipart payment A.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([0; 32]),
						expected_outbound_amount_msat: 200_000_000,
						payment_hash: PaymentHash([100; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingInitialPayment { .. }));
			assert!(action.is_none());
		}
		// Intercepts the first HTLC of a different multipart payment B.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([1; 32]),
						expected_outbound_amount_msat: 1_000_000,
						payment_hash: PaymentHash([101; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingInitialPayment { .. }));
			assert!(action.is_none());
		}
		// Intercepts the second HTLC of multipart payment A, completing the expected payment and
		// opening the channel.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([2; 32]),
						expected_outbound_amount_msat: 300_000_000,
						payment_hash: PaymentHash([100; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingChannelOpen { .. }));
			assert!(matches!(action, Some(HTLCInterceptedAction::OpenChannel(_))));
		}
		// Channel opens, becomes ready, and multipart payment A gets forwarded.
		{
			let ForwardPaymentAction(channel_id, payment) = state
				.channel_ready(ChannelId([200; 32]), None, &payment_size_msat, |_| true)
				.unwrap()
				.forward
				.unwrap();
			assert_eq!(channel_id, ChannelId([200; 32]));
			assert_eq!(payment.opening_fee_msat, 10_000_000);
			assert_eq!(
				payment.htlcs,
				vec![
					InterceptedHTLC {
						intercept_id: InterceptId([0; 32]),
						expected_outbound_amount_msat: 200_000_000,
						payment_hash: PaymentHash([100; 32]),
					},
					InterceptedHTLC {
						intercept_id: InterceptId([2; 32]),
						expected_outbound_amount_msat: 300_000_000,
						payment_hash: PaymentHash([100; 32]),
					},
				]
			);
		}
		// Intercepts the first HTLC of a different payment C.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([3; 32]),
						expected_outbound_amount_msat: 2_000_000,
						payment_hash: PaymentHash([102; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingPaymentForward { .. }));
			assert!(action.is_none());
		}
		// Payment A fails.
		{
			let transition = state.htlc_handling_failed(&payment_size_msat, &[], |_| true).unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingPayment { .. }));
			// No payments have received sufficient HTLCs yet.
			assert!(transition.forward.is_none());
		}
		// Additional HTLC of payment B arrives, completing the expectd payment.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([4; 32]),
						expected_outbound_amount_msat: 500_000_000,
						payment_hash: PaymentHash([101; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingPaymentForward { .. }));
			match action {
				Some(HTLCInterceptedAction::ForwardPayment(channel_id, payment, orphaned)) => {
					assert!(orphaned.is_empty());
					assert_eq!(channel_id, ChannelId([200; 32]));
					assert_eq!(payment.opening_fee_msat, 10_000_000);
					assert_eq!(
						payment.htlcs,
						vec![
							InterceptedHTLC {
								intercept_id: InterceptId([1; 32]),
								expected_outbound_amount_msat: 1_000_000,
								payment_hash: PaymentHash([101; 32]),
							},
							InterceptedHTLC {
								intercept_id: InterceptId([4; 32]),
								expected_outbound_amount_msat: 500_000_000,
								payment_hash: PaymentHash([101; 32]),
							},
						]
					);
				},
				_ => panic!("Unexpected action when intercepted HTLC."),
			}
		}
		// Payment completes, queued payments get forwarded.
		{
			let action = state.payment_forwarded(&[payer_htlc(0)], 100000000000).unwrap();
			assert!(matches!(state, OutboundJITChannelState::PaymentForwarded { .. }));
			match action {
				PaymentForwardedOutcome::Completed(ForwardHTLCsAction(channel_id, htlcs)) => {
					assert_eq!(channel_id, ChannelId([200; 32]));
					assert_eq!(
						htlcs,
						vec![InterceptedHTLC {
							intercept_id: InterceptId([3; 32]),
							expected_outbound_amount_msat: 2_000_000,
							payment_hash: PaymentHash([102; 32]),
						}]
					);
				},
				_ => panic!("Unexpected action when forwarded payment."),
			}
		}
		// Any new HTLC gets automatically forwarded.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([5; 32]),
						expected_outbound_amount_msat: 200_000_000,
						payment_hash: PaymentHash([103; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PaymentForwarded { .. }));
			assert!(
				matches!(action, Some(HTLCInterceptedAction::ForwardHTLC(channel_id)) if channel_id == ChannelId([200; 32]))
			);
		}
	}

	#[test]
	fn test_jit_channel_state_no_mpp() {
		let payment_size_msat = None;
		let opening_fee_params = LSPS2OpeningFeeParams {
			min_fee_msat: 10_000_000,
			proportional: 10_000,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 4032,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 10_000_000,
			max_payment_size_msat: 1_000_000_000,
			promise: "ignore".to_string(),
		};
		let mut state = OutboundJITChannelState::new();
		// Intercepts payment A, opening the channel.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([0; 32]),
						expected_outbound_amount_msat: 500_000_000,
						payment_hash: PaymentHash([100; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingChannelOpen { .. }));
			assert!(matches!(action, Some(HTLCInterceptedAction::OpenChannel(_))));
		}
		// Intercepts payment B.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([1; 32]),
						expected_outbound_amount_msat: 600_000_000,
						payment_hash: PaymentHash([101; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingChannelOpen { .. }));
			assert!(action.is_none());
		}
		// Channel opens, becomes ready, and payment A gets forwarded.
		{
			let ForwardPaymentAction(channel_id, payment) = state
				.channel_ready(ChannelId([200; 32]), None, &payment_size_msat, |_| true)
				.unwrap()
				.forward
				.unwrap();
			assert_eq!(channel_id, ChannelId([200; 32]));
			assert_eq!(payment.opening_fee_msat, 10_000_000);
			assert_eq!(
				payment.htlcs,
				vec![InterceptedHTLC {
					intercept_id: InterceptId([0; 32]),
					expected_outbound_amount_msat: 500_000_000,
					payment_hash: PaymentHash([100; 32]),
				},]
			);
		}
		// Intercepts payment C.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([2; 32]),
						expected_outbound_amount_msat: 500_000_000,
						payment_hash: PaymentHash([102; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingPaymentForward { .. }));
			assert!(action.is_none());
		}
		// Payment A fails, and payment B is forwarded.
		{
			let transition = state.htlc_handling_failed(&payment_size_msat, &[], |_| true).unwrap();
			assert!(matches!(state, OutboundJITChannelState::PendingPaymentForward { .. }));
			match transition.forward {
				Some(ForwardPaymentAction(channel_id, payment)) => {
					assert_eq!(channel_id, ChannelId([200; 32]));
					assert_eq!(
						payment.htlcs,
						vec![InterceptedHTLC {
							intercept_id: InterceptId([1; 32]),
							expected_outbound_amount_msat: 600_000_000,
							payment_hash: PaymentHash([101; 32]),
						},]
					);
				},
				_ => panic!("Unexpected action when HTLC handling failed."),
			}
		}
		// Payment completes, queued payments get forwarded.
		{
			let action = state.payment_forwarded(&[payer_htlc(0)], 10000000000).unwrap();
			assert!(matches!(state, OutboundJITChannelState::PaymentForwarded { .. }));
			match action {
				PaymentForwardedOutcome::Completed(ForwardHTLCsAction(channel_id, htlcs)) => {
					assert_eq!(channel_id, ChannelId([200; 32]));
					assert_eq!(
						htlcs,
						vec![InterceptedHTLC {
							intercept_id: InterceptId([2; 32]),
							expected_outbound_amount_msat: 500_000_000,
							payment_hash: PaymentHash([102; 32]),
						}]
					);
				},
				_ => panic!("Unexpected action when forwarded payment."),
			}
		}
		// Any new HTLC gets automatically forwarded.
		{
			let (_, action) = state
				.htlc_intercepted(
					&opening_fee_params,
					&payment_size_msat,
					InterceptedHTLC {
						intercept_id: InterceptId([3; 32]),
						expected_outbound_amount_msat: 200_000_000,
						payment_hash: PaymentHash([103; 32]),
					},
					|_| true,
				)
				.unwrap();
			assert!(matches!(state, OutboundJITChannelState::PaymentForwarded { .. }));
			assert!(
				matches!(action, Some(HTLCInterceptedAction::ForwardHTLC(channel_id)) if channel_id == ChannelId([200; 32]))
			);
		}
	}

	#[test]
	fn replayed_intercepted_htlc_after_persist_is_idempotent() {
		let payment_size_msat = Some(500_000_000);
		let opening_fee_params = LSPS2OpeningFeeParams {
			min_fee_msat: 10_000_000,
			proportional: 10_000,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 4032,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 10_000_000,
			max_payment_size_msat: 1_000_000_000,
			promise: "ignore".to_string(),
		};
		let intercept_scid = 42;
		let user_channel_id = 43;
		let htlc = InterceptedHTLC {
			intercept_id: InterceptId([1; 32]),
			expected_outbound_amount_msat: 500_000_000,
			payment_hash: PaymentHash([2; 32]),
		};

		let mut jit_channel =
			OutboundJITChannel::new(payment_size_msat, opening_fee_params, user_channel_id, false);
		assert!(matches!(
			jit_channel.htlc_intercepted(htlc, |_| true).unwrap().1,
			Some(HTLCInterceptedAction::OpenChannel(_))
		));

		let mut peer_state = PeerState::new();
		peer_state.intercept_scid_by_user_channel_id.insert(user_channel_id, intercept_scid);
		peer_state.insert_outbound_channel(intercept_scid, jit_channel);

		let encoded_peer_state = peer_state.encode();
		let mut decoded_peer_state = PeerState::read(&mut Cursor::new(encoded_peer_state)).unwrap();
		let decoded_jit_channel = decoded_peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&intercept_scid)
			.unwrap();

		assert!(decoded_jit_channel.htlc_intercepted(htlc, |_| true).unwrap().1.is_none());

		let ForwardPaymentAction(_, fee_payment) = decoded_jit_channel
			.channel_ready(ChannelId([3; 32]), None, |_| true)
			.unwrap()
			.forward
			.unwrap();
		assert_eq!(fee_payment.htlcs, vec![htlc]);
	}

	#[test]
	fn removes_terminal_state_for_closed_channel() {
		let opening_fee_params = LSPS2OpeningFeeParams {
			min_fee_msat: 10_000_000,
			proportional: 10_000,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 4032,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 10_000_000,
			max_payment_size_msat: 1_000_000_000,
			promise: "ignore".to_string(),
		};
		let stale_intercept_scid = 42;
		let stale_user_channel_id = 43;
		let stale_channel_id = ChannelId([44; 32]);
		let live_intercept_scid = 45;
		let live_user_channel_id = 46;
		let live_channel_id = ChannelId([47; 32]);

		let mut stale_jit_channel =
			OutboundJITChannel::new(None, opening_fee_params.clone(), stale_user_channel_id, false);
		stale_jit_channel.state =
			OutboundJITChannelState::PaymentForwarded { channel_id: stale_channel_id };
		let mut live_jit_channel =
			OutboundJITChannel::new(None, opening_fee_params, live_user_channel_id, false);
		live_jit_channel.state =
			OutboundJITChannelState::PaymentForwarded { channel_id: live_channel_id };

		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(stale_intercept_scid, stale_jit_channel);
		peer_state.insert_outbound_channel(live_intercept_scid, live_jit_channel);
		peer_state
			.intercept_scid_by_user_channel_id
			.insert(stale_user_channel_id, stale_intercept_scid);
		peer_state
			.intercept_scid_by_user_channel_id
			.insert(live_user_channel_id, live_intercept_scid);
		peer_state.needs_persist = false;

		assert_eq!(
			peer_state.handle_channel_closed(stale_channel_id),
			Some(ChannelClosedOutcome {
				htlcs_to_fail: Vec::new(),
				removed_scids: vec![stale_intercept_scid],
			})
		);
		assert!(!peer_state
			.outbound_channels_by_intercept_scid
			.contains_key(&stale_intercept_scid));
		assert!(peer_state.outbound_channels_by_intercept_scid.contains_key(&live_intercept_scid));
		assert!(!peer_state.intercept_scid_by_user_channel_id.contains_key(&stale_user_channel_id));
		assert_eq!(
			peer_state.intercept_scid_by_user_channel_id.get(&live_user_channel_id),
			Some(&live_intercept_scid)
		);
		assert!(!peer_state.references_channel(stale_channel_id));
		assert!(peer_state.references_channel(live_channel_id));
		assert!(peer_state.needs_persist);

		peer_state.needs_persist = false;
		assert_eq!(peer_state.handle_channel_closed(stale_channel_id), None);
		assert!(!peer_state.needs_persist);
	}

	fn pending_open_entry(payment_size_msat: Option<u64>) -> OutboundJITChannel {
		let opening_fee_params = LSPS2OpeningFeeParams {
			min_fee_msat: 10_000_000,
			proportional: 10_000,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 4032,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 10_000_000,
			max_payment_size_msat: 1_000_000_000,
			promise: "ignore".to_string(),
		};
		let mut entry = OutboundJITChannel::new(payment_size_msat, opening_fee_params, 46, false);
		entry.state = OutboundJITChannelState::PendingChannelOpen {
			payment_queue: PaymentQueue::new(),
			opening_fee_msat: 10_000_000,
			amt_to_forward_msat: Some(90_000_000),
			opening_channel_id: None,
		};
		entry
	}
	/// An HTLC received from the payer, as `PaymentForwarded` and `HTLCHandlingFailed` name it.
	fn payer_htlc(htlc_id: u64) -> InboundHTLCLocator {
		let secp = bitcoin::secp256k1::Secp256k1::new();
		let secret_key = bitcoin::secp256k1::SecretKey::from_slice(&[7; 32]).unwrap();
		InboundHTLCLocator {
			channel_id: ChannelId([1; 32]),
			htlc_id: Some(htlc_id),
			amount_msat: Some(100_000_000),
			user_channel_id: Some(1),
			node_id: Some(PublicKey::from_secret_key(&secp, &secret_key)),
		}
	}

	fn forwarding(
		channel_id: ChannelId, fee_payment_htlcs: Vec<InterceptId>,
	) -> OutboundJITChannelState {
		OutboundJITChannelState::PendingPaymentForward {
			payment_queue: PaymentQueue::new(),
			opening_fee_msat: 10_000_000,
			channel_id,
			fee_payment_htlcs,
			settled_fee_payment_htlcs: Vec::new(),
			fee_payment_forwards: Vec::new(),
		}
	}

	#[test]
	fn forwarding_events_reach_the_buy_whose_fee_payment_they_name() {
		let channel_id = ChannelId([44; 32]);
		let (opened_intercept_scid, second_intercept_scid) = (42, 45);
		let mut opened = pending_open_entry(None);
		opened.user_channel_id = 43;
		let second = pending_open_entry(None);
		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(opened_intercept_scid, opened);
		peer_state.insert_outbound_channel(second_intercept_scid, second);

		let id = |htlc_id| payer_htlc(htlc_id).intercept_id().unwrap();
		peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&opened_intercept_scid)
			.unwrap()
			.state = forwarding(channel_id, vec![id(1), id(2)]);
		peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&second_intercept_scid)
			.unwrap()
			.state = forwarding(channel_id, vec![id(3)]);
		let buy = |peer_state: &mut PeerState, channel_id, htlc_ids: &[u64]| {
			let prev_htlcs: Vec<_> = htlc_ids.iter().map(|htlc_id| payer_htlc(*htlc_id)).collect();
			peer_state.fee_payment_buy(channel_id, &prev_htlcs).map(|entry| entry.user_channel_id)
		};

		// Two buys await their fee payments over the one channel.
		assert_eq!(buy(&mut peer_state, channel_id, &[2]), Some(43));
		assert_eq!(buy(&mut peer_state, channel_id, &[3]), Some(46));
		// Another HTLC over the channel is neither's, nor is the buy's HTLC over another channel.
		assert_eq!(buy(&mut peer_state, channel_id, &[4]), None);
		assert_eq!(buy(&mut peer_state, ChannelId([9; 32]), &[3]), None);

		// A buy forwarding its fee payment since before its HTLCs were recorded matches by
		// channel, as long as it is the only such buy, and keeps the channel from new buys.
		assert!(!peer_state.carries_unrecorded_fee_payment(channel_id));
		peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&second_intercept_scid)
			.unwrap()
			.state = forwarding(channel_id, Vec::new());
		assert!(peer_state.carries_unrecorded_fee_payment(channel_id));
		assert_eq!(buy(&mut peer_state, channel_id, &[4]), Some(46));
		assert_eq!(buy(&mut peer_state, channel_id, &[2]), Some(43));

		// An event from before HTLCs were reported matches by channel only if that is unambiguous.
		let legacy_htlc = InboundHTLCLocator { htlc_id: None, ..payer_htlc(1) };
		assert!(peer_state.fee_payment_buy(channel_id, &[legacy_htlc.clone()]).is_none());
		peer_state
			.outbound_channels_by_intercept_scid
			.get_mut(&opened_intercept_scid)
			.unwrap()
			.state = OutboundJITChannelState::PaymentForwarded { channel_id };
		let matched = peer_state.fee_payment_buy(channel_id, &[legacy_htlc]);
		assert_eq!(matched.map(|entry| entry.user_channel_id), Some(46));
	}

	#[test]
	fn a_buy_records_its_fee_payment_and_older_state_reads_without_it() {
		let channel_id = ChannelId([44; 32]);
		let mut entry = pending_open_entry(Some(100_000_000));
		let mut payment_queue = PaymentQueue::new();
		for (id, amount_msat) in [(1, 60_000_000), (2, 40_000_000)] {
			payment_queue.add_htlc(InterceptedHTLC {
				intercept_id: InterceptId([id; 32]),
				expected_outbound_amount_msat: amount_msat,
				payment_hash: PaymentHash([7; 32]),
			});
		}
		entry.state = OutboundJITChannelState::PendingChannelOpen {
			payment_queue,
			opening_fee_msat: 10_000_000,
			amt_to_forward_msat: Some(90_000_000),
			opening_channel_id: None,
		};
		assert!(entry.channel_ready(channel_id, None, |_| true).unwrap().forward.is_some());
		let recorded = vec![InterceptId([1; 32]), InterceptId([2; 32])];
		assert!(matches!(
			&entry.state,
			OutboundJITChannelState::PendingPaymentForward { fee_payment_htlcs, .. }
				if *fee_payment_htlcs == recorded
		));

		for fee_payment_htlcs in [recorded, Vec::new()] {
			let state = forwarding(channel_id, fee_payment_htlcs.clone());
			let decoded = OutboundJITChannelState::read(&mut Cursor::new(&state.encode())).unwrap();
			assert!(matches!(
				decoded,
				OutboundJITChannelState::PendingPaymentForward { fee_payment_htlcs: decoded, .. }
					if decoded == fee_payment_htlcs
			));
		}
	}
	#[test]
	fn a_variable_amount_buy_recomputes_its_amount_from_the_triggering_payment() {
		let mut entry = pending_open_entry(None);
		let htlc = |id: u8, amount_msat| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: amount_msat,
			payment_hash: PaymentHash([id; 32]),
		};
		let mut payment_queue = PaymentQueue::new();
		payment_queue.add_htlc(htlc(1, 50_000_000));
		payment_queue.add_htlc(htlc(2, 80_000_000));
		entry.state = OutboundJITChannelState::PendingChannelOpen {
			payment_queue,
			opening_fee_msat: 10_000_000,
			amt_to_forward_msat: None,
			opening_channel_id: None,
		};
		let awaiting = entry.awaiting_channel(45, |_| true).unwrap();
		assert_eq!(awaiting.amt_to_forward_msat, 40_000_000);
	}

	#[test]
	fn the_recorded_amount_survives_a_restart_and_older_state_reads_without_it() {
		for amt_to_forward_msat in [Some(90_000_000), None] {
			let state = OutboundJITChannelState::PendingChannelOpen {
				payment_queue: PaymentQueue::new(),
				opening_fee_msat: 10_000_000,
				amt_to_forward_msat,
				opening_channel_id: None,
			};
			let decoded = OutboundJITChannelState::read(&mut Cursor::new(&state.encode())).unwrap();
			match decoded {
				OutboundJITChannelState::PendingChannelOpen {
					amt_to_forward_msat: decoded,
					..
				} => assert_eq!(decoded, amt_to_forward_msat),
				other => panic!("Unexpected state {:?}", other),
			}
		}
	}

	#[test]
	fn a_buy_persisted_before_its_amount_was_recorded_recomputes_it() {
		let mut entry = pending_open_entry(Some(100_000_000));
		let mut payment_queue = PaymentQueue::new();
		payment_queue.add_htlc(InterceptedHTLC {
			intercept_id: InterceptId([1; 32]),
			expected_outbound_amount_msat: 100_000_000,
			payment_hash: PaymentHash([1; 32]),
		});
		entry.state = OutboundJITChannelState::PendingChannelOpen {
			payment_queue,
			opening_fee_msat: 10_000_000,
			amt_to_forward_msat: None,
			opening_channel_id: None,
		};
		let awaiting = entry.awaiting_channel(45, |_| true).unwrap();
		assert_eq!(awaiting.amt_to_forward_msat, 90_000_000);
		assert_eq!(awaiting.opening_fee_msat, 10_000_000);
	}

	#[test]
	fn a_buy_awaits_its_channel_only_while_it_holds_its_whole_payment() {
		let intercept_scid = 45;
		let mut entry = pending_open_entry(Some(100_000_000));
		let part = |id: u8, amount_msat| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: amount_msat,
			payment_hash: PaymentHash([7; 32]),
		};
		let mut payment_queue = PaymentQueue::new();
		payment_queue.add_htlc(part(1, 60_000_000));
		payment_queue.add_htlc(part(2, 40_000_000));
		entry.state = OutboundJITChannelState::PendingChannelOpen {
			payment_queue,
			opening_fee_msat: 10_000_000,
			amt_to_forward_msat: Some(90_000_000),
			opening_channel_id: None,
		};
		assert!(entry.awaiting_channel(intercept_scid, |_| true).is_some());
		// Even before HTLCHandlingFailed prunes part 2, an expired part hides the buy.
		assert_eq!(
			entry.awaiting_channel(intercept_scid, |id| id != InterceptId([2; 32])),
			None
		);

		// LDK failed a part back as it neared its expiry.
		assert!(entry.retain_htlcs(|htlc| htlc.intercept_id != InterceptId([2; 32])));
		assert_eq!(entry.awaiting_channel(intercept_scid, |_| true), None);

		// The payer's retry of the part makes the payment whole again.
		assert!(entry.htlc_intercepted(part(3, 40_000_000), |_| true).unwrap().1.is_none());
		assert!(entry.awaiting_channel(intercept_scid, |_| true).is_some());
	}

	#[test]
	fn a_variable_amount_buy_awaits_its_channel_with_any_payment_covering_its_fee() {
		let intercept_scid = 45;
		let mut entry = pending_open_entry(None);
		let htlc = |id: u8, amount_msat| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: amount_msat,
			payment_hash: PaymentHash([id; 32]),
		};
		for amt_to_forward_msat in [Some(90_000_000), None] {
			let mut payment_queue = PaymentQueue::new();
			payment_queue.add_htlc(htlc(1, 9_000_000));
			entry.state = OutboundJITChannelState::PendingChannelOpen {
				payment_queue,
				opening_fee_msat: 10_000_000,
				amt_to_forward_msat,
				opening_channel_id: None,
			};
			// Below the fee, so channel_ready would have nothing to forward.
			assert_eq!(entry.awaiting_channel(intercept_scid, |_| true), None);

			// A smaller retry than the payment the buy was opened for still pays the fee.
			assert!(entry.htlc_intercepted(htlc(2, 80_000_000), |_| true).unwrap().1.is_none());
			let awaiting = entry.awaiting_channel(intercept_scid, |_| true).unwrap();
			assert_eq!(awaiting.amt_to_forward_msat, amt_to_forward_msat.unwrap_or(70_000_000));
		}
	}

	#[test]
	fn broadcast_not_allowed_after_non_paying_fee_payment_claimed() {
		let min_fee_msat: u64 = 12345;
		let opening_fee_params = LSPS2OpeningFeeParams {
			min_fee_msat,
			proportional: 0,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 144,
			max_client_to_self_delay: 128,
			min_payment_size_msat: 1,
			max_payment_size_msat: 10_000_000_000,
			promise: "ignore".to_string(),
		};

		let payment_size_msat = Some(1_000_000);
		let user_channel_id = 4242u128;
		let mut jit_channel = OutboundJITChannel::new(
			payment_size_msat,
			opening_fee_params.clone(),
			user_channel_id,
			true,
		);

		let opening_payment_hash = PaymentHash([42; 32]);
		let htlcs_for_opening = [
			InterceptedHTLC {
				intercept_id: InterceptId([0; 32]),
				expected_outbound_amount_msat: 400_000,
				payment_hash: opening_payment_hash,
			},
			InterceptedHTLC {
				intercept_id: InterceptId([1; 32]),
				expected_outbound_amount_msat: 600_000,
				payment_hash: opening_payment_hash,
			},
		];

		assert!(
			jit_channel.htlc_intercepted(htlcs_for_opening[0].clone(), |_| true).unwrap().1.is_none()
		);
		let (_, action) = jit_channel.htlc_intercepted(htlcs_for_opening[1].clone(), |_| true).unwrap();
		match action {
			Some(HTLCInterceptedAction::OpenChannel(_)) => {},
			other => panic!("Expected OpenChannel action, got {:?}", other),
		}

		let channel_id = ChannelId([7; 32]);
		let ForwardPaymentAction(_, fee_payment) =
			jit_channel.channel_ready(channel_id, None, |_| true).unwrap().forward.unwrap();
		assert_eq!(fee_payment.opening_fee_msat, min_fee_msat);

		let followup = jit_channel.htlc_handling_failed(&[], |_| true).unwrap();
		assert!(followup.forward.is_none());

		let dummy_tx = Transaction {
			version: Version(2),
			lock_time: LockTime::ZERO,
			input: vec![],
			output: vec![],
		};
		jit_channel.set_funding_tx(dummy_tx);
		jit_channel.set_funding_tx_broadcast_safe(true);
		assert!(
			!jit_channel.should_broadcast_funding_transaction(),
			"Should not broadcast before any successful payment is claimed"
		);

		let second_payment_hash = PaymentHash([99; 32]);
		let second_htlc = InterceptedHTLC {
			intercept_id: InterceptId([2; 32]),
			expected_outbound_amount_msat: payment_size_msat.unwrap(),
			payment_hash: second_payment_hash,
		};
		let (_, action2) = jit_channel.htlc_intercepted(second_htlc, |_| true).unwrap();
		let (forwarded_channel_id, fee_payment2) = match action2 {
			Some(HTLCInterceptedAction::ForwardPayment(cid, fp, _)) => (cid, fp),
			other => panic!("Expected ForwardPayment for second HTLC, got {:?}", other),
		};
		assert_eq!(forwarded_channel_id, channel_id);
		assert_eq!(fee_payment2.opening_fee_msat, min_fee_msat);

		assert!(
			!jit_channel.should_broadcast_funding_transaction(),
			"Should not broadcast before any successful payment is claimed"
		);

		// Forward a payment that is not enough to cover the fees
		let _ = jit_channel.payment_forwarded(&[payer_htlc(0)], min_fee_msat - 1).unwrap();

		assert!(
			!jit_channel.should_broadcast_funding_transaction(),
			"Should not broadcast before all the fees are collected"
		);

		let _ = jit_channel.payment_forwarded(&[payer_htlc(1)], min_fee_msat).unwrap();

		let broadcast_allowed = jit_channel.should_broadcast_funding_transaction();

		assert!(
			broadcast_allowed,
			"Broadcast was not allowed even though all the skimmed fees were collected"
		);
	}

	fn test_opening_fee_params() -> LSPS2OpeningFeeParams {
		LSPS2OpeningFeeParams {
			min_fee_msat: 10_000_000,
			proportional: 10_000,
			valid_until: LSPSDateTime::from_str("2035-05-20T08:30:45Z").unwrap(),
			min_lifetime: 4032,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 10_000_000,
			max_payment_size_msat: 1_000_000_000,
			promise: "ignore".to_string(),
		}
	}

	#[test]
	fn test_fixed_mpp_forwarding_requires_full_payment() {
		let mut jit_channel =
			OutboundJITChannel::new(Some(500_000_000), test_opening_fee_params(), 42, false);
		let payment = |id, amount_msat, payment_hash| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: amount_msat,
			payment_hash: PaymentHash([payment_hash; 32]),
		};

		assert!(
			jit_channel.htlc_intercepted(payment(0, 20_000_000, 100), |_| true).unwrap().1.is_none()
		);
		assert!(matches!(
			jit_channel.htlc_intercepted(payment(1, 500_000_000, 101), |_| true).unwrap().1,
			Some(HTLCInterceptedAction::OpenChannel(_))
		));

		let ForwardPaymentAction(_, fee_payment) = jit_channel
			.channel_ready(ChannelId([200; 32]), None, |_| true)
			.unwrap()
			.forward
			.unwrap();
		assert_eq!(fee_payment.htlcs, vec![payment(1, 500_000_000, 101)]);
		assert!(jit_channel.htlc_handling_failed(&[], |_| true).unwrap().forward.is_none());

		let (_, action) =
			jit_channel.htlc_intercepted(payment(2, 480_000_000, 100), |_| true).unwrap();
		match action {
			Some(HTLCInterceptedAction::ForwardPayment(_, fee_payment, orphaned)) => {
				assert!(orphaned.is_empty());
				assert_eq!(
					fee_payment.htlcs,
					vec![payment(0, 20_000_000, 100), payment(2, 480_000_000, 100)]
				);
			},
			other => panic!("expected complete fixed-size MPP to forward, got {:?}", other),
		}
	}

	/// The opening fee is skimmed across all parts of a multi-part payment, and each part is
	/// reported as forwarded on its own. The fee only counts as collected once the skims of all
	/// parts add up to it.
	#[test]
	fn test_opening_fee_collected_across_payment_parts() {
		let payment_size_msat = 500_000_000;
		let mut jit_channel =
			OutboundJITChannel::new(Some(payment_size_msat), test_opening_fee_params(), 42, true);
		let part = |id, amount_msat, hash| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: amount_msat,
			payment_hash: PaymentHash([hash; 32]),
		};
		let parts = [part(0, 200_000_000, 100), part(1, 300_000_000, 100)];
		let queued = part(2, 1_000_000, 101);

		assert!(jit_channel.htlc_intercepted(parts[0], |_| true).unwrap().1.is_none());
		assert!(matches!(
			jit_channel.htlc_intercepted(parts[1], |_| true).unwrap().1,
			Some(HTLCInterceptedAction::OpenChannel(_))
		));
		assert!(jit_channel.htlc_intercepted(queued, |_| true).unwrap().1.is_none());

		let channel_id = ChannelId([200; 32]);
		let ForwardPaymentAction(_, FeePayment { opening_fee_msat, htlcs }) =
			jit_channel.channel_ready(channel_id, None, |_| true).unwrap().forward.unwrap();
		let skims: Vec<u64> = calculate_amount_to_forward_per_htlc(&htlcs, opening_fee_msat)
			.into_iter()
			.zip(htlcs.iter())
			.map(|((_, forwarded_msat), htlc)| htlc.expected_outbound_amount_msat - forwarded_msat)
			.collect();
		assert_eq!(skims.len(), 2);
		assert!(skims.iter().all(|skim| *skim > 0 && *skim < opening_fee_msat));
		assert_eq!(skims.iter().sum::<u64>(), opening_fee_msat);

		jit_channel.set_funding_tx(Transaction {
			version: Version(2),
			lock_time: LockTime::ZERO,
			input: vec![],
			output: vec![],
		});
		jit_channel.set_funding_tx_broadcast_safe(true);

		assert_eq!(
			jit_channel.payment_forwarded(&[payer_htlc(0)], skims[0]).unwrap(),
			PaymentForwardedOutcome::Partial
		);
		assert!(
			!jit_channel.should_broadcast_funding_transaction(),
			"Part of the opening fee must not count as all of it"
		);

		match jit_channel.payment_forwarded(&[payer_htlc(1)], skims[1]).unwrap() {
			PaymentForwardedOutcome::Completed(ForwardHTLCsAction(forwarded_channel_id, htlcs)) => {
				assert_eq!(forwarded_channel_id, channel_id);
				assert_eq!(htlcs, vec![queued]);
			},
			other => panic!("Expected the queued HTLCs to be released, got {:?}", other),
		}
		assert!(
			jit_channel.should_broadcast_funding_transaction(),
			"The opening fee was collected in full across both parts"
		);
	}

	/// A JIT channel holds at most a fixed number of HTLCs, but an HTLC it already holds may always
	/// be presented again, as happens when events are replayed after a restart.
	#[test]
	fn test_held_htlc_cap_admits_replays() {
		let mut jit_channel =
			OutboundJITChannel::new(Some(100_000_000), test_opening_fee_params(), 42, false);
		for i in 0..MAX_PENDING_HTLCS_PER_JIT_CHANNEL {
			let htlc = InterceptedHTLC {
				intercept_id: InterceptId([i as u8; 32]),
				expected_outbound_amount_msat: 1_000,
				payment_hash: PaymentHash([i as u8; 32]),
			};
			assert!(jit_channel.can_queue_htlc(htlc.intercept_id));
			assert!(jit_channel.htlc_intercepted(htlc, |_| true).unwrap().1.is_none());
		}

		assert!(!jit_channel.can_queue_htlc(InterceptId([255; 32])), "The cap must be enforced");
		assert!(jit_channel.can_queue_htlc(InterceptId([0; 32])), "A held HTLC must be admitted");

		assert!(jit_channel.retain_htlcs(|htlc| htlc.intercept_id != InterceptId([0; 32])));
		assert!(jit_channel.can_queue_htlc(InterceptId([255; 32])), "Dropping a part frees a slot");
	}

	/// Dropping the HTLC that failed must leave every other queued HTLC, and the state the JIT
	/// channel is in, exactly as they were.
	#[test]
	fn test_retain_htlcs_preserves_other_payments_and_state() {
		let htlc = |id, hash| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: 100_000_000,
			payment_hash: PaymentHash([hash; 32]),
		};
		let failed = htlc(0, 100);
		let sibling = htlc(1, 100);
		let other_payment = htlc(2, 101);
		let mut payment_queue = PaymentQueue::new();
		payment_queue.add_htlc(failed);
		payment_queue.add_htlc(sibling);
		payment_queue.add_htlc(other_payment);

		let opening_fee_msat = 10_000_000;
		let channel_id = ChannelId([42; 32]);
		for state in [
			OutboundJITChannelState::PendingInitialPayment { payment_queue: payment_queue.clone() },
			OutboundJITChannelState::PendingChannelOpen {
				payment_queue: payment_queue.clone(),
				opening_fee_msat,
				amt_to_forward_msat: None,
				opening_channel_id: None,
			},
			OutboundJITChannelState::PendingPaymentForward {
				payment_queue: payment_queue.clone(),
				opening_fee_msat,
				channel_id,
				fee_payment_htlcs: Vec::new(),
				settled_fee_payment_htlcs: Vec::new(),
				fee_payment_forwards: Vec::new(),
			},
			OutboundJITChannelState::PendingPayment {
				payment_queue: payment_queue.clone(),
				opening_fee_msat,
				channel_id,
			},
		] {
			let mut jit_channel =
				OutboundJITChannel::new(Some(500_000_000), test_opening_fee_params(), 42, false);
			jit_channel.state = state;
			assert!(
				jit_channel.retain_htlcs(|htlc| htlc.intercept_id != failed.intercept_id),
				"The failed HTLC must be dropped in every queued state"
			);
			assert!(
				!jit_channel.retain_htlcs(|htlc| htlc.intercept_id != failed.intercept_id),
				"A pass that drops nothing must not report a change"
			);
			let mut retained = match jit_channel.state {
				OutboundJITChannelState::PendingInitialPayment { payment_queue }
				| OutboundJITChannelState::PendingChannelOpen { payment_queue, .. }
				| OutboundJITChannelState::PendingPaymentForward { payment_queue, .. }
				| OutboundJITChannelState::PendingPayment { payment_queue, .. } => payment_queue,
				state => panic!("Dropping an HTLC must preserve the state, got {:?}", state),
			};
			assert_eq!(retained.pop_greater_than_msat(0).unwrap().htlcs, vec![sibling]);
			assert_eq!(retained.pop_greater_than_msat(0).unwrap().htlcs, vec![other_payment]);
			assert!(retained.pop_greater_than_msat(0).is_none());
		}
	}

	/// A payment that loses a part while the channel is being opened must not strand the channel:
	/// the fee is still owed and a replacement part has to be able to complete the payment.
	#[test]
	fn test_channel_ready_waits_for_a_drained_opening_payment() {
		let payment_size_msat = 500_000_000;
		let mut jit_channel =
			OutboundJITChannel::new(Some(payment_size_msat), test_opening_fee_params(), 42, false);
		let part = |id, amount_msat| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: amount_msat,
			payment_hash: PaymentHash([100; 32]),
		};

		assert!(jit_channel.htlc_intercepted(part(0, 200_000_000), |_| true).unwrap().1.is_none());
		assert!(matches!(
			jit_channel.htlc_intercepted(part(1, 300_000_000), |_| true).unwrap().1,
			Some(HTLCInterceptedAction::OpenChannel(_))
		));

		// One part is lost while the channel is opening, leaving the payment short.
		assert!(jit_channel.retain_htlcs(|htlc| htlc.intercept_id != InterceptId([0; 32])));

		let channel_id = ChannelId([200; 32]);
		assert!(
			jit_channel.channel_ready(channel_id, None, |_| true).unwrap().forward.is_none(),
			"A short opening payment must wait rather than fail the channel"
		);

		// The replacement part completes the payment on the channel that is already open.
		match jit_channel.htlc_intercepted(part(2, 200_000_000), |_| true).unwrap().1 {
			Some(HTLCInterceptedAction::ForwardPayment(
				forwarded_channel_id,
				fee_payment,
				orphaned,
			)) => {
				assert!(orphaned.is_empty());
				assert_eq!(forwarded_channel_id, channel_id);
				assert_eq!(fee_payment.htlcs, vec![part(1, 300_000_000), part(2, 200_000_000)]);
			},
			other => panic!("Expected the completed payment to forward, got {:?}", other),
		}
	}

	#[cfg(feature = "time")]
	#[test]
	fn test_expired_htlc_intercepted_and_prune_drain_partial_mpp() {
		let mut expired_params = test_opening_fee_params();
		expired_params.valid_until = LSPSDateTime::from_str("2020-01-01T00:00:00Z").unwrap();

		let mut jit_channel =
			OutboundJITChannel::new(Some(500_000_000), expired_params.clone(), 42, false);
		let part_1 = InterceptedHTLC {
			intercept_id: InterceptId([1; 32]),
			expected_outbound_amount_msat: 200_000_000,
			payment_hash: PaymentHash([9; 32]),
		};
		assert!(jit_channel.htlc_intercepted(part_1, |_| true).is_err());

		// Partial MPP already held before valid_until elapsed must be drained on prune (H4).
		let mut peer_state = PeerState::new();
		let mut holding_channel =
			OutboundJITChannel::new(Some(500_000_000), expired_params, 43, false);
		if let OutboundJITChannelState::PendingInitialPayment { ref mut payment_queue } =
			holding_channel.state
		{
			payment_queue.add_htlc(part_1);
		}
		peer_state.insert_outbound_channel(999, holding_channel);
		peer_state.intercept_scid_by_user_channel_id.insert(43, 999);

		let (pruned_scids, htlcs_to_fail) = peer_state.prune_expired_request_state();
		assert_eq!(pruned_scids, vec![999]);
		assert_eq!(htlcs_to_fail, vec![part_1.intercept_id]);
		assert!(peer_state.outbound_channels_by_intercept_scid.is_empty());
		assert!(peer_state.intercept_scid_by_user_channel_id.is_empty());
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_failure_paths_emit_expected_bolt4_codes() {
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::onion_utils::LocalHTLCFailureReason;
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;
		use alloc::collections::VecDeque;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let node_chanmgrs = create_node_chanmgrs(3, &node_cfgs, &[Some(service_cfg), None, None]);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let send_to_intercept = |intercept_scid: u64, amount_msat: u64| {
			let (payment_hash, payment_secret, _) = nodes[1]
				.node
				.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
				.unwrap();
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: intercept_scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
			.with_route_hints(vec![route_hint])
			.unwrap()
			.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
			.unwrap();
			let route = get_route(
				&nodes[2],
				&RouteParameters::from_payment_params_and_value(payment_params, amount_msat),
			)
			.unwrap();
			nodes[2]
				.node
				.send_payment_with_route(
					route,
					payment_hash,
					RecipientOnionFields::secret_only(payment_secret, amount_msat),
					PaymentId(payment_hash.0),
				)
				.unwrap();
			let ev = {
				nodes[2].chain_monitor.added_monitors.lock().unwrap().clear();
				SendEvent::from_event(nodes[2].node.get_and_clear_pending_msg_events().remove(0))
			};
			nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, payment_hash, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let assert_payer_failure =
			|intercept_scid: u64,
			 payment_hash: PaymentHash,
			 expected_reason: LocalHTLCFailureReason,
			 expected_data: &[u8]| {
				let _ = nodes[0].node.get_and_clear_pending_events();
				nodes[0].node.process_pending_htlc_forwards();
				check_added_monitors(&nodes[0], 1);
				let updates = get_htlc_update_msgs(&nodes[0], &payer_node_id);
				nodes[2].node.handle_update_fail_htlc(service_node_id, &updates.update_fail_htlcs[0]);
				do_commitment_signed_dance(
					&nodes[2],
					&nodes[0],
					&updates.commitment_signed,
					false,
					false,
				);
				let conditions = PaymentFailedConditions::new()
					.blamed_scid(intercept_scid)
					.expected_htlc_error_data(expected_reason, expected_data);
				expect_payment_failed_conditions(&nodes[2], payment_hash, false, conditions);
			};

		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let notifier = Arc::new(Notifier::new());
		let pending_messages = Arc::new(MessageQueue::new(Arc::clone(&notifier)));
		let pending_events =
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier));

		let live_scid = nodes[0].node.get_intercept_scid();
		let expired_intercept_scid = nodes[0].node.get_intercept_scid();
		let expired_prune_scid = nodes[0].node.get_intercept_scid();

		let mut live_params = test_opening_fee_params();
		live_params.min_fee_msat = 100_000;
		live_params.min_payment_size_msat = 1_000_000;
		let mut expired_params = live_params.clone();
		expired_params.valid_until = LSPSDateTime::from_str("2020-01-01T00:00:00Z").unwrap();

		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(
			live_scid,
			OutboundJITChannel::new(Some(10_000_000), live_params, 100, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(100, live_scid);

		peer_state.insert_outbound_channel(
			expired_intercept_scid,
			OutboundJITChannel::new(Some(10_000_000), expired_params.clone(), 101, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(101, expired_intercept_scid);

		// Pre-populate a partial MPP on expired_prune_scid to verify H4 on peer_disconnected.
		let (prune_id, prune_hash, prune_out, _) = send_to_intercept(expired_prune_scid, 4_000_000);
		let mut expired_prune_chan =
			OutboundJITChannel::new(Some(10_000_000), expired_params, 102, false);
		if let OutboundJITChannelState::PendingInitialPayment { ref mut payment_queue } =
			expired_prune_chan.state
		{
			payment_queue.add_htlc(InterceptedHTLC {
				intercept_id: prune_id,
				expected_outbound_amount_msat: prune_out,
				payment_hash: prune_hash,
			});
		}
		peer_state.insert_outbound_channel(expired_prune_scid, expired_prune_chan);
		peer_state.intercept_scid_by_user_channel_id.insert(102, expired_prune_scid);

		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_node_id, Mutex::new(peer_state));
		let handler = LSPS2ServiceHandler::new(
			per_peer_state,
			pending_messages,
			pending_events,
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [42; 32] },
		)
		.unwrap();
		let sync_handler = LSPS2ServiceHandlerSync::from_inner(&handler);

		// 1. channel_open_failed defaults to TemporaryChannelFailure (0x1007 + [0, 0]).
		let (id1, hash1, out1, in1) = send_to_intercept(live_scid, 10_000_000);
		sync_handler.htlc_intercepted(live_scid, id1, out1, hash1, in1).unwrap();
		sync_handler.channel_open_failed(&client_node_id, 100).unwrap();
		assert_payer_failure(live_scid, hash1, LocalHTLCFailureReason::TemporaryChannelFailure, &[0, 0]);

		// 2. channel_open_failed_with_reason(UnknownNextPeer) emits 0x400a + [].
		let (id2, hash2, out2, in2) = send_to_intercept(live_scid, 10_000_000);
		sync_handler.htlc_intercepted(live_scid, id2, out2, hash2, in2).unwrap();
		sync_handler
			.channel_open_failed_with_reason(
				&client_node_id,
				100,
				InterceptedHTLCFailureReason::UnknownNextPeer,
			)
			.unwrap();
		assert_payer_failure(live_scid, hash2, LocalHTLCFailureReason::UnknownNextPeer, &[]);

		// 3. htlc_intercepted past valid_until fails with UnknownNextPeer (0x400a + []).
		let (id3, hash3, out3, in3) = send_to_intercept(expired_intercept_scid, 10_000_000);
		assert!(matches!(
			sync_handler.htlc_intercepted(expired_intercept_scid, id3, out3, hash3, in3),
			Err(LSPS2ServiceError::InvalidState(_))
		));
		assert_payer_failure(
			expired_intercept_scid,
			hash3,
			LocalHTLCFailureReason::UnknownNextPeer,
			&[],
		);

		// 4. prune_expired_request_state via peer_disconnected fails held partial MPP with 0x400a.
		handler.peer_disconnected(client_node_id);
		assert_payer_failure(
			expired_prune_scid,
			prune_hash,
			LocalHTLCFailureReason::UnknownNextPeer,
			&[],
		);
	}

	#[test]
	fn test_pending_splice_fsm_and_tlv_roundtrip() {
		let payment_size_msat = Some(500_000_000);
		let mut jit = OutboundJITChannel::new(payment_size_msat, test_opening_fee_params(), 42, false);
		let htlc_1 = InterceptedHTLC {
			intercept_id: InterceptId([1; 32]),
			expected_outbound_amount_msat: 500_000_000,
			payment_hash: PaymentHash([10; 32]),
		};
		let htlc_2 = InterceptedHTLC {
			intercept_id: InterceptId([2; 32]),
			expected_outbound_amount_msat: 100_000_000,
			payment_hash: PaymentHash([11; 32]),
		};
		assert!(matches!(
			jit.htlc_intercepted(htlc_1, |_| true).unwrap().1,
			Some(HTLCInterceptedAction::OpenChannel(_))
		));
		assert!(jit.awaiting_channel(77, |_| true).is_some());

		let chan_id = ChannelId([9; 32]);
		let splice_id = 0xDEAD_BEEF_u128;
		jit.splice_initiated(chan_id, splice_id).unwrap();
		assert!(
			jit.awaiting_channel(77, |_| true).is_none(),
			"PendingSplice must not be listed as awaiting"
		);
		assert_eq!(jit.state.associated_channel_id(), Some(chan_id));

		// Additional HTLCs queue while PendingSplice; retain_htlcs drops matching parts.
		assert!(jit.htlc_intercepted(htlc_2, |_| true).unwrap().1.is_none());
		assert!(jit.retain_htlcs(|h| h.intercept_id != htlc_2.intercept_id));

		// TLV round-trip preserves PendingSplice (tag 253) both unnegotiated and negotiated.
		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(77, jit.clone());
		peer_state.intercept_scid_by_user_channel_id.insert(42, 77);
		let decoded = PeerState::read(&mut Cursor::new(peer_state.encode())).unwrap();
		assert_eq!(decoded.pending_splice_buy_scid(chan_id, splice_id), Some(77));

		// Unnegotiated splice_abandoned with wrong id is ignored; matching id reverts to
		// PendingChannelOpen with the payment queue intact.
		let mut abandon_branch = jit.clone();
		assert!(!abandon_branch.splice_abandoned(chan_id, splice_id + 1));
		assert!(abandon_branch.splice_abandoned(chan_id, splice_id));
		assert!(abandon_branch.awaiting_channel(77, |_| true).is_some());
		assert_eq!(abandon_branch.state.associated_channel_id(), None);
		assert!(!abandon_branch.splice_abandoned(chan_id, splice_id), "second call is a no-op");

		// Unnegotiated splice_failed with wrong id is ignored; matching id resets and drains.
		let mut fail_branch = jit.clone();
		assert!(fail_branch.splice_failed(chan_id, splice_id + 1).is_none());
		assert_eq!(fail_branch.splice_failed(chan_id, splice_id).unwrap(), vec![htlc_1]);
		assert!(fail_branch.is_pending_initial_payment());

		// Wrong channel/splice_id rejected on pure FSM channel_ready.
		assert!(jit.channel_ready(chan_id, None, |_| true).is_err());
		assert!(jit.channel_ready(chan_id, Some(splice_id + 1), |_| true).is_err());

		// splice_negotiated sets negotiated=true and blocks subsequent splice_abandoned and splice_failed.
		assert!(!jit.splice_negotiated(chan_id, splice_id + 1));
		assert!(jit.splice_negotiated(chan_id, splice_id));
		assert!(!jit.splice_negotiated(chan_id, splice_id), "second call is a no-op");
		assert!(!jit.splice_abandoned(chan_id, splice_id));
		assert!(jit.splice_failed(chan_id, splice_id).is_none());

		let mut negotiated_peer = PeerState::new();
		negotiated_peer.insert_outbound_channel(77, jit.clone());
		let decoded_neg = PeerState::read(&mut Cursor::new(negotiated_peer.encode())).unwrap();
		assert!(matches!(
			decoded_neg.outbound_channels_by_intercept_scid.get(&77).unwrap().state,
			OutboundJITChannelState::PendingSplice { negotiated: true, splice_id: s, .. }
			if s == splice_id
		));

		// Empty queue at splice lock transitions to PendingPayment rather than stranding.
		let mut drained = jit.clone();
		assert!(drained.retain_htlcs(|_| false));
		assert!(drained.channel_ready(chan_id, Some(splice_id), |_| true).unwrap().forward.is_none());
		assert!(matches!(drained.state, OutboundJITChannelState::PendingPayment { channel_id: c, .. } if c == chan_id));

		// Matching splice lock with complete payment transitions to PendingPaymentForward.
		let fwd = jit.channel_ready(chan_id, Some(splice_id), |_| true).unwrap().forward.unwrap();
		assert_eq!(fwd.0, chan_id);
		assert_eq!(fwd.1.htlcs, vec![htlc_1]);
	}

	#[test]
	fn test_withholds_funding_guard() {
		let chan_id = ChannelId([5; 32]);
		let mut peer_state = PeerState::new();
		let mut jit = OutboundJITChannel::new(Some(100_000_000), test_opening_fee_params(), 43, true);
		jit.state = OutboundJITChannelState::PendingChannelOpen {
			payment_queue: PaymentQueue::new(),
			opening_fee_msat: 1_000_000,
			amt_to_forward_msat: Some(99_000_000),
			opening_channel_id: None,
		};
		peer_state.insert_outbound_channel(12, jit);
		peer_state.intercept_scid_by_user_channel_id.insert(43, 12);

		// Found by user_channel_id even before channel_ready associates channel_id.
		assert!(peer_state.withholds_funding(&chan_id, 43));
		assert!(!peer_state.withholds_funding(&chan_id, 999));

		// Once associated with chan_id, a second lsp_trusts_client buy on chan_id must not hide it.
		let entry = peer_state.outbound_channels_by_intercept_scid.get_mut(&12).unwrap();
		entry.state = OutboundJITChannelState::PaymentForwarded { channel_id: chan_id };
		entry.set_funding_tx(Transaction {
			version: Version::TWO,
			lock_time: LockTime::ZERO,
			input: vec![],
			output: vec![],
		});
		let mut second_buy =
			OutboundJITChannel::new(Some(50_000_000), test_opening_fee_params(), 44, false);
		second_buy.state = OutboundJITChannelState::PendingSplice {
			payment_queue: PaymentQueue::new(),
			opening_fee_msat: 500_000,
			amt_to_forward_msat: Some(49_500_000),
			channel_id: chan_id,
			splice_id: 7,
			negotiated: false,
		};
		peer_state.insert_outbound_channel(13, second_buy);
		peer_state.intercept_scid_by_user_channel_id.insert(44, 13);

		assert!(peer_state.withholds_funding(&chan_id, 0));
		let entry = peer_state.outbound_channels_by_intercept_scid.get_mut(&12).unwrap();
		entry.set_funding_tx_broadcast_safe(true);
		assert!(!peer_state.withholds_funding(&chan_id, 0));
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_splice_handler_replay_sequences_and_guards() {
		use alloc::collections::VecDeque;
		use bitcoin::{Amount, FeeRate, TxOut};
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler, MessageSendEvent};
		use lightning::ln::onion_utils::LocalHTLCFailureReason;
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;
		use lightning::util::wallet_utils::WalletSourceSync;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let mut client_cfg = test_default_channel_config();
		client_cfg.channel_config.accept_underpaying_htlcs = true;
		let node_chanmgrs = create_node_chanmgrs(
			3,
			&node_cfgs,
			&[Some(service_cfg), Some(client_cfg), None],
		);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let send_to_intercept = |intercept_scid: u64, amount_msat: u64| {
			let (payment_hash, payment_secret, _) = nodes[1]
				.node
				.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
				.unwrap();
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: intercept_scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
			.with_route_hints(vec![route_hint])
			.unwrap()
			.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
			.unwrap();
			let route = get_route(
				&nodes[2],
				&RouteParameters::from_payment_params_and_value(payment_params, amount_msat),
			)
			.unwrap();
			nodes[2]
				.node
				.send_payment_with_route(
					route,
					payment_hash,
					RecipientOnionFields::secret_only(payment_secret, amount_msat),
					PaymentId(payment_hash.0),
				)
				.unwrap();
			let ev = {
				nodes[2].chain_monitor.added_monitors.lock().unwrap().clear();
				SendEvent::from_event(nodes[2].node.get_and_clear_pending_msg_events().remove(0))
			};
			nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, payment_hash, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let notifier = Arc::new(Notifier::new());
		let pending_messages = Arc::new(MessageQueue::new(Arc::clone(&notifier)));
		let pending_events =
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier));

		let mut params = test_opening_fee_params();
		params.min_fee_msat = 100_000;
		params.min_payment_size_msat = 1_000_000;

		let scid_1 = nodes[0].node.get_intercept_scid();
		let scid_2 = nodes[0].node.get_intercept_scid();
		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(
			scid_1,
			OutboundJITChannel::new(Some(10_000_000), params.clone(), 201, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(201, scid_1);
		peer_state.insert_outbound_channel(
			scid_2,
			OutboundJITChannel::new(Some(10_000_000), params, 202, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(202, scid_2);

		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_node_id, Mutex::new(peer_state));
		let handler = LSPS2ServiceHandler::new(
			per_peer_state,
			pending_messages,
			pending_events,
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [42; 32] },
		)
		.unwrap();
		let sync_handler = LSPS2ServiceHandlerSync::from_inner(&handler);

		// S1: splice_initiated(S1) -> splice_failed(S1) fails HTLC with 0x1007; rebind to S2 ->
		// stale splice_failed(S1) is ignored.
		let (id1, hash1, out1, in1) = send_to_intercept(scid_1, 10_000_000);
		sync_handler.htlc_intercepted(scid_1, id1, out1, hash1, in1).unwrap();
		sync_handler.splice_initiated(&client_node_id, 201, &chan_id, 111).unwrap();
		assert!(sync_handler.buys_awaiting_channel(&client_node_id).is_empty());
		sync_handler
			.splice_failed(
				&client_node_id,
				&chan_id,
				Some(111),
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_updates = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_updates.update_fail_htlcs[0]);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_updates.commitment_signed, false, false);
		expect_payment_failed_conditions(
			&nodes[2],
			hash1,
			false,
			PaymentFailedConditions::new()
				.blamed_scid(scid_1)
				.expected_htlc_error_data(LocalHTLCFailureReason::TemporaryChannelFailure, &[0, 0]),
		);

		// Rebind scid_1 to S2 = 222.
		let (id2, hash2, out2, in2) = send_to_intercept(scid_1, 10_000_000);
		sync_handler.htlc_intercepted(scid_1, id2, out2, hash2, in2).unwrap();
		sync_handler.splice_initiated(&client_node_id, 201, &chan_id, 222).unwrap();
		// Stale S1 failure and foreign events (S2) leave PendingSplice(222) untouched.
		sync_handler
			.splice_failed(
				&client_node_id,
				&chan_id,
				Some(111),
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
		sync_handler.splice_negotiated(&client_node_id, &chan_id, None).unwrap();
		sync_handler.splice_negotiated(&client_node_id, &chan_id, Some(999)).unwrap();
		sync_handler
			.splice_failed(
				&client_node_id,
				&chan_id,
				None,
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
		sync_handler.channel_ready(201, &chan_id, &client_node_id, None).unwrap();
		sync_handler.channel_ready(201, &chan_id, &client_node_id, Some(999)).unwrap();
		assert!(nodes[0].node.is_intercepted_htlc_pending(id2));

		// S3: splice_negotiated(222) blocks splice_failed(222), then channel_ready(Some(222))
		// forwards and replays idempotently.
		sync_handler.splice_negotiated(&client_node_id, &chan_id, Some(222)).unwrap();
		sync_handler.splice_negotiated(&client_node_id, &chan_id, Some(222)).unwrap();
		sync_handler
			.splice_failed(
				&client_node_id,
				&chan_id,
				Some(222),
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
		assert!(nodes[0].node.is_intercepted_htlc_pending(id2));
		sync_handler.channel_ready(999_999, &chan_id, &client_node_id, Some(222)).unwrap();
		assert!(!nodes[0].node.is_intercepted_htlc_pending(id2));
		sync_handler.channel_ready(999_999, &chan_id, &client_node_id, Some(222)).unwrap();

		// Settle payment 2 so channel is idle again for splice guard tests.
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let pay_ev = SendEvent::from_node(&nodes[0]);
		nodes[1].node.handle_update_add_htlc(service_node_id, &pay_ev.msgs[0]);
		do_commitment_signed_dance(&nodes[1], &nodes[0], &pay_ev.commitment_msg, false, true);
		nodes[1].node.process_pending_htlc_forwards();
		let preimage2 = match nodes[1].node.get_and_clear_pending_events().remove(0) {
			Event::PaymentClaimable { purpose, .. } => purpose.preimage().unwrap(),
			other => panic!("expected PaymentClaimable, got {:?}", other),
		};
		nodes[1].node.claim_funds(preimage2);
		check_added_monitors(&nodes[1], 1);
		let _ = nodes[1].node.get_and_clear_pending_events();
		let fulfill_1 = get_htlc_update_msgs(&nodes[1], &service_node_id);
		nodes[0].node.handle_update_fulfill_htlc(client_node_id, fulfill_1.update_fulfill_htlcs[0].clone());
		check_added_monitors(&nodes[0], 1);
		let fulfill_0 = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		do_commitment_signed_dance(&nodes[0], &nodes[1], &fulfill_1.commitment_signed, false, false);
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[2].node.handle_update_fulfill_htlc(service_node_id, fulfill_0.update_fulfill_htlcs[0].clone());
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fulfill_0.commitment_signed, false, false);
		expect_payment_sent(&nodes[2], preimage2, None, true, true);

		// Guard test: client-only round under negotiation IS allowed; local contribution IS refused.
		let (id3, hash3, out3, in3) = send_to_intercept(scid_2, 10_000_000);
		sync_handler.htlc_intercepted(scid_2, id3, out3, hash3, in3).unwrap();

		// Client initiates a splice-out (counterparty-only round on service's side).
		let splice_out = vec![TxOut {
			value: Amount::from_sat(50_000),
			script_pubkey: nodes[1].wallet_source.get_change_script().unwrap(),
		}];
		let client_contrib = nodes[1]
			.node
			.splice_channel(&chan_id, &service_node_id)
			.unwrap()
			.splice_out(splice_out, FeeRate::from_sat_per_kwu(253), FeeRate::MAX)
			.unwrap();
		nodes[1]
			.node
			.funding_contributed(&chan_id, &service_node_id, client_contrib, None)
			.unwrap();
		let stfu_1 = match nodes[1].node.get_and_clear_pending_msg_events().remove(0) {
			MessageSendEvent::SendStfu { msg, .. } => msg,
			other => panic!("expected SendStfu, got {:?}", other),
		};
		nodes[0].node.handle_stfu(client_node_id, &stfu_1);
		let stfu_0 = match nodes[0].node.get_and_clear_pending_msg_events().remove(0) {
			MessageSendEvent::SendStfu { msg, .. } => msg,
			other => panic!("expected SendStfu, got {:?}", other),
		};
		nodes[1].node.handle_stfu(service_node_id, &stfu_0);
		let splice_init = match nodes[1].node.get_and_clear_pending_msg_events().remove(0) {
			MessageSendEvent::SendSpliceInit { msg, .. } => msg,
			other => panic!("expected SendSpliceInit, got {:?}", other),
		};
		nodes[0].node.handle_splice_init(client_node_id, &splice_init);
		let _splice_ack = nodes[0].node.get_and_clear_pending_msg_events();

		// Counterparty-only round under negotiation MUST be allowed.
		sync_handler.splice_initiated(&client_node_id, 202, &chan_id, 333).unwrap();
		// Clean up buy 202 back to PendingChannelOpen by failing 333 so we can test refusal.
		sync_handler
			.splice_failed(
				&client_node_id,
				&chan_id,
				Some(333),
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_u = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_u.update_fail_htlcs[0]);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_u.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();

		// Abort client round and let service start a local splice (carrying our contribution) ->
		// splice_initiated MUST refuse it.
		nodes[0].node.handle_tx_abort(
			client_node_id,
			&lightning::ln::msgs::TxAbort { channel_id: chan_id, data: b"abort".to_vec() },
		);
		let tx_abort_reply = match nodes[0].node.get_and_clear_pending_msg_events().remove(0) {
			MessageSendEvent::SendTxAbort { msg, .. } => msg,
			other => panic!("expected SendTxAbort, got {:?}", other),
		};
		nodes[1].node.handle_tx_abort(service_node_id, &tx_abort_reply);
		let _ = nodes[1].node.get_and_clear_pending_events();

		let (id4, hash4, out4, in4) = send_to_intercept(scid_2, 10_000_000);
		sync_handler.htlc_intercepted(scid_2, id4, out4, hash4, in4).unwrap();

		let service_splice_out = vec![TxOut {
			value: Amount::from_sat(50_000),
			script_pubkey: nodes[0].wallet_source.get_change_script().unwrap(),
		}];
		let service_contrib = nodes[0]
			.node
			.splice_channel(&chan_id, &client_node_id)
			.unwrap()
			.splice_out(service_splice_out, FeeRate::from_sat_per_kwu(253), FeeRate::MAX)
			.unwrap();
		nodes[0]
			.node
			.funding_contributed(&chan_id, &client_node_id, service_contrib, None)
			.unwrap();
		assert!(matches!(
			sync_handler.splice_initiated(&client_node_id, 202, &chan_id, 444),
			Err(LSPS2ServiceError::InvalidState(_))
		));
		assert_eq!(sync_handler.buys_awaiting_channel(&client_node_id).len(), 1);
		let _ = nodes[0].node.get_and_clear_pending_msg_events();
		let _ = nodes[1].node.get_and_clear_pending_msg_events();
	}

	#[test]
	fn test_channel_blocks_splice_initiation() {
		use bitcoin::hashes::Hash;
		use bitcoin::Txid;
		use lightning::ln::channel_state::SpliceCandidateDetails;

		assert!(!channel_blocks_splice_initiation(None));

		let counterparty_negotiating = SpliceDetails {
			candidates: vec![SpliceCandidateDetails {
				contribution: None,
				status: SpliceCandidateStatus::ConstructingTransaction {
					is_initiator: false,
					funding_feerate_sat_per_1000_weight: 253,
					new_channel_value_satoshis: 1_000_000,
				},
			}],
			confirmed_candidate: None,
			received_splice_locked_txid: None,
		};
		assert!(!channel_blocks_splice_initiation(Some(&counterparty_negotiating)));

		let negotiated = SpliceDetails {
			candidates: vec![SpliceCandidateDetails {
				contribution: None,
				status: SpliceCandidateStatus::Negotiated {
					txid: Txid::all_zeros(),
					new_channel_value_satoshis: 1_000_000,
				},
			}],
			confirmed_candidate: None,
			received_splice_locked_txid: None,
		};
		assert!(channel_blocks_splice_initiation(Some(&negotiated)));
	}

	#[test]
	fn test_partial_mpp_guard_redrive_and_payment_forwarded_dedup() {
		let chan_id = ChannelId([8; 32]);
		let mut params = test_opening_fee_params();
		params.min_fee_msat = 10_000_000;
		params.proportional = 0;

		let htlc_1 = InterceptedHTLC {
			intercept_id: payer_htlc(1).intercept_id().unwrap(),
			expected_outbound_amount_msat: 200_000_000,
			payment_hash: PaymentHash([10; 32]),
		};
		let htlc_2 = InterceptedHTLC {
			intercept_id: payer_htlc(2).intercept_id().unwrap(),
			expected_outbound_amount_msat: 300_000_000,
			payment_hash: PaymentHash([10; 32]),
		};
		let retry_htlc = InterceptedHTLC {
			intercept_id: payer_htlc(3).intercept_id().unwrap(),
			expected_outbound_amount_msat: 500_000_000,
			payment_hash: PaymentHash([11; 32]),
		};
		let queued_htlc = InterceptedHTLC {
			intercept_id: payer_htlc(4).intercept_id().unwrap(),
			expected_outbound_amount_msat: 1_000_000,
			payment_hash: PaymentHash([12; 32]),
		};

		// H5: partial MPP expired before channel_ready fails surviving part and never forwards it.
		let mut h5_only = OutboundJITChannel::new(Some(500_000_000), params.clone(), 42, true);
		h5_only.htlc_intercepted(htlc_1, |_| true).unwrap();
		h5_only.htlc_intercepted(htlc_2, |_| true).unwrap();
		let transition = h5_only
			.channel_ready(chan_id, None, |id| id != htlc_1.intercept_id)
			.unwrap();
		assert!(transition.forward.is_none());
		assert_eq!(transition.orphaned_htlcs, vec![htlc_2.intercept_id]);
		assert!(matches!(h5_only.state, OutboundJITChannelState::PendingPayment { .. }));

		// H5 with a complete queued retry: fails orphaned part and selects the complete retry.
		let mut h5_with_retry = OutboundJITChannel::new(Some(500_000_000), params.clone(), 43, true);
		h5_with_retry.htlc_intercepted(htlc_1, |_| true).unwrap();
		h5_with_retry.htlc_intercepted(htlc_2, |_| true).unwrap();
		h5_with_retry.htlc_intercepted(retry_htlc, |_| true).unwrap();
		let transition = h5_with_retry
			.channel_ready(chan_id, None, |id| id != htlc_1.intercept_id)
			.unwrap();
		assert_eq!(transition.orphaned_htlcs, vec![htlc_2.intercept_id]);
		assert_eq!(transition.forward.unwrap().1.htlcs, vec![retry_htlc]);

		// Complete 2-part MPP: regenerated HTLCIntercepted re-drives with exact skimmed amounts,
		// and PaymentForwarded deduplicates replayed part 1 without double-counting the fee.
		let mut jit = OutboundJITChannel::new(Some(500_000_000), params, 44, true);
		jit.htlc_intercepted(htlc_1, |_| true).unwrap();
		jit.htlc_intercepted(htlc_2, |_| true).unwrap();
		jit.htlc_intercepted(queued_htlc, |_| true).unwrap();
		let fwd = jit.channel_ready(chan_id, None, |_| true).unwrap().forward.unwrap();
		let expected_amounts = calculate_amount_to_forward_per_htlc(&fwd.1.htlcs, 10_000_000);
		let skim_1 = htlc_1.expected_outbound_amount_msat - expected_amounts[0].1;
		let skim_2 = htlc_2.expected_outbound_amount_msat - expected_amounts[1].1;

		// TLV round-trip preserves fee_payment_forwards and settled_fee_payment_htlcs.
		// Verify exact asymmetric per-part amounts in both (H1, H2) and (H2, H1) regen orders.
		assert_ne!(skim_1, skim_2);
		let encoded = jit.state.encode();
		let mut decoded = OutboundJITChannel {
			state: OutboundJITChannelState::read(&mut Cursor::new(&encoded)).unwrap(),
			..jit.clone()
		};
		assert!(decoded.can_queue_htlc(htlc_1.intercept_id));
		assert_eq!(
			decoded.htlc_intercepted(htlc_1, |_| true).unwrap(),
			(false, Some(HTLCInterceptedAction::ForwardFeeHTLC(chan_id, expected_amounts[0].1)))
		);
		assert_eq!(
			decoded.htlc_intercepted(htlc_2, |_| true).unwrap(),
			(false, Some(HTLCInterceptedAction::ForwardFeeHTLC(chan_id, expected_amounts[1].1)))
		);
		let mut decoded_rev = OutboundJITChannel {
			state: OutboundJITChannelState::read(&mut Cursor::new(&encoded)).unwrap(),
			..jit.clone()
		};
		assert_eq!(
			decoded_rev.htlc_intercepted(htlc_2, |_| true).unwrap(),
			(false, Some(HTLCInterceptedAction::ForwardFeeHTLC(chan_id, expected_amounts[1].1)))
		);
		assert_eq!(
			decoded_rev.htlc_intercepted(htlc_1, |_| true).unwrap(),
			(false, Some(HTLCInterceptedAction::ForwardFeeHTLC(chan_id, expected_amounts[0].1)))
		);

		decoded.set_funding_tx(Transaction {
			version: Version(2),
			lock_time: LockTime::ZERO,
			input: vec![],
			output: vec![],
		});
		decoded.set_funding_tx_broadcast_safe(true);

		// First delivery of part 1 records it; replay is a NoOp and does not double-count.
		assert_eq!(
			decoded.payment_forwarded(&[payer_htlc(1)], skim_1).unwrap(),
			PaymentForwardedOutcome::Partial
		);
		// TLV round-trip after part 1 preserves settled_fee_payment_htlcs (odd TLV 1_000_001).
		let decoded_after_part_1 =
			OutboundJITChannelState::read(&mut Cursor::new(&decoded.state.encode())).unwrap();
		decoded.state = decoded_after_part_1;
		assert_eq!(
			decoded.payment_forwarded(&[payer_htlc(1)], skim_1).unwrap(),
			PaymentForwardedOutcome::NoOp
		);
		assert!(
			!decoded.should_broadcast_funding_transaction(),
			"Replayed part 1 must not double-count opening fee"
		);
		// Already-settled fee HTLC must not be re-forwarded if HTLCIntercepted is replayed.
		assert_eq!(decoded.htlc_intercepted(htlc_1, |_| true).unwrap(), (false, None));

		// Part 2 completes the fee and releases the queued HTLC.
		match decoded.payment_forwarded(&[payer_htlc(2)], skim_2).unwrap() {
			PaymentForwardedOutcome::Completed(ForwardHTLCsAction(cid, htlcs)) => {
				assert_eq!(cid, chan_id);
				assert_eq!(htlcs, vec![queued_htlc]);
			},
			other => panic!("expected Completed, got {:?}", other),
		}
		assert!(decoded.should_broadcast_funding_transaction());
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_q4_persist_first_crash_recovery_partial_mpp_and_dedup() {
		use alloc::collections::VecDeque;
		use core::sync::atomic::AtomicBool;
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::onion_utils::LocalHTLCFailureReason;
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		struct SwitchableKVStore {
			inner: TestStore,
			fail_writes: Arc<AtomicBool>,
		}
		impl lightning::util::persist::KVStoreSync for SwitchableKVStore {
			fn read(
				&self, primary_namespace: &str, secondary_namespace: &str, key: &str,
			) -> Result<Vec<u8>, lightning::io::Error> {
				lightning::util::persist::KVStoreSync::read(
					&self.inner,
					primary_namespace,
					secondary_namespace,
					key,
				)
			}
			fn write(
				&self, primary_namespace: &str, secondary_namespace: &str, key: &str, buf: Vec<u8>,
			) -> Result<(), lightning::io::Error> {
				if self.fail_writes.load(Ordering::SeqCst) {
					return Err(lightning::io::Error::new(
						lightning::io::ErrorKind::Other,
						"injected write failure",
					));
				}
				lightning::util::persist::KVStoreSync::write(
					&self.inner,
					primary_namespace,
					secondary_namespace,
					key,
					buf,
				)
			}
			fn remove(
				&self, primary_namespace: &str, secondary_namespace: &str, key: &str, lazy: bool,
			) -> Result<(), lightning::io::Error> {
				lightning::util::persist::KVStoreSync::remove(
					&self.inner,
					primary_namespace,
					secondary_namespace,
					key,
					lazy,
				)
			}
			fn list(
				&self, primary_namespace: &str, secondary_namespace: &str,
			) -> Result<Vec<String>, lightning::io::Error> {
				lightning::util::persist::KVStoreSync::list(
					&self.inner,
					primary_namespace,
					secondary_namespace,
				)
			}
		}

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let mut client_cfg = test_default_channel_config();
		client_cfg.channel_config.accept_underpaying_htlcs = true;
		let node_chanmgrs = create_node_chanmgrs(
			3,
			&node_cfgs,
			&[Some(service_cfg), Some(client_cfg), None],
		);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let send_part = |intercept_scid: u64,
		                 payment_hash: PaymentHash,
		                 payment_secret: lightning_types::payment::PaymentSecret,
		                 part_msat: u64,
		                 total_msat: u64,
		                 pid_byte: u8| {
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: intercept_scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let params = RouteParameters::from_payment_params_and_value(
				PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
					.with_route_hints(vec![route_hint])
					.unwrap()
					.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
					.unwrap(),
				part_msat,
			);
			let route = get_route(&nodes[2], &params).unwrap();
			let onion = RecipientOnionFields::secret_only(payment_secret, total_msat);
			nodes[2]
				.node
				.send_payment_with_route(route, payment_hash, onion, PaymentId([pid_byte; 32]))
				.unwrap();
			check_added_monitors(&nodes[2], 1);
			let send_ev = SendEvent::from_node(&nodes[2]);
			nodes[0].node.handle_update_add_htlc(payer_node_id, &send_ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &send_ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					payment_hash: ph,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, ph, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let fail_writes = Arc::new(AtomicBool::new(false));
		let raw_store = Arc::new(SwitchableKVStore {
			inner: TestStore::new(false),
			fail_writes: Arc::clone(&fail_writes),
		});
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::clone(&raw_store)));

		let load_handler = || {
			let bytes = lightning::util::persist::KVStoreSync::read(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
			)
			.unwrap();
			let mut per_peer_state = new_hash_map();
			per_peer_state.insert(
				client_node_id,
				Mutex::new(PeerState::read(&mut Cursor::new(bytes)).unwrap()),
			);
			let notifier = Arc::new(Notifier::new());
			let msg_queue = Arc::new(MessageQueue::new(Arc::clone(&notifier)));
			let event_queue = Arc::new(EventQueue::new(
				VecDeque::new(),
				Arc::clone(&kv_store),
				Arc::clone(&notifier),
			));
			LSPS2ServiceHandler::new(
				per_peer_state,
				msg_queue,
				event_queue,
				nodes[0].node,
				Arc::clone(&kv_store),
				nodes[0].tx_broadcaster,
				LSPS2ServiceConfig { promise_secret: [7; 32] },
			)
			.unwrap()
		};

		let mut params = test_opening_fee_params();
		params.min_fee_msat = 100_000;
		params.proportional = 0;

		let scid_1 = nodes[0].node.get_intercept_scid();
		{
			let mut peer_state = PeerState::new();
			let jit = OutboundJITChannel::new(Some(10_000_000), params.clone(), 501, false);
			peer_state.insert_outbound_channel(scid_1, jit);
			peer_state.intercept_scid_by_user_channel_id.insert(501, scid_1);
			lightning::util::persist::KVStoreSync::write(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
				peer_state.encode(),
			)
			.unwrap();
		}
		let handler_inner = load_handler();
		let handler = LSPS2ServiceHandlerSync::from_inner(&handler_inner);

		// 1) Persist failure on channel_ready leaves ChannelManager untouched.
		let (hash_a, secret_a, _) = nodes[1]
			.node
			.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
			.unwrap();
		let (p1, ph_a, out_1, in_1) = send_part(scid_1, hash_a, secret_a, 4_000_000, 10_000_000, 1);
		let (p2, _, out_2, in_2) = send_part(scid_1, hash_a, secret_a, 6_000_000, 10_000_000, 2);
		handler.htlc_intercepted(scid_1, p1, out_1, ph_a, in_1).unwrap();
		handler.htlc_intercepted(scid_1, p2, out_2, ph_a, in_2).unwrap();

		fail_writes.store(true, Ordering::SeqCst);
		assert!(matches!(
			handler.channel_ready(501, &chan_id, &client_node_id, None),
			Err(LSPS2ServiceError::PersistenceFailed(_))
		));
		assert!(nodes[0].node.is_intercepted_htlc_pending(p1));
		assert!(nodes[0].node.is_intercepted_htlc_pending(p2));
		fail_writes.store(false, Ordering::SeqCst);

		// 2) H5: part 1 fails/expires at ChannelManager before channel_ready -> surviving part 2
		// is failed back with TemporaryChannelFailure (0x1007) and never partially forwarded.
		nodes[0].node.fail_intercepted_htlc(p1).unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		handler.channel_ready(501, &chan_id, &client_node_id, None).unwrap();
		assert!(!nodes[0].node.is_intercepted_htlc_pending(p2));
		assert!(nodes[0].node.get_and_clear_pending_msg_events().is_empty());

		// Drain both failure updates back to payer and confirm p2 failed with TemporaryChannelFailure.
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fails = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		assert_eq!(fails.update_fail_htlcs.len(), 2);
		for f in &fails.update_fail_htlcs {
			nodes[2].node.handle_update_fail_htlc(service_node_id, f);
		}
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fails.commitment_signed, false, false);
		let payer_events = nodes[2].node.get_and_clear_pending_events();
		let mut saw_temp_chan_fail = false;
		for ev in payer_events {
			if let Event::PaymentPathFailed {
				failure:
					lightning::events::PathFailure::OnPath {
						network_update: Some(lightning::routing::gossip::NetworkUpdate::ChannelFailure { .. }),
					},
				..
			} = ev
			{
				saw_temp_chan_fail = true;
			}
			let _ = LocalHTLCFailureReason::TemporaryChannelFailure;
		}
		assert!(saw_temp_chan_fail, "surviving MPP part must fail with TemporaryChannelFailure");

		// 3) Crash after persist before forward: persist PendingPaymentForward directly to KVStore
		// while ChannelManager still holds both parts of a 2-part MPP, reload handler, and feed
		// regenerated HTLCIntercepted events.
		let (hash_b, secret_b, _) = nodes[1]
			.node
			.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
			.unwrap();
		let (m1, ph_b, mout_1, min_1) =
			send_part(scid_1, hash_b, secret_b, 4_000_000, 10_000_000, 3);
		let (m2, _, mout_2, min_2) = send_part(scid_1, hash_b, secret_b, 6_000_000, 10_000_000, 4);
		let (hash_q, secret_q, _) = nodes[1]
			.node
			.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
			.unwrap();
		let (q1, ph_q, qout_1, qin_1) =
			send_part(scid_1, hash_q, secret_q, 1_000_000, 1_000_000, 5);

		// Simulate state persisted by htlc_intercepted(PendingPayment -> PendingPaymentForward)
		// right before calling forward_intercepted_htlc, followed by a crash.
		let m_htlcs = vec![
			InterceptedHTLC {
				intercept_id: m1,
				expected_outbound_amount_msat: mout_1,
				payment_hash: ph_b,
			},
			InterceptedHTLC {
				intercept_id: m2,
				expected_outbound_amount_msat: mout_2,
				payment_hash: ph_b,
			},
		];
		let expected_forwards = calculate_amount_to_forward_per_htlc(&m_htlcs, 100_000);
		let skim_1 = mout_1 - expected_forwards[0].1;
		let skim_2 = mout_2 - expected_forwards[1].1;
		let mut crashed_peer = PeerState::new();
		let mut crashed_jit = OutboundJITChannel::new(Some(10_000_000), params, 501, false);
		let mut pq = PaymentQueue::new();
		pq.add_htlc(InterceptedHTLC {
			intercept_id: q1,
			expected_outbound_amount_msat: qout_1,
			payment_hash: ph_q,
		});
		crashed_jit.state = OutboundJITChannelState::PendingPaymentForward {
			payment_queue: pq,
			opening_fee_msat: 100_000,
			channel_id: chan_id,
			fee_payment_htlcs: vec![m1, m2],
			settled_fee_payment_htlcs: Vec::new(),
			fee_payment_forwards: expected_forwards
				.iter()
				.map(|(intercept_id, amount_to_forward_msat)| FeePaymentForward {
					intercept_id: *intercept_id,
					amount_to_forward_msat: *amount_to_forward_msat,
				})
				.collect(),
		};
		crashed_peer.insert_outbound_channel(scid_1, crashed_jit);
		crashed_peer.intercept_scid_by_user_channel_id.insert(501, scid_1);
		lightning::util::persist::KVStoreSync::write(
			&raw_store.inner,
			LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
			LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
			&client_node_id.to_string(),
			crashed_peer.encode(),
		)
		.unwrap();

		// Reload handler from KVStore and re-drive regenerated HTLCIntercepted events in reverse
		// order (m2 then m1) to confirm asymmetric per-part skim amounts are preserved.
		let restarted_inner = load_handler();
		let restarted = LSPS2ServiceHandlerSync::from_inner(&restarted_inner);
		restarted.htlc_intercepted(scid_1, m2, mout_2, ph_b, min_2).unwrap();
		restarted.htlc_intercepted(scid_1, m1, mout_1, ph_b, min_1).unwrap();
		assert!(!nodes[0].node.is_intercepted_htlc_pending(m1));
		assert!(!nodes[0].node.is_intercepted_htlc_pending(m2));
		assert!(nodes[0].node.is_intercepted_htlc_pending(q1));

		// Forward both parts to client and verify exact per-HTLC skimmed amounts.
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fwd_ev = SendEvent::from_node(&nodes[0]);
		assert_eq!(fwd_ev.msgs.len(), 2);
		assert_eq!(fwd_ev.msgs[0].amount_msat, expected_forwards[1].1);
		assert_eq!(fwd_ev.msgs[1].amount_msat, expected_forwards[0].1);
		for msg in &fwd_ev.msgs {
			nodes[1].node.handle_update_add_htlc(service_node_id, msg);
		}
		do_commitment_signed_dance(&nodes[1], &nodes[0], &fwd_ev.commitment_msg, false, true);
		nodes[1].node.process_pending_htlc_forwards();
		let preimage_b = match nodes[1].node.get_and_clear_pending_events().remove(0) {
			Event::PaymentClaimable { amount_msat, purpose, .. } => {
				assert_eq!(amount_msat, 9_900_000);
				purpose.preimage().unwrap()
			},
			other => panic!("expected PaymentClaimable, got {:?}", other),
		};
		nodes[1].node.claim_funds(preimage_b);
		check_added_monitors(&nodes[1], 2);
		let _ = nodes[1].node.get_and_clear_pending_events();
		let mut pf_parts: Vec<(Vec<InboundHTLCLocator>, u64)> = Vec::new();
		let mut next_fulfill = get_htlc_update_msgs(&nodes[1], &service_node_id);
		for i in 0..2 {
			assert_eq!(next_fulfill.update_fulfill_htlcs.len(), 1);
			nodes[0].node.handle_update_fulfill_htlc(
				client_node_id,
				next_fulfill.update_fulfill_htlcs[0].clone(),
			);
			check_added_monitors(&nodes[0], 1);
			let fulfill_0 = get_htlc_update_msgs(&nodes[0], &payer_node_id);
			nodes[0]
				.node
				.handle_commitment_signed_batch_test(client_node_id, &next_fulfill.commitment_signed);
			check_added_monitors(&nodes[0], 1);
			let (_, bs_raa, mut holding_cell) =
				do_main_commitment_signed_dance(&nodes[0], &nodes[1], false);
			nodes[0].node.handle_revoke_and_ack(client_node_id, &bs_raa);
			check_added_monitors(&nodes[0], 1);
			for ev in nodes[0].node.get_and_clear_pending_events() {
				if let Event::PaymentForwarded { prev_htlcs, skimmed_fee_msat, .. } = ev {
					pf_parts.push((prev_htlcs, skimmed_fee_msat.unwrap()));
				}
			}
			for f in fulfill_0.update_fulfill_htlcs {
				nodes[2].node.handle_update_fulfill_htlc(service_node_id, f);
			}
			do_commitment_signed_dance(
				&nodes[2],
				&nodes[0],
				&fulfill_0.commitment_signed,
				false,
				false,
			);
			let _ = nodes[2].node.get_and_clear_pending_events();
			check_added_monitors(&nodes[2], 1);
			if i == 0 {
				assert_eq!(holding_cell.len(), 1);
				next_fulfill = match holding_cell.remove(0) {
					lightning::ln::msgs::MessageSendEvent::UpdateHTLCs { updates, .. } => updates,
					other => panic!("expected UpdateHTLCs, got {:?}", other),
				};
			} else {
				assert!(holding_cell.is_empty());
			}
		}
		assert_eq!(pf_parts.len(), 2);
		assert_eq!(pf_parts[0].1 + pf_parts[1].1, skim_1 + skim_2);

		// 4) Replay part 1 PaymentForwarded twice: queued q1 must NOT be released until part 2.
		restarted.payment_forwarded(chan_id, &pf_parts[0].0, pf_parts[0].1).unwrap();
		restarted.payment_forwarded(chan_id, &pf_parts[0].0, pf_parts[0].1).unwrap();
		assert!(
			nodes[0].node.is_intercepted_htlc_pending(q1),
			"Replayed part 1 PaymentForwarded must not release queued HTLCs"
		);

		restarted.payment_forwarded(chan_id, &pf_parts[1].0, pf_parts[1].1).unwrap();
		assert!(
			!nodes[0].node.is_intercepted_htlc_pending(q1),
			"Part 2 PaymentForwarded must complete fee collection and forward queued HTLC"
		);

		// Clean up remaining pending messages/events before drop.
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let q_ev = SendEvent::from_node(&nodes[0]);
		nodes[1].node.handle_update_add_htlc(service_node_id, &q_ev.msgs[0]);
		do_commitment_signed_dance(&nodes[1], &nodes[0], &q_ev.commitment_msg, false, true);
		nodes[1].node.process_pending_htlc_forwards();
		let _ = nodes[1].node.get_and_clear_pending_events();
		let _ = qin_1;
		let _ = handler;
	}

	#[test]
	fn test_channel_closed_all_states_and_reconcile_fsm() {
		let chan_c = ChannelId([10; 32]);
		let chan_other = ChannelId([11; 32]);
		let params = test_opening_fee_params();

		let mk_htlc = |id: u8| InterceptedHTLC {
			intercept_id: InterceptId([id; 32]),
			expected_outbound_amount_msat: 500_000_000,
			payment_hash: PaymentHash([id; 32]),
		};

		// TLV round-trip for PendingChannelOpen.opening_channel_id (1_000_001) and
		// OutboundJITChannel.closed_opening_channel_ids (1_000_001).
		let mut open_buy = OutboundJITChannel::new(Some(500_000_000), params.clone(), 1, false);
		open_buy.htlc_intercepted(mk_htlc(1), |_| true).unwrap();
		assert!(open_buy.channel_open_initiated(chan_c).unwrap());
		assert!(!open_buy.channel_open_initiated(chan_c).unwrap(), "idempotent repeat");
		// Cannot start a splice while an initial channel open is already initiated.
		assert!(open_buy.splice_initiated(chan_other, 99).is_err());
		open_buy.record_closed_opening_channel_id(ChannelId([99; 32]));
		let decoded_open = OutboundJITChannel::read(&mut Cursor::new(open_buy.encode())).unwrap();
		assert_eq!(decoded_open.state.associated_channel_id(), Some(chan_c));
		assert_eq!(decoded_open.closed_opening_channel_ids, vec![ChannelId([99; 32])]);

		// PeerState::handle_channel_closed cleans ALL 5 channel-bearing states referencing chan_c
		// in one pass while leaving buys on chan_other untouched.
		let mut peer = PeerState::new();

		// Buy 1: PendingChannelOpen { opening_channel_id: Some(chan_c) } -> reset + drain htlc(1).
		peer.insert_outbound_channel(101, open_buy);
		peer.intercept_scid_by_user_channel_id.insert(1, 101);

		// Buy 2: PendingSplice { channel_id: chan_c } -> reset + drain htlc(2).
		let mut splice_buy = OutboundJITChannel::new(Some(500_000_000), params.clone(), 2, false);
		splice_buy.htlc_intercepted(mk_htlc(2), |_| true).unwrap();
		splice_buy.splice_initiated(chan_c, 222).unwrap();
		peer.insert_outbound_channel(102, splice_buy);
		peer.intercept_scid_by_user_channel_id.insert(2, 102);

		// Buy 3: PendingPaymentForward { channel_id: chan_c } -> remove + drain queue & unsettled fee HTLC.
		let mut fwd_buy = OutboundJITChannel::new(Some(500_000_000), params.clone(), 3, false);
		let mut pq_fwd = PaymentQueue::new();
		pq_fwd.add_htlc(mk_htlc(30));
		fwd_buy.state = OutboundJITChannelState::PendingPaymentForward {
			payment_queue: pq_fwd,
			opening_fee_msat: 10_000_000,
			channel_id: chan_c,
			fee_payment_htlcs: vec![InterceptId([31; 32]), InterceptId([32; 32])],
			settled_fee_payment_htlcs: vec![InterceptId([31; 32])],
			fee_payment_forwards: Vec::new(),
		};
		peer.insert_outbound_channel(103, fwd_buy);
		peer.intercept_scid_by_user_channel_id.insert(3, 103);

		// Buy 4: PendingPayment { channel_id: chan_c } -> remove + drain htlc(4).
		let mut pend_buy = OutboundJITChannel::new(Some(500_000_000), params.clone(), 4, false);
		let mut pq_pend = PaymentQueue::new();
		pq_pend.add_htlc(mk_htlc(4));
		pend_buy.state = OutboundJITChannelState::PendingPayment {
			payment_queue: pq_pend,
			opening_fee_msat: 10_000_000,
			channel_id: chan_c,
		};
		peer.insert_outbound_channel(104, pend_buy);
		peer.intercept_scid_by_user_channel_id.insert(4, 104);

		// Buy 5: PaymentForwarded { channel_id: chan_c } -> remove.
		let mut done_buy = OutboundJITChannel::new(Some(500_000_000), params.clone(), 5, false);
		done_buy.state = OutboundJITChannelState::PaymentForwarded { channel_id: chan_c };
		peer.insert_outbound_channel(105, done_buy);
		peer.intercept_scid_by_user_channel_id.insert(5, 105);

		// Buy 6: PendingChannelOpen on chan_other -> MUST stay untouched.
		let mut other_buy = OutboundJITChannel::new(Some(500_000_000), params.clone(), 6, false);
		other_buy.htlc_intercepted(mk_htlc(6), |_| true).unwrap();
		other_buy.channel_open_initiated(chan_other).unwrap();
		peer.insert_outbound_channel(106, other_buy);
		peer.intercept_scid_by_user_channel_id.insert(6, 106);

		let outcome = peer.handle_channel_closed(chan_c).unwrap();
		assert!(outcome.htlcs_to_fail.contains(&InterceptId([1; 32])));
		assert!(outcome.htlcs_to_fail.contains(&InterceptId([2; 32])));
		assert!(outcome.htlcs_to_fail.contains(&InterceptId([30; 32])));
		assert!(outcome.htlcs_to_fail.contains(&InterceptId([32; 32])));
		assert!(
			!outcome.htlcs_to_fail.contains(&InterceptId([31; 32])),
			"settled fee HTLC should not be failed"
		);
		assert!(outcome.htlcs_to_fail.contains(&InterceptId([4; 32])));
		assert_eq!(outcome.htlcs_to_fail.len(), 5);
		for scid in [103, 104, 105] {
			assert!(outcome.removed_scids.contains(&scid));
			assert!(!peer.outbound_channels_by_intercept_scid.contains_key(&scid));
		}
		assert!(peer.outbound_channels_by_intercept_scid.get(&101).unwrap().is_pending_initial_payment());
		assert!(peer
			.outbound_channels_by_intercept_scid
			.get(&101)
			.unwrap()
			.closed_opening_channel_ids
			.contains(&chan_c));
		assert!(peer.outbound_channels_by_intercept_scid.get(&102).unwrap().is_pending_initial_payment());
		assert_eq!(
			peer.outbound_channels_by_intercept_scid.get(&106).unwrap().state.associated_channel_id(),
			Some(chan_other)
		);
		assert!(!peer.references_channel(chan_c));
		// Replaying channel_closed(chan_c) is a strict no-op.
		assert_eq!(peer.handle_channel_closed(chan_c), None);

		// Pure FSM reconcile_pending_splice covers all 3 startup outcomes.
		let mut rec_base = OutboundJITChannel::new(Some(500_000_000), params, 7, false);
		rec_base.htlc_intercepted(mk_htlc(7), |_| true).unwrap();
		rec_base.splice_initiated(chan_c, 777).unwrap();

		let mut missing = rec_base.clone();
		assert_eq!(
			missing.state.reconcile_pending_splice(|_| false, |_, _| false),
			ReconcilePendingSpliceAction::ResolvedClosed(vec![InterceptId([7; 32])])
		);
		assert!(missing.is_pending_initial_payment());

		let mut kept = rec_base.clone();
		assert_eq!(
			kept.state.reconcile_pending_splice(|_| true, |_, _| true),
			ReconcilePendingSpliceAction::Keep
		);
		assert!(matches!(kept.state, OutboundJITChannelState::PendingSplice { splice_id: 777, .. }));

		let mut reverted = rec_base;
		assert_eq!(
			reverted.state.reconcile_pending_splice(|_| true, |_, _| false),
			ReconcilePendingSpliceAction::RevertedToPendingChannelOpen
		);
		assert!(reverted.awaiting_channel(700, |_| true).is_some());
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_q5_channel_closed_replay_safety_crash_reset_and_reconcile_r() {
		use alloc::collections::VecDeque;
		use bitcoin::{Amount, FeeRate, TxOut};
		use core::sync::atomic::AtomicBool;
		use lightning::events::{Event, EventsProvider};
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler, MessageSendEvent};
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::{KVStoreSync, KVStoreSyncWrapper};
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;
		use lightning::util::wallet_utils::WalletSourceSync;

		struct SwitchableKVStore {
			inner: TestStore,
			fail_writes: Arc<AtomicBool>,
		}
		impl KVStoreSync for SwitchableKVStore {
			fn read(
				&self, primary_namespace: &str, secondary_namespace: &str, key: &str,
			) -> Result<Vec<u8>, lightning::io::Error> {
				KVStoreSync::read(&self.inner, primary_namespace, secondary_namespace, key)
			}
			fn write(
				&self, primary_namespace: &str, secondary_namespace: &str, key: &str, buf: Vec<u8>,
			) -> Result<(), lightning::io::Error> {
				if self.fail_writes.load(Ordering::SeqCst) {
					return Err(lightning::io::Error::new(
						lightning::io::ErrorKind::Other,
						"injected write failure",
					));
				}
				KVStoreSync::write(&self.inner, primary_namespace, secondary_namespace, key, buf)
			}
			fn remove(
				&self, primary_namespace: &str, secondary_namespace: &str, key: &str, lazy: bool,
			) -> Result<(), lightning::io::Error> {
				KVStoreSync::remove(&self.inner, primary_namespace, secondary_namespace, key, lazy)
			}
			fn list(
				&self, primary_namespace: &str, secondary_namespace: &str,
			) -> Result<Vec<String>, lightning::io::Error> {
				KVStoreSync::list(&self.inner, primary_namespace, secondary_namespace)
			}
		}

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		service_cfg.channel_config.outbound_splice_min_depth = 0;
		service_cfg.channel_config.inbound_splice_min_depth = 0;
		let mut client_cfg = test_default_channel_config();
		client_cfg.channel_config.accept_underpaying_htlcs = true;
		client_cfg.channel_config.outbound_splice_min_depth = 0;
		client_cfg.channel_config.inbound_splice_min_depth = 0;
		let node_chanmgrs = create_node_chanmgrs(
			3,
			&node_cfgs,
			&[Some(service_cfg), Some(client_cfg), None],
		);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, init_funding_tx) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 100_000_000);
		let init_funding_txid = init_funding_tx.compute_txid();
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let send_to_intercept = |intercept_scid: u64, amount_msat: u64| {
			let (payment_hash, payment_secret, _) = nodes[1]
				.node
				.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
				.unwrap();
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: intercept_scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
				.with_route_hints(vec![route_hint])
				.unwrap()
				.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
				.unwrap();
			let route = get_route(
				&nodes[2],
				&RouteParameters::from_payment_params_and_value(payment_params, amount_msat),
			)
			.unwrap();
			nodes[2]
				.node
				.send_payment_with_route(
					route,
					payment_hash,
					RecipientOnionFields::secret_only(payment_secret, amount_msat),
					PaymentId(payment_hash.0),
				)
				.unwrap();
			check_added_monitors(&nodes[2], 1);
			let ev = SendEvent::from_node(&nodes[2]);
			nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, payment_hash, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let fail_writes = Arc::new(AtomicBool::new(false));
		let raw_store = Arc::new(SwitchableKVStore {
			inner: TestStore::new(false),
			fail_writes: Arc::clone(&fail_writes),
		});
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::clone(&raw_store)));

		let load_handler = || {
			let bytes = KVStoreSync::read(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
			)
			.unwrap();
			let mut per_peer_state = new_hash_map();
			per_peer_state.insert(
				client_node_id,
				Mutex::new(PeerState::read(&mut Cursor::new(bytes)).unwrap()),
			);
			let notifier = Arc::new(Notifier::new());
			let msg_queue = Arc::new(MessageQueue::new(Arc::clone(&notifier)));
			let event_queue = Arc::new(EventQueue::new(
				VecDeque::new(),
				Arc::clone(&kv_store),
				Arc::clone(&notifier),
			));
			let handler = LSPS2ServiceHandler::new(
				per_peer_state,
				msg_queue,
				Arc::clone(&event_queue),
				nodes[0].node,
				Arc::clone(&kv_store),
				nodes[0].tx_broadcaster,
				LSPS2ServiceConfig { promise_secret: [9; 32] },
			)
			.unwrap();
			(handler, event_queue)
		};

		let mut params = test_opening_fee_params();
		params.min_fee_msat = 100_000;
		params.min_payment_size_msat = 1_000_000;

		let scid_open = nodes[0].node.get_intercept_scid();
		let scid_close_splice = nodes[0].node.get_intercept_scid();
		let scid_close_fwd = nodes[0].node.get_intercept_scid();
		let scid_close_pend = nodes[0].node.get_intercept_scid();
		let scid_close_done = nodes[0].node.get_intercept_scid();

		// 1) Crash after persist reset before fail_intercepted_htlc -> regenerated HTLCIntercepted
		// re-drives OpenChannel once.
		{
			let mut peer_state = PeerState::new();
			peer_state.insert_outbound_channel(
				scid_open,
				OutboundJITChannel::new(Some(10_000_000), params.clone(), 601, false),
			);
			peer_state.intercept_scid_by_user_channel_id.insert(601, scid_open);
			KVStoreSync::write(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
				peer_state.encode(),
			)
			.unwrap();
		}
		let (id_crash, hash_crash, out_crash, in_crash) = send_to_intercept(scid_open, 10_000_000);
		{
			let (h_inner, eq) = load_handler();
			let h = LSPS2ServiceHandlerSync::from_inner(&h_inner);
			// Simulate crash right after persist reset to PendingInitialPayment (before failing HTLC).
			h.htlc_intercepted(scid_open, id_crash, out_crash, hash_crash, in_crash).unwrap();
			assert!(eq.next_event().is_some());
			fail_writes.store(true, Ordering::SeqCst);
			assert!(matches!(
				h.channel_open_failed_with_reason(
					&client_node_id,
					601,
					InterceptedHTLCFailureReason::TemporaryChannelFailure,
				),
				Err(LSPS2ServiceError::PersistenceFailed(_))
			));
			assert!(nodes[0].node.is_intercepted_htlc_pending(id_crash));
			fail_writes.store(false, Ordering::SeqCst);
		}
		// Write reset state directly to KVStore (as persisted just before a crash prior to fail_intercepted_htlc).
		{
			let mut peer_state = PeerState::new();
			peer_state.insert_outbound_channel(
				scid_open,
				OutboundJITChannel::new(Some(10_000_000), params.clone(), 601, false),
			);
			peer_state.intercept_scid_by_user_channel_id.insert(601, scid_open);
			KVStoreSync::write(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
				peer_state.encode(),
			)
			.unwrap();
		}
		// Reload and deliver regenerated HTLCIntercepted -> handled cleanly once.
		{
			let (h_inner, eq) = load_handler();
			let h = LSPS2ServiceHandlerSync::from_inner(&h_inner);
			h.htlc_intercepted(scid_open, id_crash, out_crash, hash_crash, in_crash).unwrap();
			assert!(eq.next_event().is_some());

			// 2) H3 replay safety: channel_open_initiated(C1) -> channel_open_failed_for_channel(C1),
			// then retry payment 2 arrives; replaying ChannelClosed(C1) must NOT fail retry payment 2.
			let closed_open_chan = ChannelId([55; 32]);
			h.channel_open_initiated(&client_node_id, 601, &closed_open_chan).unwrap();
			h.channel_open_failed_for_channel(
				&client_node_id,
				601,
				&closed_open_chan,
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
			assert!(!nodes[0].node.is_intercepted_htlc_pending(id_crash));
			let _ = nodes[0].node.get_and_clear_pending_events();
			nodes[0].node.process_pending_htlc_forwards();
			check_added_monitors(&nodes[0], 1);
			let fail_u = get_htlc_update_msgs(&nodes[0], &payer_node_id);
			nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_u.update_fail_htlcs[0]);
			do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_u.commitment_signed, false, false);
			let _ = nodes[2].node.get_and_clear_pending_events();

			// Retry payment 2 enters PendingChannelOpen (opening_channel_id: None).
			let (id_retry, hash_retry, out_retry, in_retry) =
				send_to_intercept(scid_open, 10_000_000);
			h.htlc_intercepted(scid_open, id_retry, out_retry, hash_retry, in_retry).unwrap();
			assert!(eq.next_event().is_some());

			// Replay stale close of closed_open_chan BEFORE and AFTER channel_open_initiated(&chan_id).
			h.channel_closed(closed_open_chan).unwrap();
			h.channel_open_failed_for_channel(
				&client_node_id,
				601,
				&closed_open_chan,
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
			assert!(nodes[0].node.is_intercepted_htlc_pending(id_retry));

			h.channel_open_initiated(&client_node_id, 601, &chan_id).unwrap();
			h.channel_open_failed_for_channel(
				&client_node_id,
				601,
				&closed_open_chan,
				InterceptedHTLCFailureReason::TemporaryChannelFailure,
			)
			.unwrap();
			assert!(
				nodes[0].node.is_intercepted_htlc_pending(id_retry),
				"Replayed ChannelClosed(old) must not fail a retried open"
			);

			// Clean up id_retry.
			nodes[0].node.fail_intercepted_htlc(id_retry).unwrap();
			let _ = nodes[0].node.get_and_clear_pending_events();
			nodes[0].node.process_pending_htlc_forwards();
			check_added_monitors(&nodes[0], 1);
			let fail_r = get_htlc_update_msgs(&nodes[0], &payer_node_id);
			nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_r.update_fail_htlcs[0]);
			do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_r.commitment_signed, false, false);
			let _ = nodes[2].node.get_and_clear_pending_events();
		}

		// 3) channel_closed cleans PendingSplice, PendingPaymentForward, PendingPayment, and
		// PaymentForwarded on the same channel, persists first, and is replay-safe.
		let closed_chan = ChannelId([77; 32]);
		let (id_sp, hash_sp, out_sp, _) = send_to_intercept(scid_close_splice, 10_000_000);
		let (id_fw, hash_fw, out_fw, _) = send_to_intercept(scid_close_fwd, 10_000_000);
		let (id_pd, hash_pd, out_pd, _) = send_to_intercept(scid_close_pend, 10_000_000);
		{
			let mut peer = PeerState::new();
			let mut b_sp = OutboundJITChannel::new(Some(10_000_000), params.clone(), 701, false);
			let mut pq_sp = PaymentQueue::new();
			pq_sp.add_htlc(InterceptedHTLC {
				intercept_id: id_sp,
				expected_outbound_amount_msat: out_sp,
				payment_hash: hash_sp,
			});
			b_sp.state = OutboundJITChannelState::PendingSplice {
				payment_queue: pq_sp,
				opening_fee_msat: 100_000,
				amt_to_forward_msat: Some(9_900_000),
				channel_id: closed_chan,
				splice_id: 701,
				negotiated: false,
			};
			peer.insert_outbound_channel(scid_close_splice, b_sp);
			peer.intercept_scid_by_user_channel_id.insert(701, scid_close_splice);

			let mut b_fw = OutboundJITChannel::new(Some(10_000_000), params.clone(), 702, false);
			let mut pq_fw = PaymentQueue::new();
			pq_fw.add_htlc(InterceptedHTLC {
				intercept_id: id_fw,
				expected_outbound_amount_msat: out_fw,
				payment_hash: hash_fw,
			});
			b_fw.state = OutboundJITChannelState::PendingPaymentForward {
				payment_queue: pq_fw,
				opening_fee_msat: 100_000,
				channel_id: closed_chan,
				fee_payment_htlcs: Vec::new(),
				settled_fee_payment_htlcs: Vec::new(),
				fee_payment_forwards: Vec::new(),
			};
			peer.insert_outbound_channel(scid_close_fwd, b_fw);
			peer.intercept_scid_by_user_channel_id.insert(702, scid_close_fwd);

			let mut b_pd = OutboundJITChannel::new(Some(10_000_000), params.clone(), 703, false);
			let mut pq_pd = PaymentQueue::new();
			pq_pd.add_htlc(InterceptedHTLC {
				intercept_id: id_pd,
				expected_outbound_amount_msat: out_pd,
				payment_hash: hash_pd,
			});
			b_pd.state = OutboundJITChannelState::PendingPayment {
				payment_queue: pq_pd,
				opening_fee_msat: 100_000,
				channel_id: closed_chan,
			};
			peer.insert_outbound_channel(scid_close_pend, b_pd);
			peer.intercept_scid_by_user_channel_id.insert(703, scid_close_pend);

			let mut b_dn = OutboundJITChannel::new(Some(10_000_000), params.clone(), 704, false);
			b_dn.state = OutboundJITChannelState::PaymentForwarded { channel_id: closed_chan };
			peer.insert_outbound_channel(scid_close_done, b_dn);
			peer.intercept_scid_by_user_channel_id.insert(704, scid_close_done);

			KVStoreSync::write(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
				peer.encode(),
			)
			.unwrap();
		}
		{
			let (h_inner, _) = load_handler();
			let h = LSPS2ServiceHandlerSync::from_inner(&h_inner);
			fail_writes.store(true, Ordering::SeqCst);
			assert!(matches!(
				h.channel_closed(closed_chan),
				Err(LSPS2ServiceError::PersistenceFailed(_))
			));
			assert!(nodes[0].node.is_intercepted_htlc_pending(id_sp));
			assert!(nodes[0].node.is_intercepted_htlc_pending(id_fw));
			assert!(nodes[0].node.is_intercepted_htlc_pending(id_pd));
			fail_writes.store(false, Ordering::SeqCst);

			h.channel_closed(closed_chan).unwrap();
			assert!(!nodes[0].node.is_intercepted_htlc_pending(id_sp));
			assert!(!nodes[0].node.is_intercepted_htlc_pending(id_fw));
			assert!(!nodes[0].node.is_intercepted_htlc_pending(id_pd));
			// Replay is a no-op.
			h.channel_closed(closed_chan).unwrap();

			let _ = nodes[0].node.get_and_clear_pending_events();
			nodes[0].node.process_pending_htlc_forwards();
			check_added_monitors(&nodes[0], 1);
			let fails = get_htlc_update_msgs(&nodes[0], &payer_node_id);
			assert_eq!(fails.update_fail_htlcs.len(), 3);
			for f in &fails.update_fail_htlcs {
				nodes[2].node.handle_update_fail_htlc(service_node_id, f);
			}
			do_commitment_signed_dance(&nodes[2], &nodes[0], &fails.commitment_signed, false, false);
			let _ = nodes[2].node.get_and_clear_pending_events();
		}

		// 4) reconcile_on_startup() covering missing channel, unstarted splice -> PendingChannelOpen,
		// and Residual R (queued ChannelReady(A) behind a foreign splice lock B -> kept!).
		let run_zero_conf_splice_out = |initiator_idx: usize, user_splice_id: Option<u128>| {
			let acceptor_idx = 1 - initiator_idx;
			let initiator_id = nodes[initiator_idx].node.get_our_node_id();
			let acceptor_id = nodes[acceptor_idx].node.get_our_node_id();
			let splice_out = vec![TxOut {
				value: Amount::from_sat(50_000),
				script_pubkey: nodes[initiator_idx].wallet_source.get_change_script().unwrap(),
			}];
			let mut contrib = nodes[initiator_idx]
				.node
				.splice_channel(&chan_id, &acceptor_id)
				.unwrap()
				.splice_out(splice_out, FeeRate::from_sat_per_kwu(253), FeeRate::MAX)
				.unwrap();
			if let Some(sid) = user_splice_id {
				contrib = contrib.with_user_splice_id(sid);
			}
			nodes[initiator_idx]
				.node
				.funding_contributed(&chan_id, &acceptor_id, contrib, None)
				.unwrap();

			let stfu_i = match nodes[initiator_idx].node.get_and_clear_pending_msg_events().remove(0)
			{
				MessageSendEvent::SendStfu { msg, .. } => msg,
				other => panic!("expected SendStfu, got {:?}", other),
			};
			nodes[acceptor_idx].node.handle_stfu(initiator_id, &stfu_i);
			let stfu_a = match nodes[acceptor_idx].node.get_and_clear_pending_msg_events().remove(0)
			{
				MessageSendEvent::SendStfu { msg, .. } => msg,
				other => panic!("expected SendStfu, got {:?}", other),
			};
			nodes[initiator_idx].node.handle_stfu(acceptor_id, &stfu_a);

			let splice_init =
				match nodes[initiator_idx].node.get_and_clear_pending_msg_events().remove(0) {
					MessageSendEvent::SendSpliceInit { msg, .. } => msg,
					other => panic!("expected SendSpliceInit, got {:?}", other),
				};
			nodes[acceptor_idx].node.handle_splice_init(initiator_id, &splice_init);
			let splice_ack =
				match nodes[acceptor_idx].node.get_and_clear_pending_msg_events().remove(0) {
					MessageSendEvent::SendSpliceAck { msg, .. } => msg,
					other => panic!("expected SendSpliceAck, got {:?}", other),
				};
			nodes[initiator_idx].node.handle_splice_ack(acceptor_id, &splice_ack);

			// Pump interactive tx construction messages between nodes[0] and nodes[1], signing
			// FundingTransactionReadyForSigning while leaving ChannelReady queued via ReplayEvent.
			loop {
				let mut progressed = false;
				let to_sign_0 = core::cell::RefCell::new(Vec::new());
				nodes[0].node.process_pending_events(&|ev| {
					if let Event::FundingTransactionReadyForSigning {
						channel_id,
						counterparty_node_id,
						unsigned_transaction,
						..
					} = ev
					{
						to_sign_0.borrow_mut().push((
							channel_id,
							counterparty_node_id,
							unsigned_transaction,
						));
						Ok(())
					} else {
						Err(lightning::events::ReplayEvent())
					}
				});
				for (cid, peer, tx) in to_sign_0.into_inner() {
					progressed = true;
					nodes[0].node.funding_transaction_signed(&cid, &peer, tx).unwrap();
				}
				let to_sign_1 = core::cell::RefCell::new(Vec::new());
				nodes[1].node.process_pending_events(&|ev| {
					if let Event::FundingTransactionReadyForSigning {
						channel_id,
						counterparty_node_id,
						unsigned_transaction,
						..
					} = ev
					{
						to_sign_1.borrow_mut().push((
							channel_id,
							counterparty_node_id,
							unsigned_transaction,
						));
						Ok(())
					} else {
						Err(lightning::events::ReplayEvent())
					}
				});
				for (cid, peer, tx) in to_sign_1.into_inner() {
					progressed = true;
					nodes[1].node.funding_transaction_signed(&cid, &peer, tx).unwrap();
				}
				for msg in nodes[0].node.get_and_clear_pending_msg_events() {
					progressed = true;
					match msg {
						MessageSendEvent::SendTxAddInput { msg, .. } => {
							nodes[1].node.handle_tx_add_input(service_node_id, &msg);
						},
						MessageSendEvent::SendTxAddOutput { msg, .. } => {
							nodes[1].node.handle_tx_add_output(service_node_id, &msg);
						},
						MessageSendEvent::SendTxComplete { msg, .. } => {
							nodes[1].node.handle_tx_complete(service_node_id, &msg);
						},
						MessageSendEvent::UpdateHTLCs { updates, .. } => {
							nodes[1]
								.node
								.handle_commitment_signed_batch_test(
									service_node_id,
									&updates.commitment_signed,
								);
						},
						MessageSendEvent::SendTxSignatures { msg, .. } => {
							nodes[1].node.handle_tx_signatures(service_node_id, &msg);
						},
						MessageSendEvent::SendSpliceLocked { msg, .. } => {
							nodes[1].node.handle_splice_locked(service_node_id, &msg);
						},
						other => panic!("unexpected node 0 msg: {:?}", other),
					}
				}
				for msg in nodes[1].node.get_and_clear_pending_msg_events() {
					progressed = true;
					match msg {
						MessageSendEvent::SendTxAddInput { msg, .. } => {
							nodes[0].node.handle_tx_add_input(client_node_id, &msg);
						},
						MessageSendEvent::SendTxAddOutput { msg, .. } => {
							nodes[0].node.handle_tx_add_output(client_node_id, &msg);
						},
						MessageSendEvent::SendTxComplete { msg, .. } => {
							nodes[0].node.handle_tx_complete(client_node_id, &msg);
						},
						MessageSendEvent::UpdateHTLCs { updates, .. } => {
							nodes[0]
								.node
								.handle_commitment_signed_batch_test(
									client_node_id,
									&updates.commitment_signed,
								);
						},
						MessageSendEvent::SendTxSignatures { msg, .. } => {
							nodes[0].node.handle_tx_signatures(client_node_id, &msg);
						},
						MessageSendEvent::SendSpliceLocked { msg, .. } => {
							nodes[0].node.handle_splice_locked(client_node_id, &msg);
						},
						other => panic!("unexpected node 1 msg: {:?}", other),
					}
				}
				if !progressed {
					break;
				}
			}
			nodes[0].chain_monitor.added_monitors.lock().unwrap().clear();
			nodes[1].chain_monitor.added_monitors.lock().unwrap().clear();
			let _ = nodes[1].node.get_and_clear_pending_events();
		};

		let scid_r_missing = nodes[0].node.get_intercept_scid();
		let scid_r_unstarted = nodes[0].node.get_intercept_scid();
		let scid_r_queued = nodes[0].node.get_intercept_scid();
		let (id_rm, hash_rm, out_rm, _) = send_to_intercept(scid_r_missing, 10_000_000);
		let (id_ru, hash_ru, out_ru, _) = send_to_intercept(scid_r_unstarted, 10_000_000);
		let (id_rq, hash_rq, out_rq, _) = send_to_intercept(scid_r_queued, 10_000_000);

		// Lock splice A (888) and leave ChannelReady(888) queued on nodes[0], then lock foreign
		// client-initiated splice B (None) on top of it (Residual R!).
		let splice_id_r = 888u128;
		nodes[0].tx_broadcaster.txn_broadcasted.lock().unwrap().clear();
		run_zero_conf_splice_out(0, Some(splice_id_r));
		let splice_tx_a_txid = nodes[0]
			.tx_broadcaster
			.txn_broadcasted
			.lock()
			.unwrap()
			.last()
			.unwrap()
			.compute_txid();
		run_zero_conf_splice_out(1, None);
		let splice_tx_b_txid = nodes[0]
			.tx_broadcaster
			.txn_broadcasted
			.lock()
			.unwrap()
			.last()
			.unwrap()
			.compute_txid();
		assert_ne!(splice_tx_a_txid, splice_tx_b_txid, "foreign splice B must lock on top of A");
		assert!(nodes[0].node.splice_request_pending(&chan_id, &client_node_id, splice_id_r));

		{
			let mut peer = PeerState::new();
			for (scid, ucid, cid, sid, id, ph, out) in [
				(scid_r_missing, 801, ChannelId([99; 32]), 801u128, id_rm, hash_rm, out_rm),
				(scid_r_unstarted, 802, chan_id, 802u128, id_ru, hash_ru, out_ru),
				(scid_r_queued, 803, chan_id, splice_id_r, id_rq, hash_rq, out_rq),
			] {
				let mut buy = OutboundJITChannel::new(Some(10_000_000), params.clone(), ucid, false);
				let mut pq = PaymentQueue::new();
				pq.add_htlc(InterceptedHTLC {
					intercept_id: id,
					expected_outbound_amount_msat: out,
					payment_hash: ph,
				});
				buy.state = OutboundJITChannelState::PendingSplice {
					payment_queue: pq,
					opening_fee_msat: 100_000,
					amt_to_forward_msat: Some(9_900_000),
					channel_id: cid,
					splice_id: sid,
					negotiated: false,
				};
				peer.insert_outbound_channel(scid, buy);
				peer.intercept_scid_by_user_channel_id.insert(ucid, scid);
			}
			KVStoreSync::write(
				&raw_store.inner,
				LIQUIDITY_MANAGER_PERSISTENCE_PRIMARY_NAMESPACE,
				LSPS2_SERVICE_PERSISTENCE_SECONDARY_NAMESPACE,
				&client_node_id.to_string(),
				peer.encode(),
			)
			.unwrap();
		}

		let (rec_inner, _) = load_handler();
		let rec = LSPS2ServiceHandlerSync::from_inner(&rec_inner);
		rec.reconcile_on_startup().unwrap();

		// Case 1 (missing channel): failed back & reset to PendingInitialPayment.
		assert!(!nodes[0].node.is_intercepted_htlc_pending(id_rm));
		// Case 2 (unstarted splice on live channel): reverted to PendingChannelOpen, HTLC kept.
		assert!(nodes[0].node.is_intercepted_htlc_pending(id_ru));
		let awaiting = rec.buys_awaiting_channel(&client_node_id);
		assert_eq!(awaiting.len(), 1);
		assert_eq!(awaiting[0].user_channel_id, 802);
		// Case 3 (Residual R: ChannelReady(888) queued behind foreign lock): kept as PendingSplice!
		assert!(nodes[0].node.is_intercepted_htlc_pending(id_rq));
		let kept_splices = rec.pending_splices(Some(&client_node_id));
		assert_eq!(kept_splices.len(), 1);
		assert_eq!(kept_splices[0].user_splice_id, splice_id_r);
		assert_eq!(kept_splices[0].user_channel_id, 803);
		assert_eq!(rec.pending_splices(None), kept_splices);

		// Clean up remaining events/HTLCs before drop.
		nodes[0].node.fail_intercepted_htlc(id_ru).unwrap();
		nodes[0].node.fail_intercepted_htlc(id_rq).unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let clean_fails = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		for f in &clean_fails.update_fail_htlcs {
			nodes[2].node.handle_update_fail_htlc(service_node_id, f);
		}
		do_commitment_signed_dance(
			&nodes[2],
			&nodes[0],
			&clean_fails.commitment_signed,
			false,
			false,
		);
		let _ = nodes[2].node.get_and_clear_pending_events();
		for node in [&nodes[0], &nodes[1]] {
			node.chain_source.remove_watched_by_txid(init_funding_txid);
			node.chain_source.remove_watched_by_txid(splice_tx_a_txid);
		}
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_expired_htlc_before_handling_failed_hides_buy_and_refuses_splice() {
		use alloc::collections::VecDeque;
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let mut client_cfg = test_default_channel_config();
		client_cfg.channel_config.accept_underpaying_htlcs = true;
		let node_chanmgrs = create_node_chanmgrs(
			3,
			&node_cfgs,
			&[Some(service_cfg), Some(client_cfg), None],
		);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 100_000_000);
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let send_to_intercept = |intercept_scid: u64, amount_msat: u64| {
			let (payment_hash, payment_secret, _) = nodes[1]
				.node
				.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
				.unwrap();
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: intercept_scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
				.with_route_hints(vec![route_hint])
				.unwrap()
				.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
				.unwrap();
			let route = get_route(
				&nodes[2],
				&RouteParameters::from_payment_params_and_value(payment_params, amount_msat),
			)
			.unwrap();
			nodes[2]
				.node
				.send_payment_with_route(
					route,
					payment_hash,
					RecipientOnionFields::secret_only(payment_secret, amount_msat),
					PaymentId(payment_hash.0),
				)
				.unwrap();
			check_added_monitors(&nodes[2], 1);
			let ev = SendEvent::from_node(&nodes[2]);
			nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, payment_hash, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let scid = nodes[0].node.get_intercept_scid();
		let mut params = test_opening_fee_params();
		params.min_fee_msat = 100_000;
		params.min_payment_size_msat = 1_000_000;
		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(
			scid,
			OutboundJITChannel::new(Some(10_000_000), params, 901, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(901, scid);
		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_node_id, Mutex::new(peer_state));
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let notifier = Arc::new(Notifier::new());
		let handler_inner = LSPS2ServiceHandler::new(
			per_peer_state,
			Arc::new(MessageQueue::new(Arc::clone(&notifier))),
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier)),
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [11; 32] },
		)
		.unwrap();
		let handler = LSPS2ServiceHandlerSync::from_inner(&handler_inner);

		let (id1, hash1, out1, in1) = send_to_intercept(scid, 10_000_000);
		handler.htlc_intercepted(scid, id1, out1, hash1, in1).unwrap();
		assert_eq!(handler.buys_awaiting_channel(&client_node_id).len(), 1);
		assert_eq!(handler.counterparty_awaiting_channel(scid), Some(client_node_id));

		// Drop the HTLC from ChannelManager without delivering HTLCHandlingFailed to LSPS2 yet.
		nodes[0].node.fail_intercepted_htlc(id1).unwrap();
		assert!(!nodes[0].node.is_intercepted_htlc_pending(id1));

		// Buy must be hidden from buys_awaiting_channel / counterparty_awaiting_channel and
		// splice_initiated must refuse rather than starting a splice for dead HTLCs.
		assert!(handler.buys_awaiting_channel(&client_node_id).is_empty());
		assert_eq!(handler.counterparty_awaiting_channel(scid), None);
		assert!(matches!(
			handler.splice_initiated(&client_node_id, 901, &chan_id, 999),
			Err(LSPS2ServiceError::InvalidState(_))
		));
		assert!(handler.pending_splices(None).is_empty());

		// Drain failure back to payer.
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_u = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_u.update_fail_htlcs[0]);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_u.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();

		// A fresh live retry makes the buy awaiting and spliceable again.
		let (id2, hash2, out2, in2) = send_to_intercept(scid, 10_000_000);
		handler.htlc_intercepted(scid, id2, out2, hash2, in2).unwrap();
		assert_eq!(handler.buys_awaiting_channel(&client_node_id).len(), 1);
		assert_eq!(handler.counterparty_awaiting_channel(scid), Some(client_node_id));
		handler.splice_initiated(&client_node_id, 901, &chan_id, 1000).unwrap();
		assert_eq!(handler.pending_splices(Some(&client_node_id)).len(), 1);

		// Clean up before drop.
		nodes[0].node.fail_intercepted_htlc(id2).unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_u2 = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_u2.update_fail_htlcs[0]);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_u2.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();
		let _ = nodes[0].node.get_and_clear_pending_msg_events();
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_splice_abandoned_reverts_for_replan_and_exposes_valid_until() {
		use alloc::collections::VecDeque;
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let mut client_cfg = test_default_channel_config();
		client_cfg.channel_config.accept_underpaying_htlcs = true;
		let node_chanmgrs = create_node_chanmgrs(
			3,
			&node_cfgs,
			&[Some(service_cfg), Some(client_cfg), None],
		);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 100_000_000);
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let scid = nodes[0].node.get_intercept_scid();
		let mut params = test_opening_fee_params();
		params.min_fee_msat = 100_000;
		params.min_payment_size_msat = 1_000_000;
		let expected_valid_until = params.valid_until.clone();

		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(
			scid,
			OutboundJITChannel::new(Some(10_000_000), params, 951, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(951, scid);
		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_node_id, Mutex::new(peer_state));

		use core::sync::atomic::AtomicBool;
		use lightning::util::persist::KVStoreSync;
		let store = Arc::new(TestStore::new(false));
		let fail_writes = Arc::new(AtomicBool::new(false));
		struct SwitchableKVStore {
			inner: Arc<TestStore>,
			fail_writes: Arc<AtomicBool>,
		}
		impl KVStoreSync for SwitchableKVStore {
			fn read(
				&self, primary: &str, secondary: &str, key: &str,
			) -> Result<Vec<u8>, lightning::io::Error> {
				KVStoreSync::read(&*self.inner, primary, secondary, key)
			}
			fn write(
				&self, primary: &str, secondary: &str, key: &str, buf: Vec<u8>,
			) -> Result<(), lightning::io::Error> {
				if self.fail_writes.load(Ordering::SeqCst) {
					return Err(lightning::io::Error::new(
						lightning::io::ErrorKind::Other,
						"injected write failure",
					));
				}
				KVStoreSync::write(&*self.inner, primary, secondary, key, buf)
			}
			fn remove(
				&self, primary: &str, secondary: &str, key: &str, lazy: bool,
			) -> Result<(), lightning::io::Error> {
				KVStoreSync::remove(&*self.inner, primary, secondary, key, lazy)
			}
			fn list(
				&self, primary: &str, secondary: &str,
			) -> Result<Vec<String>, lightning::io::Error> {
				KVStoreSync::list(&*self.inner, primary, secondary)
			}
		}
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(SwitchableKVStore {
			inner: Arc::clone(&store),
			fail_writes: Arc::clone(&fail_writes),
		})));
		let notifier = Arc::new(Notifier::new());
		let handler_inner = LSPS2ServiceHandler::new(
			per_peer_state,
			Arc::new(MessageQueue::new(Arc::clone(&notifier))),
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier)),
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [13; 32] },
		)
		.unwrap();
		let handler = LSPS2ServiceHandlerSync::from_inner(&handler_inner);

		let (payment_hash, payment_secret, _) = nodes[1]
			.node
			.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
			.unwrap();
		let route_hint = RouteHint(vec![RouteHintHop {
			src_node_id: service_node_id,
			short_channel_id: scid,
			fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
			cltv_expiry_delta: 144,
			htlc_minimum_msat: None,
			htlc_maximum_msat: None,
		}]);
		let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
			.with_route_hints(vec![route_hint])
			.unwrap()
			.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
			.unwrap();
		let route = get_route(
			&nodes[2],
			&RouteParameters::from_payment_params_and_value(payment_params, 10_000_000),
		)
		.unwrap();
		nodes[2]
			.node
			.send_payment_with_route(
				route,
				payment_hash,
				RecipientOnionFields::secret_only(payment_secret, 10_000_000),
				PaymentId(payment_hash.0),
			)
			.unwrap();
		check_added_monitors(&nodes[2], 1);
		let ev = SendEvent::from_node(&nodes[2]);
		nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
		do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
		nodes[0].node.process_pending_htlc_forwards();
		let (id1, out1, in1) = match nodes[0].node.get_and_clear_pending_events().remove(0) {
			Event::HTLCIntercepted {
				intercept_id,
				expected_outbound_amount_msat,
				inbound_amount_msat,
				..
			} => (intercept_id, expected_outbound_amount_msat, inbound_amount_msat),
			other => panic!("expected HTLCIntercepted, got {:?}", other),
		};

		handler.htlc_intercepted(scid, id1, out1, payment_hash, in1).unwrap();
		handler.splice_initiated(&client_node_id, 951, &chan_id, 1111).unwrap();

		// Unnegotiated PendingSplice exposes valid_until so callers can cancel stale WaitingOnLock
		// attempts before CLTV expiry.
		let pending = handler.pending_splices(Some(&client_node_id));
		assert_eq!(pending.len(), 1);
		assert_eq!(pending[0].user_splice_id, 1111);
		assert!(!pending[0].negotiated);
		assert_eq!(pending[0].valid_until, expected_valid_until);
		assert!(handler.buys_awaiting_channel(&client_node_id).is_empty());

		// Persistence failure during splice_abandoned leaves PendingSplice bound.
		fail_writes.store(true, Ordering::SeqCst);
		assert!(matches!(
			handler.splice_abandoned(&client_node_id, &chan_id, Some(1111)),
			Err(LSPS2ServiceError::PersistenceFailed(_))
		));
		fail_writes.store(false, Ordering::SeqCst);
		assert_eq!(handler.pending_splices(Some(&client_node_id)).len(), 1);

		// Foreign and None calls are no-ops.
		handler.splice_abandoned(&client_node_id, &chan_id, None).unwrap();
		handler.splice_abandoned(&client_node_id, &chan_id, Some(9999)).unwrap();
		assert_eq!(handler.pending_splices(Some(&client_node_id)).len(), 1);

		// Matching unnegotiated splice_abandoned reverts to PendingChannelOpen without failing HTLCs.
		handler.splice_abandoned(&client_node_id, &chan_id, Some(1111)).unwrap();
		assert!(handler.pending_splices(None).is_empty());
		assert!(nodes[0].node.is_intercepted_htlc_pending(id1));
		assert_eq!(handler.buys_awaiting_channel(&client_node_id).len(), 1);
		assert!(!handler_inner.peer_by_channel_id.read().unwrap().contains_key(&chan_id));

		// Re-plan to a fresh splice S2, negotiate it, and confirm splice_abandoned ignores it.
		handler.splice_initiated(&client_node_id, 951, &chan_id, 2222).unwrap();
		handler.splice_negotiated(&client_node_id, &chan_id, Some(2222)).unwrap();
		handler.splice_abandoned(&client_node_id, &chan_id, Some(2222)).unwrap();
		let pending_after = handler.pending_splices(Some(&client_node_id));
		assert_eq!(pending_after.len(), 1);
		assert_eq!(pending_after[0].user_splice_id, 2222);
		assert!(pending_after[0].negotiated);

		// Clean up before drop.
		nodes[0].node.fail_intercepted_htlc(id1).unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_u = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_u.update_fail_htlcs[0]);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_u.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();
		let _ = nodes[0].node.get_and_clear_pending_msg_events();
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_two_buys_sharing_channel_settlement_close_and_legacy_tlv() {
		use alloc::collections::VecDeque;
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let mut client_cfg = test_default_channel_config();
		client_cfg.channel_config.accept_underpaying_htlcs = true;
		let node_chanmgrs = create_node_chanmgrs(
			3,
			&node_cfgs,
			&[Some(service_cfg), Some(client_cfg), None],
		);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 100_000_000);
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		let send_to_intercept = |intercept_scid: u64, amount_msat: u64| {
			let (payment_hash, payment_secret, _) = nodes[1]
				.node
				.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
				.unwrap();
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: intercept_scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
				.with_route_hints(vec![route_hint])
				.unwrap()
				.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
				.unwrap();
			let route = get_route(
				&nodes[2],
				&RouteParameters::from_payment_params_and_value(payment_params, amount_msat),
			)
			.unwrap();
			nodes[2]
				.node
				.send_payment_with_route(
					route,
					payment_hash,
					RecipientOnionFields::secret_only(payment_secret, amount_msat),
					PaymentId(payment_hash.0),
				)
				.unwrap();
			check_added_monitors(&nodes[2], 1);
			let ev = SendEvent::from_node(&nodes[2]);
			nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, payment_hash, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let scid_1 = nodes[0].node.get_intercept_scid();
		let scid_2 = nodes[0].node.get_intercept_scid();
		let scid_3 = nodes[0].node.get_intercept_scid();
		let mut params = test_opening_fee_params();
		params.min_fee_msat = 100_000;
		params.min_payment_size_msat = 1_000_000;

		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(
			scid_1,
			OutboundJITChannel::new(Some(10_000_000), params.clone(), 981, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(981, scid_1);
		peer_state.insert_outbound_channel(
			scid_2,
			OutboundJITChannel::new(Some(10_000_000), params.clone(), 982, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(982, scid_2);
		let mut buy3 = OutboundJITChannel::new(Some(10_000_000), params, 983, false);
		buy3.state = OutboundJITChannelState::PendingPayment {
			payment_queue: PaymentQueue::new(),
			opening_fee_msat: 100_000,
			channel_id: chan_id,
		};
		peer_state.insert_outbound_channel(scid_3, buy3);
		peer_state.intercept_scid_by_user_channel_id.insert(983, scid_3);

		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_node_id, Mutex::new(peer_state));
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let notifier = Arc::new(Notifier::new());
		let handler_inner = LSPS2ServiceHandler::new(
			per_peer_state,
			Arc::new(MessageQueue::new(Arc::clone(&notifier))),
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier)),
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [17; 32] },
		)
		.unwrap();
		let handler = LSPS2ServiceHandlerSync::from_inner(&handler_inner);

		// Buy 1 enters PendingPaymentForward on chan_id via initial channel_ready and forwards on
		// the wire so nodes[0] produces a real Event::PaymentForwarded for buy 1.
		let (id1, hash1, out1, in1) = send_to_intercept(scid_1, 10_000_000);
		handler.htlc_intercepted(scid_1, id1, out1, hash1, in1).unwrap();
		handler.channel_ready(981, &chan_id, &client_node_id, None).unwrap();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fwd_1 = SendEvent::from_node(&nodes[0]);
		nodes[1].node.handle_update_add_htlc(service_node_id, &fwd_1.msgs[0]);
		do_commitment_signed_dance(&nodes[1], &nodes[0], &fwd_1.commitment_msg, false, true);
		nodes[1].node.process_pending_htlc_forwards();
		let preimage_1 = match nodes[1].node.get_and_clear_pending_events().remove(0) {
			Event::PaymentClaimable { purpose, .. } => purpose.preimage().unwrap(),
			other => panic!("expected PaymentClaimable, got {:?}", other),
		};
		nodes[1].node.claim_funds(preimage_1);
		check_added_monitors(&nodes[1], 1);
		let _ = nodes[1].node.get_and_clear_pending_events();
		let fulfill_1 = get_htlc_update_msgs(&nodes[1], &service_node_id);
		nodes[0]
			.node
			.handle_update_fulfill_htlc(client_node_id, fulfill_1.update_fulfill_htlcs[0].clone());
		check_added_monitors(&nodes[0], 1);
		let fulfill_payer_1 = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[0]
			.node
			.handle_commitment_signed_batch_test(client_node_id, &fulfill_1.commitment_signed);
		check_added_monitors(&nodes[0], 1);
		let (_, bs_raa, _) = do_main_commitment_signed_dance(&nodes[0], &nodes[1], false);
		nodes[0].node.handle_revoke_and_ack(client_node_id, &bs_raa);
		check_added_monitors(&nodes[0], 1);
		let (pf_prev_htlcs_1, pf_skimmed_1) = nodes[0]
			.node
			.get_and_clear_pending_events()
			.into_iter()
			.find_map(|ev| match ev {
				Event::PaymentForwarded { prev_htlcs, skimmed_fee_msat, .. } => {
					Some((prev_htlcs, skimmed_fee_msat.unwrap()))
				},
				_ => None,
			})
			.expect("expected PaymentForwarded for buy 1");
		nodes[2].node.handle_update_fulfill_htlc(
			service_node_id,
			fulfill_payer_1.update_fulfill_htlcs[0].clone(),
		);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fulfill_payer_1.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();
		check_added_monitors(&nodes[2], 1);

		// Buy 2 splices the same chan_id and enters PendingPaymentForward while buy 1 is still in
		// PendingPaymentForward and buy 3 is in PendingPayment.
		let (id2, hash2, out2, in2) = send_to_intercept(scid_2, 10_000_000);
		handler.htlc_intercepted(scid_2, id2, out2, hash2, in2).unwrap();
		handler.splice_initiated(&client_node_id, 982, &chan_id, 5555).unwrap();
		handler.splice_negotiated(&client_node_id, &chan_id, Some(5555)).unwrap();
		handler.channel_ready(982, &chan_id, &client_node_id, Some(5555)).unwrap();

		// Persist round-trip writes legacy TLV 4 and decodes all three buys sharing chan_id.
		{
			let outer = handler_inner.per_peer_state.read().unwrap();
			let guard = outer.get(&client_node_id).unwrap().lock().unwrap();
			let encoded = guard.encode();
			let decoded = PeerState::read(&mut Cursor::new(encoded)).unwrap();
			assert_eq!(decoded.outbound_channels_by_intercept_scid.len(), 3);
			assert!(decoded.references_channel(chan_id));
		}

		// Buy 1 settles via payment_forwarded while buy 2 remains PendingPaymentForward and buy 3
		// remains PendingPayment on the same chan_id.
		handler.payment_forwarded(chan_id, &pf_prev_htlcs_1, pf_skimmed_1).unwrap();
		{
			let outer = handler_inner.per_peer_state.read().unwrap();
			let guard = outer.get(&client_node_id).unwrap().lock().unwrap();
			assert!(matches!(
				guard.outbound_channels_by_intercept_scid.get(&scid_1).unwrap().state,
				OutboundJITChannelState::PaymentForwarded { channel_id: c } if c == chan_id
			));
			assert!(matches!(
				guard.outbound_channels_by_intercept_scid.get(&scid_2).unwrap().state,
				OutboundJITChannelState::PendingPaymentForward { channel_id: c, .. } if c == chan_id
			));
			assert!(matches!(
				guard.outbound_channels_by_intercept_scid.get(&scid_3).unwrap().state,
				OutboundJITChannelState::PendingPayment { channel_id: c, .. } if c == chan_id
			));
		}

		// channel_closed cleans up all three buys sharing chan_id without hiding any of them.
		handler.channel_closed(chan_id).unwrap();
		{
			let outer = handler_inner.per_peer_state.read().unwrap();
			let guard = outer.get(&client_node_id).unwrap().lock().unwrap();
			assert!(guard.outbound_channels_by_intercept_scid.is_empty());
			assert!(guard.intercept_scid_by_user_channel_id.is_empty());
			assert!(!guard.references_channel(chan_id));
		}
		assert!(!handler_inner.peer_by_channel_id.read().unwrap().contains_key(&chan_id));
		assert!(!handler_inner.peer_by_intercept_scid.read().unwrap().contains_key(&scid_1));
		assert!(!handler_inner.peer_by_intercept_scid.read().unwrap().contains_key(&scid_2));
		assert!(!handler_inner.peer_by_intercept_scid.read().unwrap().contains_key(&scid_3));

		// Settle buy 2's in-flight HTLC on the mock network before drop.
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fwd_2 = SendEvent::from_node(&nodes[0]);
		nodes[1].node.handle_update_add_htlc(service_node_id, &fwd_2.msgs[0]);
		do_commitment_signed_dance(&nodes[1], &nodes[0], &fwd_2.commitment_msg, false, true);
		nodes[1].node.process_pending_htlc_forwards();
		let preimage_2 = match nodes[1].node.get_and_clear_pending_events().remove(0) {
			Event::PaymentClaimable { purpose, .. } => purpose.preimage().unwrap(),
			other => panic!("expected PaymentClaimable, got {:?}", other),
		};
		nodes[1].node.claim_funds(preimage_2);
		check_added_monitors(&nodes[1], 1);
		let _ = nodes[1].node.get_and_clear_pending_events();
		let fulfill_2 = get_htlc_update_msgs(&nodes[1], &service_node_id);
		nodes[0]
			.node
			.handle_update_fulfill_htlc(client_node_id, fulfill_2.update_fulfill_htlcs[0].clone());
		check_added_monitors(&nodes[0], 1);
		let fulfill_payer_2 = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		nodes[0]
			.node
			.handle_commitment_signed_batch_test(client_node_id, &fulfill_2.commitment_signed);
		check_added_monitors(&nodes[0], 1);
		let (_, bs_raa_2, _) = do_main_commitment_signed_dance(&nodes[0], &nodes[1], false);
		nodes[0].node.handle_revoke_and_ack(client_node_id, &bs_raa_2);
		check_added_monitors(&nodes[0], 1);
		nodes[2].node.handle_update_fulfill_htlc(
			service_node_id,
			fulfill_payer_2.update_fulfill_htlcs[0].clone(),
		);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fulfill_payer_2.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();
		check_added_monitors(&nodes[2], 1);
		let _ = nodes[0].node.get_and_clear_pending_events();
		let _ = nodes[0].node.get_and_clear_pending_msg_events();
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn counterparties_awaiting_channel_lists_peers_without_open_channels() {
		use alloc::collections::VecDeque;
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let node_chanmgrs = create_node_chanmgrs(3, &node_cfgs, &[Some(service_cfg), None, None]);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);

		// Only payer (nodes[2]) -> service (nodes[0]) has a channel; client (nodes[1]) has none.
		create_announced_chan_between_nodes(&nodes, 2, 0);

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_a_id = nodes[1].node.get_our_node_id();
		let client_b_id = nodes[2].node.get_our_node_id();

		let scid_a = nodes[0].node.get_intercept_scid();
		let scid_b = nodes[0].node.get_intercept_scid();
		let params = LSPS2OpeningFeeParams {
			min_fee_msat: 100_000,
			proportional: 0,
			valid_until: LSPSDateTime::from_str("2099-01-01T00:00:00Z").unwrap(),
			min_lifetime: 1000,
			max_client_to_self_delay: 2016,
			min_payment_size_msat: 1_000_000,
			max_payment_size_msat: 100_000_000,
			promise: "promise".to_string(),
		};

		let mut peer_state_a = PeerState::new();
		peer_state_a.outbound_channels_by_intercept_scid.insert(
			scid_a,
			OutboundJITChannel::new(Some(10_000_000), params.clone(), 101, false),
		);
		peer_state_a.intercept_scid_by_user_channel_id.insert(101, scid_a);

		let mut peer_state_b = PeerState::new();
		peer_state_b.outbound_channels_by_intercept_scid.insert(
			scid_b,
			OutboundJITChannel::new(Some(10_000_000), params, 102, false),
		);
		peer_state_b.intercept_scid_by_user_channel_id.insert(102, scid_b);

		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_a_id, Mutex::new(peer_state_a));
		per_peer_state.insert(client_b_id, Mutex::new(peer_state_b));

		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let notifier = Arc::new(Notifier::new());
		let handler_inner = LSPS2ServiceHandler::new(
			per_peer_state,
			Arc::new(MessageQueue::new(Arc::clone(&notifier))),
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier)),
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [21; 32] },
		)
		.unwrap();
		let handler = LSPS2ServiceHandlerSync::from_inner(&handler_inner);

		// Neither peer has an intercepted payment yet.
		assert!(handler.counterparties_awaiting_channel().is_empty());

		// Send a payment to client_a's intercept SCID while client_a has zero open channels.
		let (payment_hash, payment_secret, _) = nodes[1]
			.node
			.create_inbound_payment(None, 3600, Some(TEST_FINAL_CLTV as u16), None)
			.unwrap();
		let route_hint = RouteHint(vec![RouteHintHop {
			src_node_id: service_node_id,
			short_channel_id: scid_a,
			fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
			cltv_expiry_delta: 144,
			htlc_minimum_msat: None,
			htlc_maximum_msat: None,
		}]);
		let payment_params = PaymentParameters::from_node_id(client_a_id, TEST_FINAL_CLTV)
			.with_route_hints(vec![route_hint])
			.unwrap()
			.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
			.unwrap();
		let route = get_route(
			&nodes[2],
			&RouteParameters::from_payment_params_and_value(payment_params, 10_000_000),
		)
		.unwrap();
		nodes[2]
			.node
			.send_payment_with_route(
				route,
				payment_hash,
				RecipientOnionFields::secret_only(payment_secret, 10_000_000),
				PaymentId(payment_hash.0),
			)
			.unwrap();
		check_added_monitors(&nodes[2], 1);
		let ev = SendEvent::from_node(&nodes[2]);
		nodes[0].node.handle_update_add_htlc(client_b_id, &ev.msgs[0]);
		do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
		nodes[0].node.process_pending_htlc_forwards();
		let (intercept_id, expected_out, inbound_amt) =
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			};

		handler
			.htlc_intercepted(scid_a, intercept_id, expected_out, payment_hash, inbound_amt)
			.unwrap();

		assert!(nodes[0].node.list_channels_with_counterparty(&client_a_id).is_empty());
		assert_eq!(handler.counterparties_awaiting_channel(), vec![client_a_id]);

		// Failing the buy removes client_a from counterparties_awaiting_channel.
		handler.channel_open_failed(&client_a_id, 101).unwrap();
		assert!(handler.counterparties_awaiting_channel().is_empty());

		// Clean up the failed HTLC on the mock network before drop.
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_ev = get_htlc_update_msgs(&nodes[0], &client_b_id);
		nodes[2].node.handle_update_fail_htlc(service_node_id, &fail_ev.update_fail_htlcs[0]);
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_ev.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();
		let _ = nodes[0].node.get_and_clear_pending_events();
		let _ = nodes[0].node.get_and_clear_pending_msg_events();
	}

	fn replacement_htlc() -> InterceptedHTLC {
		InterceptedHTLC {
			intercept_id: InterceptId([9; 32]),
			expected_outbound_amount_msat: 20_000_000,
			payment_hash: PaymentHash([101; 32]),
		}
	}

	fn reread(state: &OutboundJITChannelState) -> OutboundJITChannelState {
		OutboundJITChannelState::read(&mut Cursor::new(&state.encode())).unwrap()
	}

	#[test]
	fn test_repeated_forward_is_credited_once() {
		let channel_id = ChannelId([44; 32]);
		let mut state = forwarding(channel_id, Vec::new());
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 5_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 5_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::NoOp, "A repeated forward counts once");

		// The credited forwards are still known after a restart.
		let mut state = reread(&state);
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 5_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::NoOp);

		// The same HTLC ID in another channel is a different forward.
		let other_channel_htlc =
			InboundHTLCLocator { channel_id: ChannelId([31; 32]), ..payer_htlc(0) };
		let outcome = state.payment_forwarded(&[other_channel_htlc], 5_000_000).unwrap();
		assert_eq!(
			outcome,
			PaymentForwardedOutcome::Completed(ForwardHTLCsAction(channel_id, Vec::new()))
		);
	}

	#[test]
	fn test_forward_with_several_inbound_htlcs_is_credited_once() {
		let channel_id = ChannelId([44; 32]);
		let trampoline_htlcs = [payer_htlc(0), payer_htlc(1)];
		let reordered_htlcs = [payer_htlc(1), payer_htlc(0)];
		for repeated_htlcs in [&trampoline_htlcs, &reordered_htlcs] {
			let mut state = forwarding(channel_id, Vec::new());
			let outcome = state.payment_forwarded(&trampoline_htlcs, 5_000_000).unwrap();
			assert_eq!(outcome, PaymentForwardedOutcome::Partial);
			let outcome = state.payment_forwarded(repeated_htlcs, 5_000_000).unwrap();
			assert_eq!(outcome, PaymentForwardedOutcome::NoOp);
			let outcome = state.payment_forwarded(&[payer_htlc(2)], 5_000_000).unwrap();
			assert!(matches!(outcome, PaymentForwardedOutcome::Completed(..)));
		}
	}

	#[test]
	fn test_repeated_forward_is_credited_once_across_replacement_payment() {
		let channel_id = ChannelId([44; 32]);
		let mut state = forwarding(channel_id, Vec::new());
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 5_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		assert!(state.htlc_handling_failed(&None, &[], |_| false).unwrap().forward.is_none());
		assert!(matches!(state, OutboundJITChannelState::PendingPayment { .. }));

		let mut state = reread(&state);
		let (_, action) = state
			.htlc_intercepted(&test_opening_fee_params(), &None, replacement_htlc(), |_| true)
			.unwrap();
		assert!(matches!(action, Some(HTLCInterceptedAction::ForwardPayment(..))));

		for _ in 0..2 {
			let outcome = state.payment_forwarded(&[payer_htlc(0)], 5_000_000).unwrap();
			assert_eq!(
				outcome,
				PaymentForwardedOutcome::NoOp,
				"A forward of the failed payment counts once"
			);
		}
		let outcome = state.payment_forwarded(&[payer_htlc(1)], 5_000_000).unwrap();
		assert!(matches!(outcome, PaymentForwardedOutcome::Completed(..)));
	}

	#[test]
	fn test_report_without_skimmed_fee_does_not_mask_fee() {
		let channel_id = ChannelId([44; 32]);
		let mut state = forwarding(channel_id, Vec::new());
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 0).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::NoOp);
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 10_000_000).unwrap();
		assert!(
			matches!(outcome, PaymentForwardedOutcome::Completed(..)),
			"The fee must be credited once it is reported, got {:?}",
			outcome
		);
	}

	#[test]
	fn test_replacement_payment_only_pays_outstanding_fee() {
		let channel_id = ChannelId([44; 32]);
		let params = test_opening_fee_params();

		// The replacement is already queued when the first payment fails.
		let mut state = forwarding(channel_id, Vec::new());
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 4_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		let (_, action) =
			state.htlc_intercepted(&params, &None, replacement_htlc(), |_| true).unwrap();
		assert!(action.is_none());
		let transition = state.htlc_handling_failed(&None, &[], |_| true).unwrap();
		let ForwardPaymentAction(_, fee_payment) = transition.forward.unwrap();
		assert_eq!(fee_payment.opening_fee_msat, 6_000_000, "Only the outstanding fee is skimmed");
		let outcome = state.payment_forwarded(&[payer_htlc(1)], 6_000_000).unwrap();
		assert!(matches!(outcome, PaymentForwardedOutcome::Completed(..)));

		// The replacement only arrives after the first payment failed.
		let mut state = forwarding(channel_id, Vec::new());
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 4_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		assert!(state.htlc_handling_failed(&None, &[], |_| true).unwrap().forward.is_none());
		let mut state = reread(&state);
		match state.htlc_intercepted(&params, &None, replacement_htlc(), |_| true).unwrap() {
			(_, Some(HTLCInterceptedAction::ForwardPayment(_, fee_payment, _))) => {
				assert_eq!(fee_payment.opening_fee_msat, 6_000_000)
			},
			other => panic!("Expected the replacement to be forwarded, got {:?}", other),
		}
		let outcome = state.payment_forwarded(&[payer_htlc(1)], 6_000_000).unwrap();
		assert!(matches!(outcome, PaymentForwardedOutcome::Completed(..)));
	}

	#[test]
	fn test_fee_of_failed_payment_is_collected_while_awaiting_replacement() {
		let channel_id = ChannelId([44; 32]);
		let mut state = forwarding(channel_id, Vec::new());
		assert!(state.htlc_handling_failed(&None, &[], |_| true).unwrap().forward.is_none());
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 4_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial, "A late claim is accepted");
		let outcome = state.payment_forwarded(&[payer_htlc(0)], 4_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::NoOp);
		assert!(matches!(state, OutboundJITChannelState::PendingPayment { .. }));

		// Once the fee is collected, HTLCs that are too small to pay it are released.
		let held = InterceptedHTLC { expected_outbound_amount_msat: 1, ..replacement_htlc() };
		let (_, action) = state
			.htlc_intercepted(&test_opening_fee_params(), &None, held.clone(), |_| true)
			.unwrap();
		assert!(action.is_none());
		let outcome = state.payment_forwarded(&[payer_htlc(1)], 6_000_000).unwrap();
		assert_eq!(
			outcome,
			PaymentForwardedOutcome::Completed(ForwardHTLCsAction(channel_id, vec![held]))
		);
		assert!(matches!(state, OutboundJITChannelState::PaymentForwarded { .. }));
	}

	#[test]
	fn test_late_report_without_fee_keeps_the_claim_awaited() {
		let channel_id = ChannelId([44; 32]);
		let id = |htlc_id| payer_htlc(htlc_id).intercept_id().unwrap();
		let mut state = forwarding(channel_id, vec![id(1), id(2)]);
		let transition = state.htlc_handling_failed(&None, &[id(2)], |_| false).unwrap();
		assert!(transition.forward.is_none());
		assert_eq!(state.awaiting_claim_htlcs_over(channel_id), &[id(1)][..]);

		let outcome = state.payment_forwarded(&[payer_htlc(1)], 0).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::NoOp);
		assert_eq!(state.awaiting_claim_htlcs_over(channel_id), &[id(1)][..]);

		let outcome = state.payment_forwarded(&[payer_htlc(1)], 4_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		assert!(state.awaiting_claim_htlcs_over(channel_id).is_empty());
		match &state {
			OutboundJITChannelState::PendingPayment { payment_queue, .. } => {
				assert_eq!(payment_queue.collected_fee_msat(), 4_000_000)
			},
			other => panic!("Expected PendingPayment, got {:?}", other),
		}
	}

	#[test]
	fn late_claims_of_a_failed_fee_payment_reach_its_buy_but_failures_do_not() {
		let channel_id = ChannelId([44; 32]);
		let (intercept_scid, legacy_intercept_scid) = (42, 45);
		let mut entry = pending_open_entry(None);
		entry.user_channel_id = 43;
		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(intercept_scid, entry);
		let id = |htlc_id| payer_htlc(htlc_id).intercept_id().unwrap();
		let matched = |peer_state: &PeerState, htlc_id| {
			peer_state.match_fee_payment(channel_id, &[payer_htlc(htlc_id)])
		};
		fn state(peer_state: &mut PeerState) -> &mut OutboundJITChannelState {
			&mut peer_state.outbound_channels_by_intercept_scid.get_mut(&42).unwrap().state
		}

		// Part 1 of a fee payment is first reported without its fee, then part 2 fails.
		*state(&mut peer_state) = forwarding(channel_id, vec![id(1), id(2)]);
		let outcome = state(&mut peer_state).payment_forwarded(&[payer_htlc(1)], 0).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		let transition =
			state(&mut peer_state).htlc_handling_failed(&None, &[id(2)], |_| false).unwrap();
		assert!(transition.forward.is_none());
		let restarted = reread(state(&mut peer_state));
		*state(&mut peer_state) = restarted;
		match state(&mut peer_state) {
			OutboundJITChannelState::PendingPayment { payment_queue, .. } => {
				assert_eq!(payment_queue.awaiting_claim_htlcs(), &[id(1)][..])
			},
			other => panic!("Expected PendingPayment, got {:?}", other),
		}

		// A replacement payment is forwarded, and a buy from before HTLCs were recorded forwards
		// its own over the same channel.
		let replacement = InterceptedHTLC { intercept_id: id(9), ..replacement_htlc() };
		let (_, action) = state(&mut peer_state)
			.htlc_intercepted(&test_opening_fee_params(), &None, replacement, |_| true)
			.unwrap();
		assert!(matches!(action, Some(HTLCInterceptedAction::ForwardPayment(..))));
		let mut legacy = pending_open_entry(None);
		legacy.state = forwarding(channel_id, Vec::new());
		peer_state.insert_outbound_channel(legacy_intercept_scid, legacy);

		// Part 1's report with its fee reaches the buy, and is credited towards the opening fee.
		assert_eq!(matched(&peer_state, 1), Some(FeePaymentMatch::AwaitingClaim(intercept_scid)));
		assert_eq!(peer_state.fee_payment_buy_scid(channel_id, &[payer_htlc(1)]), None);
		assert_eq!(matched(&peer_state, 9), Some(FeePaymentMatch::Current(intercept_scid)));
		let outcome =
			state(&mut peer_state).payment_forwarded(&[payer_htlc(1)], 4_000_000).unwrap();
		assert_eq!(outcome, PaymentForwardedOutcome::Partial);
		match state(&mut peer_state) {
			OutboundJITChannelState::PendingPaymentForward { payment_queue, .. } => {
				assert_eq!(payment_queue.collected_fee_msat(), 4_000_000);
				assert!(payment_queue.awaiting_claim_htlcs().is_empty());
			},
			other => panic!("Expected PendingPaymentForward, got {:?}", other),
		}

		// Once claimed, part 1 is no longer awaited, and an HTLC nobody records falls back to the
		// buy from before HTLCs were recorded.
		assert_eq!(matched(&peer_state, 1), Some(FeePaymentMatch::Current(legacy_intercept_scid)));
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_reject_buy_request_codes_wire_format_and_variable_amount_guard() {
		use alloc::collections::VecDeque;
		use lightning::ln::functional_test_utils::*;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		let chanmon_cfgs = create_chanmon_cfgs(2);
		let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
		let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[None, None]);
		let nodes = create_network(2, &node_cfgs, &node_chanmgrs);

		let client_node_id = nodes[1].node.get_our_node_id();
		let unknown_node_id = nodes[0].node.get_our_node_id();
		let promise_secret = [77; 32];
		let valid_until = LSPSDateTime::from_str("2099-01-01T00:00:00Z").unwrap();
		let opening_fee_params = LSPS2RawOpeningFeeParams {
			min_fee_msat: 100_000,
			proportional: 10_000,
			valid_until,
			min_lifetime: 1000,
			max_client_to_self_delay: 144,
			min_payment_size_msat: 1_000_000,
			max_payment_size_msat: 100_000_000,
		}
		.into_opening_fee_params(&promise_secret, &client_node_id);

		let notifier = Arc::new(Notifier::new());
		let pending_messages = Arc::new(MessageQueue::new(Arc::clone(&notifier)));
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let pending_events =
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), Arc::clone(&notifier)));
		let handler = LSPS2ServiceHandler::new(
			new_hash_map(),
			Arc::clone(&pending_messages),
			pending_events,
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret },
		)
		.unwrap();
		let sync_handler = LSPS2ServiceHandlerSync::from_inner(&handler);

		let enqueue_buy = |req_id: &str, payment_size_msat: Option<u64>| {
			let msg = LSPS2Message::Request(
				LSPSRequestId(req_id.to_string()),
				LSPS2Request::Buy(LSPS2BuyRequest {
					opening_fee_params: opening_fee_params.clone(),
					payment_size_msat,
				}),
			);
			handler.handle_message(msg, &client_node_id).unwrap();
		};
		let pop_one_msg = || {
			let mut msgs = pending_messages.get_and_clear_pending_msgs();
			assert_eq!(msgs.len(), 1);
			msgs.remove(0)
		};

		for (req_id, reason, expected_code, expected_msg) in [
			(
				"buy-1",
				LSPS2BuyRejectionReason::ClientRejected {
					message: "no confirmed coins".to_string(),
				},
				LSPS0_CLIENT_REJECTED_ERROR_CODE,
				"no confirmed coins",
			),
			(
				"buy-202",
				LSPS2BuyRejectionReason::PaymentSizeTooSmall { message: "too small".to_string() },
				LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_SMALL_ERROR_CODE,
				"too small",
			),
			(
				"buy-203",
				LSPS2BuyRejectionReason::PaymentSizeTooLarge { message: "too large".to_string() },
				LSPS2_BUY_REQUEST_PAYMENT_SIZE_TOO_LARGE_ERROR_CODE,
				"too large",
			),
		] {
			enqueue_buy(req_id, Some(10_000_000));
			sync_handler
				.reject_buy_request(&client_node_id, LSPSRequestId(req_id.to_string()), reason)
				.unwrap();

			let (peer, msg) = pop_one_msg();
			assert_eq!(peer, client_node_id);
			let wire = serde_json::to_string(&msg).unwrap();
			assert!(!wire.contains("\"data\""), "wire JSON must omit null data: {}", wire);
			match msg {
				LSPSMessage::LSPS2(LSPS2Message::Response(
					id,
					LSPS2Response::BuyError(LSPSResponseError { code, message, data }),
				)) => {
					assert_eq!(id, LSPSRequestId(req_id.to_string()));
					assert_eq!(code, expected_code);
					assert_eq!(message, expected_msg);
					assert_eq!(data, None);
				},
				other => panic!("expected LSPS2 BuyError, got {:?}", other),
			}

			assert!(matches!(
				sync_handler.reject_buy_request(
					&client_node_id,
					LSPSRequestId(req_id.to_string()),
					LSPS2BuyRejectionReason::ClientRejected { message: "again".to_string() },
				),
				Err(APIError::APIMisuseError { .. })
			));
		}

		enqueue_buy("buy-var", None);
		for disallowed in [
			LSPS2BuyRejectionReason::PaymentSizeTooSmall { message: "small".to_string() },
			LSPS2BuyRejectionReason::PaymentSizeTooLarge { message: "large".to_string() },
		] {
			assert!(matches!(
				handler.reject_buy_request(
					&client_node_id,
					LSPSRequestId("buy-var".to_string()),
					disallowed,
				),
				Err(APIError::APIMisuseError { .. })
			));
			assert!(pending_messages.get_and_clear_pending_msgs().is_empty());
		}
		handler
			.reject_buy_request(
				&client_node_id,
				LSPSRequestId("buy-var".to_string()),
				LSPS2BuyRejectionReason::ClientRejected { message: "pool busy".to_string() },
			)
			.unwrap();
		let (_, var_msg) = pop_one_msg();
		let var_wire = serde_json::to_string(&var_msg).unwrap();
		assert!(!var_wire.contains("\"data\""), "wire JSON must omit null data: {}", var_wire);
		assert!(matches!(
			var_msg,
			LSPSMessage::LSPS2(LSPS2Message::Response(
				_,
				LSPS2Response::BuyError(LSPSResponseError {
					code: LSPS0_CLIENT_REJECTED_ERROR_CODE,
					data: None,
					..
				}),
			))
		));

		handler
			.handle_message(
				LSPS2Message::Request(
					LSPSRequestId("get-info-1".to_string()),
					LSPS2Request::GetInfo(LSPS2GetInfoRequest { token: None }),
				),
				&client_node_id,
			)
			.unwrap();
		assert!(matches!(
			handler.reject_buy_request(
				&client_node_id,
				LSPSRequestId("get-info-1".to_string()),
				LSPS2BuyRejectionReason::ClientRejected { message: "wrong kind".to_string() },
			),
			Err(APIError::APIMisuseError { .. })
		));
		handler
			.invalid_token_provided(&client_node_id, LSPSRequestId("get-info-1".to_string()))
			.unwrap();
		let _ = pop_one_msg();

		assert!(matches!(
			handler.reject_buy_request(
				&unknown_node_id,
				LSPSRequestId("missing".to_string()),
				LSPS2BuyRejectionReason::ClientRejected { message: "unknown".to_string() },
			),
			Err(APIError::APIMisuseError { .. })
		));
		#[cfg(debug_assertions)]
		handler.verify_pending_request_counter();
	}

	#[cfg(all(feature = "std", feature = "time"))]
	#[test]
	fn test_live_paid_buy_ids_atomic_across_splice_transitions() {
		use alloc::collections::VecDeque;
		use lightning::events::Event;
		use lightning::ln::channelmanager::PaymentId;
		use lightning::ln::functional_test_utils::*;
		use lightning::ln::msgs::{BaseMessageHandler, ChannelMessageHandler};
		use lightning::ln::outbound_payment::RecipientOnionFields;
		use lightning::routing::gossip::RoutingFees;
		use lightning::routing::router::{
			PaymentParameters, RouteHint, RouteHintHop, RouteParameters,
		};
		use lightning::util::config::HTLCInterceptionFlags;
		use lightning::util::persist::KVStoreSyncWrapper;
		use lightning::util::test_utils::TestStore;
		use lightning::util::wakers::Notifier;

		let chanmon_cfgs = create_chanmon_cfgs(3);
		let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
		let mut service_cfg = test_default_channel_config();
		service_cfg.htlc_interception_flags = HTLCInterceptionFlags::ToInterceptSCIDs as u8;
		let node_chanmgrs = create_node_chanmgrs(3, &node_cfgs, &[Some(service_cfg), None, None]);
		let nodes = create_network(3, &node_cfgs, &node_chanmgrs);

		let service_node_id = nodes[0].node.get_our_node_id();
		let client_node_id = nodes[1].node.get_our_node_id();
		let payer_node_id = nodes[2].node.get_our_node_id();

		create_announced_chan_between_nodes_with_value(&nodes, 2, 0, 1_000_000, 0);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 100_000_000);
		let height_diff = nodes[0].best_block_info().1 - nodes[2].best_block_info().1;
		if height_diff > 0 {
			connect_blocks(&nodes[2], height_diff);
		}

		let valid_until = LSPSDateTime::from_str("2099-01-01T00:00:00Z").unwrap();
		let params = LSPS2OpeningFeeParams {
			min_fee_msat: 100_000,
			proportional: 10_000,
			valid_until,
			min_lifetime: 1000,
			max_client_to_self_delay: 144,
			min_payment_size_msat: 1_000_000,
			max_payment_size_msat: 100_000_000,
			promise: "promise".to_string(),
		};

		let scid_1 = nodes[0].node.get_intercept_scid();
		let scid_2 = nodes[0].node.get_intercept_scid();
		let mut peer_state = PeerState::new();
		peer_state.insert_outbound_channel(
			scid_1,
			OutboundJITChannel::new(Some(10_000_000), params.clone(), 201, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(201, scid_1);
		peer_state.insert_outbound_channel(
			scid_2,
			OutboundJITChannel::new(Some(10_000_000), params, 202, false),
		);
		peer_state.intercept_scid_by_user_channel_id.insert(202, scid_2);

		let mut per_peer_state = new_hash_map();
		per_peer_state.insert(client_node_id, Mutex::new(peer_state));
		let notifier = Arc::new(Notifier::new());
		let kv_store = Arc::new(KVStoreSyncWrapper(Arc::new(TestStore::new(false))));
		let handler = LSPS2ServiceHandler::new(
			per_peer_state,
			Arc::new(MessageQueue::new(Arc::clone(&notifier))),
			Arc::new(EventQueue::new(VecDeque::new(), Arc::clone(&kv_store), notifier)),
			nodes[0].node,
			kv_store,
			nodes[0].tx_broadcaster,
			LSPS2ServiceConfig { promise_secret: [55; 32] },
		)
		.unwrap();
		let sync_handler = LSPS2ServiceHandlerSync::from_inner(&handler);

		let send_to_intercept = |scid: u64, amount_msat: u64| {
			let (payment_hash, payment_secret, _) = nodes[1]
				.node
				.create_inbound_payment(Some(amount_msat), 7200, Some(TEST_FINAL_CLTV as u16), None)
				.unwrap();
			let route_hint = RouteHint(vec![RouteHintHop {
				src_node_id: service_node_id,
				short_channel_id: scid,
				fees: RoutingFees { base_msat: 0, proportional_millionths: 0 },
				cltv_expiry_delta: 144,
				htlc_minimum_msat: None,
				htlc_maximum_msat: None,
			}]);
			let payment_params = PaymentParameters::from_node_id(client_node_id, TEST_FINAL_CLTV)
				.with_route_hints(vec![route_hint])
				.unwrap()
				.with_bolt11_features(nodes[1].node.bolt11_invoice_features())
				.unwrap();
			let route_params = RouteParameters::from_payment_params_and_value(
				payment_params,
				amount_msat,
			);
			let route = get_route(&nodes[2], &route_params).unwrap();
			nodes[2]
				.node
				.send_payment_with_route(
					route,
					payment_hash,
					RecipientOnionFields::secret_only(payment_secret, amount_msat),
					PaymentId(payment_hash.0),
				)
				.unwrap();
			check_added_monitors(&nodes[2], 1);
			let ev = SendEvent::from_node(&nodes[2]);
			nodes[0].node.handle_update_add_htlc(payer_node_id, &ev.msgs[0]);
			do_commitment_signed_dance(&nodes[0], &nodes[2], &ev.commitment_msg, false, true);
			nodes[0].node.process_pending_htlc_forwards();
			match nodes[0].node.get_and_clear_pending_events().remove(0) {
				Event::HTLCIntercepted {
					intercept_id,
					expected_outbound_amount_msat,
					inbound_amount_msat,
					..
				} => (intercept_id, payment_hash, expected_outbound_amount_msat, inbound_amount_msat),
				other => panic!("expected HTLCIntercepted, got {:?}", other),
			}
		};

		let (id1, hash1, out1, in1) = send_to_intercept(scid_1, 10_000_000);
		let (id2, hash2, out2, in2) = send_to_intercept(scid_2, 10_000_000);
		sync_handler.htlc_intercepted(scid_1, id1, out1, hash1, in1).unwrap();
		sync_handler.htlc_intercepted(scid_2, id2, out2, hash2, in2).unwrap();

		let snap = sync_handler.live_paid_buy_ids();
		assert!(snap.awaiting_channel.contains(&201));
		assert!(snap.awaiting_channel.contains(&202));
		assert!(snap.unnegotiated_splices.is_empty());

		sync_handler.splice_initiated(&client_node_id, 201, &chan_id, 1001).unwrap();
		let snap = sync_handler.live_paid_buy_ids();
		assert!(!snap.awaiting_channel.contains(&201));
		assert!(snap.awaiting_channel.contains(&202));
		assert!(snap.unnegotiated_splices.contains(&201));
		assert_eq!(snap.unnegotiated_splices.len(), 1);

		sync_handler.splice_abandoned(&client_node_id, &chan_id, Some(1001)).unwrap();
		let snap = sync_handler.live_paid_buy_ids();
		assert!(snap.awaiting_channel.contains(&201));
		assert!(snap.awaiting_channel.contains(&202));
		assert!(snap.unnegotiated_splices.is_empty());

		let done = core::sync::atomic::AtomicBool::new(false);
		let mut snapshots = 0usize;
		std::thread::scope(|s| {
			struct SetDoneOnDrop<'a>(&'a core::sync::atomic::AtomicBool);
			impl Drop for SetDoneOnDrop<'_> {
				fn drop(&mut self) {
					self.0.store(true, Ordering::Release);
				}
			}

			let done_ref = &done;
			let handler_ref = &handler;
			s.spawn(move || {
				let _guard = SetDoneOnDrop(done_ref);
				let sync_w = LSPS2ServiceHandlerSync::from_inner(handler_ref);
				for i in 0..50u128 {
					let splice_id = 2000 + i;
					sync_w.splice_initiated(&client_node_id, 201, &chan_id, splice_id).unwrap();
					sync_w.splice_abandoned(&client_node_id, &chan_id, Some(splice_id)).unwrap();
				}
			});

			while !done.load(Ordering::Acquire) || snapshots == 0 {
				let snap = sync_handler.live_paid_buy_ids();
				snapshots += 1;
				let in_awaiting = snap.awaiting_channel.contains(&201);
				let in_unneg = snap.unnegotiated_splices.contains(&201);
				assert!(
					in_awaiting ^ in_unneg,
					"buy 201 must be in exactly one set: awaiting={} unnegotiated={}",
					in_awaiting,
					in_unneg
				);
				assert!(snap.awaiting_channel.contains(&202));
			}
		});
		assert!(snapshots > 0);

		sync_handler.splice_initiated(&client_node_id, 201, &chan_id, 3001).unwrap();
		sync_handler.splice_negotiated(&client_node_id, &chan_id, Some(3001)).unwrap();
		let snap = sync_handler.live_paid_buy_ids();
		assert!(!snap.awaiting_channel.contains(&201));
		assert!(!snap.unnegotiated_splices.contains(&201));
		assert!(snap.awaiting_channel.contains(&202));

		nodes[0].node.fail_intercepted_htlc(id2).unwrap();
		let snap = sync_handler.live_paid_buy_ids();
		assert!(snap.awaiting_channel.is_empty());
		assert!(snap.unnegotiated_splices.is_empty());

		nodes[0].node.fail_intercepted_htlc(id1).unwrap();
		let _ = nodes[0].node.get_and_clear_pending_events();
		nodes[0].node.process_pending_htlc_forwards();
		check_added_monitors(&nodes[0], 1);
		let fail_u = get_htlc_update_msgs(&nodes[0], &payer_node_id);
		for fail in &fail_u.update_fail_htlcs {
			nodes[2].node.handle_update_fail_htlc(service_node_id, fail);
		}
		do_commitment_signed_dance(&nodes[2], &nodes[0], &fail_u.commitment_signed, false, false);
		let _ = nodes[2].node.get_and_clear_pending_events();
		let _ = nodes[0].node.get_and_clear_pending_msg_events();
	}
}
