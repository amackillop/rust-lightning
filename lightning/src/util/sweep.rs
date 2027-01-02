// This file is licensed under the Apache License, Version 2.0 <LICENSE-APACHE
// or http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your option.
// You may not use this file except in accordance with one or both of these
// licenses.

//! This module contains an [`OutputSweeper`] utility that keeps track of
//! [`SpendableOutputDescriptor`]s, i.e., persists them in a given [`KVStoreSync`] and regularly retries
//! sweeping them.

use crate::chain::chaininterface::{
	fee_for_weight, BroadcasterInterface, ConfirmationTarget, FeeEstimator, TransactionType,
	FEERATE_FLOOR_SATS_PER_KW, INCREMENTAL_RELAY_FEE_SAT_PER_1000_WEIGHT,
};
use crate::chain::channelmonitor::{ANTI_REORG_DELAY, ARCHIVAL_DELAY_BLOCKS};
use crate::chain::{self, BlockLocator, Confirm, Filter, Listen, WatchedOutput};
use crate::io;
use crate::ln::chan_utils::SEGWIT_MARKER_FLAG_WEIGHT;
use crate::ln::msgs::DecodeError;
use crate::ln::types::ChannelId;
use crate::prelude::*;
use crate::sign::{
	ChangeDestinationSource, ChangeDestinationSourceSync, ChangeDestinationSourceSyncWrapper,
	OutputSpender, SpendableOutputDescriptor,
};
use crate::sync::Mutex;
use crate::util::logger::Logger;
use crate::util::persist::{
	KVStore, KVStoreSync, KVStoreSyncWrapper, OUTPUT_SWEEPER_PERSISTENCE_KEY,
	OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE, OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
};
use crate::util::ser::{Readable, ReadableArgs, Writeable};
use crate::{log_debug, log_error};

use bitcoin::block::Header;
use bitcoin::consensus::encode::VarInt;
use bitcoin::constants::WITNESS_SCALE_FACTOR;
use bitcoin::hashes::Hash as _;
use bitcoin::locktime::absolute::LockTime;
use bitcoin::policy::MAX_STANDARD_TX_WEIGHT;
use bitcoin::secp256k1::{PublicKey, Secp256k1};
use bitcoin::{Amount, BlockHash, Script, ScriptBuf, Transaction, Txid, WPubkeyHash};

use core::fmt;
use core::future::Future;
use core::ops::Deref;
use core::pin::{pin, Pin};
use core::sync::atomic::{AtomicBool, Ordering};
use core::task;

use super::async_poll::dummy_waker;

/// The number of blocks we wait before we prune the tracked spendable outputs.
pub const PRUNE_DELAY_BLOCKS: u32 = ARCHIVAL_DELAY_BLOCKS + ANTI_REORG_DELAY;

/// Error returned when constructing a [`SweepFeePercent`] outside `1..=99`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidSweepFeePercent(pub u8);

impl fmt::Display for InvalidSweepFeePercent {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "invalid sweep fee percent {}: must be in 1..=99", self.0)
	}
}

/// Validated maximum fee share for a fresh sweep batch, as a whole percent in `1..=99`.
///
/// Rejects `0` and `>= 100` in [`Self::new`] instead of clamping.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SweepFeePercent(u8);

impl SweepFeePercent {
	/// Constructs a [`SweepFeePercent`] if `percent` is in `1..=99`.
	pub const fn new(percent: u8) -> Result<Self, InvalidSweepFeePercent> {
		if percent >= 1 && percent <= 99 {
			Ok(Self(percent))
		} else {
			Err(InvalidSweepFeePercent(percent))
		}
	}

	/// Returns the validated percentage in `1..=99`.
	pub const fn as_u8(self) -> u8 {
		self.0
	}
}

/// Policy bounding the fees an [`OutputSweeper`] will pay for automatic sweeps.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SweepFeePolicy {
	/// Maximum feerate in satoshis per 1,000 weight units. Values below
	/// [`FEERATE_FLOOR_SATS_PER_KW`] are raised to the floor.
	///
	/// When `ConfirmationTarget::OutputSpendingFee` exceeds this limit:
	/// - unbroadcast (`PendingInitialBroadcast`) and orphaned (`PendingFirstConfirmation`
	///   with a partial or unusable `latest_spending_tx`) outputs are deferred until fees fall;
	/// - live already-broadcast (`PendingFirstConfirmation`) batches are bumped up to this
	///   limit and rebroadcast unchanged once at or above it.
	pub max_feerate_sat_per_1000_weight: Option<u32>,
	/// Maximum share of a fresh sweep batch's total input value its fee may consume (`1..=99`%).
	///
	/// Applies only to fresh (`PendingInitialBroadcast`) and orphaned resample batches;
	/// live already-broadcast batches preserve their input set for BIP 125 replacement.
	pub max_fee_percent: Option<SweepFeePercent>,
}

/// In-memory reason an unbroadcast or orphaned tracked output was not selected for sweeping
/// under the current [`SweepFeePolicy`] and fee estimate. Never persisted in TLV.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SweepHoldReason {
	/// `ConfirmationTarget::OutputSpendingFee` exceeds
	/// [`SweepFeePolicy::max_feerate_sat_per_1000_weight`].
	FeeRateOverLimit {
		/// Estimated feerate in sat/kWu, floored at [`FEERATE_FLOOR_SATS_PER_KW`].
		estimate_sat_per_1000_weight: u32,
		/// Active feerate cap in sat/kWu, floored at [`FEERATE_FLOOR_SATS_PER_KW`].
		max_sat_per_1000_weight: u32,
	},
	/// Output's marginal fee or fresh batch fee exceeds [`SweepFeePolicy::max_fee_percent`].
	///
	/// `fee_sat` is always the standalone 1-input sweep fee so it stays monotonic across steps.
	FeeShareOverLimit {
		/// Standalone 1-input sweep fee in satoshis for this output.
		fee_sat: u64,
		/// Active maximum fee share limit.
		max_percent: SweepFeePercent,
	},
	/// Output's marginal fee is `>=` its own value, or a fresh batch within `max_fee_percent`
	/// would yield a net output below `destination.minimal_non_dust()`.
	///
	/// `fee_sat` is always the standalone 1-input sweep fee.
	Uneconomic {
		/// Standalone 1-input sweep fee in satoshis for this output.
		fee_sat: u64,
	},
}

/// The state of a spendable output currently tracked by an [`OutputSweeper`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrackedSpendableOutput {
	/// The tracked output descriptor.
	pub descriptor: SpendableOutputDescriptor,
	/// The channel this output belongs to.
	///
	/// Will be `None` if no `channel_id` was given to [`OutputSweeper::track_spendable_outputs`]
	pub channel_id: Option<ChannelId>,
	/// The `node_id` of the channel counterparty.
	///
	/// Will be `None` if no `counterparty_node_id` was given to
	/// [`OutputSweeper::track_spendable_outputs`].
	///
	/// This will be `None` for outputs tracked with LDK 0.2 and prior.
	pub counterparty_node_id: Option<PublicKey>,
	/// The current status of the output spend.
	pub status: OutputSpendStatus,
}

impl TrackedSpendableOutput {
	fn to_watched_output(&self, cur_hash: BlockHash) -> WatchedOutput {
		let block_hash = self.status.first_broadcast_hash().or(Some(cur_hash));
		match &self.descriptor {
			SpendableOutputDescriptor::StaticOutput { outpoint, output, channel_keys_id: _ } => {
				WatchedOutput {
					block_hash,
					outpoint: *outpoint,
					script_pubkey: output.script_pubkey.clone(),
				}
			},
			SpendableOutputDescriptor::DelayedPaymentOutput(output) => WatchedOutput {
				block_hash,
				outpoint: output.outpoint,
				script_pubkey: output.output.script_pubkey.clone(),
			},
			SpendableOutputDescriptor::StaticPaymentOutput(output) => WatchedOutput {
				block_hash,
				outpoint: output.outpoint,
				script_pubkey: output.output.script_pubkey.clone(),
			},
		}
	}

	/// Returns whether the output is spent in the given transaction.
	pub fn is_spent_in(&self, tx: &Transaction) -> bool {
		let prev_outpoint = self.descriptor.spendable_outpoint().into_bitcoin_outpoint();
		tx.input.iter().any(|input| input.previous_output == prev_outpoint)
	}
}

impl_writeable_tlv_based!(TrackedSpendableOutput, {
	(0, descriptor, required),
	(2, channel_id, option),
	(3, counterparty_node_id, option),
	(4, status, required),
});

/// The current status of the output spend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OutputSpendStatus {
	/// The output is tracked but an initial spending transaction hasn't been generated and
	/// broadcasted yet.
	PendingInitialBroadcast {
		/// The height at which we will first generate and broadcast a spending transaction.
		delayed_until_height: Option<u32>,
	},
	/// A transaction spending the output has been broadcasted but is pending its first confirmation on-chain.
	PendingFirstConfirmation {
		/// The hash of the chain tip when we first broadcast a transaction spending this output.
		first_broadcast_hash: BlockHash,
		/// The best height when we last broadcast a transaction spending this output.
		latest_broadcast_height: u32,
		/// The transaction spending this output we last broadcasted.
		latest_spending_tx: Transaction,
	},
	/// A transaction spending the output has been confirmed on-chain but will be tracked until it
	/// reaches at least [`PRUNE_DELAY_BLOCKS`] confirmations to ensure [`Event::SpendableOutputs`]
	/// stemming from lingering [`ChannelMonitor`]s can safely be replayed.
	///
	/// [`Event::SpendableOutputs`]: crate::events::Event::SpendableOutputs
	/// [`ChannelMonitor`]: crate::chain::channelmonitor::ChannelMonitor
	PendingThresholdConfirmations {
		/// The hash of the chain tip when we first broadcast a transaction spending this output.
		first_broadcast_hash: BlockHash,
		/// The best height when we last broadcast a transaction spending this output.
		latest_broadcast_height: u32,
		/// The transaction spending this output we saw confirmed on-chain.
		latest_spending_tx: Transaction,
		/// The height at which the spending transaction was confirmed.
		confirmation_height: u32,
		/// The hash of the block in which the spending transaction was confirmed.
		confirmation_hash: BlockHash,
	},
}

impl OutputSpendStatus {
	fn broadcast(&mut self, cur_hash: BlockHash, cur_height: u32, latest_spending_tx: Transaction) {
		match self {
			Self::PendingInitialBroadcast { delayed_until_height } => {
				if let Some(delayed_until_height) = delayed_until_height {
					debug_assert!(
						cur_height >= *delayed_until_height,
						"We should never broadcast before the required height is reached."
					);
				}
				*self = Self::PendingFirstConfirmation {
					first_broadcast_hash: cur_hash,
					latest_broadcast_height: cur_height,
					latest_spending_tx,
				};
			},
			Self::PendingFirstConfirmation { first_broadcast_hash, .. } => {
				*self = Self::PendingFirstConfirmation {
					first_broadcast_hash: *first_broadcast_hash,
					latest_broadcast_height: cur_height,
					latest_spending_tx,
				};
			},
			Self::PendingThresholdConfirmations { .. } => {
				debug_assert!(false, "We should never rebroadcast confirmed transactions.");
			},
		}
	}

	fn confirmed<L: Logger>(
		&mut self, confirmation_hash: BlockHash, confirmation_height: u32,
		latest_spending_tx: Transaction, logger: &L,
	) {
		match self {
			Self::PendingInitialBroadcast { .. } => {
				log_debug!(
					logger,
					"Tracked spendable output confirmed externally in {} at height {} before initial broadcast",
					latest_spending_tx.compute_txid(),
					confirmation_height,
				);
				*self = Self::PendingThresholdConfirmations {
					first_broadcast_hash: confirmation_hash,
					latest_broadcast_height: confirmation_height,
					latest_spending_tx,
					confirmation_height,
					confirmation_hash,
				};
			},
			Self::PendingFirstConfirmation {
				first_broadcast_hash,
				latest_broadcast_height,
				..
			} => {
				*self = Self::PendingThresholdConfirmations {
					first_broadcast_hash: *first_broadcast_hash,
					latest_broadcast_height: *latest_broadcast_height,
					latest_spending_tx,
					confirmation_height,
					confirmation_hash,
				};
			},
			Self::PendingThresholdConfirmations {
				first_broadcast_hash,
				latest_broadcast_height,
				..
			} => {
				*self = Self::PendingThresholdConfirmations {
					first_broadcast_hash: *first_broadcast_hash,
					latest_broadcast_height: *latest_broadcast_height,
					latest_spending_tx,
					confirmation_height,
					confirmation_hash,
				};
			},
		}
	}

	fn unconfirmed(&mut self) {
		match self {
			Self::PendingInitialBroadcast { .. } => {
				debug_assert!(
					false,
					"We should only mark a spend as unconfirmed if it used to be confirmed."
				);
			},
			Self::PendingFirstConfirmation { .. } => {
				debug_assert!(
					false,
					"We should only mark a spend as unconfirmed if it used to be confirmed."
				);
			},
			Self::PendingThresholdConfirmations {
				first_broadcast_hash,
				latest_broadcast_height,
				latest_spending_tx,
				..
			} => {
				*self = Self::PendingFirstConfirmation {
					first_broadcast_hash: *first_broadcast_hash,
					latest_broadcast_height: *latest_broadcast_height,
					latest_spending_tx: latest_spending_tx.clone(),
				};
			},
		}
	}

	fn is_delayed(&self, cur_height: u32) -> bool {
		match self {
			Self::PendingInitialBroadcast { delayed_until_height } => {
				delayed_until_height.is_some_and(|req_height| cur_height < req_height)
			},
			Self::PendingFirstConfirmation { .. } => false,
			Self::PendingThresholdConfirmations { .. } => false,
		}
	}

	fn first_broadcast_hash(&self) -> Option<BlockHash> {
		match self {
			Self::PendingInitialBroadcast { .. } => None,
			Self::PendingFirstConfirmation { first_broadcast_hash, .. } => {
				Some(*first_broadcast_hash)
			},
			Self::PendingThresholdConfirmations { first_broadcast_hash, .. } => {
				Some(*first_broadcast_hash)
			},
		}
	}

	fn latest_broadcast_height(&self) -> Option<u32> {
		match self {
			Self::PendingInitialBroadcast { .. } => None,
			Self::PendingFirstConfirmation { latest_broadcast_height, .. } => {
				Some(*latest_broadcast_height)
			},
			Self::PendingThresholdConfirmations { latest_broadcast_height, .. } => {
				Some(*latest_broadcast_height)
			},
		}
	}

	fn confirmation_height(&self) -> Option<u32> {
		match self {
			Self::PendingInitialBroadcast { .. } => None,
			Self::PendingFirstConfirmation { .. } => None,
			Self::PendingThresholdConfirmations { confirmation_height, .. } => {
				Some(*confirmation_height)
			},
		}
	}

	fn latest_spending_tx(&self) -> Option<&Transaction> {
		match self {
			Self::PendingInitialBroadcast { .. } => None,
			Self::PendingFirstConfirmation { latest_spending_tx, .. } => Some(latest_spending_tx),
			Self::PendingThresholdConfirmations { latest_spending_tx, .. } => {
				Some(latest_spending_tx)
			},
		}
	}

	fn is_confirmed(&self) -> bool {
		match self {
			Self::PendingInitialBroadcast { .. } => false,
			Self::PendingFirstConfirmation { .. } => false,
			Self::PendingThresholdConfirmations { .. } => true,
		}
	}
}

impl_writeable_tlv_based_enum!(OutputSpendStatus,
	(0, PendingInitialBroadcast) => {
		(0, delayed_until_height, option),
	},
	(2, PendingFirstConfirmation) => {
		(0, first_broadcast_hash, required),
		(2, latest_broadcast_height, required),
		(4, latest_spending_tx, required),
	},
	(4, PendingThresholdConfirmations) => {
		(0, first_broadcast_hash, required),
		(2, latest_broadcast_height, required),
		(4, latest_spending_tx, required),
		(6, confirmation_height, required),
		(8, confirmation_hash, required),
	},
);

/// A utility that keeps track of [`SpendableOutputDescriptor`]s, persists them in a given
/// [`KVStore`] and regularly retries sweeping them based on a callback given to the constructor
/// methods.
///
/// Users should call [`Self::track_spendable_outputs`] for any [`SpendableOutputDescriptor`]s
/// received via [`Event::SpendableOutputs`].
///
/// Broadcast batches are kept together for fee replacement and rebroadcast unchanged until a
/// sufficient fee increase is available.
///
/// Outputs whose marginal spending fee exceeds their value, or whose batch cannot produce a
/// non-dust destination, remain tracked and are reconsidered on later calls. Input costs are
/// estimated with [`OutputSpender::get_spendable_output_input_weight`].
///
/// This needs to be notified of chain state changes either via its [`Listen`] or [`Confirm`]
/// implementation and hence has to be connected with the utilized chain data sources.
///
/// If chain data is provided via the [`Confirm`] interface or via filtered blocks, users are
/// required to give their chain data sources (i.e., [`Filter`] implementation) to the respective
/// constructor.
///
/// For a synchronous version of this struct, see [`OutputSweeperSync`].
///
/// This is not exported to bindings users as async is not supported outside of Rust.
///
/// [`Event::SpendableOutputs`]: crate::events::Event::SpendableOutputs
// Note that updates to documentation on this struct should be copied to the synchronous version.
pub struct OutputSweeper<
	B: BroadcasterInterface,
	D: Deref,
	E: FeeEstimator,
	F: Filter,
	K: KVStore,
	L: Logger,
	O: OutputSpender,
> where
	D::Target: ChangeDestinationSource,
{
	sweeper_state: Mutex<SweeperState>,
	pending_sweep: AtomicBool,
	broadcaster: B,
	fee_estimator: E,
	chain_data_source: Option<F>,
	output_spender: O,
	change_destination_source: D,
	kv_store: K,
	logger: L,
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter,
		K: KVStore,
		L: Logger,
		O: OutputSpender,
	> OutputSweeper<B, D, E, F, K, L, O>
where
	D::Target: ChangeDestinationSource,
{
	/// Constructs a new [`OutputSweeper`].
	///
	/// If chain data is provided via the [`Confirm`] interface or via filtered blocks, users also
	/// need to register their [`Filter`] implementation via the given `chain_data_source`.
	pub fn new(
		best_block: BlockLocator, broadcaster: B, fee_estimator: E, chain_data_source: Option<F>,
		output_spender: O, change_destination_source: D, kv_store: K, logger: L,
	) -> Self {
		let outputs = Vec::new();
		let sweeper_state = Mutex::new(SweeperState {
			outputs,
			best_block,
			dirty: false,
			pending_persistences: 0,
			fee_policy: SweepFeePolicy::default(),
			last_dest_script: default_destination_script(),
		});
		Self {
			sweeper_state,
			pending_sweep: AtomicBool::new(false),
			broadcaster,
			fee_estimator,
			chain_data_source,
			output_spender,
			change_destination_source,
			kv_store,
			logger,
		}
	}

	/// Configures the in-memory [`SweepFeePolicy`] governing automatic sweeps.
	///
	/// Not persisted in TLV; applies immediately to both newly created and restored sweepers.
	pub fn with_fee_policy(self, policy: SweepFeePolicy) -> Self {
		self.sweeper_state.lock().unwrap().fee_policy = policy;
		self
	}

	/// Tells the sweeper to track the given outputs descriptors.
	///
	/// Usually, this should be called based on the values emitted by the
	/// [`Event::SpendableOutputs`].
	///
	/// The given `exclude_static_outputs` flag controls whether the sweeper will filter out
	/// [`SpendableOutputDescriptor::StaticOutput`]s, which may be handled directly by the on-chain
	/// wallet implementation.
	///
	/// If `delay_until_height` is set, we will delay the spending until the respective block
	/// height is reached. This can be used to batch spends, e.g., to reduce on-chain fees.
	///
	/// Returns `Err` on persistence failure, in which case the call may be safely retried.
	///
	/// [`Event::SpendableOutputs`]: crate::events::Event::SpendableOutputs
	pub async fn track_spendable_outputs(
		&self, output_descriptors: Vec<SpendableOutputDescriptor>, channel_id: Option<ChannelId>,
		counterparty_node_id: Option<PublicKey>, exclude_static_outputs: bool,
		delay_until_height: Option<u32>,
	) -> Result<(), ()> {
		let mut relevant_descriptors = output_descriptors
			.into_iter()
			.filter(|desc| {
				!(exclude_static_outputs
					&& matches!(desc, SpendableOutputDescriptor::StaticOutput { .. }))
			})
			.peekable();

		if relevant_descriptors.peek().is_none() {
			return Ok(());
		}

		self.update_state(|state_lock| -> Result<((), bool), ()> {
			for descriptor in relevant_descriptors {
				let output_info = TrackedSpendableOutput {
					descriptor,
					channel_id,
					counterparty_node_id,
					status: OutputSpendStatus::PendingInitialBroadcast {
						delayed_until_height: delay_until_height,
					},
				};

				if state_lock
					.outputs
					.iter()
					.find(|o| o.descriptor == output_info.descriptor)
					.is_some()
				{
					continue;
				}

				if let Some(filter) = self.chain_data_source.as_ref() {
					let watched_output =
						output_info.to_watched_output(state_lock.best_block.block_hash);
					filter.register_output(watched_output);
				}

				state_lock.outputs.push(output_info);
				state_lock.dirty = true;
			}

			Ok(((), false))
		})
		.await
	}

	/// Returns a list of the currently tracked spendable outputs.
	pub fn tracked_spendable_outputs(&self) -> Vec<TrackedSpendableOutput> {
		self.sweeper_state.lock().unwrap().outputs.clone()
	}

	/// Returns each currently tracked spendable output paired with its in-memory
	/// [`SweepHoldReason`] under the current [`SweepFeePolicy`] and fee estimate, if held.
	pub fn tracked_spendable_outputs_with_holds(
		&self,
	) -> Vec<(TrackedSpendableOutput, Option<SweepHoldReason>)> {
		let raw_feerate =
			self.fee_estimator.get_est_sat_per_1000_weight(ConfirmationTarget::OutputSpendingFee);
		let sweeper_state = self.sweeper_state.lock().unwrap();
		let plan = self.plan_sweep(&sweeper_state, raw_feerate, &sweeper_state.last_dest_script);
		let mut holds = vec![None; sweeper_state.outputs.len()];
		for (idx, reason) in plan.holds {
			holds[idx] = Some(reason);
		}
		sweeper_state.outputs.iter().cloned().zip(holds).collect()
	}

	/// Gets the latest best block which was connected either via the [`Listen`] or
	/// [`Confirm`] interfaces.
	pub fn current_best_block(&self) -> BlockLocator {
		self.sweeper_state.lock().unwrap().best_block
	}

	/// Regenerates and broadcasts the spending transaction for any outputs that are pending. This method will be a
	/// no-op if a sweep is already pending.
	pub async fn regenerate_and_broadcast_spend_if_necessary(&self) -> Result<(), ()> {
		// Prevent concurrent sweeps.
		if self
			.pending_sweep
			.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
			.is_err()
		{
			return Ok(());
		}

		// Use an RAII guard so the flag is released even if this future is dropped mid-await
		// (e.g. cancelled by `tokio::time::timeout` or `select!`). A bare `store(false)` after
		// the await would never run on cancellation, leaving the sweeper permanently disabled.
		struct PendingSweepGuard<'a>(&'a AtomicBool);
		impl<'a> Drop for PendingSweepGuard<'a> {
			fn drop(&mut self) {
				self.0.store(false, Ordering::Release);
			}
		}
		let _guard = PendingSweepGuard(&self.pending_sweep);

		self.regenerate_and_broadcast_spend_if_necessary_internal().await
	}

	fn plan_sweep(
		&self, sweeper_state: &SweeperState, raw_feerate: u32, destination: &Script,
	) -> SweepStepPlan {
		let input_weights: Vec<u64> = sweeper_state
			.outputs
			.iter()
			.map(|o| self.output_spender.get_spendable_output_input_weight(&o.descriptor))
			.collect();
		plan_sweep_step(
			&sweeper_state.outputs,
			sweeper_state.best_block.height,
			raw_feerate,
			sweeper_state.fee_policy,
			destination,
			&input_weights,
		)
	}

	/// Regenerates and broadcasts the spending transaction for any outputs that are pending
	async fn regenerate_and_broadcast_spend_if_necessary_internal(&self) -> Result<(), ()> {
		let raw_feerate =
			self.fee_estimator.get_est_sat_per_1000_weight(ConfirmationTarget::OutputSpendingFee);

		// See if there is anything to sweep before requesting a change address.
		let has_respends = self
			.update_state(|sweeper_state| -> Result<(bool, bool), ()> {
				let plan =
					self.plan_sweep(sweeper_state, raw_feerate, &sweeper_state.last_dest_script);
				let has_respends = plan.selected_batch.is_some();

				// If there are respends, we can postpone persisting a potentially dirty state until after the sweep.
				Ok((has_respends, has_respends))
			})
			.await?;

		if !has_respends {
			return Ok(());
		}

		// Request a new change address outside of the mutex to avoid the mutex crossing await.
		let change_destination_script =
			match self.change_destination_source.get_change_destination_script().await {
				Ok(script) => script,
				Err(()) => {
					self.update_state(|_| Ok(((), false))).await?;
					return Err(());
				},
			};

		// Sweep the outputs.
		let spending_tx_and_chan_id = self
			.update_state(
				|sweeper_state| -> Result<(Option<(Transaction, Vec<(PublicKey, ChannelId)>)>, bool), ()> {
					let cur_height = sweeper_state.best_block.height;
					let cur_hash = sweeper_state.best_block.block_hash;
					sweeper_state.last_dest_script = change_destination_script.clone();

					let batch = match self
						.plan_sweep(sweeper_state, raw_feerate, &change_destination_script)
						.selected_batch
					{
						Some(batch) => batch,
						None => return Ok((None, false)),
					};

					// Rotate even on failed attempts so a broken signer cannot monopolize retries.
					let len = sweeper_state.outputs.len();
					let shift = batch.first_index() + 1;
					sweeper_state.outputs.rotate_left(shift);
					sweeper_state.dirty = true;
					let remapped = |idx: usize| (idx + len - shift) % len;

					let (descriptors, feerate, previous_tx) = match &batch {
						PlannedBatch::Fresh { indices, feerate_sat_per_1000_weight } => {
							let descriptors: Vec<&SpendableOutputDescriptor> = indices
								.iter()
								.map(|&idx| &sweeper_state.outputs[remapped(idx)].descriptor)
								.collect();
							(descriptors, *feerate_sat_per_1000_weight, None)
						},
						PlannedBatch::Respend { indices, feerate_sat_per_1000_weight } => {
							let descriptors: Vec<&SpendableOutputDescriptor> = indices
								.iter()
								.map(|&idx| &sweeper_state.outputs[remapped(idx)].descriptor)
								.collect();
							let previous_tx = sweeper_state.outputs[remapped(indices[0])]
								.status
								.latest_spending_tx();
							(descriptors, *feerate_sat_per_1000_weight, previous_tx)
						},
					};

					let spending_tx = self
						.spend_outputs(
							sweeper_state,
							&descriptors,
							change_destination_script,
							feerate,
							previous_tx,
						)
						.map_err(|e| {
							log_error!(self.logger, "Error spending outputs: {:?}", e);
						})?;

					if let Some(spending_tx) = spending_tx {
						log_debug!(
							self.logger,
							"Generating and broadcasting sweeping transaction {}",
							spending_tx.compute_txid()
						);

						let respend_outputs = sweeper_state
							.outputs
							.iter_mut()
							.filter(|o| !o.status.is_confirmed() && o.is_spent_in(&spending_tx));
						let mut channels = Vec::new();
						for output_info in respend_outputs {
							if let Some(filter) = self.chain_data_source.as_ref() {
								let watched_output = output_info.to_watched_output(cur_hash);
								filter.register_output(watched_output);
							}

							if let (Some(counterparty_node_id), Some(channel_id)) =
								(output_info.counterparty_node_id, output_info.channel_id)
							{
								if !channels.iter().any(|(cp, ch)| {
									*cp == counterparty_node_id && *ch == channel_id
								}) {
									channels.push((counterparty_node_id, channel_id));
								}
							}

							output_info.status.broadcast(cur_hash, cur_height, spending_tx.clone());
							sweeper_state.dirty = true;
						}

						Ok((Some((spending_tx, channels)), false))
					} else {
						Ok((None, false))
					}
				},
			)
			.await?;

		// Persistence completely successfully. If we have a spending transaction, we broadcast it.
		if let Some((spending_tx, channels)) = spending_tx_and_chan_id {
			self.broadcaster
				.broadcast_transactions(&[(&spending_tx, TransactionType::Sweep { channels })]);
		}

		Ok(())
	}

	fn prune_confirmed_outputs(&self, sweeper_state: &mut SweeperState) {
		let cur_height = sweeper_state.best_block.height;

		// Prune all outputs that have sufficient depth by now.
		sweeper_state.outputs.retain(|o| {
			if let Some(confirmation_height) = o.status.confirmation_height() {
				// We wait at least `PRUNE_DELAY_BLOCKS` as before that
				// `Event::SpendableOutputs` from lingering monitors might get replayed.
				if cur_height >= confirmation_height + PRUNE_DELAY_BLOCKS - 1 {
					log_debug!(self.logger,
						"Pruning swept output as sufficiently confirmed via spend in transaction {:?}. Pruned descriptor: {:?}",
						o.status.latest_spending_tx().map(|t| t.compute_txid()), o.descriptor
					);
					return false;
				}
			}
			true
		});

		sweeper_state.dirty = true;
	}

	#[cfg(feature = "std")]
	fn persist_state<'a>(
		&'a self, sweeper_state: &SweeperState,
	) -> Pin<Box<dyn Future<Output = Result<(), io::Error>> + Send + 'static>> {
		let encoded = sweeper_state.encode();

		Box::pin(self.kv_store.write(
			OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_KEY,
			encoded,
		))
	}

	#[cfg(not(feature = "std"))]
	fn persist_state<'a>(
		&'a self, sweeper_state: &SweeperState,
	) -> Pin<Box<dyn Future<Output = Result<(), io::Error>> + 'static>> {
		let encoded = sweeper_state.encode();

		Box::pin(self.kv_store.write(
			OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_KEY,
			encoded,
		))
	}

	/// Updates the sweeper state by executing the given callback. Persists the state afterwards if it is marked dirty,
	/// unless skip_persist is true. Returning true for skip_persist allows the callback to postpone persisting a
	/// potentially dirty state. Callback errors still persist any dirty state before returning.
	async fn update_state<X>(
		&self, callback: impl FnOnce(&mut SweeperState) -> Result<(X, bool), ()>,
	) -> Result<X, ()> {
		let (fut, res) = {
			let mut state_lock = self.sweeper_state.lock().unwrap();

			let (res, skip_persist) = match callback(&mut state_lock) {
				Ok((res, skip_persist)) => (Ok(res), skip_persist),
				Err(()) => (Err(()), false),
			};
			if skip_persist || (!state_lock.dirty && state_lock.pending_persistences == 0) {
				return res;
			}

			state_lock.dirty = false;
			state_lock.pending_persistences += 1;

			(self.persist_state(&state_lock), res)
		};

		// An unfinished write cannot acknowledge another caller's update. Its state must also be
		// retried if the persistence future is cancelled or fails.
		struct PendingPersistenceGuard<'a> {
			state: &'a Mutex<SweeperState>,
			completed: bool,
		}
		impl Drop for PendingPersistenceGuard<'_> {
			fn drop(&mut self) {
				let mut state = self.state.lock().unwrap();
				state.pending_persistences -= 1;
				state.dirty |= !self.completed;
			}
		}
		let mut guard = PendingPersistenceGuard { state: &self.sweeper_state, completed: false };

		fut.await.map_err(|e| {
			log_error!(self.logger, "Error persisting OutputSweeper: {:?}", e);
		})?;
		guard.completed = true;

		res
	}

	fn sweep_weight(input_count: usize, input_weight: u64, destination: &Script) -> u64 {
		sweep_weight(input_count, input_weight, destination)
	}

	fn spend_outputs(
		&self, sweeper_state: &SweeperState, descriptors: &[&SpendableOutputDescriptor],
		change_destination_script: ScriptBuf, tx_feerate: u32, previous_tx: Option<&Transaction>,
	) -> Result<Option<Transaction>, ()> {
		if descriptors.is_empty() {
			return Ok(None);
		}
		let input_value = descriptors
			.iter()
			.try_fold(0u64, |value, d| value.checked_add(output_value(d)))
			.ok_or(())?;
		let input_weight: u64 = descriptors
			.iter()
			.map(|d| self.output_spender.get_spendable_output_input_weight(d))
			.sum();
		let weight =
			Self::sweep_weight(descriptors.len(), input_weight, &change_destination_script);
		if let Some(tx) = previous_tx {
			let output_value: u64 = tx.output.iter().map(|o| o.value.to_sat()).sum();
			let previous_fee = input_value.checked_sub(output_value).ok_or(())?;
			if fee_for_weight(tx_feerate, tx.weight().to_wu()) <= previous_fee {
				return Ok(Some(tx.clone()));
			}
			let replacement_fee = previous_fee
				+ fee_for_weight(INCREMENTAL_RELAY_FEE_SAT_PER_1000_WEIGHT as u32, weight);
			if fee_for_weight(tx_feerate, weight) < replacement_fee {
				return Ok(Some(tx.clone()));
			}
		}
		if weight > MAX_STANDARD_TX_WEIGHT as u64
			|| input_value
				< fee_for_weight(tx_feerate, weight)
					+ change_destination_script.minimal_non_dust().to_sat()
		{
			return Ok(previous_tx.cloned());
		}
		let cur_height = sweeper_state.best_block.height;
		let locktime = Some(LockTime::from_height(cur_height).unwrap_or(LockTime::ZERO));
		let tx = match self.output_spender.spend_spendable_outputs(
			descriptors,
			Vec::new(),
			change_destination_script,
			tx_feerate,
			locktime,
			&Secp256k1::new(),
		) {
			Ok(tx) => tx,
			Err(()) if previous_tx.is_some() => return Ok(previous_tx.cloned()),
			Err(()) => return Err(()),
		};
		if let Some(previous_tx) = previous_tx {
			let previous_fee =
				input_value - previous_tx.output.iter().map(|o| o.value.to_sat()).sum::<u64>();
			let fee = input_value - tx.output.iter().map(|o| o.value.to_sat()).sum::<u64>();
			if fee
				< previous_fee
					+ fee_for_weight(
						INCREMENTAL_RELAY_FEE_SAT_PER_1000_WEIGHT as u32,
						tx.weight().to_wu(),
					) || fee as u128 * previous_tx.weight().to_wu() as u128
				<= previous_fee as u128 * tx.weight().to_wu() as u128
			{
				return Ok(Some(previous_tx.clone()));
			}
		}
		Ok(Some(tx))
	}

	fn transactions_confirmed_internal(
		&self, sweeper_state: &mut SweeperState, header: &Header,
		txdata: &chain::transaction::TransactionData, height: u32,
	) {
		let confirmation_hash = header.block_hash();
		for (_, tx) in txdata {
			for output_info in sweeper_state.outputs.iter_mut() {
				if output_info.is_spent_in(*tx) {
					output_info.status.confirmed(
						confirmation_hash,
						height,
						(*tx).clone(),
						&self.logger,
					)
				}
			}
		}

		sweeper_state.dirty = true;
	}

	fn best_block_updated_internal(
		&self, sweeper_state: &mut SweeperState, header: &Header, height: u32,
	) {
		sweeper_state.best_block.update_for_new_tip(header.block_hash(), height);
		self.prune_confirmed_outputs(sweeper_state);

		sweeper_state.dirty = true;
	}
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter + Sync + Send,
		K: KVStore,
		L: Logger,
		O: OutputSpender,
	> Listen for OutputSweeper<B, D, E, F, K, L, O>
where
	D::Target: ChangeDestinationSource,
{
	fn filtered_block_connected(
		&self, header: &Header, txdata: &chain::transaction::TransactionData, height: u32,
	) {
		let mut state_lock = self.sweeper_state.lock().unwrap();
		let is_rescan = state_lock.best_block.block_hash == header.block_hash()
			&& state_lock.best_block.height == height;
		if !is_rescan {
			assert_eq!(state_lock.best_block.block_hash, header.prev_blockhash,
				"Blocks must be connected in chain-order - the connected header must build on the last connected header");
			assert_eq!(state_lock.best_block.height, height - 1,
				"Blocks must be connected in chain-order - the connected block height must be one greater than the previous height");
		}

		self.transactions_confirmed_internal(&mut state_lock, header, txdata, height);
		if !is_rescan {
			self.best_block_updated_internal(&mut state_lock, header, height);
		}
	}

	fn blocks_disconnected(&self, fork_point: BlockLocator) {
		let mut state_lock = self.sweeper_state.lock().unwrap();

		assert!(state_lock.best_block.height > fork_point.height,
			"Blocks disconnected must indicate disconnection from the current best height, i.e. the new chain tip must be lower than the previous best height");
		state_lock.best_block = fork_point;

		for output_info in state_lock.outputs.iter_mut() {
			if output_info.status.confirmation_height() > Some(fork_point.height) {
				output_info.status.unconfirmed();
			}
		}

		state_lock.dirty = true;
	}
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter + Sync + Send,
		K: KVStore,
		L: Logger,
		O: OutputSpender,
	> Confirm for OutputSweeper<B, D, E, F, K, L, O>
where
	D::Target: ChangeDestinationSource,
{
	fn transactions_confirmed(
		&self, header: &Header, txdata: &chain::transaction::TransactionData, height: u32,
	) {
		let mut state_lock = self.sweeper_state.lock().unwrap();
		self.transactions_confirmed_internal(&mut *state_lock, header, txdata, height);
	}

	fn transaction_unconfirmed(&self, txid: &Txid) {
		let mut state_lock = self.sweeper_state.lock().unwrap();

		// Get what height was unconfirmed.
		let unconf_height = state_lock
			.outputs
			.iter()
			.find(|o| o.status.latest_spending_tx().map(|tx| tx.compute_txid()) == Some(*txid))
			.and_then(|o| o.status.confirmation_height());

		if let Some(unconf_height) = unconf_height {
			// Unconfirm all >= this height.
			state_lock
				.outputs
				.iter_mut()
				.filter(|o| o.status.confirmation_height() >= Some(unconf_height))
				.for_each(|o| o.status.unconfirmed());

			state_lock.dirty = true;
		}
	}

	fn best_block_updated(&self, header: &Header, height: u32) {
		let mut state_lock = self.sweeper_state.lock().unwrap();
		self.best_block_updated_internal(&mut state_lock, header, height);
	}

	fn get_relevant_txids(&self) -> Vec<(Txid, u32, Option<BlockHash>)> {
		let state_lock = self.sweeper_state.lock().unwrap();
		state_lock
			.outputs
			.iter()
			.filter_map(|o| match o.status {
				OutputSpendStatus::PendingThresholdConfirmations {
					ref latest_spending_tx,
					confirmation_height,
					confirmation_hash,
					..
				} => Some((
					latest_spending_tx.compute_txid(),
					confirmation_height,
					Some(confirmation_hash),
				)),
				_ => None,
			})
			.collect::<Vec<_>>()
	}
}

struct SweepStepPlan {
	selected_batch: Option<PlannedBatch>,
	holds: Vec<(usize, SweepHoldReason)>,
}

enum PlannedBatch {
	Fresh { indices: Vec<usize>, feerate_sat_per_1000_weight: u32 },
	Respend { indices: Vec<usize>, feerate_sat_per_1000_weight: u32 },
}

impl PlannedBatch {
	fn first_index(&self) -> usize {
		match self {
			Self::Fresh { indices, .. } | Self::Respend { indices, .. } => indices[0],
		}
	}
}

#[derive(Clone, Copy)]
struct AdmittedInput {
	idx: usize,
	value: u64,
	weight: u64,
	solo_fee: u64,
	marginal_fee: u64,
}

#[derive(Clone, Copy)]
enum BatchVerdict {
	FeeShareOverLimit(SweepFeePercent),
	Pass,
	Uneconomic,
}

fn default_destination_script() -> ScriptBuf {
	ScriptBuf::new_p2wpkh(&WPubkeyHash::all_zeros())
}

fn output_value(descriptor: &SpendableOutputDescriptor) -> u64 {
	match descriptor {
		SpendableOutputDescriptor::StaticOutput { output, .. } => output.value.to_sat(),
		SpendableOutputDescriptor::DelayedPaymentOutput(output) => output.output.value.to_sat(),
		SpendableOutputDescriptor::StaticPaymentOutput(output) => output.output.value.to_sat(),
	}
}

fn sweep_weight(input_count: usize, input_weight: u64, destination: &Script) -> u64 {
	const OUTPUT_VALUE_SIZE: usize = 8;
	const TX_VERSION_SIZE: usize = 4;
	const SINGLE_OUTPUT_COUNT_SIZE: usize = 1;
	const TX_LOCKTIME_SIZE: usize = 4;

	let output_size =
		OUTPUT_VALUE_SIZE + VarInt(destination.len() as u64).size() + destination.len();
	let base_size = TX_VERSION_SIZE
		+ VarInt(input_count as u64).size()
		+ SINGLE_OUTPUT_COUNT_SIZE
		+ output_size
		+ TX_LOCKTIME_SIZE;
	base_size as u64 * WITNESS_SCALE_FACTOR as u64 + SEGWIT_MARKER_FLAG_WEIGHT + input_weight
}

fn usable_transaction(tx: &Transaction) -> bool {
	tx.weight().to_wu() <= MAX_STANDARD_TX_WEIGHT as u64
		&& tx
			.output
			.iter()
			.any(|o| o.value > Amount::ZERO && o.value >= o.script_pubkey.minimal_non_dust())
}

fn evaluate_batch(
	batch: &[AdmittedInput], effective_feerate: u32, policy: SweepFeePolicy, destination: &Script,
) -> BatchVerdict {
	let sum_w: u64 = batch.iter().map(|i| i.weight).sum();
	let batch_value: u64 = batch.iter().map(|i| i.value).sum();
	let batch_weight = sweep_weight(batch.len(), sum_w, destination);
	let batch_fee = fee_for_weight(effective_feerate, batch_weight);
	let dust_limit = destination.minimal_non_dust().to_sat();
	if batch_value <= batch_fee {
		BatchVerdict::Uneconomic
	} else if let Some(max_pct) = policy.max_fee_percent {
		if u128::from(batch_fee) * 100 > u128::from(batch_value) * u128::from(max_pct.as_u8()) {
			BatchVerdict::FeeShareOverLimit(max_pct)
		} else if batch_value < batch_fee.saturating_add(dust_limit) {
			BatchVerdict::Uneconomic
		} else {
			BatchVerdict::Pass
		}
	} else if batch_value < batch_fee.saturating_add(dust_limit) {
		BatchVerdict::Uneconomic
	} else {
		BatchVerdict::Pass
	}
}

fn evaluate_fresh_group(
	group_indices: &[usize], outputs: &[TrackedSpendableOutput], input_weights: &[u64],
	raw_feerate: u32, max_feerate: Option<u32>, effective_feerate: u32, defer_fresh: bool,
	policy: SweepFeePolicy, destination: &Script,
) -> (Option<Vec<usize>>, Vec<(usize, SweepHoldReason)>) {
	let mut holds = Vec::new();
	if group_indices.is_empty() {
		return (None, holds);
	}
	if defer_fresh {
		if let Some(max_sat_per_1000_weight) = max_feerate {
			for &idx in group_indices {
				holds.push((
					idx,
					SweepHoldReason::FeeRateOverLimit {
						estimate_sat_per_1000_weight: raw_feerate,
						max_sat_per_1000_weight,
					},
				));
			}
		}
		return (None, holds);
	}

	let mut admitted = Vec::new();
	for &idx in group_indices {
		let value = output_value(&outputs[idx].descriptor);
		let weight = input_weights[idx];
		let marginal_fee = fee_for_weight(effective_feerate, weight);
		let solo_fee = fee_for_weight(effective_feerate, sweep_weight(1, weight, destination));
		if value <= marginal_fee {
			holds.push((idx, SweepHoldReason::Uneconomic { fee_sat: solo_fee }));
		} else if let Some(max_percent) = policy.max_fee_percent {
			if u128::from(marginal_fee) * 100 > u128::from(value) * u128::from(max_percent.as_u8())
			{
				holds.push((
					idx,
					SweepHoldReason::FeeShareOverLimit { fee_sat: solo_fee, max_percent },
				));
			} else {
				admitted.push(AdmittedInput { idx, value, weight, solo_fee, marginal_fee });
			}
		} else {
			admitted.push(AdmittedInput { idx, value, weight, solo_fee, marginal_fee });
		}
	}

	let mut packed = Vec::new();
	let mut sum_w = 0u64;
	let mut sum_v = 0u64;
	for item in admitted {
		let Some(next_v) = sum_v.checked_add(item.value) else {
			continue;
		};
		let Some(next_w) = sum_w.checked_add(item.weight) else {
			continue;
		};
		if sweep_weight(packed.len() + 1, next_w, destination) <= MAX_STANDARD_TX_WEIGHT as u64 {
			sum_v = next_v;
			sum_w = next_w;
			packed.push(item);
		}
	}
	if packed.is_empty() {
		return (None, holds);
	}

	let verdict = evaluate_batch(&packed, effective_feerate, policy, destination);
	if matches!(verdict, BatchVerdict::Pass) {
		return (Some(packed.into_iter().map(|i| i.idx).collect()), holds);
	}

	// Crossing 252 -> 253 inputs adds 8 WU for the input count VarInt; trim to the top-surplus
	// 252 inputs so a low-surplus 253rd input cannot tip a passing 252-input batch over limit.
	if packed.len() >= 253 {
		let mut trimmed = packed.clone();
		match verdict {
			BatchVerdict::FeeShareOverLimit(max_pct) => {
				let pct = u128::from(max_pct.as_u8());
				trimmed.sort_by(|a, b| {
					let sa = (u128::from(a.value) * pct)
						.saturating_sub(u128::from(a.marginal_fee) * 100);
					let sb = (u128::from(b.value) * pct)
						.saturating_sub(u128::from(b.marginal_fee) * 100);
					sb.cmp(&sa).then_with(|| a.idx.cmp(&b.idx))
				});
			},
			BatchVerdict::Uneconomic => {
				trimmed.sort_by(|a, b| {
					let sa = a.value.saturating_sub(a.marginal_fee);
					let sb = b.value.saturating_sub(b.marginal_fee);
					sb.cmp(&sa).then_with(|| a.idx.cmp(&b.idx))
				});
			},
			BatchVerdict::Pass => {},
		}
		trimmed.truncate(252);
		if matches!(
			evaluate_batch(&trimmed, effective_feerate, policy, destination),
			BatchVerdict::Pass
		) {
			let mut indices: Vec<usize> = trimmed.into_iter().map(|i| i.idx).collect();
			indices.sort_unstable();
			return (Some(indices), holds);
		}
	}

	for item in packed {
		let reason = match verdict {
			BatchVerdict::FeeShareOverLimit(max_percent) => {
				SweepHoldReason::FeeShareOverLimit { fee_sat: item.solo_fee, max_percent }
			},
			BatchVerdict::Uneconomic => SweepHoldReason::Uneconomic { fee_sat: item.solo_fee },
			BatchVerdict::Pass => unreachable!(),
		};
		holds.push((item.idx, reason));
	}
	(None, holds)
}

fn plan_sweep_step(
	outputs: &[TrackedSpendableOutput], current_height: u32, raw_feerate: u32,
	policy: SweepFeePolicy, destination: &Script, input_weights: &[u64],
) -> SweepStepPlan {
	let raw_feerate = raw_feerate.max(FEERATE_FLOOR_SATS_PER_KW);
	let max_feerate =
		policy.max_feerate_sat_per_1000_weight.map(|limit| limit.max(FEERATE_FLOOR_SATS_PER_KW));
	let defer_fresh = max_feerate.is_some_and(|max| raw_feerate > max);
	let effective_feerate = max_feerate.map_or(raw_feerate, |max| raw_feerate.min(max));

	struct PendingTxGroup<'a> {
		tx: &'a Transaction,
		indices: Vec<usize>,
		seen_outpoints: HashSet<crate::chain::transaction::OutPoint>,
		any_height_eligible: bool,
	}

	let mut initial_pool = Vec::new();
	let mut initial_seen_outpoints = new_hash_set();
	let mut pending_groups: Vec<PendingTxGroup<'_>> = Vec::new();
	let mut pending_group_by_tx: HashMap<&Transaction, usize> = new_hash_map();

	for (idx, output) in outputs.iter().enumerate() {
		if output.status.is_confirmed() || output.status.is_delayed(current_height) {
			continue;
		}
		match &output.status {
			OutputSpendStatus::PendingInitialBroadcast { .. } => {
				if initial_seen_outpoints.insert(output.descriptor.spendable_outpoint()) {
					initial_pool.push(idx);
				}
			},
			OutputSpendStatus::PendingFirstConfirmation { latest_spending_tx, .. } => {
				if !output.is_spent_in(latest_spending_tx) {
					continue;
				}
				let group_idx = match pending_group_by_tx.get(latest_spending_tx) {
					Some(&g_idx) => g_idx,
					None => {
						let g_idx = pending_groups.len();
						pending_groups.push(PendingTxGroup {
							tx: latest_spending_tx,
							indices: Vec::new(),
							seen_outpoints: new_hash_set(),
							any_height_eligible: false,
						});
						pending_group_by_tx.insert(latest_spending_tx, g_idx);
						g_idx
					},
				};
				let group = &mut pending_groups[group_idx];
				if output.status.latest_broadcast_height() < Some(current_height) {
					group.any_height_eligible = true;
				}
				if group.seen_outpoints.insert(output.descriptor.spendable_outpoint()) {
					group.indices.push(idx);
				}
			},
			OutputSpendStatus::PendingThresholdConfirmations { .. } => {},
		}
	}

	let mut executable_batches = Vec::new();
	let mut holds = Vec::new();

	for group in pending_groups {
		if !group.any_height_eligible {
			continue;
		}
		if group.tx.input.len() == group.indices.len() && usable_transaction(group.tx) {
			executable_batches.push(PlannedBatch::Respend {
				indices: group.indices,
				feerate_sat_per_1000_weight: effective_feerate,
			});
		} else {
			let (batch_opt, group_holds) = evaluate_fresh_group(
				&group.indices,
				outputs,
				input_weights,
				raw_feerate,
				max_feerate,
				effective_feerate,
				defer_fresh,
				policy,
				destination,
			);
			holds.extend(group_holds);
			if let Some(indices) = batch_opt {
				executable_batches.push(PlannedBatch::Fresh {
					indices,
					feerate_sat_per_1000_weight: effective_feerate,
				});
			}
		}
	}

	if !initial_pool.is_empty() {
		let (batch_opt, pool_holds) = evaluate_fresh_group(
			&initial_pool,
			outputs,
			input_weights,
			raw_feerate,
			max_feerate,
			effective_feerate,
			defer_fresh,
			policy,
			destination,
		);
		holds.extend(pool_holds);
		if let Some(indices) = batch_opt {
			executable_batches.push(PlannedBatch::Fresh {
				indices,
				feerate_sat_per_1000_weight: effective_feerate,
			});
		}
	}

	let selected_batch = executable_batches.into_iter().min_by_key(|b| b.first_index());
	SweepStepPlan { selected_batch, holds }
}

#[derive(Debug, Clone)]
struct SweeperState {
	outputs: Vec<TrackedSpendableOutput>,
	best_block: BlockLocator,
	dirty: bool,
	pending_persistences: usize,
	fee_policy: SweepFeePolicy,
	last_dest_script: ScriptBuf,
}

impl_writeable_tlv_based!(SweeperState, {
	(0, outputs, required_vec),
	(2, best_block, required),
	(_unused, dirty, (static_value, false)),
	(_unused, pending_persistences, (static_value, 0)),
	(_unused, fee_policy, (static_value, SweepFeePolicy::default())),
	(_unused, last_dest_script, (static_value, default_destination_script())),
});

/// A `enum` signalling to the [`OutputSweeper`] that it should delay spending an output until a
/// future block height is reached.
#[derive(Debug, Clone)]
pub enum SpendingDelay {
	/// A relative delay indicating we shouldn't spend the output before `cur_height + num_blocks`
	/// is reached.
	Relative {
		/// The number of blocks until we'll generate and broadcast the spending transaction.
		num_blocks: u32,
	},
	/// An absolute delay indicating we shouldn't spend the output before `height` is reached.
	Absolute {
		/// The height at which we'll generate and broadcast the spending transaction.
		height: u32,
	},
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter + Sync + Send,
		K: KVStore,
		L: Logger,
		O: OutputSpender,
	> ReadableArgs<(B, E, Option<F>, O, D, K, L)>
	for (BlockLocator, OutputSweeper<B, D, E, F, K, L, O>)
where
	D::Target: ChangeDestinationSource,
{
	#[inline]
	fn read<R: io::Read>(
		reader: &mut R, args: (B, E, Option<F>, O, D, K, L),
	) -> Result<Self, DecodeError> {
		let (
			broadcaster,
			fee_estimator,
			chain_data_source,
			output_spender,
			change_destination_source,
			kv_store,
			logger,
		) = args;
		let state = SweeperState::read(reader)?;
		let best_block = state.best_block;

		if let Some(filter) = chain_data_source.as_ref() {
			for output_info in &state.outputs {
				let watched_output = output_info.to_watched_output(best_block.block_hash);
				filter.register_output(watched_output);
			}
		}

		let sweeper_state = Mutex::new(state);
		Ok((
			best_block,
			OutputSweeper {
				sweeper_state,
				pending_sweep: AtomicBool::new(false),
				broadcaster,
				fee_estimator,
				chain_data_source,
				output_spender,
				change_destination_source,
				kv_store,
				logger,
			},
		))
	}
}

/// A utility that keeps track of [`SpendableOutputDescriptor`]s, persists them in a given
/// [`KVStoreSync`] and regularly retries sweeping them based on a callback given to the constructor
/// methods.
///
/// Users should call [`Self::track_spendable_outputs`] for any [`SpendableOutputDescriptor`]s
/// received via [`Event::SpendableOutputs`].
///
/// This needs to be notified of chain state changes either via its [`Listen`] or [`Confirm`]
/// implementation and hence has to be connected with the utilized chain data sources.
///
/// If chain data is provided via the [`Confirm`] interface or via filtered blocks, users are
/// required to give their chain data sources (i.e., [`Filter`] implementation) to the respective
/// constructor.
///
/// Broadcast batches are kept together for fee replacement and rebroadcast unchanged until a
/// sufficient fee increase is available.
///
/// Outputs whose marginal spending fee exceeds their value, or whose batch cannot produce a
/// non-dust destination, remain tracked and are reconsidered on later calls. Input costs are
/// estimated with [`OutputSpender::get_spendable_output_input_weight`].
///
/// For an asynchronous version of this struct, see [`OutputSweeper`].
///
/// [`Event::SpendableOutputs`]: crate::events::Event::SpendableOutputs
// Note that updates to documentation on this struct should be copied to the asynchronous version.
pub struct OutputSweeperSync<
	B: BroadcasterInterface,
	D: Deref,
	E: FeeEstimator,
	F: Filter,
	K: Deref,
	L: Logger,
	O: OutputSpender,
> where
	D::Target: ChangeDestinationSourceSync,
	K::Target: KVStoreSync,
{
	sweeper:
		OutputSweeper<B, ChangeDestinationSourceSyncWrapper<D>, E, F, KVStoreSyncWrapper<K>, L, O>,
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter,
		K: Deref,
		L: Logger,
		O: OutputSpender,
	> OutputSweeperSync<B, D, E, F, K, L, O>
where
	D::Target: ChangeDestinationSourceSync,
	K::Target: KVStoreSync,
{
	/// Constructs a new [`OutputSweeperSync`] instance.
	///
	/// If chain data is provided via the [`Confirm`] interface or via filtered blocks, users also
	/// need to register their [`Filter`] implementation via the given `chain_data_source`.
	pub fn new(
		best_block: BlockLocator, broadcaster: B, fee_estimator: E, chain_data_source: Option<F>,
		output_spender: O, change_destination_source: D, kv_store: K, logger: L,
	) -> Self {
		let change_destination_source =
			ChangeDestinationSourceSyncWrapper::new(change_destination_source);

		let kv_store = KVStoreSyncWrapper(kv_store);

		let sweeper = OutputSweeper::new(
			best_block,
			broadcaster,
			fee_estimator,
			chain_data_source,
			output_spender,
			change_destination_source,
			kv_store,
			logger,
		);
		Self { sweeper }
	}

	/// Configures the in-memory [`SweepFeePolicy`] governing automatic sweeps.
	///
	/// Wraps [`OutputSweeper::with_fee_policy`].
	pub fn with_fee_policy(mut self, policy: SweepFeePolicy) -> Self {
		self.sweeper = self.sweeper.with_fee_policy(policy);
		self
	}

	/// Tells the sweeper to track the given outputs descriptors.
	///
	/// Usually, this should be called based on the values emitted by the
	/// [`Event::SpendableOutputs`].
	///
	/// The given `exclude_static_outputs` flag controls whether the sweeper will filter out
	/// [`SpendableOutputDescriptor::StaticOutput`]s, which may be handled directly by the on-chain
	/// wallet implementation.
	///
	/// If `delay_until_height` is set, we will delay the spending until the respective block
	/// height is reached. This can be used to batch spends, e.g., to reduce on-chain fees.
	///
	/// Returns `Err` on persistence failure, in which case the call may be safely retried.
	///
	/// [`Event::SpendableOutputs`]: crate::events::Event::SpendableOutputs
	pub fn track_spendable_outputs(
		&self, output_descriptors: Vec<SpendableOutputDescriptor>, channel_id: Option<ChannelId>,
		counterparty_node_id: Option<PublicKey>, exclude_static_outputs: bool,
		delay_until_height: Option<u32>,
	) -> Result<(), ()> {
		let mut fut = pin!(self.sweeper.track_spendable_outputs(
			output_descriptors,
			channel_id,
			counterparty_node_id,
			exclude_static_outputs,
			delay_until_height,
		));
		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("OutputSweeper::track_spendable_outputs should not be pending in a sync context");
			},
		}
	}

	/// Returns a list of the currently tracked spendable outputs.
	///
	/// Wraps [`OutputSweeper::tracked_spendable_outputs`].
	pub fn tracked_spendable_outputs(&self) -> Vec<TrackedSpendableOutput> {
		self.sweeper.tracked_spendable_outputs()
	}

	/// Returns each currently tracked spendable output paired with its in-memory
	/// [`SweepHoldReason`] under the current [`SweepFeePolicy`] and fee estimate, if held.
	///
	/// Wraps [`OutputSweeper::tracked_spendable_outputs_with_holds`].
	pub fn tracked_spendable_outputs_with_holds(
		&self,
	) -> Vec<(TrackedSpendableOutput, Option<SweepHoldReason>)> {
		self.sweeper.tracked_spendable_outputs_with_holds()
	}

	/// Gets the latest best block which was connected either via [`Listen`] or [`Confirm`]
	/// interfaces.
	pub fn current_best_block(&self) -> BlockLocator {
		self.sweeper.current_best_block()
	}

	/// Regenerates and broadcasts the spending transaction for any outputs that are pending. This method will be a
	/// no-op if a sweep is already pending.
	///
	/// Wraps [`OutputSweeper::regenerate_and_broadcast_spend_if_necessary`].
	pub fn regenerate_and_broadcast_spend_if_necessary(&self) -> Result<(), ()> {
		let mut fut = pin!(self.sweeper.regenerate_and_broadcast_spend_if_necessary());
		let mut waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&mut waker);
		match fut.as_mut().poll(&mut ctx) {
			task::Poll::Ready(result) => result,
			task::Poll::Pending => {
				// In a sync context, we can't wait for the future to complete.
				unreachable!("OutputSweeper::regenerate_and_broadcast_spend_if_necessary should not be pending in a sync context");
			},
		}
	}

	/// Fetch the inner async sweeper.
	///
	/// In general you shouldn't have much reason to use this - you have a sync [`KVStore`] backing
	/// this [`OutputSweeperSync`], fetching an async [`OutputSweeper`] won't accomplish much, all
	/// the async methods will hang waiting on your sync [`KVStore`] and likely confuse your async
	/// runtime. This exists primarily for LDK-internal use, including outside of this crate.
	///
	/// This is not exported to bindings users as async is not supported outside of Rust.
	#[doc(hidden)]
	pub fn sweeper_async(
		&self,
	) -> &OutputSweeper<B, ChangeDestinationSourceSyncWrapper<D>, E, F, KVStoreSyncWrapper<K>, L, O>
	{
		&self.sweeper
	}
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter + Sync + Send,
		K: Deref,
		L: Logger,
		O: OutputSpender,
	> Listen for OutputSweeperSync<B, D, E, F, K, L, O>
where
	D::Target: ChangeDestinationSourceSync,
	K::Target: KVStoreSync,
{
	fn filtered_block_connected(
		&self, header: &Header, txdata: &chain::transaction::TransactionData, height: u32,
	) {
		self.sweeper.filtered_block_connected(header, txdata, height);
	}

	fn blocks_disconnected(&self, fork_point: BlockLocator) {
		self.sweeper.blocks_disconnected(fork_point);
	}
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter + Sync + Send,
		K: Deref,
		L: Logger,
		O: OutputSpender,
	> Confirm for OutputSweeperSync<B, D, E, F, K, L, O>
where
	D::Target: ChangeDestinationSourceSync,
	K::Target: KVStoreSync,
{
	fn transactions_confirmed(
		&self, header: &Header, txdata: &chain::transaction::TransactionData, height: u32,
	) {
		self.sweeper.transactions_confirmed(header, txdata, height)
	}

	fn transaction_unconfirmed(&self, txid: &Txid) {
		self.sweeper.transaction_unconfirmed(txid)
	}

	fn best_block_updated(&self, header: &Header, height: u32) {
		self.sweeper.best_block_updated(header, height);
	}

	fn get_relevant_txids(&self) -> Vec<(Txid, u32, Option<BlockHash>)> {
		self.sweeper.get_relevant_txids()
	}
}

impl<
		B: BroadcasterInterface,
		D: Deref,
		E: FeeEstimator,
		F: Filter + Sync + Send,
		K: Deref,
		L: Logger,
		O: OutputSpender,
	> ReadableArgs<(B, E, Option<F>, O, D, K, L)>
	for (BlockLocator, OutputSweeperSync<B, D, E, F, K, L, O>)
where
	D::Target: ChangeDestinationSourceSync,
	K::Target: KVStoreSync,
{
	#[inline]
	fn read<R: io::Read>(
		reader: &mut R, args: (B, E, Option<F>, O, D, K, L),
	) -> Result<Self, DecodeError> {
		let (a, b, c, d, change_destination_source, kv_store, e) = args;
		let change_destination_source =
			ChangeDestinationSourceSyncWrapper::new(change_destination_source);
		let kv_store = KVStoreSyncWrapper(kv_store);
		let args = (a, b, c, d, change_destination_source, kv_store, e);
		let (best_block, sweeper) =
			<(BlockLocator, OutputSweeper<_, _, _, _, _, _, _>)>::read(reader, args)?;
		Ok((best_block, OutputSweeperSync { sweeper }))
	}
}

#[cfg(all(test, feature = "std"))]
mod tests {
	use super::*;
	use crate::chain::transaction::OutPoint;
	use crate::sign::{ChangeDestinationSource, KeysManager, OutputSpender, SignerProvider};
	use crate::util::async_poll::dummy_waker;
	use crate::util::logger::Record;
	use crate::util::native_async::MaybeSend;
	use crate::util::test_utils::{
		TestBroadcaster, TestChainSource, TestFeeEstimator, TestLogger, TestStore,
	};

	use bitcoin::secp256k1::All;
	use bitcoin::transaction::Version;
	use bitcoin::{Amount, BlockHash, ScriptBuf, Transaction, TxOut, Txid};

	use core::future as core_future;
	use core::pin::pin;
	use core::sync::atomic::Ordering;
	use core::task::Poll;
	use std::sync::Arc;

	struct SweepDestination(Mutex<Result<ScriptBuf, ()>>);
	impl ChangeDestinationSourceSync for SweepDestination {
		fn get_change_destination_script(&self) -> Result<ScriptBuf, ()> {
			self.0.lock().unwrap().clone()
		}
	}

	type TestSweeper = OutputSweeperSync<
		Arc<TestBroadcaster>,
		Arc<SweepDestination>,
		Arc<TestFeeEstimator>,
		Arc<TestChainSource>,
		Arc<TestStore>,
		Arc<TestLogger>,
		Arc<KeysManager>,
	>;

	fn test_sweeper(feerate: u32) -> TestSweeper {
		let logger = Arc::new(TestLogger::new());
		let keys = Arc::new(KeysManager::new(&[42; 32], 0, 0, false));
		let destination = keys.get_destination_script([0; 32]).unwrap();
		let broadcaster = Arc::new(TestBroadcaster::new(bitcoin::Network::Testnet));
		broadcaster.blocks.lock().unwrap()[0].1 = 1_000;
		OutputSweeperSync::new(
			BlockLocator::new(BlockHash::all_zeros(), 1_000),
			broadcaster,
			Arc::new(TestFeeEstimator::new(feerate)),
			Some(Arc::new(TestChainSource::new(bitcoin::Network::Testnet))),
			keys,
			Arc::new(SweepDestination(Mutex::new(Ok(destination)))),
			Arc::new(TestStore::new(false)),
			logger,
		)
	}

	fn sweep_descriptor(
		sweeper: &TestSweeper, index: u16, value: u64,
	) -> SpendableOutputDescriptor {
		SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index },
			output: TxOut {
				value: Amount::from_sat(value),
				script_pubkey: sweeper
					.sweeper
					.output_spender
					.get_destination_script([0; 32])
					.unwrap(),
			},
			channel_keys_id: None,
		}
	}

	fn track(sweeper: &TestSweeper, descriptors: Vec<SpendableOutputDescriptor>) {
		sweeper.track_spendable_outputs(descriptors, None, None, false, None).unwrap();
	}

	fn next_block(sweeper: &TestSweeper) -> Header {
		let best = sweeper.current_best_block();
		let header = Header {
			version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
			prev_blockhash: best.block_hash,
			merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
			time: best.height,
			bits: bitcoin::pow::CompactTarget::from_consensus(42),
			nonce: 42,
		};
		sweeper.best_block_updated(&header, best.height + 1);
		sweeper.sweeper.broadcaster.blocks.lock().unwrap()[0].1 = best.height + 1;
		header
	}

	#[test]
	fn sweep_does_not_merge_or_split_broadcast_batches() {
		let sweeper = test_sweeper(1_000);
		track(&sweeper, vec![sweep_descriptor(&sweeper, 0, 100_000)]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let first = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		track(&sweeper, vec![sweep_descriptor(&sweeper, 1, 100_000)]);
		next_block(&sweeper);
		for _ in 0..3 {
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		}
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert!(
			txs.iter().all(|tx| tx.input.len() == 1),
			"New outputs must not be attached to conflicting batches"
		);
		assert!(txs.contains(&first), "Rebroadcast the accepted transaction at unchanged fees");
		assert!(txs.iter().any(|tx| tx.input[0].previous_output.vout == 1));
	}

	#[test]
	fn sweep_fee_bumps_cover_the_previous_absolute_fee() {
		let sweeper = test_sweeper(1_000);
		track(&sweeper, vec![sweep_descriptor(&sweeper, 0, 100_000)]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		*sweeper.sweeper.fee_estimator.sat_per_kw.lock().unwrap() = 1_001;
		next_block(&sweeper);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let replacement = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		let previous_fee = 100_000 - original.output[0].value.to_sat();
		let replacement_fee = 100_000 - replacement.output[0].value.to_sat();
		if replacement != original {
			assert!(
				replacement_fee
					>= previous_fee
						+ crate::chain::chaininterface::fee_for_weight(
							crate::chain::chaininterface::INCREMENTAL_RELAY_FEE_SAT_PER_1000_WEIGHT
								as u32,
							replacement.weight().to_wu()
						),
				"Replacement must pay for evicting its original transaction"
			);
		}
		*sweeper.sweeper.fee_estimator.sat_per_kw.lock().unwrap() = 2_000;
		next_block(&sweeper);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let bump = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert!(
			bump.output[0].value < replacement.output[0].value,
			"Rising fees must produce a usable bump"
		);
	}

	#[test]
	fn sweep_rebuilds_after_a_partial_batch_confirmation() {
		let sweeper = test_sweeper(1_000);
		let first = sweep_descriptor(&sweeper, 0, 100_000);
		let second = sweep_descriptor(&sweeper, 1, 100_000);
		track(&sweeper, vec![first.clone(), second.clone()]);
		let script = sweeper.sweeper.output_spender.get_destination_script([0; 32]).unwrap();
		let batch = sweeper
			.sweeper
			.output_spender
			.spend_spendable_outputs(
				&[&first, &second],
				vec![],
				script.clone(),
				1_000,
				None,
				&Secp256k1::new(),
			)
			.unwrap();
		let external = sweeper
			.sweeper
			.output_spender
			.spend_spendable_outputs(&[&first], vec![], script, 1_000, None, &Secp256k1::new())
			.unwrap();
		for output in &mut sweeper.sweeper.sweeper_state.lock().unwrap().outputs {
			output.status.broadcast(BlockHash::all_zeros(), 1_000, batch.clone());
		}
		let header = next_block(&sweeper);
		sweeper.transactions_confirmed(&header, &[(0, &external)], 1_001);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 1);
		assert_eq!(
			txs[0].input[0].previous_output,
			second.spendable_outpoint().into_bitcoin_outpoint()
		);
	}

	#[test]
	fn sweep_reorg_does_not_recombine_split_batches() {
		let sweeper = test_sweeper(1_000);
		let descriptors: Vec<_> = (0..3).map(|i| sweep_descriptor(&sweeper, i, 100_000)).collect();
		track(&sweeper, descriptors.clone());
		let script = sweeper.sweeper.output_spender.get_destination_script([0; 32]).unwrap();
		let spend = |descriptors: &[&SpendableOutputDescriptor]| {
			sweeper
				.sweeper
				.output_spender
				.spend_spendable_outputs(
					descriptors,
					vec![],
					script.clone(),
					1_000,
					None,
					&Secp256k1::new(),
				)
				.unwrap()
		};
		let original = spend(&descriptors.iter().collect::<Vec<_>>());
		let external = spend(&[&descriptors[0]]);
		let split = spend(&[&descriptors[1]]);
		for output in &mut sweeper.sweeper.sweeper_state.lock().unwrap().outputs {
			output.status.broadcast(BlockHash::all_zeros(), 1_000, original.clone());
		}
		let header = next_block(&sweeper);
		sweeper.transactions_confirmed(&header, &[(0, &external)], 1_001);
		{
			let mut state = sweeper.sweeper.sweeper_state.lock().unwrap();
			state.outputs[1].status.broadcast(header.block_hash(), 1_001, split.clone());
			state.outputs.rotate_left(2);
		}
		sweeper.transaction_unconfirmed(&external.compute_txid());
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(
			txs[0].input.len(),
			1,
			"A reorg must not reunite independently broadcast batches"
		);
		assert_eq!(txs[0].input[0].previous_output.vout, 2);
		let outputs = sweeper.tracked_spendable_outputs();
		assert_eq!(
			outputs
				.iter()
				.find(|o| o.descriptor == descriptors[1])
				.unwrap()
				.status
				.latest_spending_tx(),
			Some(&split)
		);
	}

	#[test]
	fn sweep_defers_uneconomic_inputs_until_fees_fall() {
		let sweeper = test_sweeper(10_000);
		let valuable = sweep_descriptor(&sweeper, 0, 100_000);
		let small = sweep_descriptor(&sweeper, 1, 2_000);
		let dust = sweep_descriptor(&sweeper, 2, 1);
		track(&sweeper, vec![valuable.clone(), small.clone(), dust.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(
			txs[0].input.len(),
			1,
			"Uneconomic inputs must not consume other outputs' value"
		);
		assert_eq!(
			txs[0].input[0].previous_output,
			valuable.spendable_outpoint().into_bitcoin_outpoint()
		);
		for output in sweeper.tracked_spendable_outputs() {
			assert_eq!(output.status.latest_spending_tx().is_some(), output.descriptor == valuable);
		}
		*sweeper.sweeper.fee_estimator.sat_per_kw.lock().unwrap() = 253;
		for _ in 0..3 {
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		}
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(
			txs[0].input[0].previous_output,
			small.spendable_outpoint().into_bitcoin_outpoint()
		);
		assert!(sweeper.tracked_spendable_outputs().iter().any(|o| o.descriptor == dust
			&& matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. })));
	}

	#[test]
	fn sweep_requires_a_non_dust_destination() {
		let sweeper = test_sweeper(1_000);
		track(&sweeper, vec![sweep_descriptor(&sweeper, 0, 500)]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert!(
			sweeper.sweeper.broadcaster.txn_broadcast().is_empty(),
			"A sweep must recover a non-dust output"
		);
		assert!(matches!(
			sweeper.tracked_spendable_outputs()[0].status,
			OutputSpendStatus::PendingInitialBroadcast { .. }
		));
		*sweeper.sweeper.fee_estimator.sat_per_kw.lock().unwrap() = 253;
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].output.len(), 1);
		assert!(txs[0].output[0].value >= txs[0].output[0].script_pubkey.minimal_non_dust());
	}

	#[test]
	fn sweep_uses_the_relay_fee_floor() {
		let sweeper = test_sweeper(0);
		track(&sweeper, vec![sweep_descriptor(&sweeper, 0, 100_000)]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let tx = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert!(
			100_000 - tx.output[0].value.to_sat() >= tx.weight().to_wu() / 4,
			"Sweeps must pay at least the relay fee floor"
		);
	}

	#[test]
	fn sweep_combines_small_positive_value_inputs() {
		let sweeper = test_sweeper(1_000);
		track(&sweeper, (0..3).map(|i| sweep_descriptor(&sweeper, i, 450)).collect());
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 3);
		assert_eq!(txs[0].output.len(), 1);
		assert!(txs[0].output[0].value >= txs[0].output[0].script_pubkey.minimal_non_dust());
	}

	#[test]
	fn sweep_splits_oversized_persisted_batches() {
		let sweeper = test_sweeper(1_000);
		let descriptors: Vec<_> =
			(0..3_000).map(|i| sweep_descriptor(&sweeper, i, 10_000)).collect();
		let refs: Vec<_> = descriptors.iter().collect();
		let script = sweeper.sweeper.output_spender.get_destination_script([0; 32]).unwrap();
		let oversized = sweeper
			.sweeper
			.output_spender
			.spend_spendable_outputs(&refs, vec![], script, 1_000, None, &Secp256k1::new())
			.unwrap();
		assert!(oversized.weight().to_wu() > bitcoin::policy::MAX_STANDARD_TX_WEIGHT as u64);
		track(&sweeper, descriptors);
		for output in &mut sweeper.sweeper.sweeper_state.lock().unwrap().outputs {
			output.status.broadcast(BlockHash::all_zeros(), 999, oversized.clone());
		}
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert!(
			txs[0].weight().to_wu() <= bitcoin::policy::MAX_STANDARD_TX_WEIGHT as u64,
			"Persisted nonstandard batches must be split into relayable transactions"
		);
	}

	#[test]
	fn sweep_limits_transaction_weight() {
		let sweeper = test_sweeper(1_000);
		track(&sweeper, (0..3_000).map(|i| sweep_descriptor(&sweeper, i, 10_000)).collect());
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert!(
			txs[0].weight().to_wu() <= bitcoin::policy::MAX_STANDARD_TX_WEIGHT as u64,
			"A large backlog must produce standard-sized transactions"
		);
		assert!(sweeper
			.tracked_spendable_outputs()
			.iter()
			.any(|o| o.status.latest_spending_tx().is_none()));
	}

	fn restart(sweeper: &TestSweeper) -> TestSweeper {
		let inner = &sweeper.sweeper;
		let store = Arc::clone(&inner.kv_store.0);
		let bytes = KVStoreSync::read(
			&*store,
			OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_KEY,
		)
		.unwrap();
		let destination = inner.output_spender.get_destination_script([0; 32]).unwrap();
		let args = (
			Arc::clone(&inner.broadcaster),
			Arc::clone(&inner.fee_estimator),
			inner.chain_data_source.clone(),
			Arc::clone(&inner.output_spender),
			Arc::new(SweepDestination(Mutex::new(Ok(destination)))),
			store,
			Arc::clone(&inner.logger),
		);
		<(BlockLocator, TestSweeper)>::read(&mut &bytes[..], args).unwrap().1
	}

	fn set_feerate(sweeper: &TestSweeper, sat_per_kw: u32) {
		*sweeper.sweeper.fee_estimator.sat_per_kw.lock().unwrap() = sat_per_kw;
	}

	fn fee(tx: &Transaction, input_value: u64) -> u64 {
		input_value - tx.output.iter().map(|o| o.value.to_sat()).sum::<u64>()
	}

	fn assert_latest_spend(
		sweeper: &TestSweeper, descriptor: &SpendableOutputDescriptor, tx: &Transaction,
	) {
		let output = sweeper
			.tracked_spendable_outputs()
			.into_iter()
			.find(|o| &o.descriptor == descriptor)
			.unwrap();
		assert_eq!(output.status.latest_spending_tx(), Some(tx));
		assert_eq!(
			output.status.latest_broadcast_height(),
			Some(sweeper.current_best_block().height)
		);
	}

	fn assert_replaces(replacement: &Transaction, original: &Transaction, input_value: u64) {
		let (new_fee, old_fee) = (fee(replacement, input_value), fee(original, input_value));
		assert!(
			new_fee
				>= old_fee
					+ fee_for_weight(
						INCREMENTAL_RELAY_FEE_SAT_PER_1000_WEIGHT as u32,
						replacement.weight().to_wu()
					),
			"A replacement must pay for its own relay on top of the original's fee"
		);
		assert!(
			new_fee as u128 * original.weight().to_wu() as u128
				> old_fee as u128 * replacement.weight().to_wu() as u128,
			"A replacement must pay a strictly higher feerate than the original"
		);
	}

	#[test]
	fn sweep_rebroadcasts_its_spend_until_a_replacement_can_relay() {
		let sweeper = test_sweeper(1_000);
		let descriptor = sweep_descriptor(&sweeper, 0, 100_000);
		track(&sweeper, vec![descriptor.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();

		for sat_per_kw in [1_001, 1_000, 1_252, 500, 253] {
			set_feerate(&sweeper, sat_per_kw);
			next_block(&sweeper);
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
			assert_eq!(
				sweeper.sweeper.broadcaster.txn_broadcast(),
				vec![original.clone()],
				"At {sat_per_kw} sat/kW the original must be rebroadcast unchanged"
			);
			assert_latest_spend(&sweeper, &descriptor, &original);
		}

		set_feerate(&sweeper, 2_000);
		next_block(&sweeper);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let replacement = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_ne!(replacement, original);
		assert_replaces(&replacement, &original, 100_000);
		assert_latest_spend(&sweeper, &descriptor, &replacement);
	}

	#[test]
	fn sweep_replaces_a_batch_with_an_input_that_became_uneconomic() {
		let sweeper = test_sweeper(1_000);
		let large = sweep_descriptor(&sweeper, 0, 100_000);
		let small = sweep_descriptor(&sweeper, 1, 1_000);
		let small_weight = sweeper.sweeper.output_spender.get_spendable_output_input_weight(&small);
		assert!(fee_for_weight(1_000, small_weight) < 1_000);
		assert!(fee_for_weight(10_000, small_weight) > 1_000);
		let inputs = |tx: &Transaction| {
			let mut inputs: Vec<_> = tx.input.iter().map(|i| i.previous_output).collect();
			inputs.sort();
			inputs
		};
		track(&sweeper, vec![large.clone(), small.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_eq!(original.input.len(), 2);

		set_feerate(&sweeper, 10_000);
		next_block(&sweeper);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let mut txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		let replacement = txs.pop().unwrap();
		assert_ne!(replacement, original, "A small input must not hold back the batch's fee bump");
		assert_eq!(inputs(&replacement), inputs(&original));
		assert_replaces(&replacement, &original, 101_000);
		assert_latest_spend(&sweeper, &large, &replacement);
		assert_latest_spend(&sweeper, &small, &replacement);
	}

	#[test]
	fn sweep_rebroadcasts_its_persisted_spend_after_a_restart() {
		let sweeper = test_sweeper(1_000);
		let descriptor = sweep_descriptor(&sweeper, 0, 100_000);
		track(&sweeper, vec![descriptor.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();

		let restarted = restart(&sweeper);
		next_block(&restarted);
		restarted.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert_eq!(restarted.sweeper.broadcaster.txn_broadcast(), vec![original.clone()]);
		assert_latest_spend(&restarted, &descriptor, &original);

		set_feerate(&restarted, 2_000);
		next_block(&restarted);
		restarted.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let replacement = restarted.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_replaces(&replacement, &original, 100_000);
		assert_latest_spend(&restarted, &descriptor, &replacement);
	}

	#[test]
	fn sweep_rebroadcasts_a_pending_batch_beside_an_uneconomic_output() {
		let sweeper = test_sweeper(10_000);
		let pending = sweep_descriptor(&sweeper, 0, 100_000);
		track(&sweeper, vec![pending.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		// Worth less than the fee for its own input at this estimate.
		let small = sweep_descriptor(&sweeper, 1, 1_000);
		track(&sweeper, vec![small.clone()]);

		for _ in 0..2 {
			next_block(&sweeper);
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
			assert_eq!(sweeper.sweeper.broadcaster.txn_broadcast(), vec![original.clone()]);
			assert_latest_spend(&sweeper, &pending, &original);

			let tracked = sweeper.tracked_spendable_outputs();
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
			assert!(sweeper.sweeper.broadcaster.txn_broadcast().is_empty());
			assert_eq!(sweeper.tracked_spendable_outputs(), tracked);
			assert!(tracked.iter().any(|o| o.descriptor == small
				&& matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. })));
		}
	}

	struct DummyBroadcaster;
	impl BroadcasterInterface for DummyBroadcaster {
		fn broadcast_transactions(&self, _: &[(&Transaction, TransactionType)]) {}
	}

	struct DummyFeeEstimator;
	impl FeeEstimator for DummyFeeEstimator {
		fn get_est_sat_per_1000_weight(&self, _: ConfirmationTarget) -> u32 {
			1000
		}
	}

	struct DummyFilter;
	impl Filter for DummyFilter {
		fn register_tx(&self, _: &Txid, _: &bitcoin::Script) {}
		fn register_output(&self, _: WatchedOutput) {}
	}

	struct DummyLogger;
	impl Logger for DummyLogger {
		fn log(&self, _: Record) {}
	}

	struct DummyOutputSpender;
	impl OutputSpender for DummyOutputSpender {
		fn spend_spendable_outputs(
			&self, _: &[&SpendableOutputDescriptor], _: Vec<TxOut>, _: ScriptBuf, _: u32,
			_: Option<LockTime>, _: &Secp256k1<All>,
		) -> Result<Transaction, ()> {
			Ok(Transaction {
				version: Version::TWO,
				lock_time: LockTime::ZERO,
				input: Vec::new(),
				output: Vec::new(),
			})
		}
	}

	struct DummyChangeDestSource;
	impl ChangeDestinationSource for DummyChangeDestSource {
		fn get_change_destination_script<'a>(
			&'a self,
		) -> impl Future<Output = Result<ScriptBuf, ()>> + MaybeSend + 'a {
			core_future::ready(Ok(ScriptBuf::new()))
		}
	}

	struct PendingKVStore;
	impl KVStore for PendingKVStore {
		fn read(
			&self, _: &str, _: &str, _: &str,
		) -> impl Future<Output = Result<Vec<u8>, io::Error>> + 'static + MaybeSend {
			core_future::ready(Err(io::Error::new(io::ErrorKind::NotFound, "")))
		}
		fn write(
			&self, _: &str, _: &str, _: &str, _: Vec<u8>,
		) -> impl Future<Output = Result<(), io::Error>> + 'static + MaybeSend {
			core_future::pending()
		}
		fn remove(
			&self, _: &str, _: &str, _: &str, _: bool,
		) -> impl Future<Output = Result<(), io::Error>> + 'static + MaybeSend {
			core_future::ready(Ok(()))
		}
		fn list(
			&self, _: &str, _: &str,
		) -> impl Future<Output = Result<Vec<String>, io::Error>> + 'static + MaybeSend {
			core_future::ready(Ok(Vec::new()))
		}
	}

	fn test_descriptor() -> SpendableOutputDescriptor {
		SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 0 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: ScriptBuf::new() },
			channel_keys_id: None,
		}
	}

	fn check_duplicate_tracking_waits_for_persistence(cancel_first: bool) {
		let store = TestStore::new(false);
		let sweeper = OutputSweeper::new(
			BlockLocator::new(BlockHash::all_zeros(), 1_000),
			DummyBroadcaster,
			DummyFeeEstimator,
			None::<DummyFilter>,
			DummyOutputSpender,
			Box::new(DummyChangeDestSource),
			&store,
			DummyLogger,
		);
		let waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&waker);
		let mut first = Box::pin(sweeper.track_spendable_outputs(
			vec![test_descriptor()],
			None,
			None,
			false,
			None,
		));
		assert_eq!(first.as_mut().poll(&mut ctx), Poll::Pending);
		let mut first = Some(first);
		if cancel_first {
			drop(first.take());
		}

		let mut retry = pin!(sweeper.track_spendable_outputs(
			vec![test_descriptor()],
			None,
			None,
			false,
			None,
		));
		assert_eq!(
			retry.as_mut().poll(&mut ctx),
			Poll::Pending,
			"Duplicate tracking must await durable persistence",
		);
		assert_eq!(
			store
				.list_pending_async_writes(
					OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
					OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
					OUTPUT_SWEEPER_PERSISTENCE_KEY,
				)
				.len(),
			2
		);
		store.complete_all_async_writes();
		assert_eq!(retry.as_mut().poll(&mut ctx), Poll::Ready(Ok(())));
		if let Some(mut first) = first {
			assert_eq!(first.as_mut().poll(&mut ctx), Poll::Ready(Ok(())));
		}
		assert_eq!(sweeper.tracked_spendable_outputs().len(), 1);
	}

	#[test]
	fn cancelled_tracking_retries_persistence() {
		check_duplicate_tracking_waits_for_persistence(true);
	}

	#[test]
	fn concurrent_duplicate_tracking_waits_for_persistence() {
		check_duplicate_tracking_waits_for_persistence(false);
	}

	struct FailingChangeDestSource;
	impl ChangeDestinationSource for FailingChangeDestSource {
		fn get_change_destination_script<'a>(
			&'a self,
		) -> impl Future<Output = Result<ScriptBuf, ()>> + MaybeSend + 'a {
			core_future::ready(Err(()))
		}
	}

	struct FailingOutputSpender;
	impl OutputSpender for FailingOutputSpender {
		fn spend_spendable_outputs(
			&self, _: &[&SpendableOutputDescriptor], _: Vec<TxOut>, _: ScriptBuf, _: u32,
			_: Option<LockTime>, _: &Secp256k1<All>,
		) -> Result<Transaction, ()> {
			Err(())
		}
	}

	fn check_failed_sweep_persists_chain_state<D: ChangeDestinationSource, O: OutputSpender>(
		change_source: D, spender: O,
	) {
		let store = TestStore::new(false);
		let initial_hash = BlockHash::from_byte_array([1; 32]);
		let sweeper = OutputSweeper::new(
			BlockLocator::new(initial_hash, 1_000),
			DummyBroadcaster,
			DummyFeeEstimator,
			None::<DummyFilter>,
			spender,
			Box::new(change_source),
			KVStoreSyncWrapper(&store),
			DummyLogger,
		);
		let waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&waker);
		assert_eq!(
			pin!(sweeper.track_spendable_outputs(
				vec![test_descriptor()],
				None,
				None,
				false,
				None,
			))
			.as_mut()
			.poll(&mut ctx),
			Poll::Ready(Ok(()))
		);

		let header = Header {
			version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
			prev_blockhash: initial_hash,
			merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
			time: 1,
			bits: bitcoin::pow::CompactTarget::from_consensus(42),
			nonce: 42,
		};
		sweeper.best_block_updated(&header, 1_001);
		assert_eq!(
			pin!(sweeper.regenerate_and_broadcast_spend_if_necessary()).as_mut().poll(&mut ctx),
			Poll::Ready(Err(()))
		);
		let bytes = KVStoreSync::read(
			&store,
			OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_KEY,
		)
		.unwrap();
		let persisted_state = SweeperState::read(&mut &bytes[..]).unwrap();
		assert_eq!(
			persisted_state.best_block,
			sweeper.current_best_block(),
			"Failed sweeps must persist chain progress",
		);
	}

	#[test]
	fn address_failure_persists_chain_state() {
		check_failed_sweep_persists_chain_state(FailingChangeDestSource, DummyOutputSpender);
	}

	#[test]
	fn signing_failure_persists_chain_state() {
		check_failed_sweep_persists_chain_state(DummyChangeDestSource, FailingOutputSpender);
	}

	#[test]
	fn pending_sweep_flag_resets_after_future_drop() {
		let best_block = BlockLocator::new(BlockHash::all_zeros(), 1_000);

		let sweeper: OutputSweeper<
			DummyBroadcaster,
			Box<DummyChangeDestSource>,
			DummyFeeEstimator,
			DummyFilter,
			PendingKVStore,
			DummyLogger,
			DummyOutputSpender,
		> = OutputSweeper::new(
			best_block,
			DummyBroadcaster,
			DummyFeeEstimator,
			None,
			DummyOutputSpender,
			Box::new(DummyChangeDestSource),
			PendingKVStore,
			DummyLogger,
		);

		// Inject a tracked output directly so the sweep loop has work to do.
		let descriptor = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 0 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: ScriptBuf::new() },
			channel_keys_id: None,
		};
		sweeper.sweeper_state.lock().unwrap().outputs.push(TrackedSpendableOutput {
			descriptor,
			channel_id: None,
			counterparty_node_id: None,
			status: OutputSpendStatus::PendingInitialBroadcast { delayed_until_height: None },
		});

		// Start a sweep, poll once (the persist step stays Pending because our KVStore's
		// `write` future is `future::pending()`), then drop the future to mimic
		// cancellation - the sort of thing a `tokio::time::timeout` wrapper produces.
		{
			let mut fut = pin!(sweeper.regenerate_and_broadcast_spend_if_necessary());
			let waker = dummy_waker();
			let mut ctx = task::Context::from_waker(&waker);
			assert!(matches!(fut.as_mut().poll(&mut ctx), Poll::Pending));
		}

		// Once the future has been dropped, `pending_sweep` must be cleared. The bug
		// is that the flag is only ever cleared after the inner future returns, so a
		// dropped future leaves it stuck `true` and every subsequent call to
		// `regenerate_and_broadcast_spend_if_necessary` short-circuits with `Ok(())`,
		// permanently disabling the sweeper.
		assert!(
			!sweeper.pending_sweep.load(Ordering::Acquire),
			"pending_sweep flag was not reset when the future was dropped",
		);
	}

	#[test]
	fn filtered_block_connected_allows_same_block_rescan() {
		let best_block = BlockLocator::new(BlockHash::all_zeros(), 0);
		let sweeper: OutputSweeper<
			DummyBroadcaster,
			Box<DummyChangeDestSource>,
			DummyFeeEstimator,
			DummyFilter,
			PendingKVStore,
			DummyLogger,
			DummyOutputSpender,
		> = OutputSweeper::new(
			best_block.clone(),
			DummyBroadcaster,
			DummyFeeEstimator,
			None,
			DummyOutputSpender,
			Box::new(DummyChangeDestSource),
			PendingKVStore,
			DummyLogger,
		);

		let header = Header {
			version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
			prev_blockhash: best_block.block_hash,
			merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
			time: 1,
			bits: bitcoin::pow::CompactTarget::from_consensus(42),
			nonce: 42,
		};
		let tracked_outpoint = bitcoin::OutPoint { txid: Txid::all_zeros(), vout: 0 };
		let spending_tx = Transaction {
			version: Version::TWO,
			lock_time: LockTime::ZERO,
			input: vec![bitcoin::TxIn { previous_output: tracked_outpoint, ..Default::default() }],
			output: Vec::new(),
		};
		let descriptor = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: tracked_outpoint.txid, index: tracked_outpoint.vout as u16 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: ScriptBuf::new() },
			channel_keys_id: None,
		};
		sweeper.sweeper_state.lock().unwrap().outputs.push(TrackedSpendableOutput {
			descriptor,
			channel_id: None,
			counterparty_node_id: None,
			status: OutputSpendStatus::PendingFirstConfirmation {
				first_broadcast_hash: best_block.block_hash,
				latest_broadcast_height: best_block.height,
				latest_spending_tx: spending_tx.clone(),
			},
		});

		sweeper.filtered_block_connected(&header, &[], 1);
		let txdata = [(0, &spending_tx)];
		sweeper.filtered_block_connected(&header, &txdata, 1);

		let current_best_block = sweeper.current_best_block();
		assert_eq!(current_best_block.block_hash, header.block_hash());
		assert_eq!(current_best_block.height, 1);
		assert_eq!(current_best_block.get_hash_at_height(0), Some(best_block.block_hash));
		assert!(matches!(
			sweeper.tracked_spendable_outputs()[0].status,
			OutputSpendStatus::PendingThresholdConfirmations {
				confirmation_height: 1,
				confirmation_hash,
				..
			} if confirmation_hash == header.block_hash()
		));
	}

	fn delayed_payment_descriptor(
		keys: &KeysManager, index: u16, value: u64, to_self_delay: u16,
	) -> SpendableOutputDescriptor {
		use crate::ln::chan_utils::get_revokeable_redeemscript;
		use crate::ln::channel_keys::{DelayedPaymentKey, RevocationKey};
		use crate::sign::{ChannelSigner, DelayedPaymentOutputDescriptor};
		use bitcoin::secp256k1::SecretKey;

		let secp_ctx = Secp256k1::new();
		let channel_keys_id = [7u8; 32];
		let signer = keys.derive_channel_signer(channel_keys_id);
		let delayed_payment_basepoint = signer.pubkeys(&secp_ctx).delayed_payment_basepoint;
		let per_commitment_point =
			PublicKey::from_secret_key(&secp_ctx, &SecretKey::from_slice(&[2u8; 32]).unwrap());
		let revocation_pubkey = RevocationKey(PublicKey::from_secret_key(
			&secp_ctx,
			&SecretKey::from_slice(&[3u8; 32]).unwrap(),
		));
		let delayed_payment_key = DelayedPaymentKey::from_basepoint(
			&secp_ctx,
			&delayed_payment_basepoint,
			&per_commitment_point,
		);
		let witness_script =
			get_revokeable_redeemscript(&revocation_pubkey, to_self_delay, &delayed_payment_key);
		SpendableOutputDescriptor::DelayedPaymentOutput(DelayedPaymentOutputDescriptor {
			outpoint: OutPoint { txid: Txid::all_zeros(), index },
			per_commitment_point,
			to_self_delay,
			output: TxOut {
				value: Amount::from_sat(value),
				script_pubkey: witness_script.to_p2wsh(),
			},
			revocation_pubkey,
			channel_keys_id,
			channel_value_satoshis: 1_000_000,
			channel_transaction_parameters: None,
		})
	}

	struct CountingDestination {
		script: Mutex<Result<ScriptBuf, ()>>,
		calls: core::sync::atomic::AtomicUsize,
	}

	impl CountingDestination {
		fn new(script: ScriptBuf) -> Self {
			Self { script: Mutex::new(Ok(script)), calls: core::sync::atomic::AtomicUsize::new(0) }
		}
		fn calls(&self) -> usize {
			self.calls.load(Ordering::SeqCst)
		}
	}

	impl ChangeDestinationSourceSync for CountingDestination {
		fn get_change_destination_script(&self) -> Result<ScriptBuf, ()> {
			self.calls.fetch_add(1, Ordering::SeqCst);
			self.script.lock().unwrap().clone()
		}
	}

	struct CountingStore {
		inner: TestStore,
		writes: core::sync::atomic::AtomicUsize,
	}

	impl CountingStore {
		fn new() -> Self {
			Self { inner: TestStore::new(false), writes: core::sync::atomic::AtomicUsize::new(0) }
		}
		fn writes(&self) -> usize {
			self.writes.load(Ordering::SeqCst)
		}
	}

	impl KVStoreSync for CountingStore {
		fn read(
			&self, primary_namespace: &str, secondary_namespace: &str, key: &str,
		) -> io::Result<Vec<u8>> {
			KVStoreSync::read(&self.inner, primary_namespace, secondary_namespace, key)
		}
		fn write(
			&self, primary_namespace: &str, secondary_namespace: &str, key: &str, buf: Vec<u8>,
		) -> io::Result<()> {
			self.writes.fetch_add(1, Ordering::SeqCst);
			KVStoreSync::write(&self.inner, primary_namespace, secondary_namespace, key, buf)
		}
		fn remove(
			&self, primary_namespace: &str, secondary_namespace: &str, key: &str, lazy: bool,
		) -> io::Result<()> {
			KVStoreSync::remove(&self.inner, primary_namespace, secondary_namespace, key, lazy)
		}
		fn list(
			&self, primary_namespace: &str, secondary_namespace: &str,
		) -> io::Result<Vec<String>> {
			KVStoreSync::list(&self.inner, primary_namespace, secondary_namespace)
		}
	}

	#[test]
	fn sweep_fee_percent_validates_bounds_without_clamping() {
		assert_eq!(SweepFeePercent::new(0), Err(InvalidSweepFeePercent(0)));
		assert_eq!(SweepFeePercent::new(100), Err(InvalidSweepFeePercent(100)));
		assert_eq!(SweepFeePercent::new(255), Err(InvalidSweepFeePercent(255)));
		assert_eq!(SweepFeePercent::new(1).map(SweepFeePercent::as_u8), Ok(1));
		assert_eq!(SweepFeePercent::new(30).map(SweepFeePercent::as_u8), Ok(30));
		assert_eq!(SweepFeePercent::new(99).map(SweepFeePercent::as_u8), Ok(99));
	}

	#[test]
	fn external_spend_of_deferred_output_confirms_and_prunes_pre_and_post_restart() {
		let policy =
			SweepFeePolicy { max_feerate_sat_per_1000_weight: Some(2_500), max_fee_percent: None };

		for across_restart in [false, true] {
			let sweeper = test_sweeper(20_000).with_fee_policy(policy);
			let desc = sweep_descriptor(&sweeper, 0, 100_000);
			let desc_script = match &desc {
				SpendableOutputDescriptor::StaticOutput { output, .. } => {
					output.script_pubkey.clone()
				},
				_ => unreachable!(),
			};
			track(&sweeper, vec![desc.clone()]);

			assert!(
				sweeper
					.sweeper
					.chain_data_source
					.as_ref()
					.unwrap()
					.watched_outputs
					.lock()
					.unwrap()
					.contains(&(desc.spendable_outpoint(), desc_script.clone())),
				"track_spendable_outputs must register watched outputs with Filter"
			);

			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
			assert!(sweeper.sweeper.broadcaster.txn_broadcast().is_empty());
			assert!(matches!(
				sweeper.tracked_spendable_outputs()[0].status,
				OutputSpendStatus::PendingInitialBroadcast { .. }
			));

			let active =
				if across_restart { restart(&sweeper).with_fee_policy(policy) } else { sweeper };

			let external_tx = Transaction {
				version: Version::TWO,
				lock_time: LockTime::ZERO,
				input: vec![bitcoin::TxIn {
					previous_output: desc.spendable_outpoint().into_bitcoin_outpoint(),
					..Default::default()
				}],
				output: vec![TxOut { value: Amount::from_sat(99_000), script_pubkey: desc_script }],
			};
			let conf_header = next_block(&active);
			let conf_height = active.current_best_block().height;
			active.transactions_confirmed(&conf_header, &[(0, &external_tx)], conf_height);

			let tracked = active.tracked_spendable_outputs_with_holds();
			assert_eq!(tracked.len(), 1);
			assert_eq!(tracked[0].1, None);
			assert!(matches!(
				tracked[0].0.status,
				OutputSpendStatus::PendingThresholdConfirmations {
					confirmation_height,
					confirmation_hash,
					..
				} if confirmation_height == conf_height
					&& confirmation_hash == conf_header.block_hash()
			));

			let prune_height = conf_height + PRUNE_DELAY_BLOCKS - 1;
			let mut best = active.current_best_block();
			let prune_header = Header {
				version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
				prev_blockhash: best.block_hash,
				merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
				time: prune_height,
				bits: bitcoin::pow::CompactTarget::from_consensus(42),
				nonce: 42,
			};
			active.best_block_updated(&prune_header, prune_height);
			best = active.current_best_block();
			assert_eq!(best.height, prune_height);
			assert!(active.tracked_spendable_outputs().is_empty());
		}
	}

	#[test]
	fn sweep_defers_fresh_output_over_max_feerate_and_recovers_on_drop_or_restart() {
		let policy =
			SweepFeePolicy { max_feerate_sat_per_1000_weight: Some(6_250), max_fee_percent: None };
		let sweeper = test_sweeper(20_000).with_fee_policy(policy);
		let desc = sweep_descriptor(&sweeper, 0, 100_000);
		track(&sweeper, vec![desc.clone()]);

		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert!(sweeper.sweeper.broadcaster.txn_broadcast().is_empty());
		let tracked = sweeper.tracked_spendable_outputs_with_holds();
		assert_eq!(tracked.len(), 1);
		assert!(matches!(tracked[0].0.status, OutputSpendStatus::PendingInitialBroadcast { .. }));
		assert_eq!(
			tracked[0].1,
			Some(SweepHoldReason::FeeRateOverLimit {
				estimate_sat_per_1000_weight: 20_000,
				max_sat_per_1000_weight: 6_250,
			})
		);

		let raised = restart(&sweeper).with_fee_policy(SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(25_000),
			max_fee_percent: None,
		});
		assert_eq!(raised.tracked_spendable_outputs_with_holds()[0].1, None);
		raised.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert_eq!(raised.sweeper.broadcaster.txn_broadcast().len(), 1);

		set_feerate(&sweeper, 6_250);
		assert_eq!(sweeper.tracked_spendable_outputs_with_holds()[0].1, None);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert_eq!(sweeper.sweeper.broadcaster.txn_broadcast().len(), 1);
	}

	#[test]
	fn sweep_floors_max_feerate_at_relay_fee_floor() {
		let policy =
			SweepFeePolicy { max_feerate_sat_per_1000_weight: Some(100), max_fee_percent: None };
		let sweeper = test_sweeper(500).with_fee_policy(policy);
		track(&sweeper, vec![sweep_descriptor(&sweeper, 0, 100_000)]);

		assert_eq!(
			sweeper.tracked_spendable_outputs_with_holds()[0].1,
			Some(SweepHoldReason::FeeRateOverLimit {
				estimate_sat_per_1000_weight: 500,
				max_sat_per_1000_weight: FEERATE_FLOOR_SATS_PER_KW,
			})
		);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert!(sweeper.sweeper.broadcaster.txn_broadcast().is_empty());

		set_feerate(&sweeper, 0);
		assert_eq!(sweeper.tracked_spendable_outputs_with_holds()[0].1, None);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert_eq!(sweeper.sweeper.broadcaster.txn_broadcast().len(), 1);
	}

	#[test]
	fn sweep_never_starves_live_respend_behind_deferred_fresh_and_marks_queued_unheld() {
		let max_percent = SweepFeePercent::new(30).unwrap();
		let policy = SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(10_000),
			max_fee_percent: Some(max_percent),
		};
		let sweeper = test_sweeper(1_000).with_fee_policy(policy);
		let a_desc = sweep_descriptor(&sweeper, 0, 100_000);
		track(&sweeper, vec![a_desc.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let a_original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();

		set_feerate(&sweeper, 6_250);
		let b_desc = delayed_payment_descriptor(&sweeper.sweeper.output_spender, 1, 2_500, 1440);
		let c_desc = sweep_descriptor(&sweeper, 2, 100_000);
		{
			let mut state = sweeper.sweeper.sweeper_state.lock().unwrap();
			let a_entry = state.outputs.remove(0);
			state.outputs = vec![
				TrackedSpendableOutput {
					descriptor: b_desc.clone(),
					channel_id: None,
					counterparty_node_id: None,
					status: OutputSpendStatus::PendingInitialBroadcast {
						delayed_until_height: None,
					},
				},
				a_entry,
				TrackedSpendableOutput {
					descriptor: c_desc.clone(),
					channel_id: None,
					counterparty_node_id: None,
					status: OutputSpendStatus::PendingInitialBroadcast {
						delayed_until_height: None,
					},
				},
			];
		}

		next_block(&sweeper);
		let with_holds = sweeper.tracked_spendable_outputs_with_holds();
		let hold_for = |d: &SpendableOutputDescriptor| {
			with_holds.iter().find(|(o, _)| &o.descriptor == d).unwrap().1
		};
		assert_eq!(
			hold_for(&b_desc),
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 3_019, max_percent })
		);
		assert_eq!(hold_for(&a_desc), None);
		assert_eq!(
			hold_for(&c_desc),
			None,
			"Admitted fresh output queued behind an executable respend must report hold: None"
		);

		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let bump = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_eq!(bump.input.len(), 1);
		assert_eq!(
			bump.input[0].previous_output,
			a_desc.spendable_outpoint().into_bitcoin_outpoint()
		);
		assert_replaces(&bump, &a_original, 100_000);

		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let c_tx = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_eq!(c_tx.input.len(), 1);
		assert_eq!(
			c_tx.input[0].previous_output,
			c_desc.spendable_outpoint().into_bitcoin_outpoint()
		);
		let tracked = sweeper.tracked_spendable_outputs_with_holds();
		let b_state = tracked.iter().find(|(o, _)| o.descriptor == b_desc).unwrap();
		assert!(matches!(b_state.0.status, OutputSpendStatus::PendingInitialBroadcast { .. }));
		assert_eq!(
			b_state.1,
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 3_019, max_percent })
		);
	}

	#[test]
	fn sweep_excludes_over_share_hostages_and_amortizes_compatible_outputs() {
		let max_percent = SweepFeePercent::new(30).unwrap();
		let policy = SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(6_250),
			max_fee_percent: Some(max_percent),
		};

		let sweeper = test_sweeper(6_250).with_fee_policy(policy);
		let large = delayed_payment_descriptor(&sweeper.sweeper.output_spender, 0, 50_000, 1440);
		let mut descriptors = vec![large.clone()];
		for i in 1..=12 {
			descriptors.push(delayed_payment_descriptor(
				&sweeper.sweeper.output_spender,
				i,
				2_500,
				1440,
			));
		}
		track(&sweeper, descriptors);

		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 1);
		assert_eq!(
			txs[0].input[0].previous_output,
			large.spendable_outpoint().into_bitcoin_outpoint()
		);
		let tracked = sweeper.tracked_spendable_outputs_with_holds();
		let held_small: Vec<_> = tracked.iter().filter(|(o, _)| o.descriptor != large).collect();
		assert_eq!(held_small.len(), 12);
		for (o, hold) in held_small {
			assert!(matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. }));
			assert_eq!(
				*hold,
				Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 3_019, max_percent })
			);
		}

		let amort_sweeper = test_sweeper(4_000).with_fee_policy(policy);
		let m1 = delayed_payment_descriptor(&amort_sweeper.sweeper.output_spender, 0, 6_000, 1440);
		let m2 = delayed_payment_descriptor(&amort_sweeper.sweeper.output_spender, 1, 6_000, 1440);
		track(&amort_sweeper, vec![m1]);
		amort_sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert!(amort_sweeper.sweeper.broadcaster.txn_broadcast().is_empty());
		assert_eq!(
			amort_sweeper.tracked_spendable_outputs_with_holds()[0].1,
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 1_932, max_percent })
		);
		track(&amort_sweeper, vec![m2]);
		amort_sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = amort_sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 2);

		let reject_sweeper = test_sweeper(4_000).with_fee_policy(policy);
		let r1 = delayed_payment_descriptor(&reject_sweeper.sweeper.output_spender, 0, 4_500, 1440);
		let r2 = delayed_payment_descriptor(&reject_sweeper.sweeper.output_spender, 1, 4_500, 1440);
		track(&reject_sweeper, vec![r1, r2]);
		reject_sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert!(reject_sweeper.sweeper.broadcaster.txn_broadcast().is_empty());
		for (o, hold) in reject_sweeper.tracked_spendable_outputs_with_holds() {
			assert!(matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. }));
			assert_eq!(
				hold,
				Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 1_932, max_percent })
			);
		}
	}

	#[test]
	fn sweep_hold_fee_sat_is_monotonic_across_marginal_and_batch_share_boundary() {
		let max_percent = SweepFeePercent::new(30).unwrap();
		let policy = SweepFeePolicy {
			max_feerate_sat_per_1000_weight: None,
			max_fee_percent: Some(max_percent),
		};
		let sweeper = test_sweeper(3_800).with_fee_policy(policy);
		let desc = delayed_payment_descriptor(&sweeper.sweeper.output_spender, 0, 4_000, 1440);
		let w = sweeper.sweeper.output_spender.get_spendable_output_input_weight(&desc);
		assert_eq!(w, 317);
		track(&sweeper, vec![desc]);

		let hold_high = sweeper.tracked_spendable_outputs_with_holds()[0].1;
		assert_eq!(
			hold_high,
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 1_836, max_percent })
		);

		set_feerate(&sweeper, 3_750);
		let hold_low = sweeper.tracked_spendable_outputs_with_holds()[0].1;
		assert_eq!(
			hold_low,
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 1_812, max_percent })
		);
	}

	#[test]
	fn sweep_classifies_dust_only_failure_as_uneconomic_not_fee_share() {
		let policy = SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(6_250),
			max_fee_percent: Some(SweepFeePercent::new(30).unwrap()),
		};
		let sweeper = test_sweeper(253).with_fee_policy(policy);
		track(&sweeper, vec![sweep_descriptor(&sweeper, 0, 400)]);

		assert_eq!(
			sweeper.tracked_spendable_outputs_with_holds()[0].1,
			Some(SweepHoldReason::Uneconomic { fee_sat: 111 })
		);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert!(sweeper.sweeper.broadcaster.txn_broadcast().is_empty());
	}

	#[test]
	fn sweep_packs_over_252_inputs_with_exact_varint_weight_and_trims_boundary() {
		let sweeper = test_sweeper(1_000);
		track(&sweeper, (0..1_470).map(|i| sweep_descriptor(&sweeper, i, 10_000)).collect());
		assert!(
			sweeper.tracked_spendable_outputs_with_holds().iter().all(|(_, h)| h.is_none()),
			"Admitted outputs left out solely by MAX_STANDARD_TX_WEIGHT must report hold: None"
		);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 1_469);
		assert!(txs[0].weight().to_wu() <= MAX_STANDARD_TX_WEIGHT as u64);

		let max_percent = SweepFeePercent::new(30).unwrap();
		let boundary_sweeper = test_sweeper(10_000).with_fee_policy(SweepFeePolicy {
			max_feerate_sat_per_1000_weight: None,
			max_fee_percent: Some(max_percent),
		});
		let mut descriptors: Vec<_> =
			(0..252).map(|i| sweep_descriptor(&boundary_sweeper, i, 9_067)).collect();
		let high_surplus = sweep_descriptor(&boundary_sweeper, 252, 14_600);
		descriptors.push(high_surplus.clone());
		track(&boundary_sweeper, descriptors);

		assert!(
			boundary_sweeper
				.tracked_spendable_outputs_with_holds()
				.iter()
				.all(|(_, h)| h.is_none()),
			"Trimmed 253rd admitted output must carry hold: None while 252-input batch sweeps"
		);
		boundary_sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let txs = boundary_sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 252);
		assert!(
			txs[0]
				.input
				.iter()
				.any(|i| i.previous_output
					== high_surplus.spendable_outpoint().into_bitcoin_outpoint()),
			"Descending-surplus trim must keep the high-surplus output"
		);
		let remaining: Vec<_> = boundary_sweeper
			.tracked_spendable_outputs_with_holds()
			.into_iter()
			.filter(|(o, _)| matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. }))
			.collect();
		assert_eq!(remaining.len(), 1);
		assert_eq!(
			remaining[0].1,
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 4_380, max_percent })
		);
	}

	#[test]
	fn async_replan_handles_state_mutation_and_heavier_dest_script_across_await() {
		struct PausingDestSource {
			script: Mutex<ScriptBuf>,
			ready: AtomicBool,
			calls: core::sync::atomic::AtomicUsize,
		}
		struct PausingFuture<'a>(&'a PausingDestSource);
		impl Future for PausingFuture<'_> {
			type Output = Result<ScriptBuf, ()>;
			fn poll(self: Pin<&mut Self>, _cx: &mut task::Context<'_>) -> Poll<Self::Output> {
				if self.0.ready.load(Ordering::SeqCst) {
					Poll::Ready(Ok(self.0.script.lock().unwrap().clone()))
				} else {
					Poll::Pending
				}
			}
		}
		impl ChangeDestinationSource for PausingDestSource {
			fn get_change_destination_script<'a>(
				&'a self,
			) -> impl Future<Output = Result<ScriptBuf, ()>> + MaybeSend + 'a {
				self.calls.fetch_add(1, Ordering::SeqCst);
				PausingFuture(self)
			}
		}

		let keys = Arc::new(KeysManager::new(&[42; 32], 0, 0, false));
		let p2wpkh = keys.get_destination_script([0; 32]).unwrap();
		let broadcaster = Arc::new(TestBroadcaster::new(bitcoin::Network::Testnet));
		broadcaster.blocks.lock().unwrap()[0].1 = 1_000;
		let dest = Arc::new(PausingDestSource {
			script: Mutex::new(p2wpkh.clone()),
			ready: AtomicBool::new(false),
			calls: core::sync::atomic::AtomicUsize::new(0),
		});
		let store = Arc::new(CountingStore::new());
		let sweeper = OutputSweeper::new(
			BlockLocator::new(BlockHash::all_zeros(), 1_000),
			Arc::clone(&broadcaster),
			Arc::new(TestFeeEstimator::new(1_000)),
			None::<Arc<TestChainSource>>,
			Arc::clone(&keys),
			Arc::clone(&dest),
			KVStoreSyncWrapper(Arc::clone(&store)),
			Arc::new(TestLogger::new()),
		);

		let d0 = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 0 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: p2wpkh.clone() },
			channel_keys_id: None,
		};
		let d1 = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 1 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: p2wpkh.clone() },
			channel_keys_id: None,
		};
		let waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&waker);
		assert_eq!(
			pin!(sweeper.track_spendable_outputs(
				vec![d0.clone(), d1.clone()],
				None,
				None,
				false,
				None,
			))
			.as_mut()
			.poll(&mut ctx),
			Poll::Ready(Ok(()))
		);

		let mut fut = pin!(sweeper.regenerate_and_broadcast_spend_if_necessary());
		assert_eq!(fut.as_mut().poll(&mut ctx), Poll::Pending);

		sweeper.sweeper_state.lock().unwrap().outputs.remove(0);
		dest.ready.store(true, Ordering::SeqCst);
		assert_eq!(fut.as_mut().poll(&mut ctx), Poll::Ready(Ok(())));
		let txs = broadcaster.txn_broadcast();
		assert_eq!(txs.len(), 1);
		assert_eq!(txs[0].input.len(), 1);
		assert_eq!(
			txs[0].input[0].previous_output,
			d1.spendable_outpoint().into_bitcoin_outpoint()
		);

		let p2pkh = ScriptBuf::new_p2pkh(&bitcoin::PubkeyHash::all_zeros());
		assert_eq!(p2pkh.minimal_non_dust().to_sat(), 546);
		let dest_b = Arc::new(PausingDestSource {
			script: Mutex::new(p2pkh.clone()),
			ready: AtomicBool::new(true),
			calls: core::sync::atomic::AtomicUsize::new(0),
		});
		let store_b = Arc::new(CountingStore::new());
		let broadcaster_b = Arc::new(TestBroadcaster::new(bitcoin::Network::Testnet));
		broadcaster_b.blocks.lock().unwrap()[0].1 = 1_000;
		let sweeper_b = OutputSweeper::new(
			BlockLocator::new(BlockHash::all_zeros(), 1_000),
			Arc::clone(&broadcaster_b),
			Arc::new(TestFeeEstimator::new(253)),
			None::<Arc<TestChainSource>>,
			Arc::clone(&keys),
			Arc::clone(&dest_b),
			KVStoreSyncWrapper(Arc::clone(&store_b)),
			Arc::new(TestLogger::new()),
		);
		let d_small_0 = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 0 },
			output: TxOut { value: Amount::from_sat(500), script_pubkey: p2wpkh.clone() },
			channel_keys_id: None,
		};
		let d_small_1 = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 1 },
			output: TxOut { value: Amount::from_sat(100), script_pubkey: p2wpkh },
			channel_keys_id: None,
		};
		assert_eq!(
			pin!(sweeper_b.track_spendable_outputs(
				vec![d_small_0.clone(), d_small_1.clone()],
				None,
				None,
				false,
				None,
			))
			.as_mut()
			.poll(&mut ctx),
			Poll::Ready(Ok(()))
		);
		let writes_after_track = store_b.writes();
		let order_before = sweeper_b.tracked_spendable_outputs();

		assert_eq!(
			pin!(sweeper_b.regenerate_and_broadcast_spend_if_necessary()).as_mut().poll(&mut ctx),
			Poll::Ready(Ok(()))
		);
		assert_eq!(dest_b.calls.load(Ordering::SeqCst), 1);
		assert_eq!(store_b.writes(), writes_after_track, "Deferred re-plan must not dirty state");
		assert_eq!(
			sweeper_b.tracked_spendable_outputs(),
			order_before,
			"Deferred re-plan must not rotate outputs"
		);
		assert!(broadcaster_b.txn_broadcast().is_empty());

		assert_eq!(
			pin!(sweeper_b.regenerate_and_broadcast_spend_if_necessary()).as_mut().poll(&mut ctx),
			Poll::Ready(Ok(()))
		);
		assert_eq!(dest_b.calls.load(Ordering::SeqCst), 1);
		assert_eq!(store_b.writes(), writes_after_track);
		let expected_solo_fee = fee_for_weight(253, sweep_weight(1, 272, &p2pkh));
		assert_eq!(
			sweeper_b.tracked_spendable_outputs_with_holds()[0].1,
			Some(SweepHoldReason::Uneconomic { fee_sat: expected_solo_fee })
		);
	}

	#[test]
	fn signing_failure_rotates_queue_and_persists_chain_state() {
		let store = TestStore::new(false);
		let initial_hash = BlockHash::from_byte_array([1; 32]);
		let sweeper = OutputSweeper::new(
			BlockLocator::new(initial_hash, 1_000),
			DummyBroadcaster,
			DummyFeeEstimator,
			None::<DummyFilter>,
			FailingOutputSpender,
			Box::new(DummyChangeDestSource),
			KVStoreSyncWrapper(&store),
			DummyLogger,
		);
		let d0 = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 0 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: ScriptBuf::new() },
			channel_keys_id: None,
		};
		let d1 = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 1 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: ScriptBuf::new() },
			channel_keys_id: None,
		};
		let waker = dummy_waker();
		let mut ctx = task::Context::from_waker(&waker);
		assert_eq!(
			pin!(sweeper.track_spendable_outputs(
				vec![d0.clone(), d1.clone()],
				None,
				None,
				false,
				None,
			))
			.as_mut()
			.poll(&mut ctx),
			Poll::Ready(Ok(()))
		);
		let header = Header {
			version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
			prev_blockhash: initial_hash,
			merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
			time: 1,
			bits: bitcoin::pow::CompactTarget::from_consensus(42),
			nonce: 42,
		};
		sweeper.best_block_updated(&header, 1_001);
		assert_eq!(
			pin!(sweeper.regenerate_and_broadcast_spend_if_necessary()).as_mut().poll(&mut ctx),
			Poll::Ready(Err(()))
		);
		let after = sweeper.tracked_spendable_outputs();
		assert_eq!(after[0].descriptor, d1);
		assert_eq!(after[1].descriptor, d0);
		let bytes = KVStoreSync::read(
			&store,
			OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_KEY,
		)
		.unwrap();
		let persisted = SweeperState::read(&mut &bytes[..]).unwrap();
		assert_eq!(persisted.best_block.height, 1_001);
	}

	#[test]
	fn orphan_groups_stay_isolated_and_defer_on_share_without_writes() {
		let keys = Arc::new(KeysManager::new(&[42; 32], 0, 0, false));
		let destination = keys.get_destination_script([0; 32]).unwrap();
		let dest = Arc::new(CountingDestination::new(destination.clone()));
		let store = Arc::new(CountingStore::new());
		let broadcaster = Arc::new(TestBroadcaster::new(bitcoin::Network::Testnet));
		broadcaster.blocks.lock().unwrap()[0].1 = 1_000;
		let fee_estimator = Arc::new(TestFeeEstimator::new(1_000));
		let sweeper = OutputSweeperSync::new(
			BlockLocator::new(BlockHash::all_zeros(), 1_000),
			Arc::clone(&broadcaster),
			Arc::clone(&fee_estimator),
			None::<Arc<TestChainSource>>,
			Arc::clone(&keys),
			Arc::clone(&dest),
			Arc::clone(&store),
			Arc::new(TestLogger::new()),
		);

		let mk_static = |index: u16, value: u64| SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index },
			output: TxOut { value: Amount::from_sat(value), script_pubkey: destination.clone() },
			channel_keys_id: None,
		};
		let d_a0 = mk_static(0, 100_000);
		let d_a1 = mk_static(1, 100_000);
		let d_b0 = mk_static(2, 100_000);
		let d_b1 = mk_static(3, 100_000);
		let d_fresh = mk_static(4, 100_000);
		let tx_a = keys
			.spend_spendable_outputs(
				&[&d_a0, &d_a1],
				vec![],
				destination.clone(),
				1_000,
				None,
				&Secp256k1::new(),
			)
			.unwrap();
		let tx_b = keys
			.spend_spendable_outputs(
				&[&d_b0, &d_b1],
				vec![],
				destination.clone(),
				1_000,
				None,
				&Secp256k1::new(),
			)
			.unwrap();
		{
			let mut state = sweeper.sweeper.sweeper_state.lock().unwrap();
			state.outputs = vec![
				TrackedSpendableOutput {
					descriptor: d_a0.clone(),
					channel_id: None,
					counterparty_node_id: None,
					status: OutputSpendStatus::PendingFirstConfirmation {
						first_broadcast_hash: BlockHash::all_zeros(),
						latest_broadcast_height: 999,
						latest_spending_tx: tx_a,
					},
				},
				TrackedSpendableOutput {
					descriptor: d_b0.clone(),
					channel_id: None,
					counterparty_node_id: None,
					status: OutputSpendStatus::PendingFirstConfirmation {
						first_broadcast_hash: BlockHash::all_zeros(),
						latest_broadcast_height: 999,
						latest_spending_tx: tx_b,
					},
				},
				TrackedSpendableOutput {
					descriptor: d_fresh.clone(),
					channel_id: None,
					counterparty_node_id: None,
					status: OutputSpendStatus::PendingInitialBroadcast {
						delayed_until_height: None,
					},
				},
			];
		}

		for expected in [&d_a0, &d_b0, &d_fresh] {
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
			let txs = broadcaster.txn_broadcast();
			assert_eq!(txs.len(), 1);
			assert_eq!(
				txs[0].input.len(),
				1,
				"Distinct orphan groups and fresh outputs must not merge"
			);
			assert_eq!(
				txs[0].input[0].previous_output,
				expected.spendable_outpoint().into_bitcoin_outpoint()
			);
		}

		let max_percent = SweepFeePercent::new(30).unwrap();
		let sweeper = sweeper.with_fee_policy(SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(10_000),
			max_fee_percent: Some(max_percent),
		});
		*fee_estimator.sat_per_kw.lock().unwrap() = 6_250;
		let orphan_small = delayed_payment_descriptor(&keys, 10, 2_500, 1440);
		let orphan_sibling = delayed_payment_descriptor(&keys, 11, 100_000, 1440);
		let orphan_tx = keys
			.spend_spendable_outputs(
				&[&orphan_small, &orphan_sibling],
				vec![],
				destination,
				1_000,
				None,
				&Secp256k1::new(),
			)
			.unwrap();
		{
			let mut state = sweeper.sweeper.sweeper_state.lock().unwrap();
			state.outputs = vec![TrackedSpendableOutput {
				descriptor: orphan_small,
				channel_id: None,
				counterparty_node_id: None,
				status: OutputSpendStatus::PendingFirstConfirmation {
					first_broadcast_hash: BlockHash::all_zeros(),
					latest_broadcast_height: 999,
					latest_spending_tx: orphan_tx,
				},
			}];
			state.dirty = false;
		}
		let dest_calls_before = dest.calls();
		let writes_before = store.writes();
		for _ in 0..5 {
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		}
		assert!(broadcaster.txn_broadcast().is_empty());
		assert_eq!(dest.calls(), dest_calls_before);
		assert_eq!(store.writes(), writes_before);
		assert_eq!(
			sweeper.tracked_spendable_outputs_with_holds()[0].1,
			Some(SweepHoldReason::FeeShareOverLimit { fee_sat: 3_019, max_percent })
		);
	}

	#[test]
	fn persistence_liveness_and_zero_write_spam_under_deferral() {
		let keys = Arc::new(KeysManager::new(&[42; 32], 0, 0, false));
		let destination = keys.get_destination_script([0; 32]).unwrap();
		let dest = Arc::new(CountingDestination::new(destination.clone()));
		let store = Arc::new(CountingStore::new());
		let broadcaster = Arc::new(TestBroadcaster::new(bitcoin::Network::Testnet));
		broadcaster.blocks.lock().unwrap()[0].1 = 1_000;
		let sweeper = OutputSweeperSync::new(
			BlockLocator::new(BlockHash::all_zeros(), 1_000),
			Arc::clone(&broadcaster),
			Arc::new(TestFeeEstimator::new(20_000)),
			None::<Arc<TestChainSource>>,
			Arc::clone(&keys),
			Arc::clone(&dest),
			Arc::clone(&store),
			Arc::new(TestLogger::new()),
		)
		.with_fee_policy(SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(6_250),
			max_fee_percent: None,
		});

		let deferred_desc = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 0 },
			output: TxOut { value: Amount::from_sat(100_000), script_pubkey: destination.clone() },
			channel_keys_id: None,
		};
		let confirmed_desc = SpendableOutputDescriptor::StaticOutput {
			outpoint: OutPoint { txid: Txid::all_zeros(), index: 1 },
			output: TxOut { value: Amount::from_sat(50_000), script_pubkey: destination.clone() },
			channel_keys_id: None,
		};
		sweeper
			.track_spendable_outputs(
				vec![deferred_desc.clone(), confirmed_desc.clone()],
				None,
				None,
				false,
				None,
			)
			.unwrap();

		let conf_tx = Transaction {
			version: Version::TWO,
			lock_time: LockTime::ZERO,
			input: vec![bitcoin::TxIn {
				previous_output: confirmed_desc.spendable_outpoint().into_bitcoin_outpoint(),
				..Default::default()
			}],
			output: vec![TxOut { value: Amount::from_sat(49_000), script_pubkey: destination }],
		};
		let h1 = Header {
			version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
			prev_blockhash: BlockHash::all_zeros(),
			merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
			time: 1_001,
			bits: bitcoin::pow::CompactTarget::from_consensus(42),
			nonce: 42,
		};
		sweeper.best_block_updated(&h1, 1_001);
		sweeper.transactions_confirmed(&h1, &[(0, &conf_tx)], 1_001);

		let writes_before = store.writes();
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert_eq!(store.writes(), writes_before + 1, "Dirty chain state must persist once");
		assert_eq!(dest.calls(), 0, "Deferred sweep must not request a change destination");
		assert!(broadcaster.txn_broadcast().is_empty());

		for _ in 0..5 {
			sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		}
		assert_eq!(store.writes(), writes_before + 1);
		assert_eq!(dest.calls(), 0);

		let prune_height = 1_001 + PRUNE_DELAY_BLOCKS - 1;
		let h_prune = Header {
			version: bitcoin::block::Version::NO_SOFT_FORK_SIGNALLING,
			prev_blockhash: h1.block_hash(),
			merkle_root: bitcoin::hash_types::TxMerkleNode::all_zeros(),
			time: prune_height,
			bits: bitcoin::pow::CompactTarget::from_consensus(42),
			nonce: 42,
		};
		sweeper.best_block_updated(&h_prune, prune_height);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		assert_eq!(store.writes(), writes_before + 2);
		assert_eq!(dest.calls(), 0);

		let bytes = KVStoreSync::read(
			&*store,
			OUTPUT_SWEEPER_PERSISTENCE_PRIMARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_SECONDARY_NAMESPACE,
			OUTPUT_SWEEPER_PERSISTENCE_KEY,
		)
		.unwrap();
		let persisted = SweeperState::read(&mut &bytes[..]).unwrap();
		assert_eq!(persisted.best_block.height, prune_height);
		assert_eq!(persisted.outputs.len(), 1);
		assert_eq!(persisted.outputs[0].descriptor, deferred_desc);
	}

	#[test]
	fn live_respend_caps_rbf_at_max_feerate_and_preserves_multi_input_batch() {
		let policy = SweepFeePolicy {
			max_feerate_sat_per_1000_weight: Some(6_250),
			max_fee_percent: Some(SweepFeePercent::new(30).unwrap()),
		};
		let sweeper = test_sweeper(1_250).with_fee_policy(policy);
		let large = sweep_descriptor(&sweeper, 0, 100_000);
		let small = sweep_descriptor(&sweeper, 1, 1_500);
		track(&sweeper, vec![large.clone(), small.clone()]);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let original = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_eq!(original.input.len(), 2);

		set_feerate(&sweeper, 20_000);
		next_block(&sweeper);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let capped = sweeper.sweeper.broadcaster.txn_broadcast().pop().unwrap();
		assert_ne!(capped, original);
		assert_eq!(capped.input.len(), 2);
		assert_replaces(&capped, &original, 101_500);
		let expected_max_fee =
			fee_for_weight(6_250, sweep_weight(2, 272 * 2, &default_destination_script()));
		assert!(
			fee(&capped, 101_500) <= expected_max_fee,
			"Capped replacement fee {} must not exceed 6,250 sat/kWu max fee {}",
			fee(&capped, 101_500),
			expected_max_fee,
		);

		set_feerate(&sweeper, 30_000);
		next_block(&sweeper);
		sweeper.regenerate_and_broadcast_spend_if_necessary().unwrap();
		let rebroadcast = sweeper.sweeper.broadcaster.txn_broadcast();
		assert_eq!(rebroadcast, vec![capped]);
	}
}
