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
use bitcoin::locktime::absolute::LockTime;
use bitcoin::policy::MAX_STANDARD_TX_WEIGHT;
use bitcoin::secp256k1::{PublicKey, Secp256k1};
use bitcoin::{Amount, BlockHash, Script, ScriptBuf, Transaction, Txid};

use core::future::Future;
use core::ops::Deref;
use core::pin::{pin, Pin};
use core::sync::atomic::{AtomicBool, Ordering};
use core::task;

use super::async_poll::dummy_waker;

/// The number of blocks we wait before we prune the tracked spendable outputs.
pub const PRUNE_DELAY_BLOCKS: u32 = ARCHIVAL_DELAY_BLOCKS + ANTI_REORG_DELAY;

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

	fn confirmed(
		&mut self, confirmation_hash: BlockHash, confirmation_height: u32,
		latest_spending_tx: Transaction,
	) {
		match self {
			Self::PendingInitialBroadcast { .. } => {
				// Generally we can't see any of our transactions confirmed if they haven't been
				// broadcasted yet, so this should never be reachable via `transactions_confirmed`.
				debug_assert!(false, "We should never confirm when we haven't broadcasted. This a bug and should never happen, please report.");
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
		let sweeper_state =
			Mutex::new(SweeperState { outputs, best_block, dirty: false, pending_persistences: 0 });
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

	/// Regenerates and broadcasts the spending transaction for any outputs that are pending
	async fn regenerate_and_broadcast_spend_if_necessary_internal(&self) -> Result<(), ()> {
		let tx_feerate = self
			.fee_estimator
			.get_est_sat_per_1000_weight(ConfirmationTarget::OutputSpendingFee)
			.max(FEERATE_FLOOR_SATS_PER_KW);
		let filter_fn = |o: &TrackedSpendableOutput, cur_height: u32| {
			if o.status.is_confirmed() {
				// Don't rebroadcast confirmed txs.
				return false;
			}

			if o.status.is_delayed(cur_height) {
				// Don't generate and broadcast if still delayed
				return false;
			}

			if o.status.latest_broadcast_height() >= Some(cur_height) {
				// Only broadcast once per block height.
				return false;
			}

			if matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. }) {
				return self.output_value(&o.descriptor)
					> fee_for_weight(
						tx_feerate,
						self.output_spender.get_spendable_output_input_weight(&o.descriptor),
					);
			}
			true
		};

		// See if there is anything to sweep before requesting a change address.
		let has_respends = self
			.update_state(|sweeper_state| -> Result<(bool, bool), ()> {
				let cur_height = sweeper_state.best_block.height;
				let has_respends = sweeper_state.outputs.iter().any(|o| filter_fn(o, cur_height));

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

					let first = match sweeper_state.outputs.iter().position(|o| filter_fn(o, cur_height)) {
						Some(first) => first,
						None => return Ok((None, false)),
					};
					// Rotate even on failed attempts so a broken signer cannot monopolize retries.
					sweeper_state.outputs.rotate_left(first + 1);
					sweeper_state.dirty = true;
					let first = sweeper_state.outputs.last().unwrap();
					let spending_tx = self
						.generate_spending_transaction(sweeper_state, first, change_destination_script, tx_feerate, &filter_fn)
						.map_err(|e| { log_error!(self.logger, "Error spending outputs: {:?}", e); })?;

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

	fn usable_transaction(tx: &Transaction) -> bool {
		tx.weight().to_wu() <= MAX_STANDARD_TX_WEIGHT as u64
			&& tx
				.output
				.iter()
				.any(|o| o.value > Amount::ZERO && o.value >= o.script_pubkey.minimal_non_dust())
	}

	fn generate_spending_transaction(
		&self, state: &SweeperState, first: &TrackedSpendableOutput, destination: ScriptBuf,
		feerate: u32, eligible: impl Fn(&TrackedSpendableOutput, u32) -> bool,
	) -> Result<Option<Transaction>, ()> {
		let previous_tx = first.status.latest_spending_tx();
		let candidates: HashMap<_, _> = state
			.outputs
			.iter()
			.filter(|o| {
				if let Some(tx) = previous_tx {
					!o.status.is_confirmed()
						&& o.status.latest_spending_tx() == Some(tx)
						&& o.is_spent_in(tx)
				} else {
					matches!(o.status, OutputSpendStatus::PendingInitialBroadcast { .. })
						&& eligible(o, state.best_block.height)
				}
			})
			.map(|o| (o.descriptor.spendable_outpoint(), &o.descriptor))
			.collect();
		// Preserve relayable unconfirmed batches so replacements pay for the same input set.
		// Outputs left behind by partial confirmations or unusable transactions can be resampled.
		let previous_tx = previous_tx
			.filter(|tx| tx.input.len() == candidates.len() && Self::usable_transaction(tx));
		let mut descriptors = Vec::new();
		let mut input_weight = 0;
		for descriptor in candidates.into_values() {
			if previous_tx.is_none() {
				let weight = self.output_spender.get_spendable_output_input_weight(descriptor);
				let value = self.output_value(descriptor);
				if value <= fee_for_weight(feerate, weight) {
					continue;
				}
				let total_weight =
					Self::sweep_weight(descriptors.len() + 1, input_weight + weight, &destination);
				if total_weight > MAX_STANDARD_TX_WEIGHT as u64 {
					continue;
				}
				input_weight += weight;
				descriptors.push(descriptor);
			} else {
				descriptors.push(descriptor);
			}
		}
		self.spend_outputs(state, &descriptors, destination, feerate, previous_tx)
	}

	fn output_value(&self, descriptor: &SpendableOutputDescriptor) -> u64 {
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

	fn spend_outputs(
		&self, sweeper_state: &SweeperState, descriptors: &[&SpendableOutputDescriptor],
		change_destination_script: ScriptBuf, tx_feerate: u32, previous_tx: Option<&Transaction>,
	) -> Result<Option<Transaction>, ()> {
		if descriptors.is_empty() {
			return Ok(None);
		}
		let input_value = descriptors
			.iter()
			.try_fold(0u64, |value, d| value.checked_add(self.output_value(d)))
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
					output_info.status.confirmed(confirmation_hash, height, (*tx).clone())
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

#[derive(Debug, Clone)]
struct SweeperState {
	outputs: Vec<TrackedSpendableOutput>,
	best_block: BlockLocator,
	dirty: bool,
	pending_persistences: usize,
}

impl_writeable_tlv_based!(SweeperState, {
	(0, outputs, required_vec),
	(2, best_block, required),
	(_unused, dirty, (static_value, false)),
	(_unused, pending_persistences, (static_value, 0)),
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

	use bitcoin::hashes::Hash as _;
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
}
