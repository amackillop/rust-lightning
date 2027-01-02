// This file is Copyright its original authors, visible in version control
// history.
//
// This file is licensed under the Apache License, Version 2.0 <LICENSE-APACHE
// or http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your option.
// You may not use this file except in accordance with one or both of these
// licenses.

//! Tests for [`ChannelMonitor::open_bump_claims`], [`ChannelMonitor::has_payment_preimage`] and
//! [`ChannelMonitor::unconfirmed_holder_commitment`].
//!
//! [`ChannelMonitor::open_bump_claims`]: crate::chain::channelmonitor::ChannelMonitor::open_bump_claims
//! [`ChannelMonitor::has_payment_preimage`]: crate::chain::channelmonitor::ChannelMonitor::has_payment_preimage
//! [`ChannelMonitor::unconfirmed_holder_commitment`]: crate::chain::channelmonitor::ChannelMonitor::unconfirmed_holder_commitment

use crate::chain::channelmonitor::{
	ChannelMonitor, ConfirmedSpend, OpenBumpClaim, OpenBumpClaimKind, ANTI_REORG_DELAY,
};
use crate::chain::BlockLocator;
use crate::events::bump_transaction::BumpTransactionEvent;
use crate::events::Event;
use crate::ln::functional_test_utils::*;
use crate::ln::msgs::{BaseMessageHandler, ChannelMessageHandler, MessageSendEvent};
use crate::ln::types::ChannelId;
use crate::types::payment::{PaymentHash, PaymentPreimage};
use crate::util::config::UserConfig;
use crate::util::ser::{ReadableArgs, Writeable};
use crate::util::test_channel_signer::TestChannelSigner;

use bitcoin::{OutPoint, Transaction};

#[allow(unused_imports)]
use crate::prelude::*;

fn anchor_config(p2a_anchor: bool) -> UserConfig {
	let mut config = test_default_channel_config();
	config.channel_handshake_config.negotiate_anchors_zero_fee_htlc_tx = true;
	config.channel_handshake_config.negotiate_anchor_zero_fee_commitments = p2a_anchor;
	config
}

fn drain(nodes: &[Node]) {
	for node in nodes {
		node.node.get_and_clear_pending_msg_events();
		node.node.get_and_clear_pending_events();
		node.chain_monitor.chain_monitor.get_and_clear_pending_events();
		node.chain_monitor.added_monitors.lock().unwrap().clear();
	}
}

fn open_claims(node: &Node, channel_id: ChannelId) -> Vec<OpenBumpClaim> {
	get_monitor!(node, channel_id).open_bump_claims()
}

/// The HTLC claims of `node`, ordered by expiry.
fn htlc_claims(node: &Node, channel_id: ChannelId) -> Vec<OpenBumpClaim> {
	let mut claims: Vec<_> = open_claims(node, channel_id)
		.into_iter()
		.filter(|claim| matches!(claim.kind, OpenBumpClaimKind::HolderHtlc { .. }))
		.collect();
	claims.sort_by_key(|claim| match claim.kind {
		OpenBumpClaimKind::ChannelCloseAnchor { .. } => unreachable!(),
		OpenBumpClaimKind::HolderHtlc { cltv_expiry, .. } => cltv_expiry,
	});
	claims
}

/// Mines `tx` on `node`, returning the spend it is expected to be reported as.
fn confirm(node: &Node, tx: &Transaction) -> ConfirmedSpend {
	mine_transaction(node, tx);
	ConfirmedSpend { txid: tx.compute_txid(), height: node.best_block_info().1 }
}

fn spending(txn: &[Transaction], outpoint: OutPoint) -> Transaction {
	txn.iter()
		.find(|tx| tx.input.iter().any(|input| input.previous_output == outpoint))
		.unwrap()
		.clone()
}

#[test]
fn has_payment_preimage_only_once_learned() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[None, None]);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let (_, _, chan_id, _) = create_announced_chan_between_nodes(&nodes, 0, 1);
	let (preimage, learned_hash, ..) = route_payment(&nodes[0], &[&nodes[1]], 1_000_000);
	let (_, pending_hash, ..) = route_payment(&nodes[0], &[&nodes[1]], 1_000_000);

	let has_preimage =
		|hash: &PaymentHash| get_monitor!(nodes[1], chan_id).has_payment_preimage(hash);
	assert!(!has_preimage(&learned_hash));

	nodes[1].node.claim_funds(preimage);
	assert!(has_preimage(&learned_hash));
	assert!(!has_preimage(&pending_hash));
	assert!(!has_preimage(&PaymentHash([42; 32])));
	drain(&nodes);
}

fn do_test_anchor_claim(p2a_anchor: bool, counterparty_commitment_confirms: bool) {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let config = anchor_config(p2a_anchor);
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config)]);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let (_, _, chan_id, _) =
		create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
	let counterparty_commitment = get_local_commitment_txn!(nodes[1], chan_id).pop().unwrap();

	let node_b_id = nodes[1].node.get_our_node_id();
	let message = "test".to_string();
	nodes[0].node.force_close_broadcasting_latest_txn(&chan_id, &node_b_id, message).unwrap();
	let mut events = nodes[0].chain_monitor.chain_monitor.get_and_clear_pending_events();
	assert_eq!(events.len(), 1);
	let (claim_id, commitment_tx, anchor_outpoint) = match events.pop().unwrap() {
		Event::BumpTransaction(BumpTransactionEvent::ChannelClose {
			claim_id,
			commitment_tx,
			anchor_descriptor,
			..
		}) => (claim_id, commitment_tx, anchor_descriptor.outpoint),
		event => panic!("Unexpected event: {:?}", event),
	};
	let unconfirmed = OpenBumpClaim {
		claim_id: Some(claim_id),
		outpoint: anchor_outpoint,
		kind: OpenBumpClaimKind::ChannelCloseAnchor {
			amount_sat: commitment_tx.output[anchor_outpoint.vout as usize].value.to_sat(),
		},
		confirmed_spend: None,
	};
	assert_eq!(open_claims(&nodes[0], chan_id), vec![unconfirmed.clone()]);

	let confirmed_tx =
		if counterparty_commitment_confirms { &counterparty_commitment } else { &commitment_tx };
	let spend = confirm(&nodes[0], confirmed_tx);
	assert_eq!(spend.txid == anchor_outpoint.txid, !counterparty_commitment_confirms);
	let confirmed = OpenBumpClaim { confirmed_spend: Some(spend), ..unconfirmed };
	connect_blocks(&nodes[0], ANTI_REORG_DELAY - 2);
	assert_eq!(open_claims(&nodes[0], chan_id), vec![confirmed]);
	connect_blocks(&nodes[0], 1);
	assert_eq!(open_claims(&nodes[0], chan_id), Vec::new());
	drain(&nodes);
}

#[test]
fn anchor_claim_tracks_commitment_confirmation() {
	for p2a_anchor in [false, true] {
		do_test_anchor_claim(p2a_anchor, false);
		do_test_anchor_claim(p2a_anchor, true);
	}
}

/// `aggregated` selects whether both preimages are known when the commitment transaction
/// confirms, giving one claim for both HTLCs, or are learned after it, giving one claim each.
fn do_test_preimage_htlc_claims(p2a_anchor: bool, aggregated: bool) {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let config = anchor_config(p2a_anchor);
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config)]);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let (_, _, chan_id, _) =
		create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
	let (first_preimage, first_hash, ..) = route_payment(&nodes[0], &[&nodes[1]], 10_000_000);
	connect_blocks(&nodes[0], 3);
	connect_blocks(&nodes[1], 3);
	let (second_preimage, second_hash, ..) = route_payment(&nodes[0], &[&nodes[1]], 20_000_000);

	let htlcs = nodes[1].node.list_channels().pop().unwrap().pending_inbound_htlcs;
	let expiry = |hash| htlcs.iter().find(|htlc| htlc.payment_hash == hash).unwrap().cltv_expiry;
	let (first_expiry, second_expiry) = (expiry(first_hash), expiry(second_hash));
	assert!(first_expiry < second_expiry);

	let commitment_tx = get_local_commitment_txn!(nodes[1], chan_id).pop().unwrap();
	let claim_funds = |preimage: PaymentPreimage| nodes[1].node.claim_funds(preimage);
	if aggregated {
		claim_funds(first_preimage);
		claim_funds(second_preimage);
	}
	mine_transaction(&nodes[0], &commitment_tx);
	mine_transaction(&nodes[1], &commitment_tx);
	if !aggregated {
		claim_funds(first_preimage);
		claim_funds(second_preimage);
	}

	let claims = htlc_claims(&nodes[1], chan_id);
	assert_eq!(claims.len(), 2);
	for (claim, (cltv_expiry, amount_sat)) in
		claims.iter().zip([(first_expiry, 10_000), (second_expiry, 20_000)])
	{
		assert_eq!(
			claim.kind,
			OpenBumpClaimKind::HolderHtlc { has_preimage: true, cltv_expiry, amount_sat }
		);
		assert_eq!(claim.outpoint.txid, commitment_tx.compute_txid());
		assert!(claim.claim_id.is_some());
		assert_eq!(claim.confirmed_spend, None);
	}
	assert_eq!(claims[0].claim_id == claims[1].claim_id, aggregated);

	nodes[0].tx_broadcaster.txn_broadcast();
	connect_blocks(&nodes[0], first_expiry - nodes[0].best_block_info().1);
	let timeout_tx = spending(&nodes[0].tx_broadcaster.txn_broadcast(), claims[0].outpoint);
	assert_eq!(timeout_tx.input.len(), 1);
	assert_eq!(open_claims(&nodes[0], chan_id), Vec::new());
	let spend = confirm(&nodes[1], &timeout_tx);

	// A claim spent in full keeps its id, while an output split from a claim loses it.
	let claim_id = if aggregated { None } else { claims[0].claim_id };
	let taken = OpenBumpClaim { claim_id, confirmed_spend: Some(spend), ..claims[0].clone() };
	connect_blocks(&nodes[1], ANTI_REORG_DELAY - 2);
	assert_eq!(htlc_claims(&nodes[1], chan_id), vec![taken, claims[1].clone()]);
	connect_blocks(&nodes[1], 1);
	assert_eq!(htlc_claims(&nodes[1], chan_id), vec![claims[1].clone()]);
	drain(&nodes);
}

#[test]
fn separate_preimage_htlc_claims_track_counterparty_timeout() {
	for p2a_anchor in [false, true] {
		do_test_preimage_htlc_claims(p2a_anchor, false);
	}
}

#[test]
fn aggregated_preimage_htlc_claim_splits_on_counterparty_timeout() {
	for p2a_anchor in [false, true] {
		do_test_preimage_htlc_claims(p2a_anchor, true);
	}
}

fn do_test_locktimed_htlc_claim(p2a_anchor: bool) {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let config = anchor_config(p2a_anchor);
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config)]);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let (_, _, chan_id, _) =
		create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
	let (preimage, ..) = route_payment(&nodes[0], &[&nodes[1]], 10_000_000);
	let htlcs = nodes[0].node.list_channels().pop().unwrap().pending_outbound_htlcs;
	let cltv_expiry = htlcs[0].cltv_expiry;

	let commitment_tx = get_local_commitment_txn!(nodes[0], chan_id).pop().unwrap();
	mine_transaction(&nodes[0], &commitment_tx);
	mine_transaction(&nodes[1], &commitment_tx);

	let claims = htlc_claims(&nodes[0], chan_id);
	assert_eq!(claims.len(), 1);
	assert_eq!(claims[0].claim_id, None);
	assert_eq!(claims[0].outpoint.txid, commitment_tx.compute_txid());
	assert_eq!(
		claims[0].kind,
		OpenBumpClaimKind::HolderHtlc { has_preimage: false, cltv_expiry, amount_sat: 10_000 }
	);
	assert_eq!(claims[0].confirmed_spend, None);

	nodes[1].tx_broadcaster.txn_broadcast();
	nodes[1].node.claim_funds(preimage);
	let claim_tx = spending(&nodes[1].tx_broadcaster.txn_broadcast(), claims[0].outpoint);
	assert_eq!(open_claims(&nodes[1], chan_id), Vec::new());
	let spend = confirm(&nodes[0], &claim_tx);

	let taken = OpenBumpClaim { confirmed_spend: Some(spend), ..claims[0].clone() };
	connect_blocks(&nodes[0], ANTI_REORG_DELAY - 2);
	assert_eq!(htlc_claims(&nodes[0], chan_id), vec![taken]);
	connect_blocks(&nodes[0], 1);
	assert_eq!(htlc_claims(&nodes[0], chan_id), Vec::new());
	drain(&nodes);
}

#[test]
fn locktimed_htlc_claim_tracks_counterparty_preimage_spend() {
	for p2a_anchor in [false, true] {
		do_test_locktimed_htlc_claim(p2a_anchor);
	}
}

#[test]
fn channel_without_anchors_has_no_open_bump_claims() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let config = test_legacy_channel_config();
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config)]);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let (_, _, chan_id, _) =
		create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
	let (preimage, ..) = route_payment(&nodes[0], &[&nodes[1]], 10_000_000);
	let htlcs = nodes[0].node.list_channels().pop().unwrap().pending_outbound_htlcs;
	let cltv_expiry = htlcs[0].cltv_expiry;

	let node_b_id = nodes[1].node.get_our_node_id();
	let message = "test".to_string();
	nodes[0].node.force_close_broadcasting_latest_txn(&chan_id, &node_b_id, message).unwrap();
	assert_eq!(open_claims(&nodes[0], chan_id), Vec::new());

	let commitment_tx = nodes[0].tx_broadcaster.txn_broadcast().remove(0);
	mine_transaction(&nodes[0], &commitment_tx);
	mine_transaction(&nodes[1], &commitment_tx);
	assert_eq!(open_claims(&nodes[0], chan_id), Vec::new());

	// The broadcasts show that both sides hold HTLC claims which the query leaves out.
	let spends_commitment = |txn: Vec<Transaction>| {
		txn.iter().any(|tx| tx.input[0].previous_output.txid == commitment_tx.compute_txid())
	};
	nodes[1].tx_broadcaster.txn_broadcast();
	nodes[1].node.claim_funds(preimage);
	assert!(spends_commitment(nodes[1].tx_broadcaster.txn_broadcast()));
	assert_eq!(open_claims(&nodes[1], chan_id), Vec::new());

	nodes[0].tx_broadcaster.txn_broadcast();
	connect_blocks(&nodes[0], cltv_expiry - nodes[0].best_block_info().1);
	assert!(spends_commitment(nodes[0].tx_broadcaster.txn_broadcast()));
	assert_eq!(open_claims(&nodes[0], chan_id), Vec::new());
	drain(&nodes);
}

fn claimed_amounts(node: &Node, channel_id: ChannelId) -> Vec<u64> {
	let commitment = get_monitor!(node, channel_id).unconfirmed_holder_commitment();
	let mut amounts = commitment.map_or_else(Vec::new, |c| c.claimed_htlc_amounts_sat);
	amounts.sort_unstable();
	amounts
}

fn do_test_unconfirmed_holder_claimed_htlcs(p2a_anchor: bool, counterparty_commitment: bool) {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let persister;
	let chain_monitor;
	let config = anchor_config(p2a_anchor);
	let node_chanmgrs =
		create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config.clone())]);
	let node_b_reload;
	let mut nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let (_, _, chan_id, _) =
		create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
	let (first_preimage, ..) = route_payment(&nodes[0], &[&nodes[1]], 10_000_900);
	let (second_preimage, ..) = route_payment(&nodes[0], &[&nodes[1]], 20_000_000);
	let (dust_preimage, ..) = route_payment(&nodes[0], &[&nodes[1]], 3_000);
	route_payment(&nodes[0], &[&nodes[1]], 30_000_000);
	let counterparty_tx = get_local_commitment_txn!(nodes[0], chan_id).pop().unwrap();
	let holder_tx = get_local_commitment_txn!(nodes[1], chan_id).pop().unwrap();

	nodes[1].node.claim_funds(first_preimage);
	nodes[1].node.claim_funds(dust_preimage);
	assert_eq!(claimed_amounts(&nodes[1], chan_id), Vec::<u64>::new());

	let node_a_id = nodes[0].node.get_our_node_id();
	let message = "test".to_string();
	nodes[1].node.force_close_broadcasting_latest_txn(&chan_id, &node_a_id, message).unwrap();
	assert_eq!(claimed_amounts(&nodes[1], chan_id), vec![10_000]);
	drain(&nodes);

	nodes[1].node.claim_funds(second_preimage);
	assert_eq!(claimed_amounts(&nodes[1], chan_id), vec![10_000, 20_000]);
	drain(&nodes);

	let monitor = get_monitor!(nodes[1], chan_id).encode();
	let manager = nodes[1].node.encode();
	reload_node!(nodes[1], config, &manager, &[&monitor], persister, chain_monitor, node_b_reload);
	assert_eq!(claimed_amounts(&nodes[1], chan_id), vec![10_000, 20_000]);

	let confirmed_tx = if counterparty_commitment { &counterparty_tx } else { &holder_tx };
	mine_transaction(&nodes[1], confirmed_tx);
	assert_eq!(claimed_amounts(&nodes[1], chan_id), Vec::<u64>::new());
	connect_blocks(&nodes[1], ANTI_REORG_DELAY - 1);
	assert_eq!(claimed_amounts(&nodes[1], chan_id), Vec::<u64>::new());
	drain(&nodes);
}

#[test]
fn unconfirmed_holder_commitment_lists_claimed_inbound_htlcs() {
	for p2a_anchor in [false, true] {
		do_test_unconfirmed_holder_claimed_htlcs(p2a_anchor, false);
		do_test_unconfirmed_holder_claimed_htlcs(p2a_anchor, true);
	}
}

/// The commitment transaction of the `ChannelClose` event pending on `node`.
fn closing_commitment(node: &Node) -> Transaction {
	let events = node.chain_monitor.chain_monitor.get_and_clear_pending_events();
	events
		.into_iter()
		.find_map(|event| match event {
			Event::BumpTransaction(BumpTransactionEvent::ChannelClose {
				commitment_tx, ..
			}) => Some(commitment_tx),
			_ => None,
		})
		.unwrap()
}

#[test]
fn unconfirmed_holder_commitment_weighs_the_signed_transaction() {
	for p2a_anchor in [false, true] {
		let chanmon_cfgs = create_chanmon_cfgs(2);
		let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
		let config = anchor_config(p2a_anchor);
		let node_chanmgrs =
			create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config)]);
		let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
		let preimages: Vec<_> =
			(0..6).map(|_| route_payment(&nodes[0], &[&nodes[1]], 10_000_000).0).collect();
		// The fulfills are never delivered, so every HTLC stays on the commitment.
		for preimage in preimages {
			nodes[1].node.claim_funds(preimage);
		}
		assert_eq!(get_monitor!(nodes[1], chan_id).unconfirmed_holder_commitment(), None);

		let node_a_id = nodes[0].node.get_our_node_id();
		let message = "test".to_string();
		nodes[1].node.force_close_broadcasting_latest_txn(&chan_id, &node_a_id, message).unwrap();
		let commitment_tx = closing_commitment(&nodes[1]);
		// The funding witness is the CHECKMULTISIG dummy, both signatures and the script.
		let shortest_sig_len =
			commitment_tx.input[0].witness.iter().skip(1).take(2).map(<[u8]>::len).min().unwrap();

		let commitment = get_monitor!(nodes[1], chan_id).unconfirmed_holder_commitment().unwrap();
		assert_eq!(commitment.nondust_htlc_count, 6);
		assert_eq!(commitment.claimed_htlc_amounts_sat, vec![10_000; 6]);
		let signed_wu = commitment_tx.weight().to_wu();
		assert!(commitment.weight_wu >= signed_wu);
		assert!(commitment.weight_wu - signed_wu <= 72 - shortest_sig_len as u64);
		drain(&nodes);
	}
}

#[test]
fn late_holder_update_does_not_change_the_unconfirmed_holder_commitment() {
	for p2a_anchor in [false, true] {
		let chanmon_cfgs = create_chanmon_cfgs(2);
		let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
		let config = anchor_config(p2a_anchor);
		let node_chanmgrs =
			create_node_chanmgrs(2, &node_cfgs, &[Some(config.clone()), Some(config)]);
		let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
		let (_, _, chan_id, _) =
			create_announced_chan_between_nodes_with_value(&nodes, 0, 1, 1_000_000, 500_000_000);
		let (preimage, payment_hash, ..) = route_payment(&nodes[0], &[&nodes[1]], 10_000_000);
		let node_a_id = nodes[0].node.get_our_node_id();
		let node_b_id = nodes[1].node.get_our_node_id();

		// Run the fulfill up to the commitment_signed which removes the HTLC from B's commitment.
		nodes[1].node.claim_funds(preimage);
		check_added_monitors(&nodes[1], 1);
		expect_payment_claimed!(nodes[1], payment_hash, 10_000_000);
		let mut updates = get_htlc_update_msgs(&nodes[1], &node_a_id);
		let fulfill = updates.update_fulfill_htlcs.remove(0);
		nodes[0].node.handle_update_fulfill_htlc(node_b_id, fulfill);
		nodes[0].node.handle_commitment_signed_batch_test(node_b_id, &updates.commitment_signed);
		check_added_monitors(&nodes[0], 1);
		let (raa, commitment_signed) = get_revoke_commit_msgs(&nodes[0], &node_b_id);
		nodes[1].node.handle_revoke_and_ack(node_a_id, &raa);
		check_added_monitors(&nodes[1], 1);

		get_monitor!(nodes[1], chan_id).broadcast_latest_holder_commitment_txn(
			&nodes[1].tx_broadcaster,
			&nodes[1].fee_estimator,
			&nodes[1].logger,
		);
		let before = get_monitor!(nodes[1], chan_id).unconfirmed_holder_commitment().unwrap();
		assert_eq!(before.claimed_htlc_amounts_sat, vec![10_000]);

		nodes[1].node.handle_commitment_signed_batch_test(node_a_id, &commitment_signed);
		let after = get_monitor!(nodes[1], chan_id).unconfirmed_holder_commitment();
		assert_eq!(after.as_ref(), Some(&before));

		let encoded = get_monitor!(nodes[1], chan_id).encode();
		let keys = nodes[1].keys_manager;
		let (_, reloaded) = <(BlockLocator, ChannelMonitor<TestChannelSigner>)>::read(
			&mut &encoded[..],
			(keys, keys),
		)
		.unwrap();
		assert_eq!(reloaded.unconfirmed_holder_commitment(), Some(before));

		// The late update did replace the monitor's latest holder commitment.
		let latest = get_monitor!(nodes[1], chan_id)
			.unsafe_get_latest_holder_commitment_txn(&nodes[1].logger);
		assert!(latest[0].output.iter().all(|output| output.value.to_sat() != 10_000));
		nodes[1].chain_monitor.added_monitors.lock().unwrap().clear();
		nodes[1].node.get_and_clear_pending_msg_events();
		nodes[1].node.get_and_clear_pending_events();
		drain(&nodes);
	}
}
