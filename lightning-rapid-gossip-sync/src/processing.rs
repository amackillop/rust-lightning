use core::cmp::max;
use core::ops::Deref;
use core::sync::atomic::Ordering;

use bitcoin::constants::ChainHash;

use lightning::io::{self, Read};
use lightning::ln::msgs::{
	DecodeError, ErrorAction, LightningError, SocketAddress, UnsignedChannelUpdate,
	UnsignedNodeAnnouncement,
};
use lightning::routing::gossip::{
	BoundedAnnouncementError, NetworkGraph, NodeAlias, NodeId, CHAN_COUNT_ESTIMATE,
	NODE_COUNT_ESTIMATE,
};
use lightning::types::features::{ChannelFeatures, NodeFeatures};
use lightning::util::logger::Logger;
use lightning::util::ser::{
	BigSize, CollectionLength, FixedLengthReader, LengthLimitedRead, Readable, MAX_BUF_SIZE,
};
use lightning::{log_debug, log_given_level, log_gossip, log_trace, log_warn};

use crate::{GraphSyncBoundError, GraphSyncBounds, GraphSyncError, RapidGossipSync};

#[cfg(all(feature = "std", not(test)))]
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(all(not(feature = "std"), not(test)))]
use alloc::{borrow::ToOwned, vec, vec::Vec};

/// The purpose of this prefix is to identify the serialization format, should other rapid gossip
/// sync formats arise in the future.
///
/// The fourth byte is the protocol version in case our format gets updated.
const GOSSIP_PREFIX: [u8; 3] = [76, 68, 75];

/// Maximum vector allocation capacity for distinct node IDs. This constraint is necessary to
/// avoid malicious updates being able to trigger excessive memory allocation.
const MAX_INITIAL_NODE_ID_VECTOR_CAPACITY: u32 = 50_000;

/// We disallow gossip data that's more than two weeks old, per BOLT 7's
/// suggestion.
const STALE_RGS_UPDATE_AGE_LIMIT_SECS: u64 = 60 * 60 * 24 * 14;

/// Backdate applied RGS timestamps by one week so channels expire after a further week without
/// updates.
const BACKDATE_SECS: u32 = 24 * 3600 * 7;

// Updates backdated by a week more than 24 hours ahead of wall time are rejected on std.
const FUTURE_RGS_UPDATE_LIMIT_SECS: u64 = 24 * 3600;

const MAX_NODE_COUNT: u32 = (NODE_COUNT_ESTIMATE as u32) * 10;
const MAX_CHANNEL_COUNT: u64 = (CHAN_COUNT_ESTIMATE as u64) * 10;

fn skip_exact<R: io::Read>(r: &mut R, mut len: u64) -> Result<(), DecodeError> {
	let mut buf = [0u8; 64];
	while len > 0 {
		let chunk = core::cmp::min(len, buf.len() as u64) as usize;
		match r.read(&mut buf[..chunk]) {
			Ok(0) => return Err(DecodeError::ShortRead),
			Ok(n) => len -= n as u64,
			Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
			Err(e) => return Err(DecodeError::Io(e.kind())),
		}
	}
	Ok(())
}

fn read_bytes_with_len<R: io::Read>(r: &mut R, mut remaining: u64) -> Result<Vec<u8>, DecodeError> {
	let mut ret = Vec::new();
	while remaining > 0 {
		let chunk = core::cmp::min(remaining, MAX_BUF_SIZE as u64) as usize;
		let start = ret.len();
		ret.resize(start + chunk, 0);
		r.read_exact(&mut ret[start..])?;
		remaining -= chunk as u64;
	}
	Ok(ret)
}

fn read_bounded_feature_bytes<R: io::Read>(
	r: &mut R, max_feature_bytes: Option<u16>,
) -> Result<Option<Vec<u8>>, DecodeError> {
	let len: CollectionLength = Readable::read(r)?;
	if let Some(max) = max_feature_bytes {
		if len.0 > max as u64 {
			skip_exact(r, len.0)?;
			return Ok(None);
		}
	}
	Ok(Some(read_bytes_with_len(r, len.0)?))
}

fn check_bounded_feature_bytes<R: io::Read>(
	r: &mut R, max_feature_bytes: Option<u16>,
) -> Result<bool, DecodeError> {
	let len: CollectionLength = Readable::read(r)?;
	skip_exact(r, len.0)?;
	Ok(max_feature_bytes.map_or(true, |max| len.0 <= max as u64))
}

impl<NG: Deref<Target = NetworkGraph<L>>, L: Logger> RapidGossipSync<NG, L> {
	#[cfg(feature = "std")]
	pub(crate) fn current_time_unix_std() -> Option<u64> {
		#[allow(unused_mut, unused_assignments)]
		let mut current_time_unix = None;
		#[cfg(not(test))]
		{
			// Note that many tests rely on being able to set arbitrarily old timestamps, thus we
			// disable this check during tests!
			current_time_unix = Some(
				SystemTime::now()
					.duration_since(UNIX_EPOCH)
					.expect("Time must be > 1970")
					.as_secs(),
			);
		}
		current_time_unix
	}

	#[cfg(feature = "std")]
	pub(crate) fn update_network_graph_from_byte_stream<R: io::Read>(
		&self, read_cursor: &mut R,
	) -> Result<u32, GraphSyncError> {
		self.update_network_graph_from_byte_stream_no_std(
			read_cursor,
			Self::current_time_unix_std(),
		)
	}

	pub(crate) fn update_network_graph_from_byte_stream_no_std<R: io::Read>(
		&self, read_cursor: &mut R, current_time_unix: Option<u64>,
	) -> Result<u32, GraphSyncError> {
		self.apply_network_graph_from_byte_stream_no_std(
			read_cursor,
			current_time_unix,
			GraphSyncBounds::default(),
		)
	}

	pub(crate) fn validate_rgs_slice(
		&self, update_data: &[u8], current_time_unix: Option<u64>, bounds: GraphSyncBounds,
		assume_empty_graph: bool,
	) -> Result<(), GraphSyncError> {
		if let Some(max) = bounds.max_snapshot_bytes {
			if update_data.len() > max as usize {
				return Err(GraphSyncBoundError::SnapshotTooLarge {
					actual: Some(u32::try_from(update_data.len()).unwrap_or(u32::MAX)),
					max,
				}
				.into());
			}
		}

		let mut cursor = io::Cursor::new(update_data);
		let read_cursor = &mut cursor;

		let mut protocol_prefix = [0u8; 3];
		read_cursor.read_exact(&mut protocol_prefix)?;
		if protocol_prefix != GOSSIP_PREFIX {
			return Err(DecodeError::UnknownVersion.into());
		}

		let version: u8 = Readable::read(read_cursor)?;
		if version != 1 && version != 2 {
			return Err(DecodeError::UnknownVersion.into());
		}
		let parse_node_details = version == 2;

		let chain_hash: ChainHash = Readable::read(read_cursor)?;
		if chain_hash != self.network_graph.get_chain_hash() {
			return Err(LightningError {
				err: "Rapid Gossip Sync data's chain hash does not match the network graph's"
					.to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}

		let latest_seen_timestamp: u32 = Readable::read(read_cursor)?;
		let backdated_timestamp = latest_seen_timestamp.saturating_sub(BACKDATE_SECS);
		if let Some(time) = current_time_unix {
			let stale_cutoff = time.saturating_sub(STALE_RGS_UPDATE_AGE_LIMIT_SECS);
			if (latest_seen_timestamp as u64) < stale_cutoff {
				return Err(LightningError {
					err: "Rapid Gossip Sync data is more than two weeks old".to_owned(),
					action: ErrorAction::IgnoreError,
				}
				.into());
			}
			if assume_empty_graph && (backdated_timestamp as u64) < stale_cutoff {
				return Err(LightningError {
					err: "Rapid Gossip Sync data is too old to replace the network graph"
						.to_owned(),
					action: ErrorAction::IgnoreError,
				}
				.into());
			}
			if assume_empty_graph
				&& (backdated_timestamp as u64) > time.saturating_add(FUTURE_RGS_UPDATE_LIMIT_SECS)
			{
				return Err(LightningError {
					err: "Rapid Gossip Sync snapshot is too far in the future to replace the network graph"
						.to_owned(),
					action: ErrorAction::IgnoreError,
				}
				.into());
			}
		}

		let mut default_feature_count: usize = 0;
		if parse_node_details {
			let count: u8 = Readable::read(read_cursor)?;
			default_feature_count = count as usize;
			for _ in 0..count {
				let len: CollectionLength = Readable::read(read_cursor)?;
				if let Some(max) = bounds.max_feature_bytes {
					if len.0 > max as u64 {
						return Err(GraphSyncBoundError::FeatureVectorTooLarge {
							bytes: u32::try_from(len.0).unwrap_or(u32::MAX),
							max,
						}
						.into());
					}
				}
				skip_exact(read_cursor, len.0)?;
			}
		}

		let node_id_count: u32 = Readable::read(read_cursor)?;
		if let Some(max) = bounds.max_nodes {
			if node_id_count > max {
				return Err(GraphSyncBoundError::TooManyNodes { count: node_id_count, max }.into());
			}
		}
		if node_id_count > MAX_NODE_COUNT {
			return Err(LightningError {
				err: "RGS data contained nonsense number of nodes to update".to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}

		let mut node_ids: Vec<NodeId> = Vec::with_capacity(core::cmp::min(
			node_id_count,
			MAX_INITIAL_NODE_ID_VECTOR_CAPACITY,
		) as usize);

		if parse_node_details {
			for _ in 0..node_id_count {
				let mut pubkey_bytes = [0u8; 33];
				read_cursor.read_exact(&mut pubkey_bytes)?;

				let node_detail_flag = pubkey_bytes[0];
				let has_address_details = (node_detail_flag & (1 << 2)) > 0;
				let feature_detail_marker = (node_detail_flag & (0b111 << 3)) >> 3;
				let is_reminder = (node_detail_flag & (1 << 6)) > 0;
				let has_additional_data = (node_detail_flag & (1 << 7)) > 0;

				pubkey_bytes[0] = node_detail_flag & 0b_0000_0011;
				let current_node_id = NodeId::from_slice(&pubkey_bytes)?;
				node_ids.push(current_node_id);

				if is_reminder || has_address_details || feature_detail_marker > 0 {
					if has_address_details {
						let address_count: u8 = Readable::read(read_cursor)?;
						let addresses_oversized =
							bounds.max_node_addresses.is_some_and(|max| address_count > max);
						if addresses_oversized {
							for _ in 0..address_count {
								let current_byte_count: u8 = Readable::read(read_cursor)?;
								skip_exact(read_cursor, current_byte_count as u64)?;
							}
						} else {
							for _ in 0..address_count {
								let current_byte_count: u8 = Readable::read(read_cursor)?;
								let mut address_reader =
									FixedLengthReader::new(read_cursor, current_byte_count as u64);
								if <SocketAddress as Readable>::read(&mut address_reader).is_ok() {
									if address_reader.bytes_remain() {
										return Err(DecodeError::ShortRead.into());
									}
								} else {
									let remaining = address_reader.remaining_bytes();
									skip_exact(read_cursor, remaining)?;
								}
							}
						}
					}

					if feature_detail_marker > 0 {
						if feature_detail_marker < 7 {
							let feature_index = (feature_detail_marker - 1) as usize;
							if feature_index >= default_feature_count {
								return Err(DecodeError::InvalidValue.into());
							}
						} else {
							let _ =
								check_bounded_feature_bytes(read_cursor, bounds.max_feature_bytes)?;
						}
					}
				}

				if has_additional_data {
					let additional_len: CollectionLength = Readable::read(read_cursor)?;
					skip_exact(read_cursor, additional_len.0)?;
				}
			}
		} else {
			for _ in 0..node_id_count {
				let current_node_id: NodeId = Readable::read(read_cursor)?;
				node_ids.push(current_node_id);
			}
		}

		let announcement_count: u32 = Readable::read(read_cursor)?;
		if let Some(max) = bounds.max_channels {
			if (announcement_count as u64) > MAX_CHANNEL_COUNT {
				return Err(GraphSyncBoundError::TooManyChannels {
					count: announcement_count,
					max: max.min(MAX_CHANNEL_COUNT as u32),
				}
				.into());
			}
		}

		let mut new_channels: usize = 0;
		{
			let read_only_network_graph =
				if assume_empty_graph { None } else { Some(self.network_graph.read_only()) };
			let existing_channels =
				read_only_network_graph.as_ref().map_or(0usize, |g| g.channels().len());
			let existing_nodes =
				read_only_network_graph.as_ref().map_or(0usize, |g| g.nodes().len());
			let mut seen_new_node = vec![0u8; (node_id_count as usize).saturating_add(7) / 8];
			let mut previous_scid: u64 = 0;
			let mut last_admitted_scid: Option<u64> = None;
			let mut new_nodes: usize = 0;

			for i in 0..announcement_count {
				let channel_admitted =
					check_bounded_feature_bytes(read_cursor, bounds.max_feature_bytes)?;

				let scid_delta: BigSize = Readable::read(read_cursor)?;
				let short_channel_id =
					previous_scid.checked_add(scid_delta.0).ok_or(DecodeError::InvalidValue)?;
				previous_scid = short_channel_id;

				let node_id_1_index: BigSize = Readable::read(read_cursor)?;
				let mut node_id_2_index: BigSize = Readable::read(read_cursor)?;
				let has_additional_data = (node_id_2_index.0 & (1 << 63)) > 0;
				node_id_2_index.0 &= !(1 << 63);

				if max(node_id_1_index.0, node_id_2_index.0) >= node_id_count as u64 {
					return Err(DecodeError::InvalidValue.into());
				}
				let idx1 = node_id_1_index.0 as usize;
				let idx2 = node_id_2_index.0 as usize;
				let node_id_1 = node_ids[idx1];
				let node_id_2 = node_ids[idx2];

				if version >= 2 && has_additional_data {
					let additional_len: CollectionLength = Readable::read(read_cursor)?;
					let mut additional_data_reader =
						FixedLengthReader::new(read_cursor, additional_len.0);
					let _: BigSize = Readable::read(&mut additional_data_reader)?;
					let remaining = additional_data_reader.remaining_bytes();
					if remaining > 0 {
						skip_exact(read_cursor, remaining)?;
					}
				}

				if !channel_admitted {
					continue;
				}
				if bounds.max_channels.is_none()
					&& (existing_channels as u64) + (i as u64) > MAX_CHANNEL_COUNT
				{
					continue;
				}
				if node_id_1 == node_id_2 {
					return Err(LightningError {
						err: "Channel announcement node had a channel with itself".to_owned(),
						action: ErrorAction::IgnoreError,
					}
					.into());
				}

				let already_in_graph = read_only_network_graph
					.as_ref()
					.is_some_and(|g| g.channels().contains_key(&short_channel_id));
				if last_admitted_scid != Some(short_channel_id) && !already_in_graph {
					last_admitted_scid = Some(short_channel_id);
					new_channels = new_channels.saturating_add(1);
					for idx in [idx1, idx2] {
						let node_id = node_ids[idx];
						let already_in_nodes = read_only_network_graph
							.as_ref()
							.is_some_and(|g| g.nodes().contains_key(&node_id));
						if !already_in_nodes {
							let byte = idx / 8;
							let bit = 1u8 << (idx % 8);
							if (seen_new_node[byte] & bit) == 0 {
								seen_new_node[byte] |= bit;
								new_nodes = new_nodes.saturating_add(1);
							}
						}
					}
				}
			}
			if let Some(max_c) = bounds.max_channels {
				let total_channels = existing_channels.saturating_add(new_channels);
				if total_channels > max_c as usize {
					return Err(GraphSyncBoundError::TooManyChannels {
						count: u32::try_from(total_channels).unwrap_or(u32::MAX),
						max: max_c,
					}
					.into());
				}
			}
			if let Some(max_n) = bounds.max_nodes {
				let total_nodes = existing_nodes.saturating_add(new_nodes);
				if total_nodes > max_n as usize {
					return Err(GraphSyncBoundError::TooManyNodes {
						count: u32::try_from(total_nodes).unwrap_or(u32::MAX),
						max: max_n,
					}
					.into());
				}
			}
		}
		core::mem::drop(node_ids);

		let mut previous_scid: u64 = 0;
		let update_count: u32 = Readable::read(read_cursor)?;
		if (update_count as u64) > MAX_CHANNEL_COUNT {
			return Err(LightningError {
				err: "RGS data contained nonsense number of channels to update".to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}
		if assume_empty_graph && (update_count == 0 || new_channels == 0) {
			return Err(LightningError {
				err: "Refusing to replace network graph with an empty RGS snapshot".to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}
		if update_count == 0 {
			return Ok(());
		}

		let _: u16 = Readable::read(read_cursor)?;
		let _: u64 = Readable::read(read_cursor)?;
		let _: u32 = Readable::read(read_cursor)?;
		let _: u32 = Readable::read(read_cursor)?;
		let _: u64 = Readable::read(read_cursor)?;

		let mut previous_channel_direction = None;
		for _ in 0..update_count {
			let scid_delta: BigSize = Readable::read(read_cursor)?;
			let short_channel_id =
				previous_scid.checked_add(scid_delta.0).ok_or(DecodeError::InvalidValue)?;
			previous_scid = short_channel_id;

			let channel_flags: u8 = Readable::read(read_cursor)?;
			if version >= 2 {
				let direction = (channel_flags & 1) == 1;
				let is_same_direction_update = Some(direction) == previous_channel_direction;
				previous_channel_direction = Some(direction);

				if scid_delta.0 == 0 && is_same_direction_update {
					let additional_len: CollectionLength = Readable::read(read_cursor)?;
					skip_exact(read_cursor, additional_len.0)?;
					continue;
				}
			}

			if channel_flags & 0b_0100_0000 > 0 {
				let _: u16 = Readable::read(read_cursor)?;
			}
			if channel_flags & 0b_0010_0000 > 0 {
				let _: u64 = Readable::read(read_cursor)?;
			}
			if channel_flags & 0b_0001_0000 > 0 {
				let _: u32 = Readable::read(read_cursor)?;
			}
			if channel_flags & 0b_0000_1000 > 0 {
				let _: u32 = Readable::read(read_cursor)?;
			}
			if channel_flags & 0b_0000_0100 > 0 {
				let _: u64 = Readable::read(read_cursor)?;
			}
		}

		Ok(())
	}

	pub(crate) fn apply_network_graph_from_byte_stream_no_std<R: io::Read>(
		&self, read_cursor: &mut R, current_time_unix: Option<u64>, bounds: GraphSyncBounds,
	) -> Result<u32, GraphSyncError> {
		log_trace!(self.logger, "Processing RGS data...");
		let mut protocol_prefix = [0u8; 3];

		read_cursor.read_exact(&mut protocol_prefix)?;
		if protocol_prefix != GOSSIP_PREFIX {
			return Err(DecodeError::UnknownVersion.into());
		}

		let version: u8 = Readable::read(read_cursor)?;
		if version != 1 && version != 2 {
			return Err(DecodeError::UnknownVersion.into());
		}

		let parse_node_details = version == 2;

		let chain_hash: ChainHash = Readable::read(read_cursor)?;
		let ng_chain_hash = self.network_graph.get_chain_hash();
		if chain_hash != ng_chain_hash {
			return Err(LightningError {
				err: "Rapid Gossip Sync data's chain hash does not match the network graph's"
					.to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}

		let latest_seen_timestamp: u32 = Readable::read(read_cursor)?;

		if let Some(time) = current_time_unix {
			if (latest_seen_timestamp as u64) < time.saturating_sub(STALE_RGS_UPDATE_AGE_LIMIT_SECS)
			{
				return Err(LightningError {
					err: "Rapid Gossip Sync data is more than two weeks old".to_owned(),
					action: ErrorAction::IgnoreError,
				}
				.into());
			}
		}

		// backdate the applied timestamp by a week
		let backdated_timestamp = latest_seen_timestamp.saturating_sub(BACKDATE_SECS);

		let mut default_node_features = Vec::new();
		if parse_node_details {
			let default_feature_count: u8 = Readable::read(read_cursor)?;
			for _ in 0..default_feature_count {
				let len: CollectionLength = Readable::read(read_cursor)?;
				if let Some(max) = bounds.max_feature_bytes {
					if len.0 > max as u64 {
						return Err(GraphSyncBoundError::FeatureVectorTooLarge {
							bytes: u32::try_from(len.0).unwrap_or(u32::MAX),
							max,
						}
						.into());
					}
				}
				let feature_bytes = read_bytes_with_len(read_cursor, len.0)?;
				default_node_features.push(NodeFeatures::from_be_bytes(feature_bytes));
			}
		};

		let node_id_count: u32 = Readable::read(read_cursor)?;
		if let Some(max) = bounds.max_nodes {
			if node_id_count > max {
				return Err(GraphSyncBoundError::TooManyNodes { count: node_id_count, max }.into());
			}
		}
		if node_id_count > MAX_NODE_COUNT {
			return Err(LightningError {
				err: "RGS data contained nonsense number of nodes to update".to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}
		let mut node_ids: Vec<NodeId> = Vec::with_capacity(core::cmp::min(
			node_id_count,
			MAX_INITIAL_NODE_ID_VECTOR_CAPACITY,
		) as usize);
		let network_graph = &self.network_graph;
		let mut node_modifications: Vec<UnsignedNodeAnnouncement> = Vec::new();
		let mut skipped_node_modifications: u32 = 0;

		let read_only_network_graph = network_graph.read_only();

		if parse_node_details {
			for _ in 0..node_id_count {
				let mut pubkey_bytes = [0u8; 33];
				read_cursor.read_exact(&mut pubkey_bytes)?;

				/*
				We encode additional information in the pubkey parity byte with the following mapping:

				7: expect extra data after the pubkey
				6: use this as a reminder without altering anything
				5-3: index of new features among default (1-6). If index is 7 (all 3 bits are set, it's
				outside the present default range). 0 means no feature changes.
				2: addresses have changed

				1: used for all keys
				0: used for odd keys
				*/
				let node_detail_flag = pubkey_bytes.first().ok_or(DecodeError::ShortRead)?;

				let has_address_details = (node_detail_flag & (1 << 2)) > 0;
				let feature_detail_marker = (node_detail_flag & (0b111 << 3)) >> 3;
				let is_reminder = (node_detail_flag & (1 << 6)) > 0;
				let has_additional_data = (node_detail_flag & (1 << 7)) > 0;

				// extract the relevant bits for pubkey parity
				let key_parity = node_detail_flag & 0b_0000_0011;
				pubkey_bytes[0] = key_parity;

				let current_node_id = NodeId::from_slice(&pubkey_bytes)?;
				node_ids.push(current_node_id);

				if is_reminder || has_address_details || feature_detail_marker > 0 {
					let mut skip_node_modification = false;
					let mut parsed_addresses: Option<Vec<SocketAddress>> = None;
					let mut parsed_features: Option<NodeFeatures> = None;

					if has_address_details {
						let address_count: u8 = Readable::read(read_cursor)?;
						let addresses_oversized =
							bounds.max_node_addresses.is_some_and(|max| address_count > max);
						if addresses_oversized {
							skip_node_modification = true;
							for _ in 0..address_count {
								let current_byte_count: u8 = Readable::read(read_cursor)?;
								skip_exact(read_cursor, current_byte_count as u64)?;
							}
						} else {
							let mut node_addresses: Vec<SocketAddress> = Vec::new();
							for address_index in 0..address_count {
								let current_byte_count: u8 = Readable::read(read_cursor)?;
								let mut address_reader =
									FixedLengthReader::new(read_cursor, current_byte_count as u64);
								if let Ok(current_address) = Readable::read(&mut address_reader) {
									node_addresses.push(current_address);
									if address_reader.bytes_remain() {
										return Err(DecodeError::ShortRead.into());
									}
								} else {
									// Do not crash to allow future socket address forwards compatibility
									log_gossip!(
										self.logger,
										"Failure to parse address at index {} for node ID {}",
										address_index,
										current_node_id
									);
									let remaining = address_reader.remaining_bytes();
									skip_exact(read_cursor, remaining)?;
								}
							}
							parsed_addresses = Some(node_addresses);
						}
					}

					if feature_detail_marker > 0 {
						if feature_detail_marker < 7 {
							let feature_index = (feature_detail_marker - 1) as usize;
							let default_features = default_node_features
								.get(feature_index)
								.ok_or(DecodeError::InvalidValue)?;
							if !skip_node_modification {
								parsed_features = Some(default_features.clone());
							}
						} else if skip_node_modification {
							let len: CollectionLength = Readable::read(read_cursor)?;
							skip_exact(read_cursor, len.0)?;
						} else if let Some(feature_bytes) =
							read_bounded_feature_bytes(read_cursor, bounds.max_feature_bytes)?
						{
							parsed_features = Some(NodeFeatures::from_be_bytes(feature_bytes));
						} else {
							skip_node_modification = true;
						}
					}

					if skip_node_modification {
						skipped_node_modifications = skipped_node_modifications.saturating_add(1);
					} else {
						let mut synthetic_node_announcement = UnsignedNodeAnnouncement {
							features: NodeFeatures::empty(),
							timestamp: backdated_timestamp,
							node_id: current_node_id,
							rgb: [0, 0, 0],
							alias: NodeAlias([0u8; 32]),
							addresses: Vec::new(),
							excess_address_data: Vec::new(),
							excess_data: Vec::new(),
						};

						if let Some(info) = read_only_network_graph
							.nodes()
							.get(&current_node_id)
							.and_then(|node| node.announcement_info.as_ref())
						{
							synthetic_node_announcement.features = info.features().clone();
							synthetic_node_announcement.rgb.clone_from(&info.rgb());
							synthetic_node_announcement.alias = *info.alias();
							synthetic_node_announcement.addresses = info.addresses().to_vec();
						}

						if let Some(addresses) = parsed_addresses {
							synthetic_node_announcement.addresses = addresses;
						}
						if let Some(features) = parsed_features {
							synthetic_node_announcement.features = features;
						}

						node_modifications.push(synthetic_node_announcement);
					}
				}

				if has_additional_data {
					let additional_len: CollectionLength = Readable::read(read_cursor)?;
					skip_exact(read_cursor, additional_len.0)?;
					log_gossip!(
						self.logger,
						"Ignoring {} bytes of additional data in node announcement",
						additional_len.0
					);
				}
			}
		} else {
			for _ in 0..node_id_count {
				let current_node_id = Readable::read(read_cursor)?;
				node_ids.push(current_node_id);
			}
		}

		if skipped_node_modifications > 0 {
			log_warn!(
				self.logger,
				"Skipped {} node announcements exceeding configured RGS bounds",
				skipped_node_modifications
			);
		}

		let original_graph_channel_count = read_only_network_graph.channels().len() as u32;
		core::mem::drop(read_only_network_graph);

		let mut previous_scid: u64 = 0;
		let announcement_count: u32 = Readable::read(read_cursor)?;
		if let Some(max) = bounds.max_channels {
			if (announcement_count as u64) > MAX_CHANNEL_COUNT {
				return Err(GraphSyncBoundError::TooManyChannels {
					count: announcement_count,
					max: max.min(MAX_CHANNEL_COUNT as u32),
				}
				.into());
			}
		}

		let mut skipped_channels: u32 = 0;
		for i in 0..announcement_count {
			let features_bytes = read_bounded_feature_bytes(read_cursor, bounds.max_feature_bytes)?;

			// handle SCID
			let scid_delta: BigSize = Readable::read(read_cursor)?;
			let short_channel_id =
				previous_scid.checked_add(scid_delta.0).ok_or(DecodeError::InvalidValue)?;
			previous_scid = short_channel_id;

			let node_id_1_index: BigSize = Readable::read(read_cursor)?;
			let mut node_id_2_index: BigSize = Readable::read(read_cursor)?;
			let has_additional_data = (node_id_2_index.0 & (1 << 63)) > 0;
			// ensure 63rd bit isn't set
			node_id_2_index.0 &= !(1 << 63);

			if max(node_id_1_index.0, node_id_2_index.0) >= node_id_count as u64 {
				return Err(DecodeError::InvalidValue.into());
			};
			let node_id_1 = node_ids[node_id_1_index.0 as usize];
			let node_id_2 = node_ids[node_id_2_index.0 as usize];

			let mut funding_sats: Option<u64> = None;

			if version >= 2 && has_additional_data {
				// forwards compatibility
				let additional_len: CollectionLength = Readable::read(read_cursor)?;
				let mut additional_data_reader =
					FixedLengthReader::new(read_cursor, additional_len.0);
				let funding_sats_read: BigSize = Readable::read(&mut additional_data_reader)?;
				let remaining = additional_data_reader.remaining_bytes();
				funding_sats = Some(funding_sats_read.0);
				if remaining > 0 {
					skip_exact(read_cursor, remaining)?;
					log_gossip!(
						self.logger,
						"Ignoring {} bytes of additional data in channel announcement",
						remaining
					);
				}
			}

			let features = match features_bytes {
				Some(bytes) => ChannelFeatures::from_be_bytes(bytes),
				None => {
					skipped_channels = skipped_channels.saturating_add(1);
					continue;
				},
			};

			if bounds.max_channels.is_none()
				&& (original_graph_channel_count as u64) + (i as u64) > MAX_CHANNEL_COUNT
			{
				continue;
			}

			log_gossip!(
				self.logger,
				"Adding channel {} from RGS announcement at {}",
				short_channel_id,
				latest_seen_timestamp
			);

			let announcement_result = network_graph
				.add_channel_from_partial_announcement_with_bounds(
					short_channel_id,
					funding_sats,
					backdated_timestamp as u64,
					features,
					node_id_1,
					node_id_2,
					bounds.max_channels,
					bounds.max_nodes,
				);
			match announcement_result {
				Ok(()) => {},
				Err(BoundedAnnouncementError::Lightning(lightning_error)) => {
					if let ErrorAction::IgnoreDuplicateGossip = lightning_error.action {
						// everything is fine, just a duplicate channel announcement
					} else {
						log_warn!(
							self.logger,
							"Failed to process channel announcement: {:?}",
							lightning_error
						);
						return Err(lightning_error.into());
					}
				},
				Err(BoundedAnnouncementError::TooManyChannels { count, max }) => {
					return Err(GraphSyncBoundError::TooManyChannels { count, max }.into());
				},
				Err(BoundedAnnouncementError::TooManyNodes { count, max }) => {
					return Err(GraphSyncBoundError::TooManyNodes { count, max }.into());
				},
			}
		}

		if skipped_channels > 0 {
			log_warn!(
				self.logger,
				"Skipped {} channel announcements exceeding max_feature_bytes",
				skipped_channels
			);
		}

		for modification in node_modifications {
			match network_graph.update_node_from_unsigned_announcement(&modification) {
				Ok(_) => {},
				Err(LightningError { action: ErrorAction::IgnoreDuplicateGossip, .. }) => {},
				Err(LightningError { action: ErrorAction::IgnoreAndLog(level), err }) => {
					log_given_level!(
						self.logger,
						level,
						"Failed to apply node announcement: {:?}",
						err
					);
				},
				Err(LightningError { action: ErrorAction::IgnoreError, err }) => {
					log_gossip!(self.logger, "Failed to apply node announcement: {:?}", err);
				},
				Err(e) => return Err(e.into()),
			}
		}

		// updates start at a new scid
		previous_scid = 0;

		let update_count: u32 = Readable::read(read_cursor)?;
		if update_count as u64 > MAX_CHANNEL_COUNT {
			return Err(LightningError {
				err: "RGS data contained nonsense number of channels to update".to_owned(),
				action: ErrorAction::IgnoreError,
			}
			.into());
		}
		log_debug!(self.logger, "Processing RGS update from {} with {} nodes, {} channel announcements and {} channel updates.",
			latest_seen_timestamp, node_id_count, announcement_count, update_count);
		if update_count == 0 {
			return Ok(latest_seen_timestamp);
		}

		// obtain default values for non-incremental updates
		let default_cltv_expiry_delta: u16 = Readable::read(read_cursor)?;
		let default_htlc_minimum_msat: u64 = Readable::read(read_cursor)?;
		let default_fee_base_msat: u32 = Readable::read(read_cursor)?;
		let default_fee_proportional_millionths: u32 = Readable::read(read_cursor)?;
		let default_htlc_maximum_msat: u64 = Readable::read(read_cursor)?;

		let mut previous_channel_direction = None;

		for _ in 0..update_count {
			let scid_delta: BigSize = Readable::read(read_cursor)?;
			let short_channel_id =
				previous_scid.checked_add(scid_delta.0).ok_or(DecodeError::InvalidValue)?;
			previous_scid = short_channel_id;

			let channel_flags: u8 = Readable::read(read_cursor)?;

			if version >= 2 {
				let direction = (channel_flags & 1) == 1;
				let is_same_direction_update = Some(direction) == previous_channel_direction;
				previous_channel_direction = Some(direction);

				if scid_delta.0 == 0 && is_same_direction_update {
					// this is additional data for forwards compatibility
					let additional_len: CollectionLength = Readable::read(read_cursor)?;
					skip_exact(read_cursor, additional_len.0)?;
					log_gossip!(
						self.logger,
						"Ignoring {} bytes of additional data in channel update",
						additional_len.0
					);
					continue;
				}
			}

			// flags are always sent in full, and hence always need updating
			let standard_channel_flags = channel_flags & 0b_0000_0011;

			let mut synthetic_update = UnsignedChannelUpdate {
				chain_hash,
				short_channel_id,
				timestamp: backdated_timestamp,
				message_flags: 1, // Only must_be_one
				channel_flags: standard_channel_flags,
				cltv_expiry_delta: default_cltv_expiry_delta,
				htlc_minimum_msat: default_htlc_minimum_msat,
				htlc_maximum_msat: default_htlc_maximum_msat,
				fee_base_msat: default_fee_base_msat,
				fee_proportional_millionths: default_fee_proportional_millionths,
				excess_data: Vec::new(),
			};

			let mut skip_update_for_unknown_channel = false;

			if (channel_flags & 0b_1000_0000) != 0 {
				// incremental update, field flags will indicate mutated values
				let read_only_network_graph = network_graph.read_only();
				if let Some(directional_info) = read_only_network_graph
					.channels()
					.get(&short_channel_id)
					.and_then(|channel| channel.get_directional_info(channel_flags))
				{
					synthetic_update.cltv_expiry_delta = directional_info.cltv_expiry_delta;
					synthetic_update.htlc_minimum_msat = directional_info.htlc_minimum_msat;
					synthetic_update.htlc_maximum_msat = directional_info.htlc_maximum_msat;
					synthetic_update.fee_base_msat = directional_info.fees.base_msat;
					synthetic_update.fee_proportional_millionths =
						directional_info.fees.proportional_millionths;
				} else {
					log_trace!(self.logger,
						"Skipping application of channel update for chan {} with flags {} as original data is missing.",
						short_channel_id, channel_flags);
					skip_update_for_unknown_channel = true;
				}
			};

			if channel_flags & 0b_0100_0000 > 0 {
				let cltv_expiry_delta: u16 = Readable::read(read_cursor)?;
				synthetic_update.cltv_expiry_delta = cltv_expiry_delta;
			}

			if channel_flags & 0b_0010_0000 > 0 {
				let htlc_minimum_msat: u64 = Readable::read(read_cursor)?;
				synthetic_update.htlc_minimum_msat = htlc_minimum_msat;
			}

			if channel_flags & 0b_0001_0000 > 0 {
				let fee_base_msat: u32 = Readable::read(read_cursor)?;
				synthetic_update.fee_base_msat = fee_base_msat;
			}

			if channel_flags & 0b_0000_1000 > 0 {
				let fee_proportional_millionths: u32 = Readable::read(read_cursor)?;
				synthetic_update.fee_proportional_millionths = fee_proportional_millionths;
			}

			if channel_flags & 0b_0000_0100 > 0 {
				let htlc_maximum_msat: u64 = Readable::read(read_cursor)?;
				synthetic_update.htlc_maximum_msat = htlc_maximum_msat;
			}

			if skip_update_for_unknown_channel {
				continue;
			}

			log_gossip!(
				self.logger,
				"Updating channel {} with flags {} from RGS announcement at {}",
				short_channel_id,
				channel_flags,
				latest_seen_timestamp
			);
			match network_graph.update_channel_unsigned(&synthetic_update) {
				Ok(_) => {},
				Err(LightningError { action: ErrorAction::IgnoreDuplicateGossip, .. }) => {},
				Err(LightningError { action: ErrorAction::IgnoreAndLog(level), err }) => {
					log_given_level!(
						self.logger,
						level,
						"Failed to apply channel update: {:?}",
						err
					);
				},
				Err(LightningError { action: ErrorAction::IgnoreError, .. }) => {},
				Err(e) => return Err(e.into()),
			}
		}

		self.network_graph.set_last_rapid_gossip_sync_timestamp(latest_seen_timestamp);

		if let Some(time) = current_time_unix {
			self.network_graph.remove_stale_channels_and_tracking_with_time(time)
		}

		self.is_initial_sync_complete.store(true, Ordering::Release);
		log_trace!(self.logger, "Done processing RGS data from {}", latest_seen_timestamp);
		Ok(latest_seen_timestamp)
	}
}

#[cfg(test)]
mod tests {
	use bitcoin::Network;

	#[cfg(feature = "std")]
	use lightning::ln::msgs::DecodeError;

	use lightning::routing::gossip::{NetworkGraph, NodeId};
	use lightning::util::test_utils::TestLogger;

	use crate::processing::STALE_RGS_UPDATE_AGE_LIMIT_SECS;
	use crate::{GraphSyncError, RapidGossipSync};

	const VALID_RGS_BINARY: [u8; 300] = [
		76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247, 79,
		147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 227, 98, 218, 0, 0, 0,
		4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251, 187, 172, 38,
		46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125, 157, 176, 223,
		175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136, 88, 216, 115, 11,
		111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106, 204, 131, 186, 35,
		93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138, 181, 64, 187, 103, 127,
		68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175, 110, 32, 237, 0, 217, 90,
		31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128, 76, 97, 0, 0, 0, 2, 0, 0, 255,
		8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68, 226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 4,
		0, 40, 0, 0, 0, 0, 0, 0, 3, 232, 0, 0, 3, 232, 0, 0, 0, 1, 0, 0, 0, 0, 29, 129, 25, 192,
		255, 8, 153, 192, 0, 2, 27, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 100, 0, 0, 2, 224,
		0, 0, 0, 0, 58, 85, 116, 216, 0, 29, 0, 0, 0, 1, 0, 0, 0, 125, 0, 0, 0, 0, 58, 85, 116,
		216, 255, 2, 68, 226, 0, 6, 11, 0, 1, 0, 0, 1,
	];
	const VALID_BINARY_TIMESTAMP: u64 = 1642291930;

	#[test]
	#[cfg(feature = "std")]
	fn network_graph_fails_to_update_from_clipped_input() {
		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		let example_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 227, 98, 218,
			0, 0, 0, 4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251,
			187, 172, 38, 46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125,
			157, 176, 223, 175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136,
			88, 216, 115, 11, 111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106,
			204, 131, 186, 35, 93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138,
			181, 64, 187, 103, 127, 68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175,
			110, 32, 237, 0, 217, 90, 31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128,
			76, 97, 0, 0, 0, 2, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68,
			226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 2, 0, 40, 0, 0, 0, 0, 0, 0, 3, 232, 0, 0, 0, 100,
			0, 0, 2, 224, 0, 0, 0, 0, 29, 129, 25, 192, 255, 8, 153, 192, 0, 2, 27, 0, 0, 36, 0, 0,
			0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 58, 85, 116, 216, 255, 2, 68, 226, 0, 6, 11, 0, 1, 24, 0,
			0, 3, 232, 0, 0, 0,
		];
		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let update_result = rapid_sync.update_network_graph(&example_input[..]);
		assert!(update_result.is_err());
		if let Err(GraphSyncError::DecodeError(DecodeError::ShortRead)) = update_result {
			// this is the expected error type
		} else {
			panic!("Unexpected update result: {:?}", update_result)
		}
	}

	#[test]
	fn node_data_update_succeeds_with_v2() {
		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		let example_input = [
			76, 68, 75, 2, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 102, 97, 206, 240,
			0, 0, 0, 0, 2, 63, 27, 132, 197, 86, 123, 18, 100, 64, 153, 93, 62, 213, 170, 186, 5,
			101, 215, 30, 24, 52, 96, 72, 25, 255, 156, 23, 245, 233, 213, 221, 7, 143, 5, 38, 4,
			1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
			1, 1, 1, 0, 2, 3, 0, 4, 7, 1, 127, 0, 0, 1, 37, 163, 14, 5, 10, 103, 111, 111, 103,
			108, 101, 46, 99, 111, 109, 1, 187, 19, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
			1, 5, 57, 13, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 2, 23, 48, 62, 77, 75, 108,
			209, 54, 16, 50, 202, 155, 210, 174, 185, 217, 0, 170, 77, 69, 217, 234, 216, 10, 201,
			66, 51, 116, 196, 81, 167, 37, 77, 7, 102, 0, 0, 2, 25, 48, 0, 0, 0, 1, 0, 0, 1, 0, 1,
			0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 1, 0, 0, 1,
		];

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let update_result = rapid_sync.update_network_graph_no_std(&example_input[..], None);
		assert!(update_result.is_ok());

		let read_only_graph = network_graph.read_only();
		let nodes = read_only_graph.nodes();
		assert_eq!(nodes.len(), 2);

		{
			// address node
			let node_id = NodeId::from_slice(&[
				3, 27, 132, 197, 86, 123, 18, 100, 64, 153, 93, 62, 213, 170, 186, 5, 101, 215, 30,
				24, 52, 96, 72, 25, 255, 156, 23, 245, 233, 213, 221, 7, 143,
			])
			.unwrap();
			let node = nodes.get(&node_id).unwrap();
			let announcement_info = node.announcement_info.as_ref().unwrap();
			let addresses = announcement_info.addresses();
			assert_eq!(addresses.len(), 5);
		}

		{
			// feature node
			let node_id = NodeId::from_slice(&[
				2, 77, 75, 108, 209, 54, 16, 50, 202, 155, 210, 174, 185, 217, 0, 170, 77, 69, 217,
				234, 216, 10, 201, 66, 51, 116, 196, 81, 167, 37, 77, 7, 102,
			])
			.unwrap();
			let node = nodes.get(&node_id).unwrap();
			let announcement_info = node.announcement_info.as_ref().unwrap();
			let features = announcement_info.features();
			println!("features: {}", features);
			// assert_eq!(addresses.len(), 5);
		}

		logger.assert_log_contains(
			"lightning_rapid_gossip_sync::processing",
			"Failed to apply node announcement",
			0,
		);
	}

	#[test]
	fn node_date_update_succeeds_without_channels() {
		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);

		let example_input = [
			76, 68, 75, 2, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 102, 105, 183,
			240, 0, 0, 0, 0, 1, 63, 27, 132, 197, 86, 123, 18, 100, 64, 153, 93, 62, 213, 170, 186,
			5, 101, 215, 30, 24, 52, 96, 72, 25, 255, 156, 23, 245, 233, 213, 221, 7, 143, 5, 13,
			3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 7, 1, 127, 0, 0, 1, 37, 163, 19, 2, 1, 1, 1,
			1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 57, 38, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
			1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 3, 0, 4, 14, 5,
			10, 103, 111, 111, 103, 108, 101, 46, 99, 111, 109, 1, 187, 0, 2, 23, 48, 0, 0, 0, 0,
			0, 0, 0, 0,
		];

		let update_result = rapid_sync.update_network_graph_no_std(&example_input[..], None);
		assert!(update_result.is_ok());

		logger.assert_log_contains(
			"lightning_rapid_gossip_sync::processing",
			"Failed to apply node announcement: \"No existing channels for node_announcement\"",
			1,
		);
	}

	#[test]
	fn update_ignores_v2_additional_data() {
		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);

		let example_input = [
			76, 68, 75, 2, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 102, 106, 12, 80,
			1, 0, 2, 23, 48, 0, 0, 0, 3, 143, 27, 132, 197, 86, 123, 18, 100, 64, 153, 93, 62, 213,
			170, 186, 5, 101, 215, 30, 24, 52, 96, 72, 25, 255, 156, 23, 245, 233, 213, 221, 7,
			143, 5, 38, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
			1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 3, 0, 4, 19, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
			1, 1, 5, 57, 13, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 7, 1, 127, 0, 0, 1, 37, 163,
			14, 5, 10, 103, 111, 111, 103, 108, 101, 46, 99, 111, 109, 1, 187, 0, 255, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 77, 75, 108, 209, 54, 16,
			50, 202, 155, 210, 174, 185, 217, 0, 170, 77, 69, 217, 234, 216, 10, 201, 66, 51, 116,
			196, 81, 167, 37, 77, 7, 102, 0, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 186, 83, 31, 230, 6, 129, 52, 80, 61, 39, 35, 19, 50, 39, 200,
			103, 172, 143, 166, 200, 60, 83, 126, 154, 68, 195, 197, 189, 189, 203, 31, 227, 55, 0,
			2, 22, 49, 0, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 1, 0, 0, 1, 0, 255, 128, 0, 0, 0, 0, 0, 0, 1, 0, 147, 42, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
			23, 23, 23, 23, 23, 23, 23, 23, 23, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 17, 42, 42, 42, 42, 42, 42, 42,
			42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 0, 1, 0, 1, 0, 17, 42, 42, 42, 42, 42, 42, 42,
			42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
		];

		let update_result = rapid_sync.update_network_graph_no_std(&example_input[..], None);
		assert!(update_result.is_ok());

		logger.assert_log_contains(
			"lightning_rapid_gossip_sync::processing",
			"Ignoring 255 bytes of additional data in node announcement",
			3,
		);
		// Note that our extra data is 147 bytes long, but the first byte (42) is read as the
		// channel's funding amount (as a BigSize).
		logger.assert_log_contains(
			"lightning_rapid_gossip_sync::processing",
			"Ignoring 146 bytes of additional data in channel announcement",
			1,
		);
		logger.assert_log_contains(
			"lightning_rapid_gossip_sync::processing",
			"Ignoring 17 bytes of additional data in channel update",
			1,
		);
	}

	#[test]
	#[cfg(feature = "std")]
	fn incremental_only_update_ignores_missing_channel() {
		let incremental_update_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 229, 183, 167,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 136, 0, 0, 0, 221, 255, 2,
			68, 226, 0, 6, 11, 0, 1, 128,
		];

		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let update_result = rapid_sync.update_network_graph(&incremental_update_input[..]);
		assert!(update_result.is_ok());
	}

	#[test]
	#[cfg(feature = "std")]
	fn incremental_only_update_fails_without_prior_updates() {
		let announced_update_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 229, 183, 167,
			0, 0, 0, 4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251,
			187, 172, 38, 46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125,
			157, 176, 223, 175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136,
			88, 216, 115, 11, 111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106,
			204, 131, 186, 35, 93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138,
			181, 64, 187, 103, 127, 68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175,
			110, 32, 237, 0, 217, 90, 31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128,
			76, 97, 0, 0, 0, 2, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68,
			226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 136, 0, 0, 0, 221, 255,
			2, 68, 226, 0, 6, 11, 0, 1, 128,
		];

		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		rapid_sync.update_network_graph(&announced_update_input[..]).unwrap();
	}

	#[test]
	#[cfg(feature = "std")]
	fn incremental_only_update_fails_without_prior_same_direction_updates() {
		let initialization_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 227, 98, 218,
			0, 0, 0, 4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251,
			187, 172, 38, 46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125,
			157, 176, 223, 175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136,
			88, 216, 115, 11, 111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106,
			204, 131, 186, 35, 93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138,
			181, 64, 187, 103, 127, 68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175,
			110, 32, 237, 0, 217, 90, 31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128,
			76, 97, 0, 0, 0, 2, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68,
			226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 2, 0, 40, 0, 0, 0, 0, 0, 0, 3, 232, 0, 0, 3, 232,
			0, 0, 0, 1, 0, 0, 0, 0, 58, 85, 116, 216, 255, 8, 153, 192, 0, 2, 27, 0, 0, 25, 0, 0,
			0, 1, 0, 0, 0, 125, 255, 2, 68, 226, 0, 6, 11, 0, 1, 5, 0, 0, 0, 0, 29, 129, 25, 192,
		];

		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let initialization_result = rapid_sync.update_network_graph(&initialization_input[..]);
		if initialization_result.is_err() {
			panic!("Unexpected initialization result: {:?}", initialization_result)
		}

		assert_eq!(network_graph.read_only().channels().len(), 2);
		let initialized = network_graph.to_string();
		assert!(initialized
			.contains("021607cfce19a4c5e7e6e738663dfafbbbac262e4ff76c2c9b30dbeefc35c00643"));
		assert!(initialized
			.contains("02247d9db0dfafea745ef8c9e161eb322f73ac3f8858d8730b6fd97254747ce76b"));
		assert!(initialized
			.contains("029e01f279986acc83ba235d46d80aede0b7595f410353b93a8ab540bb677f4432"));
		assert!(initialized
			.contains("02c913118a8895b9e29c89af6e20ed00d95a1f64e4952edbafa84d048f26804c61"));
		assert!(initialized.contains("619737530008010752"));
		assert!(initialized.contains("783241506229452801"));

		let opposite_direction_incremental_update_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 229, 183, 167,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 136, 0, 0, 0, 221, 255, 2,
			68, 226, 0, 6, 11, 0, 1, 128,
		];
		rapid_sync.update_network_graph(&opposite_direction_incremental_update_input[..]).unwrap();
	}

	#[test]
	#[cfg(feature = "std")]
	fn incremental_update_succeeds_with_prior_announcements_and_full_updates() {
		let initialization_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 227, 98, 218,
			0, 0, 0, 4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251,
			187, 172, 38, 46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125,
			157, 176, 223, 175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136,
			88, 216, 115, 11, 111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106,
			204, 131, 186, 35, 93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138,
			181, 64, 187, 103, 127, 68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175,
			110, 32, 237, 0, 217, 90, 31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128,
			76, 97, 0, 0, 0, 2, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68,
			226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 4, 0, 40, 0, 0, 0, 0, 0, 0, 3, 232, 0, 0, 3, 232,
			0, 0, 0, 1, 0, 0, 0, 0, 58, 85, 116, 216, 255, 8, 153, 192, 0, 2, 27, 0, 0, 56, 0, 0,
			0, 0, 0, 0, 0, 1, 0, 0, 0, 100, 0, 0, 2, 224, 0, 25, 0, 0, 0, 1, 0, 0, 0, 125, 255, 2,
			68, 226, 0, 6, 11, 0, 1, 4, 0, 0, 0, 0, 29, 129, 25, 192, 0, 5, 0, 0, 0, 0, 29, 129,
			25, 192,
		];

		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let initialization_result = rapid_sync.update_network_graph(&initialization_input[..]);
		assert!(initialization_result.is_ok());

		let single_direction_incremental_update_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 229, 183, 167,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 136, 0, 0, 0, 221, 255, 2,
			68, 226, 0, 6, 11, 0, 1, 128,
		];
		let update_result =
			rapid_sync.update_network_graph(&single_direction_incremental_update_input[..]);
		if update_result.is_err() {
			panic!("Unexpected update result: {:?}", update_result)
		}

		assert_eq!(network_graph.read_only().channels().len(), 2);
		let after = network_graph.to_string();
		assert!(
			after.contains("021607cfce19a4c5e7e6e738663dfafbbbac262e4ff76c2c9b30dbeefc35c00643")
		);
		assert!(
			after.contains("02247d9db0dfafea745ef8c9e161eb322f73ac3f8858d8730b6fd97254747ce76b")
		);
		assert!(
			after.contains("029e01f279986acc83ba235d46d80aede0b7595f410353b93a8ab540bb677f4432")
		);
		assert!(
			after.contains("02c913118a8895b9e29c89af6e20ed00d95a1f64e4952edbafa84d048f26804c61")
		);
		assert!(after.contains("619737530008010752"));
		assert!(after.contains("783241506229452801"));
	}

	#[test]
	#[cfg(feature = "std")]
	fn update_succeeds_when_duplicate_gossip_is_applied() {
		let initialization_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 227, 98, 218,
			0, 0, 0, 4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251,
			187, 172, 38, 46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125,
			157, 176, 223, 175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136,
			88, 216, 115, 11, 111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106,
			204, 131, 186, 35, 93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138,
			181, 64, 187, 103, 127, 68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175,
			110, 32, 237, 0, 217, 90, 31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128,
			76, 97, 0, 0, 0, 2, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68,
			226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 4, 0, 40, 0, 0, 0, 0, 0, 0, 3, 232, 0, 0, 3, 232,
			0, 0, 0, 1, 0, 0, 0, 0, 58, 85, 116, 216, 255, 8, 153, 192, 0, 2, 27, 0, 0, 56, 0, 0,
			0, 0, 0, 0, 0, 1, 0, 0, 0, 100, 0, 0, 2, 224, 0, 25, 0, 0, 0, 1, 0, 0, 0, 125, 255, 2,
			68, 226, 0, 6, 11, 0, 1, 4, 0, 0, 0, 0, 29, 129, 25, 192, 0, 5, 0, 0, 0, 0, 29, 129,
			25, 192,
		];

		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let initialization_result = rapid_sync.update_network_graph(&initialization_input[..]);
		assert!(initialization_result.is_ok());

		let single_direction_incremental_update_input = [
			76, 68, 75, 1, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 229, 183, 167,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
			0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 136, 0, 0, 0, 221, 255, 2,
			68, 226, 0, 6, 11, 0, 1, 128,
		];
		let update_result_1 =
			rapid_sync.update_network_graph(&single_direction_incremental_update_input[..]);
		// Apply duplicate update
		let update_result_2 =
			rapid_sync.update_network_graph(&single_direction_incremental_update_input[..]);
		assert!(update_result_1.is_ok());
		assert!(update_result_2.is_ok());
	}

	#[test]
	#[cfg(feature = "std")]
	fn full_update_succeeds() {
		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let update_result = rapid_sync.update_network_graph(&VALID_RGS_BINARY);
		if update_result.is_err() {
			panic!("Unexpected update result: {:?}", update_result)
		}

		assert_eq!(network_graph.read_only().channels().len(), 2);
		let after = network_graph.to_string();
		assert!(
			after.contains("021607cfce19a4c5e7e6e738663dfafbbbac262e4ff76c2c9b30dbeefc35c00643")
		);
		assert!(
			after.contains("02247d9db0dfafea745ef8c9e161eb322f73ac3f8858d8730b6fd97254747ce76b")
		);
		assert!(
			after.contains("029e01f279986acc83ba235d46d80aede0b7595f410353b93a8ab540bb677f4432")
		);
		assert!(
			after.contains("02c913118a8895b9e29c89af6e20ed00d95a1f64e4952edbafa84d048f26804c61")
		);
		assert!(after.contains("619737530008010752"));
		assert!(after.contains("783241506229452801"));
	}

	#[test]
	fn full_update_succeeds_at_the_beginning_of_the_unix_era() {
		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		// this is mostly for checking uint underflow issues before the fuzzer does
		let update_result = rapid_sync.update_network_graph_no_std(&VALID_RGS_BINARY, Some(0));
		assert!(update_result.is_ok());
		assert_eq!(network_graph.read_only().channels().len(), 2);
	}

	#[test]
	fn prunes_after_update() {
		// this is the timestamp encoded in the binary data of valid_input below
		let logger = TestLogger::new();

		let latest_nonpruning_time = VALID_BINARY_TIMESTAMP + 60 * 60 * 24 * 7;

		{
			let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
			assert_eq!(network_graph.read_only().channels().len(), 0);

			let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
			let update_result = rapid_sync
				.update_network_graph_no_std(&VALID_RGS_BINARY, Some(latest_nonpruning_time));
			assert!(update_result.is_ok());
			assert_eq!(network_graph.read_only().channels().len(), 2);
		}

		{
			let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
			assert_eq!(network_graph.read_only().channels().len(), 0);

			let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
			let update_result = rapid_sync
				.update_network_graph_no_std(&VALID_RGS_BINARY, Some(latest_nonpruning_time + 1));
			assert!(update_result.is_ok());
			assert_eq!(network_graph.read_only().channels().len(), 0);
		}
	}

	#[test]
	fn timestamp_edge_cases_are_handled_correctly() {
		// this is the timestamp encoded in the binary data of valid_input below
		let logger = TestLogger::new();

		let latest_succeeding_time = VALID_BINARY_TIMESTAMP + STALE_RGS_UPDATE_AGE_LIMIT_SECS;
		let earliest_failing_time = latest_succeeding_time + 1;

		{
			let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
			assert_eq!(network_graph.read_only().channels().len(), 0);

			let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
			let update_result = rapid_sync
				.update_network_graph_no_std(&VALID_RGS_BINARY, Some(latest_succeeding_time));
			assert!(update_result.is_ok());
			assert_eq!(network_graph.read_only().channels().len(), 0);
		}

		{
			let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
			assert_eq!(network_graph.read_only().channels().len(), 0);

			let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
			let update_result = rapid_sync
				.update_network_graph_no_std(&VALID_RGS_BINARY, Some(earliest_failing_time));
			assert!(update_result.is_err());
			if let Err(GraphSyncError::LightningError(lightning_error)) = update_result {
				assert_eq!(
					lightning_error.err,
					"Rapid Gossip Sync data is more than two weeks old"
				);
			} else {
				panic!("Unexpected update result: {:?}", update_result)
			}
		}
	}

	#[test]
	#[cfg(feature = "std")]
	pub fn update_fails_with_unknown_version() {
		let unknown_version_input = [
			76, 68, 75, 3, 111, 226, 140, 10, 182, 241, 179, 114, 193, 166, 162, 70, 174, 99, 247,
			79, 147, 30, 131, 101, 225, 90, 8, 156, 104, 214, 25, 0, 0, 0, 0, 0, 97, 227, 98, 218,
			0, 0, 0, 4, 2, 22, 7, 207, 206, 25, 164, 197, 231, 230, 231, 56, 102, 61, 250, 251,
			187, 172, 38, 46, 79, 247, 108, 44, 155, 48, 219, 238, 252, 53, 192, 6, 67, 2, 36, 125,
			157, 176, 223, 175, 234, 116, 94, 248, 201, 225, 97, 235, 50, 47, 115, 172, 63, 136,
			88, 216, 115, 11, 111, 217, 114, 84, 116, 124, 231, 107, 2, 158, 1, 242, 121, 152, 106,
			204, 131, 186, 35, 93, 70, 216, 10, 237, 224, 183, 89, 95, 65, 3, 83, 185, 58, 138,
			181, 64, 187, 103, 127, 68, 50, 2, 201, 19, 17, 138, 136, 149, 185, 226, 156, 137, 175,
			110, 32, 237, 0, 217, 90, 31, 100, 228, 149, 46, 219, 175, 168, 77, 4, 143, 38, 128,
			76, 97, 0, 0, 0, 2, 0, 0, 255, 8, 153, 192, 0, 2, 27, 0, 0, 0, 1, 0, 0, 255, 2, 68,
			226, 0, 6, 11, 0, 1, 2, 3, 0, 0, 0, 4, 0, 40, 0, 0, 0, 0, 0, 0, 3, 232, 0, 0, 3, 232,
			0, 0, 0, 1, 0, 0, 0, 0, 29, 129, 25, 192, 255, 8, 153, 192, 0, 2, 27, 0, 0, 60, 0, 0,
			0, 0, 0, 0, 0, 1, 0, 0, 0, 100, 0, 0, 2, 224, 0, 0, 0, 0, 58, 85, 116, 216, 0, 29, 0,
			0, 0, 1, 0, 0, 0, 125, 0, 0, 0, 0, 58, 85, 116, 216, 255, 2, 68, 226, 0, 6, 11, 0, 1,
			0, 0, 1,
		];

		let logger = TestLogger::new();
		let network_graph = NetworkGraph::new(Network::Bitcoin, &logger);
		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let update_result = rapid_sync.update_network_graph(&unknown_version_input[..]);

		assert!(update_result.is_err());

		if let Err(GraphSyncError::DecodeError(DecodeError::UnknownVersion)) = update_result {
			// this is the expected error type
		} else {
			panic!("Unexpected update result: {:?}", update_result)
		}
	}

	#[test]
	fn fails_early_on_chain_hash_mismatch() {
		let logger = TestLogger::new();
		// Set to testnet so that the VALID_RGS_BINARY chain hash of mainnet does not match.
		let network_graph = NetworkGraph::new(Network::Testnet, &logger);

		assert_eq!(network_graph.read_only().channels().len(), 0);

		let rapid_sync = RapidGossipSync::new(&network_graph, &logger);
		let update_result = rapid_sync.update_network_graph_no_std(&VALID_RGS_BINARY, Some(0));
		assert!(update_result.is_err());
		if let Err(GraphSyncError::LightningError(err)) = update_result {
			assert_eq!(
				err.err,
				"Rapid Gossip Sync data's chain hash does not match the network graph's"
			);
		} else {
			panic!("Unexpected update result: {:?}", update_result)
		}
	}

	mod bounded_tests {
		use super::*;
		use crate::{GraphSyncBoundError, GraphSyncBounds};
		use bitcoin::constants::ChainHash;
		use lightning::ln::msgs::{DecodeError, ErrorAction, SocketAddress};
		use lightning::util::ser::{BigSize, CollectionLength, Writeable};

		fn make_pubkey_bytes(id: u32) -> [u8; 33] {
			let mut bytes = [0u8; 33];
			bytes[0] = 2;
			bytes[1..5].copy_from_slice(&id.to_be_bytes());
			bytes
		}

		fn make_node_id(id: u32) -> NodeId {
			NodeId::from_slice(&make_pubkey_bytes(id)).unwrap()
		}

		enum TestAddress {
			Raw(Vec<u8>),
			Valid(SocketAddress),
		}

		struct TestNodeV2 {
			id: u32,
			addresses: Option<Vec<TestAddress>>,
			custom_features: Option<Vec<u8>>,
			default_feature_idx: Option<u8>,
			additional_data: Option<Vec<u8>>,
		}

		impl TestNodeV2 {
			fn plain(id: u32) -> Self {
				Self {
					id,
					addresses: None,
					custom_features: None,
					default_feature_idx: None,
					additional_data: None,
				}
			}
		}

		struct TestChannel {
			scid: u64,
			features: Vec<u8>,
			node1_idx: u64,
			node2_idx: u64,
			funding_sats_v2: Option<(u64, Vec<u8>)>,
		}

		struct TestUpdate {
			scid: u64,
			direction: u8,
			incremental: bool,
			fee_base_msat: Option<u32>,
			fee_proportional_millionths: Option<u32>,
			v2_additional_data: Option<Vec<u8>>,
		}

		impl TestUpdate {
			fn plain(scid: u64, direction: u8, incremental: bool) -> Self {
				Self {
					scid,
					direction,
					incremental,
					fee_base_msat: None,
					fee_proportional_millionths: None,
					v2_additional_data: None,
				}
			}
		}

		fn write_len_prefixed(out: &mut Vec<u8>, bytes: &[u8]) {
			CollectionLength(bytes.len() as u64).write(out).unwrap();
			out.extend_from_slice(bytes);
		}

		fn write_updates(out: &mut Vec<u8>, updates: &[TestUpdate]) {
			(updates.len() as u32).write(out).unwrap();
			if !updates.is_empty() {
				40u16.write(out).unwrap();
				1000u64.write(out).unwrap();
				1000u32.write(out).unwrap();
				1u32.write(out).unwrap();
				100_000_000u64.write(out).unwrap();

				let mut prev_scid = 0u64;
				for upd in updates {
					BigSize(upd.scid - prev_scid).write(out).unwrap();
					prev_scid = upd.scid;
					if let Some(ref extra) = upd.v2_additional_data {
						(upd.direction & 1).write(out).unwrap();
						write_len_prefixed(out, extra);
					} else {
						let mut flags =
							(upd.direction & 1) | if upd.incremental { 0b1000_0000 } else { 0 };
						if upd.fee_base_msat.is_some() {
							flags |= 0b_0001_0000;
						}
						if upd.fee_proportional_millionths.is_some() {
							flags |= 0b_0000_1000;
						}
						flags.write(out).unwrap();
						if let Some(fee_base) = upd.fee_base_msat {
							fee_base.write(out).unwrap();
						}
						if let Some(fee_prop) = upd.fee_proportional_millionths {
							fee_prop.write(out).unwrap();
						}
					}
				}
			}
		}

		fn build_v1_snapshot(
			timestamp: u32, node_ids: &[u32], channels: &[TestChannel], updates: &[TestUpdate],
		) -> Vec<u8> {
			let mut out = Vec::new();
			out.extend_from_slice(&[76, 68, 75, 1]);
			ChainHash::using_genesis_block(Network::Bitcoin).write(&mut out).unwrap();
			timestamp.write(&mut out).unwrap();

			(node_ids.len() as u32).write(&mut out).unwrap();
			for &id in node_ids {
				out.extend_from_slice(&make_pubkey_bytes(id));
			}

			(channels.len() as u32).write(&mut out).unwrap();
			let mut prev_scid = 0u64;
			for ch in channels {
				write_len_prefixed(&mut out, &ch.features);
				BigSize(ch.scid - prev_scid).write(&mut out).unwrap();
				prev_scid = ch.scid;
				BigSize(ch.node1_idx).write(&mut out).unwrap();
				BigSize(ch.node2_idx).write(&mut out).unwrap();
			}

			write_updates(&mut out, updates);
			out
		}

		fn build_v2_snapshot(
			timestamp: u32, default_features: &[Vec<u8>], nodes: &[TestNodeV2],
			channels: &[TestChannel], updates: &[TestUpdate],
		) -> Vec<u8> {
			let mut out = Vec::new();
			out.extend_from_slice(&[76, 68, 75, 2]);
			ChainHash::using_genesis_block(Network::Bitcoin).write(&mut out).unwrap();
			timestamp.write(&mut out).unwrap();

			(default_features.len() as u8).write(&mut out).unwrap();
			for df in default_features {
				write_len_prefixed(&mut out, df);
			}

			(nodes.len() as u32).write(&mut out).unwrap();
			for node in nodes {
				let mut pk = make_pubkey_bytes(node.id);
				let mut flag = pk[0];
				if node.addresses.is_some() {
					flag |= 1 << 2;
				}
				if node.custom_features.is_some() {
					flag |= 7 << 3;
				} else if let Some(idx) = node.default_feature_idx {
					flag |= (idx & 0b111) << 3;
				}
				if node.additional_data.is_some() {
					flag |= 1 << 7;
				}
				pk[0] = flag;
				out.extend_from_slice(&pk);

				if let Some(ref addrs) = node.addresses {
					(addrs.len() as u8).write(&mut out).unwrap();
					for addr in addrs {
						match addr {
							TestAddress::Valid(socket_addr) => {
								let mut encoded = Vec::new();
								socket_addr.write(&mut encoded).unwrap();
								(encoded.len() as u8).write(&mut out).unwrap();
								out.extend_from_slice(&encoded);
							},
							TestAddress::Raw(raw) => {
								(raw.len() as u8).write(&mut out).unwrap();
								out.extend_from_slice(raw);
							},
						}
					}
				}
				if let Some(ref feats) = node.custom_features {
					write_len_prefixed(&mut out, feats);
				}
				if let Some(ref extra) = node.additional_data {
					write_len_prefixed(&mut out, extra);
				}
			}

			(channels.len() as u32).write(&mut out).unwrap();
			let mut prev_scid = 0u64;
			for ch in channels {
				write_len_prefixed(&mut out, &ch.features);
				BigSize(ch.scid - prev_scid).write(&mut out).unwrap();
				prev_scid = ch.scid;
				BigSize(ch.node1_idx).write(&mut out).unwrap();
				let node2_raw = if ch.funding_sats_v2.is_some() {
					ch.node2_idx | (1 << 63)
				} else {
					ch.node2_idx
				};
				BigSize(node2_raw).write(&mut out).unwrap();
				if let Some((funding_sats, ref trailing)) = ch.funding_sats_v2 {
					let mut extra = Vec::new();
					BigSize(funding_sats).write(&mut extra).unwrap();
					extra.extend_from_slice(trailing);
					write_len_prefixed(&mut out, &extra);
				}
			}

			write_updates(&mut out, updates);
			out
		}

		#[test]
		fn bounds_reject_snapshot_too_large_without_mutating_graph() {
			for is_v2 in [false, true] {
				let logger = TestLogger::new();
				let graph = NetworkGraph::new(Network::Bitcoin, &logger);
				let rgs = RapidGossipSync::new(&graph, &logger);

				let snap1_chs = [TestChannel {
					scid: 100,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: if is_v2 { Some((50_000, vec![])) } else { None },
				}];
				let snap1_upds = [TestUpdate::plain(100, 0, false)];
				let snap1 = if is_v2 {
					build_v2_snapshot(
						1_700_000_000,
						&[],
						&[TestNodeV2::plain(1), TestNodeV2::plain(2)],
						&snap1_chs,
						&snap1_upds,
					)
				} else {
					build_v1_snapshot(1_700_000_000, &[1, 2], &snap1_chs, &snap1_upds)
				};
				rgs.update_network_graph_no_std_with_bounds(
					&snap1,
					None,
					GraphSyncBounds::default(),
				)
				.unwrap();
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));

				let snap2_chs = [TestChannel {
					scid: 200,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: if is_v2 { Some((60_000, vec![])) } else { None },
				}];
				let snap2_upds = [TestUpdate::plain(200, 0, false)];
				let snap2 = if is_v2 {
					build_v2_snapshot(
						1_700_003_600,
						&[],
						&[TestNodeV2::plain(3), TestNodeV2::plain(4)],
						&snap2_chs,
						&snap2_upds,
					)
				} else {
					build_v1_snapshot(1_700_003_600, &[3, 4], &snap2_chs, &snap2_upds)
				};
				let bounds = GraphSyncBounds {
					max_snapshot_bytes: Some(snap2.len() as u32 - 1),
					..GraphSyncBounds::default()
				};

				match rgs.update_network_graph_no_std_with_bounds(&snap2, None, bounds) {
					Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::SnapshotTooLarge {
						actual: Some(actual),
						max,
					})) => {
						assert_eq!(actual, snap2.len() as u32);
						assert_eq!(max, snap2.len() as u32 - 1);
					},
					other => panic!("expected SnapshotTooLarge, got {:?}", other),
				}
				match rgs.replace_network_graph_no_std_with_bounds(&snap2, None, bounds) {
					Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::SnapshotTooLarge {
						actual: Some(actual),
						max,
					})) => {
						assert_eq!(actual, snap2.len() as u32);
						assert_eq!(max, snap2.len() as u32 - 1);
					},
					other => panic!("expected SnapshotTooLarge on replace, got {:?}", other),
				}
				assert_eq!(graph.read_only().channels().len(), 1);
				assert!(graph.read_only().channels().contains_key(&100));
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));
			}
		}

		#[test]
		fn bounds_reject_max_channels_and_max_nodes_delta_atomically() {
			for is_v2 in [false, true] {
				let logger = TestLogger::new();
				let graph = NetworkGraph::new(Network::Bitcoin, &logger);
				let rgs = RapidGossipSync::new(&graph, &logger);

				let base_channels = [
					TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 20,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				];
				let base_updates =
					[TestUpdate::plain(10, 0, false), TestUpdate::plain(20, 0, false)];
				let base = if is_v2 {
					build_v2_snapshot(
						1_700_000_000,
						&[],
						&[TestNodeV2::plain(1), TestNodeV2::plain(2), TestNodeV2::plain(3)],
						&base_channels,
						&base_updates,
					)
				} else {
					build_v1_snapshot(1_700_000_000, &[1, 2, 3], &base_channels, &base_updates)
				};
				rgs.update_network_graph_no_std_with_bounds(
					&base,
					None,
					GraphSyncBounds::default(),
				)
				.unwrap();

				let delta_over_chans = {
					let chs = [
						TestChannel {
							scid: 30,
							features: vec![],
							node1_idx: 0,
							node2_idx: 2,
							funding_sats_v2: None,
						},
						TestChannel {
							scid: 40,
							features: vec![],
							node1_idx: 0,
							node2_idx: 1,
							funding_sats_v2: None,
						},
						TestChannel {
							scid: 50,
							features: vec![],
							node1_idx: 1,
							node2_idx: 2,
							funding_sats_v2: None,
						},
					];
					let upds = [
						TestUpdate::plain(30, 0, false),
						TestUpdate::plain(40, 0, false),
						TestUpdate::plain(50, 0, false),
					];
					if is_v2 {
						build_v2_snapshot(
							1_700_003_600,
							&[],
							&[TestNodeV2::plain(1), TestNodeV2::plain(2), TestNodeV2::plain(3)],
							&chs,
							&upds,
						)
					} else {
						build_v1_snapshot(1_700_003_600, &[1, 2, 3], &chs, &upds)
					}
				};
				let chan_bounds = GraphSyncBounds {
					max_channels: Some(3),
					max_nodes: Some(5),
					..GraphSyncBounds::default()
				};
				match rgs.update_network_graph_no_std_with_bounds(
					&delta_over_chans,
					None,
					chan_bounds,
				) {
					Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::TooManyChannels {
						count: 5,
						max: 3,
					})) => {},
					other => panic!("expected TooManyChannels(5, 3), got {:?}", other),
				}
				assert_eq!(graph.read_only().channels().len(), 2);
				assert_eq!(graph.read_only().nodes().len(), 3);
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));

				let delta_over_nodes = {
					let chs = [
						TestChannel {
							scid: 30,
							features: vec![],
							node1_idx: 0,
							node2_idx: 1,
							funding_sats_v2: None,
						},
						TestChannel {
							scid: 40,
							features: vec![],
							node1_idx: 1,
							node2_idx: 2,
							funding_sats_v2: None,
						},
					];
					let upds = [TestUpdate::plain(30, 0, false), TestUpdate::plain(40, 0, false)];
					if is_v2 {
						build_v2_snapshot(
							1_700_003_600,
							&[],
							&[TestNodeV2::plain(4), TestNodeV2::plain(5), TestNodeV2::plain(6)],
							&chs,
							&upds,
						)
					} else {
						build_v1_snapshot(1_700_003_600, &[4, 5, 6], &chs, &upds)
					}
				};
				let node_bounds = GraphSyncBounds {
					max_channels: Some(10),
					max_nodes: Some(4),
					..GraphSyncBounds::default()
				};
				match rgs.update_network_graph_no_std_with_bounds(
					&delta_over_nodes,
					None,
					node_bounds,
				) {
					Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::TooManyNodes {
						count: 6,
						max: 4,
					})) => {},
					other => panic!("expected TooManyNodes(6, 4), got {:?}", other),
				}
				assert_eq!(graph.read_only().channels().len(), 2);
				assert_eq!(graph.read_only().nodes().len(), 3);
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));

				let delta_fitting = {
					let chs = [TestChannel {
						scid: 30,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					}];
					let upds = [TestUpdate::plain(30, 0, false)];
					if is_v2 {
						build_v2_snapshot(
							1_700_003_600,
							&[],
							&[TestNodeV2::plain(1), TestNodeV2::plain(3)],
							&chs,
							&upds,
						)
					} else {
						build_v1_snapshot(1_700_003_600, &[1, 3], &chs, &upds)
					}
				};
				let tight_bounds = GraphSyncBounds {
					max_channels: Some(3),
					max_nodes: Some(3),
					..GraphSyncBounds::default()
				};
				let ts = rgs
					.update_network_graph_no_std_with_bounds(&delta_fitting, None, tight_bounds)
					.unwrap();
				assert_eq!(ts, 1_700_003_600);
				assert_eq!(graph.read_only().channels().len(), 3);
				assert_eq!(graph.read_only().nodes().len(), 3);
			}
		}

		#[test]
		fn bounds_reject_oversized_default_node_features_v2() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let snap = build_v2_snapshot(
				1_700_000_000,
				&[vec![0xaa; 32]],
				&[TestNodeV2::plain(1), TestNodeV2::plain(2)],
				&[TestChannel {
					scid: 10,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(10, 0, false)],
			);
			let bounds =
				GraphSyncBounds { max_feature_bytes: Some(16), ..GraphSyncBounds::default() };

			match rgs.update_network_graph_no_std_with_bounds(&snap, None, bounds) {
				Err(GraphSyncError::BoundExceeded(
					GraphSyncBoundError::FeatureVectorTooLarge { bytes: 32, max: 16 },
				)) => {},
				other => panic!("expected FeatureVectorTooLarge(32, 16), got {:?}", other),
			}
			assert_eq!(graph.read_only().channels().len(), 0);
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), None);
		}

		#[test]
		fn bounds_per_entry_containment_v2_node_addresses_and_custom_features() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let addr = |last_octet: u8| {
				TestAddress::Valid(SocketAddress::TcpIpV4 {
					addr: [127, 0, 0, last_octet],
					port: 9735,
				})
			};
			let nodes = [
				TestNodeV2 {
					id: 1,
					addresses: Some(vec![addr(1), addr(2), addr(3), addr(4)]),
					custom_features: None,
					default_feature_idx: None,
					additional_data: Some(vec![9u8; 10]),
				},
				TestNodeV2 {
					id: 2,
					addresses: Some(vec![addr(5)]),
					custom_features: Some(vec![0x55; 40]),
					default_feature_idx: None,
					additional_data: None,
				},
				TestNodeV2 {
					id: 3,
					addresses: Some(vec![addr(6)]),
					custom_features: Some(vec![0x17, 0x30]),
					default_feature_idx: None,
					additional_data: None,
				},
			];
			let channels = [
				TestChannel {
					scid: 100,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				},
				TestChannel {
					scid: 200,
					features: vec![],
					node1_idx: 1,
					node2_idx: 2,
					funding_sats_v2: None,
				},
			];
			let updates = [TestUpdate::plain(100, 0, false), TestUpdate::plain(200, 0, false)];

			let snap = build_v2_snapshot(1_700_000_000, &[], &nodes, &channels, &updates);
			let bounds = GraphSyncBounds {
				max_feature_bytes: Some(16),
				max_node_addresses: Some(2),
				..GraphSyncBounds::default()
			};
			rgs.update_network_graph_no_std_with_bounds(&snap, None, bounds).unwrap();

			let ro = graph.read_only();
			assert_eq!(ro.channels().len(), 2);
			assert!(ro.channels().contains_key(&100));
			assert!(ro.channels().contains_key(&200));
			assert!(ro.nodes().get(&make_node_id(1)).unwrap().announcement_info.is_none());
			assert!(ro.nodes().get(&make_node_id(2)).unwrap().announcement_info.is_none());
			let node3_info =
				ro.nodes().get(&make_node_id(3)).unwrap().announcement_info.as_ref().unwrap();
			assert_eq!(node3_info.addresses().len(), 1);
			assert_eq!(node3_info.features().le_flags(), &[0x30, 0x17]);

			logger.assert_log_contains(
				"lightning_rapid_gossip_sync::processing",
				"Skipped 2 node announcements exceeding configured RGS bounds",
				1,
			);
		}

		#[test]
		fn bounds_per_entry_containment_channel_features_preserves_scid_delta_v1_and_v2() {
			for is_v2 in [false, true] {
				let logger = TestLogger::new();
				let graph = NetworkGraph::new(Network::Bitcoin, &logger);
				let rgs = RapidGossipSync::new(&graph, &logger);

				let channels = [
					TestChannel {
						scid: 100,
						features: vec![0x01, 0x02],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: if is_v2 { Some((50_000, vec![7, 8])) } else { None },
					},
					TestChannel {
						scid: 250,
						features: vec![0xaa; 40],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: if is_v2 { Some((60_000, vec![1, 2, 3])) } else { None },
					},
					TestChannel {
						scid: 400,
						features: vec![0x03],
						node1_idx: 2,
						node2_idx: 3,
						funding_sats_v2: None,
					},
				];
				let updates = [
					TestUpdate::plain(100, 0, false),
					TestUpdate::plain(250, 0, false),
					TestUpdate::plain(250, 1, true),
					TestUpdate::plain(400, 0, false),
				];
				let snap = if is_v2 {
					build_v2_snapshot(
						1_700_000_000,
						&[],
						&[
							TestNodeV2::plain(1),
							TestNodeV2::plain(2),
							TestNodeV2::plain(3),
							TestNodeV2::plain(4),
						],
						&channels,
						&updates,
					)
				} else {
					build_v1_snapshot(1_700_000_000, &[1, 2, 3, 4], &channels, &updates)
				};

				let bounds = GraphSyncBounds {
					max_channels: Some(2),
					max_feature_bytes: Some(16),
					..GraphSyncBounds::default()
				};
				rgs.update_network_graph_no_std_with_bounds(&snap, None, bounds).unwrap();

				let ro = graph.read_only();
				assert_eq!(ro.channels().len(), 2);
				assert_eq!(
					ro.channels().get(&100).unwrap().capacity_sats,
					if is_v2 { Some(50_000) } else { None }
				);
				assert!(!ro.channels().contains_key(&250));
				assert_eq!(ro.channels().get(&400).unwrap().capacity_sats, None);

				logger.assert_log_contains(
					"lightning_rapid_gossip_sync::processing",
					"Skipped 1 channel announcements exceeding max_feature_bytes",
					1,
				);
			}
		}

		#[test]
		fn bounds_skipped_oversized_scid_followed_by_valid_zero_delta_at_cap() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let channels = [
				TestChannel {
					scid: 100,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				},
				TestChannel {
					scid: 200,
					features: vec![0xff; 40],
					node1_idx: 1,
					node2_idx: 2,
					funding_sats_v2: None,
				},
				TestChannel {
					scid: 200,
					features: vec![],
					node1_idx: 1,
					node2_idx: 2,
					funding_sats_v2: None,
				},
			];
			let updates = [TestUpdate::plain(100, 0, false), TestUpdate::plain(200, 0, false)];
			let snap = build_v1_snapshot(1_700_000_000, &[1, 2, 3], &channels, &updates);

			let cap_one = GraphSyncBounds {
				max_channels: Some(1),
				max_feature_bytes: Some(16),
				..GraphSyncBounds::default()
			};
			match rgs.update_network_graph_no_std_with_bounds(&snap, None, cap_one) {
				Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::TooManyChannels {
					count: 2,
					max: 1,
				})) => {},
				other => panic!("expected TooManyChannels(2, 1), got {:?}", other),
			}
			assert_eq!(graph.read_only().channels().len(), 0);
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), None);

			let cap_two = GraphSyncBounds {
				max_channels: Some(2),
				max_feature_bytes: Some(16),
				..GraphSyncBounds::default()
			};
			rgs.update_network_graph_no_std_with_bounds(&snap, None, cap_two).unwrap();
			assert_eq!(graph.read_only().channels().len(), 2);
			assert!(graph.read_only().channels().contains_key(&100));
			assert!(graph.read_only().channels().contains_key(&200));
		}

		#[test]
		fn replace_rejects_empty_all_skipped_and_stale_before_clear() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let t1 = 1_700_000_000u32;
			let initial = build_v1_snapshot(
				t1,
				&[1, 2, 3],
				&[
					TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 20,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				],
				&[TestUpdate::plain(10, 0, false), TestUpdate::plain(20, 0, false)],
			);
			rgs.update_network_graph_no_std_with_bounds(
				&initial,
				Some(t1 as u64),
				GraphSyncBounds::default(),
			)
			.unwrap();

			let empty = build_v1_snapshot(t1 + 3600, &[], &[], &[]);
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&empty,
					Some((t1 + 3600) as u64),
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::LightningError(_))
			));
			assert_eq!(graph.read_only().channels().len(), 2);
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t1));

			let no_updates = build_v1_snapshot(
				t1 + 3600,
				&[4, 5],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[],
			);
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&no_updates,
					Some((t1 + 3600) as u64),
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::LightningError(_))
			));
			assert_eq!(graph.read_only().channels().len(), 2);
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t1));

			let all_skipped = build_v1_snapshot(
				t1 + 3600,
				&[4, 5],
				&[TestChannel {
					scid: 99,
					features: vec![0xbb; 32],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			let feat_bounds =
				GraphSyncBounds { max_feature_bytes: Some(16), ..GraphSyncBounds::default() };
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&all_skipped,
					Some((t1 + 3600) as u64),
					feat_bounds
				),
				Err(GraphSyncError::LightningError(_))
			));
			assert_eq!(graph.read_only().channels().len(), 2);
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t1));

			let replacement = build_v1_snapshot(
				t1 + 3600,
				&[4, 5],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			let stale_replace_now = (t1 + 3600) as u64 + 60 * 60 * 24 * 7 + 1;
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&replacement,
					Some(stale_replace_now),
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::LightningError(_))
			));
			assert_eq!(graph.read_only().channels().len(), 2);
			assert!(graph.read_only().channels().contains_key(&10));
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t1));

			let fresh_replace_now = (t1 + 3600) as u64 + 60 * 60 * 24 * 7;
			let new_ts = rgs
				.replace_network_graph_no_std_with_bounds(
					&replacement,
					Some(fresh_replace_now),
					GraphSyncBounds::default(),
				)
				.unwrap();
			assert_eq!(new_ts, t1 + 3600);
			assert_eq!(graph.read_only().channels().len(), 1);
			assert!(graph.read_only().channels().contains_key(&99));
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t1 + 3600));
			assert!(rgs.is_initial_sync_complete());
		}

		#[test]
		fn bounds_truncated_tail_leaves_prior_graph_and_timestamp_untouched() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let snap1 = build_v1_snapshot(
				1_700_000_000,
				&[1, 2, 3],
				&[
					TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 20,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				],
				&[TestUpdate::plain(10, 0, false), TestUpdate::plain(20, 0, false)],
			);
			rgs.update_network_graph_no_std_with_bounds(&snap1, None, GraphSyncBounds::default())
				.unwrap();

			let mut snap2 = build_v1_snapshot(
				1_700_003_600,
				&[4, 5],
				&[TestChannel {
					scid: 30,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(30, 0, false)],
			);
			snap2.truncate(snap2.len() - 2);

			assert!(matches!(
				rgs.update_network_graph_no_std_with_bounds(
					&snap2,
					None,
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::DecodeError(DecodeError::ShortRead))
			));
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&snap2,
					None,
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::DecodeError(DecodeError::ShortRead))
			));
			assert_eq!(graph.read_only().channels().len(), 2);
			assert!(graph.read_only().channels().contains_key(&10));
			assert!(graph.read_only().channels().contains_key(&20));
			assert!(!graph.read_only().channels().contains_key(&30));
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));
		}

		#[test]
		fn replace_clears_in_place_when_delta_would_exceed_cap() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::with_capacity(Network::Bitcoin, &logger, 10, 10);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let bounds = GraphSyncBounds {
				max_channels: Some(2),
				max_nodes: Some(3),
				..GraphSyncBounds::default()
			};

			let snap1 = build_v1_snapshot(
				1_700_000_000,
				&[1, 2, 3],
				&[
					TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 20,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				],
				&[TestUpdate::plain(10, 0, false), TestUpdate::plain(20, 0, false)],
			);
			rgs.update_network_graph_no_std_with_bounds(&snap1, None, bounds).unwrap();

			let full_snap2 = build_v1_snapshot(
				1_700_003_600,
				&[4, 5, 6],
				&[
					TestChannel {
						scid: 100,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 200,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				],
				&[TestUpdate::plain(100, 0, false), TestUpdate::plain(200, 0, false)],
			);

			assert!(matches!(
				rgs.update_network_graph_no_std_with_bounds(&full_snap2, None, bounds),
				Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::TooManyChannels {
					count: 4,
					max: 2
				}))
			));
			assert!(graph.read_only().channels().contains_key(&10));

			let new_ts =
				rgs.replace_network_graph_no_std_with_bounds(&full_snap2, None, bounds).unwrap();
			assert_eq!(new_ts, 1_700_003_600);
			assert_eq!(graph.read_only().channels().len(), 2);
			assert!(!graph.read_only().channels().contains_key(&10));
			assert!(graph.read_only().channels().contains_key(&100));
			assert!(graph.read_only().channels().contains_key(&200));
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_003_600));
		}

		#[test]
		fn bounds_v2_default_feature_idx_applied_and_out_of_range_rejected_atomically() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let valid_snap = build_v2_snapshot(
				1_700_000_000,
				&[vec![0x01, 0x02], vec![0x17, 0x30]],
				&[
					TestNodeV2 {
						id: 1,
						addresses: None,
						custom_features: None,
						default_feature_idx: Some(1),
						additional_data: None,
					},
					TestNodeV2 {
						id: 2,
						addresses: None,
						custom_features: None,
						default_feature_idx: Some(2),
						additional_data: None,
					},
				],
				&[TestChannel {
					scid: 100,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: Some((75_000, vec![9, 10])),
				}],
				&[TestUpdate::plain(100, 0, false)],
			);
			rgs.update_network_graph_no_std_with_bounds(
				&valid_snap,
				None,
				GraphSyncBounds::default(),
			)
			.unwrap();

			{
				let ro = graph.read_only();
				assert_eq!(ro.channels().get(&100).unwrap().capacity_sats, Some(75_000));
				assert_eq!(
					ro.nodes()
						.get(&make_node_id(1))
						.unwrap()
						.announcement_info
						.as_ref()
						.unwrap()
						.features()
						.le_flags(),
					&[0x02, 0x01]
				);
				assert_eq!(
					ro.nodes()
						.get(&make_node_id(2))
						.unwrap()
						.announcement_info
						.as_ref()
						.unwrap()
						.features()
						.le_flags(),
					&[0x30, 0x17]
				);
			}

			let out_of_range_snap = build_v2_snapshot(
				1_700_003_600,
				&[vec![0x01, 0x02]],
				&[
					TestNodeV2 {
						id: 3,
						addresses: None,
						custom_features: None,
						default_feature_idx: Some(2),
						additional_data: None,
					},
					TestNodeV2::plain(4),
				],
				&[TestChannel {
					scid: 200,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: Some((80_000, vec![])),
				}],
				&[TestUpdate::plain(200, 0, false)],
			);
			assert!(matches!(
				rgs.update_network_graph_no_std_with_bounds(
					&out_of_range_snap,
					None,
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::DecodeError(DecodeError::InvalidValue))
			));
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&out_of_range_snap,
					None,
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::DecodeError(DecodeError::InvalidValue))
			));

			let ro = graph.read_only();
			assert_eq!(ro.channels().len(), 1);
			assert_eq!(ro.channels().get(&100).unwrap().capacity_sats, Some(75_000));
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));
		}

		#[test]
		fn bounds_v2_unparseable_socket_address_trailing_bytes_skipped() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let valid_addr_1 = SocketAddress::TcpIpV4 { addr: [10, 0, 0, 1], port: 9735 };
			let valid_addr_2 = SocketAddress::TcpIpV4 { addr: [10, 0, 0, 2], port: 9735 };
			let snap = build_v2_snapshot(
				1_700_000_000,
				&[],
				&[
					TestNodeV2 {
						id: 1,
						addresses: Some(vec![
							TestAddress::Raw(vec![99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]),
							TestAddress::Valid(valid_addr_1.clone()),
						]),
						custom_features: None,
						default_feature_idx: None,
						additional_data: None,
					},
					TestNodeV2 {
						id: 2,
						addresses: Some(vec![TestAddress::Valid(valid_addr_2.clone())]),
						custom_features: None,
						default_feature_idx: None,
						additional_data: None,
					},
				],
				&[TestChannel {
					scid: 100,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: Some((123_456, vec![1, 2, 3])),
				}],
				&[TestUpdate::plain(100, 0, false)],
			);
			let bounds = GraphSyncBounds {
				max_channels: Some(2),
				max_nodes: Some(4),
				max_node_addresses: Some(4),
				..GraphSyncBounds::default()
			};

			rgs.update_network_graph_no_std_with_bounds(&snap, None, bounds).unwrap();
			{
				let ro = graph.read_only();
				assert_eq!(ro.channels().get(&100).unwrap().capacity_sats, Some(123_456));
				assert_eq!(
					ro.nodes()
						.get(&make_node_id(1))
						.unwrap()
						.announcement_info
						.as_ref()
						.unwrap()
						.addresses(),
					core::slice::from_ref(&valid_addr_1)
				);
				assert_eq!(
					ro.nodes()
						.get(&make_node_id(2))
						.unwrap()
						.announcement_info
						.as_ref()
						.unwrap()
						.addresses(),
					core::slice::from_ref(&valid_addr_2)
				);
			}

			rgs.replace_network_graph_no_std_with_bounds(&snap, None, bounds).unwrap();
			let ro = graph.read_only();
			assert_eq!(ro.channels().get(&100).unwrap().capacity_sats, Some(123_456));
			assert_eq!(
				ro.nodes()
					.get(&make_node_id(1))
					.unwrap()
					.announcement_info
					.as_ref()
					.unwrap()
					.addresses(),
				&[valid_addr_1]
			);
		}

		#[test]
		fn bounds_v2_channel_update_additional_data_skipped_and_following_update_applied() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let snap = build_v2_snapshot(
				1_700_000_000,
				&[],
				&[TestNodeV2::plain(1), TestNodeV2::plain(2), TestNodeV2::plain(3)],
				&[
					TestChannel {
						scid: 100,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: Some((500_000, vec![])),
					},
					TestChannel {
						scid: 200,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: Some((600_000, vec![4, 5])),
					},
				],
				&[
					TestUpdate {
						scid: 100,
						direction: 0,
						incremental: false,
						fee_base_msat: Some(1_111),
						fee_proportional_millionths: Some(22),
						v2_additional_data: None,
					},
					TestUpdate {
						scid: 100,
						direction: 0,
						incremental: false,
						fee_base_msat: None,
						fee_proportional_millionths: None,
						v2_additional_data: Some(vec![0xff; 6]),
					},
					TestUpdate {
						scid: 200,
						direction: 0,
						incremental: false,
						fee_base_msat: Some(5_432),
						fee_proportional_millionths: Some(777),
						v2_additional_data: None,
					},
					TestUpdate {
						scid: 200,
						direction: 1,
						incremental: false,
						fee_base_msat: Some(9_876),
						fee_proportional_millionths: Some(321),
						v2_additional_data: None,
					},
				],
			);

			for replace in [false, true] {
				if replace {
					rgs.replace_network_graph_no_std_with_bounds(
						&snap,
						None,
						GraphSyncBounds::default(),
					)
					.unwrap();
				} else {
					rgs.update_network_graph_no_std_with_bounds(
						&snap,
						None,
						GraphSyncBounds::default(),
					)
					.unwrap();
				}
				let ro = graph.read_only();
				let ch100 = ro.channels().get(&100).unwrap();
				assert_eq!(ch100.capacity_sats, Some(500_000));
				let ch100_dir = ch100.one_to_two.as_ref().unwrap();
				assert_eq!(ch100_dir.fees.base_msat, 1_111);
				assert_eq!(ch100_dir.fees.proportional_millionths, 22);

				let ch200 = ro.channels().get(&200).unwrap();
				assert_eq!(ch200.capacity_sats, Some(600_000));
				let ch200_dir = ch200.one_to_two.as_ref().unwrap();
				assert_eq!(ch200_dir.fees.base_msat, 5_432);
				assert_eq!(ch200_dir.fees.proportional_millionths, 777);
				let ch200_rev = ch200.two_to_one.as_ref().unwrap();
				assert_eq!(ch200_rev.fees.base_msat, 9_876);
				assert_eq!(ch200_rev.fees.proportional_millionths, 321);
			}
		}

		#[test]
		fn bounds_reject_upfront_announcement_count_over_max_channel_count() {
			for version in [1u8, 2u8] {
				let logger = TestLogger::new();
				let graph = NetworkGraph::new(Network::Bitcoin, &logger);
				let rgs = RapidGossipSync::new(&graph, &logger);

				let seed_snap = build_v1_snapshot(
					1_700_000_000,
					&[1, 2],
					&[TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					}],
					&[TestUpdate::plain(10, 0, false)],
				);
				rgs.update_network_graph_no_std_with_bounds(
					&seed_snap,
					None,
					GraphSyncBounds::default(),
				)
				.unwrap();

				let excessive_count = (crate::processing::MAX_CHANNEL_COUNT as u32) + 1;
				let mut raw = Vec::new();
				raw.extend_from_slice(&[76, 68, 75, version]);
				ChainHash::using_genesis_block(Network::Bitcoin).write(&mut raw).unwrap();
				1_700_003_600u32.write(&mut raw).unwrap();
				if version == 2 {
					0u8.write(&mut raw).unwrap();
				}
				0u32.write(&mut raw).unwrap();
				excessive_count.write(&mut raw).unwrap();

				for (configured_max, expected_max) in
					[(10u32, 10u32), (u32::MAX, crate::processing::MAX_CHANNEL_COUNT as u32)]
				{
					let bounds = GraphSyncBounds {
						max_channels: Some(configured_max),
						..GraphSyncBounds::default()
					};
					match rgs.update_network_graph_no_std_with_bounds(&raw, None, bounds) {
						Err(GraphSyncError::BoundExceeded(
							GraphSyncBoundError::TooManyChannels { count, max },
						)) => {
							assert_eq!(count, excessive_count);
							assert_eq!(max, expected_max);
						},
						other => panic!("expected upfront TooManyChannels, got {:?}", other),
					}
					match rgs.replace_network_graph_no_std_with_bounds(&raw, None, bounds) {
						Err(GraphSyncError::BoundExceeded(
							GraphSyncBoundError::TooManyChannels { count, max },
						)) => {
							assert_eq!(count, excessive_count);
							assert_eq!(max, expected_max);
						},
						other => {
							panic!("expected upfront TooManyChannels on replace, got {:?}", other)
						},
					}
				}

				assert_eq!(graph.read_only().channels().len(), 1);
				assert!(graph.read_only().channels().contains_key(&10));
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(1_700_000_000));
			}
		}

		#[test]
		fn replace_rejects_future_snapshot_before_clear_and_accepts_within_window() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let now = 1_700_000_000u32;
			let day = 24 * 3600u32;
			let initial = build_v1_snapshot(
				now,
				&[1, 2],
				&[TestChannel {
					scid: 10,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate {
					scid: 10,
					direction: 0,
					incremental: false,
					fee_base_msat: Some(1_000),
					fee_proportional_millionths: Some(10),
					v2_additional_data: None,
				}],
			);
			rgs.update_network_graph_no_std_with_bounds(
				&initial,
				Some(now as u64),
				GraphSyncBounds::default(),
			)
			.unwrap();

			for future_ts in [now + 9 * day, now + 8 * day + 1] {
				let future_snap = build_v1_snapshot(
					future_ts,
					&[3, 4],
					&[TestChannel {
						scid: 99,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					}],
					&[TestUpdate {
						scid: 99,
						direction: 0,
						incremental: false,
						fee_base_msat: Some(2_222),
						fee_proportional_millionths: Some(333),
						v2_additional_data: None,
					}],
				);
				match rgs.replace_network_graph_no_std_with_bounds(
					&future_snap,
					Some(now as u64),
					GraphSyncBounds::default(),
				) {
					Err(GraphSyncError::LightningError(err)) => {
						assert_eq!(
							err.err,
							"Rapid Gossip Sync snapshot is too far in the future to replace the network graph"
						);
						assert!(matches!(err.action, ErrorAction::IgnoreError));
					},
					other => panic!("expected future-snapshot LightningError, got {:?}", other),
				}
				let ro = graph.read_only();
				assert_eq!(ro.channels().len(), 1);
				assert!(ro.channels().contains_key(&10));
				assert!(!ro.channels().contains_key(&99));
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(now));
			}

			for (valid_ts, scid, fee_base, fee_prop) in [
				(now + 7 * day, 99u64, 2_222u32, 333u32),
				(now + 8 * day, 199u64, 4_444u32, 555u32),
			] {
				let valid_snap = build_v1_snapshot(
					valid_ts,
					&[3, 4],
					&[TestChannel {
						scid,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					}],
					&[TestUpdate {
						scid,
						direction: 0,
						incremental: false,
						fee_base_msat: Some(fee_base),
						fee_proportional_millionths: Some(fee_prop),
						v2_additional_data: None,
					}],
				);
				let new_ts = rgs
					.replace_network_graph_no_std_with_bounds(
						&valid_snap,
						Some(now as u64),
						GraphSyncBounds::default(),
					)
					.unwrap();
				assert_eq!(new_ts, valid_ts);
				let ro = graph.read_only();
				assert_eq!(ro.channels().len(), 1);
				let dir = ro.channels().get(&scid).unwrap().one_to_two.as_ref().unwrap();
				assert_eq!(dir.fees.base_msat, fee_base);
				assert_eq!(dir.fees.proportional_millionths, fee_prop);
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(valid_ts));
			}
		}

		#[test]
		fn replace_validator_rejections_and_oversized_addresses_preserve_invariants() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let t1 = 1_700_000_000u32;
			let t2 = t1 + 3600;
			let initial = build_v1_snapshot(
				t1,
				&[1, 2, 3],
				&[
					TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 20,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				],
				&[TestUpdate::plain(10, 0, false), TestUpdate::plain(20, 0, false)],
			);
			rgs.update_network_graph_no_std_with_bounds(
				&initial,
				Some(t1 as u64),
				GraphSyncBounds::default(),
			)
			.unwrap();

			let assert_initial_intact = || {
				let ro = graph.read_only();
				assert_eq!(ro.channels().len(), 2);
				assert!(ro.channels().contains_key(&10));
				assert!(ro.channels().contains_key(&20));
				assert_eq!(ro.nodes().len(), 3);
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t1));
			};

			let mut wrong_chain = build_v1_snapshot(
				t2,
				&[4, 5],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			wrong_chain[4..36]
				.copy_from_slice(&ChainHash::using_genesis_block(Network::Testnet).to_bytes());
			match rgs.replace_network_graph_no_std_with_bounds(
				&wrong_chain,
				Some(t2 as u64),
				GraphSyncBounds::default(),
			) {
				Err(GraphSyncError::LightningError(err)) => {
					assert_eq!(
						err.err,
						"Rapid Gossip Sync data's chain hash does not match the network graph's"
					);
				},
				other => panic!("expected chain hash mismatch LightningError, got {:?}", other),
			}
			assert_initial_intact();

			let oversized_default_feat = build_v2_snapshot(
				t2,
				&[vec![0xaa; 32]],
				&[TestNodeV2::plain(4), TestNodeV2::plain(5)],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			let feat_bounds =
				GraphSyncBounds { max_feature_bytes: Some(16), ..GraphSyncBounds::default() };
			match rgs.replace_network_graph_no_std_with_bounds(
				&oversized_default_feat,
				Some(t2 as u64),
				feat_bounds,
			) {
				Err(GraphSyncError::BoundExceeded(
					GraphSyncBoundError::FeatureVectorTooLarge { bytes: 32, max: 16 },
				)) => {},
				other => panic!("expected FeatureVectorTooLarge(32, 16), got {:?}", other),
			}
			assert_initial_intact();

			let upfront_too_many_nodes = build_v1_snapshot(
				t2,
				&[4, 5, 6, 7],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			let node_bounds = GraphSyncBounds { max_nodes: Some(3), ..GraphSyncBounds::default() };
			match rgs.replace_network_graph_no_std_with_bounds(
				&upfront_too_many_nodes,
				Some(t2 as u64),
				node_bounds,
			) {
				Err(GraphSyncError::BoundExceeded(GraphSyncBoundError::TooManyNodes {
					count: 4,
					max: 3,
				})) => {},
				other => panic!("expected TooManyNodes(4, 3), got {:?}", other),
			}
			assert_initial_intact();

			let bad_node_idx = build_v1_snapshot(
				t2,
				&[4, 5],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 2,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&bad_node_idx,
					Some(t2 as u64),
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::DecodeError(DecodeError::InvalidValue))
			));
			assert_initial_intact();

			let self_channel = build_v1_snapshot(
				t2,
				&[4, 5],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 0,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			match rgs.replace_network_graph_no_std_with_bounds(
				&self_channel,
				Some(t2 as u64),
				GraphSyncBounds::default(),
			) {
				Err(GraphSyncError::LightningError(err)) => {
					assert_eq!(err.err, "Channel announcement node had a channel with itself");
				},
				other => panic!("expected self-channel LightningError, got {:?}", other),
			}
			assert_initial_intact();

			let valid_addr = SocketAddress::TcpIpV4 { addr: [127, 0, 0, 1], port: 9735 };
			let mut addr_with_trailing = Vec::new();
			valid_addr.write(&mut addr_with_trailing).unwrap();
			addr_with_trailing.push(0x99);
			let trailing_addr_snap = build_v2_snapshot(
				t2,
				&[],
				&[
					TestNodeV2 {
						id: 4,
						addresses: Some(vec![TestAddress::Raw(addr_with_trailing.clone())]),
						custom_features: None,
						default_feature_idx: None,
						additional_data: None,
					},
					TestNodeV2::plain(5),
				],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			assert!(matches!(
				rgs.replace_network_graph_no_std_with_bounds(
					&trailing_addr_snap,
					Some(t2 as u64),
					GraphSyncBounds::default()
				),
				Err(GraphSyncError::DecodeError(DecodeError::ShortRead))
			));
			assert_initial_intact();

			let valid_addr_2 = SocketAddress::TcpIpV4 { addr: [127, 0, 0, 2], port: 9735 };
			let oversized_addrs_snap = build_v2_snapshot(
				t2,
				&[],
				&[
					TestNodeV2 {
						id: 4,
						addresses: Some(vec![
							TestAddress::Valid(valid_addr.clone()),
							TestAddress::Valid(valid_addr_2.clone()),
							TestAddress::Raw(addr_with_trailing),
						]),
						custom_features: None,
						default_feature_idx: None,
						additional_data: None,
					},
					TestNodeV2 {
						id: 5,
						addresses: Some(vec![TestAddress::Valid(valid_addr_2.clone())]),
						custom_features: None,
						default_feature_idx: None,
						additional_data: None,
					},
				],
				&[TestChannel {
					scid: 99,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}],
				&[TestUpdate::plain(99, 0, false)],
			);
			let addr_bounds =
				GraphSyncBounds { max_node_addresses: Some(2), ..GraphSyncBounds::default() };
			let new_ts = rgs
				.replace_network_graph_no_std_with_bounds(
					&oversized_addrs_snap,
					Some(t2 as u64),
					addr_bounds,
				)
				.unwrap();
			assert_eq!(new_ts, t2);
			let ro = graph.read_only();
			assert_eq!(ro.channels().len(), 1);
			assert!(ro.channels().contains_key(&99));
			assert!(ro.nodes().get(&make_node_id(4)).unwrap().announcement_info.is_none());
			assert_eq!(
				ro.nodes()
					.get(&make_node_id(5))
					.unwrap()
					.announcement_info
					.as_ref()
					.unwrap()
					.addresses(),
				&[valid_addr_2]
			);
			assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t2));
		}

		#[test]
		fn bounds_v1_node_id_2_bit_63_masked_without_reading_additional_data() {
			let logger = TestLogger::new();
			let graph = NetworkGraph::new(Network::Bitcoin, &logger);
			let rgs = RapidGossipSync::new(&graph, &logger);

			let snap = build_v1_snapshot(
				1_700_000_000,
				&[1, 2],
				&[TestChannel {
					scid: 100,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1 | (1 << 63),
					funding_sats_v2: None,
				}],
				&[TestUpdate {
					scid: 100,
					direction: 0,
					incremental: false,
					fee_base_msat: Some(2_345),
					fee_proportional_millionths: Some(67),
					v2_additional_data: None,
				}],
			);

			for replace in [false, true] {
				let res = if replace {
					rgs.replace_network_graph_no_std_with_bounds(
						&snap,
						None,
						GraphSyncBounds::default(),
					)
				} else {
					rgs.update_network_graph_no_std_with_bounds(
						&snap,
						None,
						GraphSyncBounds::default(),
					)
				};
				assert_eq!(res.unwrap(), 1_700_000_000);
				let ro = graph.read_only();
				assert_eq!(ro.channels().len(), 1);
				let ch = ro.channels().get(&100).unwrap();
				assert_eq!(ch.node_one, make_node_id(1));
				assert_eq!(ch.node_two, make_node_id(2));
				assert_eq!(ch.capacity_sats, None);
				let dir = ch.one_to_two.as_ref().unwrap();
				assert_eq!(dir.fees.base_msat, 2_345);
				assert_eq!(dir.fees.proportional_millionths, 67);
			}
		}

		#[test]
		fn bounds_delta_reannouncing_known_scid_at_max_channels_succeeds() {
			for is_v2 in [false, true] {
				let logger = TestLogger::new();
				let graph = NetworkGraph::new(Network::Bitcoin, &logger);
				let rgs = RapidGossipSync::new(&graph, &logger);

				let t1 = 1_700_000_000u32;
				let t2 = t1 + 3600;
				let base_channels = [
					TestChannel {
						scid: 10,
						features: vec![],
						node1_idx: 0,
						node2_idx: 1,
						funding_sats_v2: None,
					},
					TestChannel {
						scid: 20,
						features: vec![],
						node1_idx: 1,
						node2_idx: 2,
						funding_sats_v2: None,
					},
				];
				let base_updates =
					[TestUpdate::plain(10, 0, false), TestUpdate::plain(20, 0, false)];
				let base = if is_v2 {
					build_v2_snapshot(
						t1,
						&[],
						&[TestNodeV2::plain(1), TestNodeV2::plain(2), TestNodeV2::plain(3)],
						&base_channels,
						&base_updates,
					)
				} else {
					build_v1_snapshot(t1, &[1, 2, 3], &base_channels, &base_updates)
				};
				let bounds = GraphSyncBounds {
					max_channels: Some(2),
					max_nodes: Some(3),
					..GraphSyncBounds::default()
				};
				rgs.update_network_graph_no_std_with_bounds(&base, None, bounds).unwrap();

				let reannounce_channels = [TestChannel {
					scid: 10,
					features: vec![],
					node1_idx: 0,
					node2_idx: 1,
					funding_sats_v2: None,
				}];
				let reannounce_updates = [TestUpdate {
					scid: 10,
					direction: 0,
					incremental: false,
					fee_base_msat: Some(7_777),
					fee_proportional_millionths: Some(88),
					v2_additional_data: None,
				}];
				let delta = if is_v2 {
					build_v2_snapshot(
						t2,
						&[],
						&[TestNodeV2::plain(1), TestNodeV2::plain(2)],
						&reannounce_channels,
						&reannounce_updates,
					)
				} else {
					build_v1_snapshot(t2, &[1, 2], &reannounce_channels, &reannounce_updates)
				};

				let new_ts =
					rgs.update_network_graph_no_std_with_bounds(&delta, None, bounds).unwrap();
				assert_eq!(new_ts, t2);
				let ro = graph.read_only();
				assert_eq!(ro.channels().len(), 2);
				assert_eq!(ro.nodes().len(), 3);
				let ch10_dir = ro.channels().get(&10).unwrap().one_to_two.as_ref().unwrap();
				assert_eq!(ch10_dir.fees.base_msat, 7_777);
				assert_eq!(ch10_dir.fees.proportional_millionths, 88);
				assert_eq!(graph.get_last_rapid_gossip_sync_timestamp(), Some(t2));
			}
		}
	}
}
