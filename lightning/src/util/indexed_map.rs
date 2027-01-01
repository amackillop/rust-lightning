//! This module has a map which can be iterated in a deterministic order. See the [`IndexedMap`].

use crate::prelude::*;
use alloc::slice::Iter;
use core::hash::Hash;
use core::ops::{Bound, RangeBounds};

/// A map which can be iterated in a deterministic order.
///
/// This would traditionally be accomplished by simply using a [`BTreeMap`], however B-Trees
/// generally have very slow lookups. Because we use a nodes+channels map while finding routes
/// across the network graph, our network graph backing map must be as performant as possible.
/// However, because peers expect to sync the network graph from us (and we need to support that
/// without holding a lock on the graph for the duration of the sync or dumping the entire graph
/// into our outbound message queue), we need an iterable map with a consistent iteration order we
/// can jump to a starting point on.
///
/// Thus, we have a custom data structure here - its API mimics that of Rust's [`BTreeMap`], but is
/// actually backed by a [`HashMap`], with some additional tracking to ensure we can iterate over
/// keys in the order defined by [`Ord`].
///
/// This is not exported to bindings users as bindings provide alternate accessors rather than exposing maps directly.
///
/// [`BTreeMap`]: alloc::collections::BTreeMap
#[derive(Clone, Debug, Eq)]
pub struct IndexedMap<K: Hash + Ord, V> {
	map: HashMap<K, V>,
	keys: Vec<K>,
	keys_sorted: bool,
}

impl<K: Clone + Hash + Ord, V> IndexedMap<K, V> {
	/// Constructs a new, empty map
	pub fn new() -> Self {
		Self { map: new_hash_map(), keys: Vec::new(), keys_sorted: true }
	}

	/// Constructs a new, empty map with the given capacity pre-allocated
	pub fn with_capacity(capacity: usize) -> Self {
		Self {
			map: hash_map_with_capacity(capacity),
			keys: Vec::with_capacity(capacity),
			keys_sorted: true,
		}
	}

	#[inline(always)]
	/// Fetches the element with the given `key`, if one exists.
	pub fn get(&self, key: &K) -> Option<&V> {
		self.map.get(key)
	}

	/// Fetches a mutable reference to the element with the given `key`, if one exists.
	pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
		self.map.get_mut(key)
	}

	/// Fetches the key-value pair corresponding to the supplied key, if one exists.
	pub fn get_key_value(&self, key: &K) -> Option<(&K, &V)> {
		self.map.get_key_value(key)
	}

	#[inline]
	/// Returns true if an element with the given `key` exists in the map.
	pub fn contains_key(&self, key: &K) -> bool {
		self.map.contains_key(key)
	}

	/// Removes the element with the given `key`, returning it, if one exists.
	pub fn remove(&mut self, key: &K) -> Option<V> {
		let ret = self.map.remove(key);
		if let Some(_) = ret {
			let idx =
				self.keys.iter().position(|k| k == key).expect("map and keys must be consistent");
			self.keys.remove(idx);
		}
		ret
	}

	/// Removes elements with the given `keys` in bulk, returning the set of removed elements.
	pub fn remove_fetch_bulk(&mut self, keys: &HashSet<K>) -> Vec<(K, V)> {
		let mut res = Vec::with_capacity(keys.len());
		for key in keys.iter() {
			if let Some((k, v)) = self.map.remove_entry(key) {
				res.push((k, v));
			}
		}
		self.keys.retain(|k| !keys.contains(k));
		res
	}

	/// Removes elements with the given `keys` in bulk.
	pub fn remove_bulk(&mut self, keys: &HashSet<K>) {
		for key in keys.iter() {
			self.map.remove(key);
		}
		self.keys.retain(|k| !keys.contains(k));
	}

	/// Inserts the given `key`/`value` pair into the map, returning the element that was
	/// previously stored at the given `key`, if one exists.
	pub fn insert(&mut self, key: K, value: V) -> Option<V> {
		let ret = self.map.insert(key.clone(), value);
		if ret.is_none() {
			self.keys.push(key);
			self.keys_sorted = false;
		}
		ret
	}

	/// Returns an [`Entry`] for the given `key` in the map, allowing access to the value.
	pub fn entry(&mut self, key: K) -> Entry<'_, K, V> {
		match self.map.entry(key.clone()) {
			hash_map::Entry::Vacant(entry) => Entry::Vacant(VacantEntry {
				underlying_entry: entry,
				key,
				keys: &mut self.keys,
				keys_sorted: &mut self.keys_sorted,
			}),
			hash_map::Entry::Occupied(entry) => {
				Entry::Occupied(OccupiedEntry { underlying_entry: entry, keys: &mut self.keys })
			},
		}
	}

	/// Returns an iterator which iterates over the keys in the map, in a random order.
	pub fn unordered_keys(&self) -> impl Iterator<Item = &K> {
		self.map.keys()
	}

	/// Returns an iterator which iterates over the `key`/`value` pairs in a random order.
	pub fn unordered_iter(&self) -> impl Iterator<Item = (&K, &V)> {
		self.map.iter()
	}

	/// Returns an iterator which iterates over the `key`s and mutable references to `value`s in a
	/// random order.
	pub fn unordered_iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
		self.map.iter_mut()
	}

	/// Returns an iterator which iterates over the `key`/`value` pairs in a given range.
	pub fn range<R: RangeBounds<K>>(&mut self, range: R) -> Range<'_, K, V> {
		if !self.keys_sorted {
			self.keys.sort_unstable();
			self.keys_sorted = true;
		}
		let start = match range.start_bound() {
			Bound::Unbounded => 0,
			Bound::Included(key) => self.keys.binary_search(key).unwrap_or_else(|index| index),
			Bound::Excluded(key) => {
				self.keys.binary_search(key).map(|index| index + 1).unwrap_or_else(|index| index)
			},
		};
		let end = match range.end_bound() {
			Bound::Unbounded => self.keys.len(),
			Bound::Included(key) => {
				self.keys.binary_search(key).map(|index| index + 1).unwrap_or_else(|index| index)
			},
			Bound::Excluded(key) => self.keys.binary_search(key).unwrap_or_else(|index| index),
		};

		Range { inner_range: self.keys[start..end].iter(), map: &self.map }
	}

	/// Returns the number of `key`/`value` pairs in the map
	pub fn len(&self) -> usize {
		self.map.len()
	}

	/// Returns true if there are no elements in the map
	pub fn is_empty(&self) -> bool {
		self.map.is_empty()
	}

	/// Removes all entries from the map while keeping allocated memory for both the hash table and
	/// the sorted key index.
	pub fn clear(&mut self) {
		self.map.clear();
		self.keys.clear();
		self.keys_sorted = true;
	}

	#[cfg(test)]
	pub(crate) fn capacity(&self) -> usize {
		self.map.capacity()
	}

	#[cfg(test)]
	pub(crate) fn keys_capacity(&self) -> usize {
		self.keys.capacity()
	}
}

impl<K: Hash + Ord + PartialEq, V: PartialEq> PartialEq for IndexedMap<K, V> {
	fn eq(&self, other: &Self) -> bool {
		self.map == other.map
	}
}

/// An iterator over a range of values in an [`IndexedMap`]
///
/// This is not exported to bindings users as bindings provide alternate accessors rather than exposing maps directly.
pub struct Range<'a, K: Hash + Ord, V> {
	inner_range: Iter<'a, K>,
	map: &'a HashMap<K, V>,
}
impl<'a, K: Hash + Ord, V: 'a> Iterator for Range<'a, K, V> {
	type Item = (&'a K, &'a V);
	fn next(&mut self) -> Option<(&'a K, &'a V)> {
		self.inner_range
			.next()
			.map(|k| (k, self.map.get(k).expect("map and keys must be consistent")))
	}
}

/// An [`Entry`] for a key which currently has no value
///
/// This is not exported to bindings users as bindings provide alternate accessors rather than exposing maps directly.
pub struct VacantEntry<'a, K: Hash + Ord, V> {
	underlying_entry: VacantHashMapEntry<'a, K, V>,
	key: K,
	keys: &'a mut Vec<K>,
	keys_sorted: &'a mut bool,
}

/// An [`Entry`] for an existing key-value pair
///
/// This is not exported to bindings users as bindings provide alternate accessors rather than exposing maps directly.
pub struct OccupiedEntry<'a, K: Hash + Ord, V> {
	underlying_entry: OccupiedHashMapEntry<'a, K, V>,
	keys: &'a mut Vec<K>,
}

/// A mutable reference to a position in the map. This can be used to reference, add, or update the
/// value at a fixed key.
///
/// This is not exported to bindings users as bindings provide alternate accessors rather than exposing maps directly.
pub enum Entry<'a, K: Hash + Ord, V> {
	/// A mutable reference to a position within the map where there is no value.
	Vacant(VacantEntry<'a, K, V>),
	/// A mutable reference to a position within the map where there is currently a value.
	Occupied(OccupiedEntry<'a, K, V>),
}

impl<'a, K: Hash + Ord, V> VacantEntry<'a, K, V> {
	/// Insert a value into the position described by this entry.
	pub fn insert(self, value: V) -> &'a mut V {
		*self.keys_sorted = false;
		self.keys.push(self.key);
		self.underlying_entry.insert(value)
	}
}

impl<'a, K: Hash + Ord, V> OccupiedEntry<'a, K, V> {
	/// Remove the value at the position described by this entry.
	pub fn remove_entry(self) -> (K, V) {
		let res = self.underlying_entry.remove_entry();
		let idx =
			self.keys.iter().position(|k| k == &res.0).expect("map and keys must be consistent");
		self.keys.remove(idx);
		res
	}

	/// Get a reference to the key at the position described by this entry.
	pub fn key(&self) -> &K {
		self.underlying_entry.key()
	}

	/// Get a reference to the value at the position described by this entry.
	pub fn get(&self) -> &V {
		self.underlying_entry.get()
	}

	/// Get a mutable reference to the value at the position described by this entry.
	pub fn get_mut(&mut self) -> &mut V {
		self.underlying_entry.get_mut()
	}

	/// Consume this entry, returning a mutable reference to the value at the position described by
	/// this entry.
	pub fn into_mut(self) -> &'a mut V {
		self.underlying_entry.into_mut()
	}
}

#[cfg(test)]
mod tests {
	use super::IndexedMap;

	#[test]
	fn clear_preserves_capacity_and_sorts_after_refill() {
		let mut map = IndexedMap::<u64, u32>::with_capacity(64);
		let initial_cap = map.capacity();
		let initial_keys_cap = map.keys_capacity();
		assert_eq!(initial_keys_cap, 64);

		map.insert(30, 3);
		map.insert(10, 1);
		map.insert(20, 2);
		assert_eq!(map.len(), 3);
		assert!(!map.is_empty());
		let ordered: Vec<(u64, u32)> = map.range(..).map(|(k, v)| (*k, *v)).collect();
		assert_eq!(ordered, vec![(10, 1), (20, 2), (30, 3)]);

		map.clear();
		assert_eq!(map.len(), 0);
		assert!(map.is_empty());
		assert_eq!(map.capacity(), initial_cap);
		assert_eq!(map.keys_capacity(), initial_keys_cap);

		map.insert(50, 5);
		map.insert(5, 0);
		map.insert(25, 4);
		let refilled: Vec<(u64, u32)> = map.range(..).map(|(k, v)| (*k, *v)).collect();
		assert_eq!(refilled, vec![(5, 0), (25, 4), (50, 5)]);
		assert_eq!(map.capacity(), initial_cap);
		assert_eq!(map.keys_capacity(), initial_keys_cap);
	}

	#[test]
	fn tombstone_proof_churn_channels() {
		const RESERVED: usize = 28_673;
		const MAX_CAPACITY: usize = 57_344;
		const SAFE_LIVE: u64 = 28_671;
		const REPLACEMENTS: u64 = 1_000_000;

		let mut map = IndexedMap::<u64, u64>::with_capacity(RESERVED);
		assert_eq!(map.capacity(), MAX_CAPACITY);
		assert_eq!(map.keys_capacity(), RESERVED);

		for k in 0..SAFE_LIVE {
			assert!(map.insert(k, k).is_none());
		}

		let mut prev_cap = map.capacity();
		let mut rebounds = 0usize;
		for step in 0..REPLACEMENTS {
			assert!(map.remove(&step).is_some());
			assert!(map.insert(SAFE_LIVE + step, SAFE_LIVE + step).is_none());
			let cap = map.capacity();
			assert!(
				cap <= MAX_CAPACITY,
				"channel map doubled at step {}: capacity {} > {}",
				step,
				cap,
				MAX_CAPACITY
			);
			assert_eq!(map.keys_capacity(), RESERVED);
			if cap > prev_cap + 1 {
				rebounds += 1;
			}
			prev_cap = cap;
		}
		assert!(rebounds > 0, "expected at least one in-place rehash capacity rebound");

		// Exact boundary control: 28,673 live items exceed half of 57,344 so hashbrown doubles.
		const CONTROL_LIVE: u64 = 28_673;
		let mut ctrl = IndexedMap::<u64, u64>::with_capacity(RESERVED);
		for k in 0..CONTROL_LIVE {
			assert!(ctrl.insert(k, k).is_none());
		}
		let mut max_cap = ctrl.capacity();
		for step in 0..REPLACEMENTS {
			assert!(ctrl.remove(&step).is_some());
			assert!(ctrl.insert(CONTROL_LIVE + step, CONTROL_LIVE + step).is_none());
			max_cap = max_cap.max(ctrl.capacity());
			if max_cap > MAX_CAPACITY {
				break;
			}
		}
		assert!(
			max_cap > MAX_CAPACITY,
			"expected boundary control at {} live to double past {}, got {}",
			CONTROL_LIVE,
			MAX_CAPACITY,
			max_cap
		);
	}

	#[test]
	fn tombstone_proof_churn_nodes() {
		const RESERVED: usize = 8_000;
		const MAX_CAPACITY: usize = 14_336;
		const SAFE_LIVE: u32 = 7_167;
		const REPLACEMENTS: u32 = 200_000;

		let make_key = |id: u32| -> [u8; 33] {
			let mut key = [0u8; 33];
			key[0] = 2;
			key[1..5].copy_from_slice(&id.to_be_bytes());
			key
		};

		let mut map = IndexedMap::<[u8; 33], u32>::with_capacity(RESERVED);
		assert_eq!(map.capacity(), MAX_CAPACITY);
		assert_eq!(map.keys_capacity(), RESERVED);

		for k in 0..SAFE_LIVE {
			assert!(map.insert(make_key(k), k).is_none());
		}

		let mut prev_cap = map.capacity();
		let mut rebounds = 0usize;
		for step in 0..REPLACEMENTS {
			assert!(map.remove(&make_key(step)).is_some());
			assert!(map.insert(make_key(SAFE_LIVE + step), SAFE_LIVE + step).is_none());
			let cap = map.capacity();
			assert!(
				cap <= MAX_CAPACITY,
				"node map doubled at step {}: capacity {} > {}",
				step,
				cap,
				MAX_CAPACITY
			);
			assert_eq!(map.keys_capacity(), RESERVED);
			if cap > prev_cap + 1 {
				rebounds += 1;
			}
			prev_cap = cap;
		}
		assert!(rebounds > 0, "expected at least one in-place rehash capacity rebound");

		// Exact boundary control: 7,169 live items exceed half of 14,336 so hashbrown doubles.
		const CONTROL_LIVE: u32 = 7_169;
		let mut ctrl = IndexedMap::<[u8; 33], u32>::with_capacity(RESERVED);
		for k in 0..CONTROL_LIVE {
			assert!(ctrl.insert(make_key(k), k).is_none());
		}
		let mut max_cap = ctrl.capacity();
		for step in 0..REPLACEMENTS {
			assert!(ctrl.remove(&make_key(step)).is_some());
			assert!(ctrl.insert(make_key(CONTROL_LIVE + step), CONTROL_LIVE + step).is_none());
			max_cap = max_cap.max(ctrl.capacity());
			if max_cap > MAX_CAPACITY {
				break;
			}
		}
		assert!(
			max_cap > MAX_CAPACITY,
			"expected boundary control at {} live to double past {}, got {}",
			CONTROL_LIVE,
			MAX_CAPACITY,
			max_cap
		);
	}
}
