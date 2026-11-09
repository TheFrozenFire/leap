//! Shared storage contract for trusted flat bases and private mutable overlays.
//!
//! A base denotes a fixed sequence. `get` returns its exact indexed value,
//! with a stable reference for the base's lifetime. Decoding a page does not
//! change that sequence. An arena appends above its base; forks share the base
//! and have independent suffixes. Rewinding cannot remove trusted base values.
//! Maps compare complete keys after probing and overlays shadow base entries,
//! including deletions. Hashes affect lookup speed, never key equality.
//!
//! Bulk I/O, page initialization and lookup are the opaque storage boundary
//! for Aeneas. The checking algorithms above this interface use ordinary loops
//! and the same terms as an eagerly decoded store.
use crate::flat::Image;
use rustc_hash::FxHashMap;
use std::{
    borrow::Borrow,
    hash::Hash,
    ops::Index,
    sync::{Arc, OnceLock},
};

const PAGE: usize = 256;

pub enum Base<T> {
    Owned(Vec<T>),
    Flat {
        image: Arc<Image>,
        len: usize,
        pages: Box<[OnceLock<Box<[T]>>]>,
        decode: fn(&Image, usize) -> T,
    },
    Joined {
        prefix: Arc<Base<T>>,
        suffix: Vec<T>,
    },
}
impl<T> Default for Base<T> {
    fn default() -> Self {
        Self::Owned(Vec::new())
    }
}
impl<T> Base<T> {
    pub fn new() -> Self {
        Self::Owned(Vec::new())
    }
    pub fn flat(image: Arc<Image>, len: usize, decode: fn(&Image, usize) -> T) -> Self {
        Self::Flat {
            image,
            len,
            decode,
            pages: (0..len.div_ceil(PAGE)).map(|_| OnceLock::new()).collect(),
        }
    }
    pub fn len(&self) -> usize {
        match self {
            Self::Owned(v) => v.len(),
            Self::Flat { len, .. } => *len,
            Self::Joined { prefix, suffix } => prefix.len() + suffix.len(),
        }
    }
    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len() {
            return None;
        }
        Some(match self {
            Self::Owned(v) => &v[i],
            Self::Joined { prefix, suffix } => {
                if i < prefix.len() {
                    &prefix[i]
                } else {
                    &suffix[i - prefix.len()]
                }
            }
            Self::Flat {
                image,
                len,
                pages,
                decode,
            } => {
                let page = i / PAGE;
                let values = pages[page].get_or_init(|| {
                    let start = page * PAGE;
                    let end = (start + PAGE).min(*len);
                    let mut values = Vec::with_capacity(end - start);
                    for j in start..end {
                        values.push(decode(image, j));
                    }
                    values.into_boxed_slice()
                });
                &values[i % PAGE]
            }
        })
    }
    pub fn capacity(&self) -> usize {
        match self {
            Self::Owned(v) => v.capacity(),
            Self::Flat { len, .. } => *len,
            Self::Joined { prefix, suffix } => prefix.len() + suffix.capacity(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn reserve(&mut self, n: usize) {
        if let Self::Owned(v) = self {
            v.reserve(n);
        }
    }
    pub fn append(&mut self, tail: &mut Vec<T>) {
        if tail.is_empty() {
            return;
        }
        if let Self::Owned(v) = self {
            if v.is_empty() {
                std::mem::swap(v, tail);
            } else {
                v.append(tail);
            }
        } else if let Self::Joined { suffix, .. } = self {
            suffix.append(tail);
        } else {
            *self = Self::Joined {
                prefix: Arc::new(std::mem::take(self)),
                suffix: std::mem::take(tail),
            };
        }
    }
    pub fn can_rewind(&self, n: usize) -> bool {
        match self {
            Self::Owned(_) => true,
            Self::Flat { len, .. } => n >= *len,
            Self::Joined { prefix, .. } => n >= prefix.len(),
        }
    }
    pub fn truncate(&mut self, n: usize) {
        match self {
            Self::Owned(v) => v.truncate(n),
            Self::Joined { prefix, suffix } => {
                suffix.truncate(n.checked_sub(prefix.len()).expect("rewind below base"))
            }
            Self::Flat { len, .. } => assert!(n >= *len, "rewind below base"),
        }
    }
    pub fn split_off(&mut self, n: usize) -> Vec<T> {
        match self {
            Self::Owned(v) => v.split_off(n),
            Self::Joined { prefix, suffix } => {
                suffix.split_off(n.checked_sub(prefix.len()).expect("rewind below base"))
            }
            Self::Flat { len, .. } => {
                assert_eq!(n, *len);
                Vec::new()
            }
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..self.len()).map(|i| &self[i])
    }
    #[cfg(test)]
    pub fn as_ptr(&self) -> *const T {
        match self {
            Self::Owned(v) => v.as_ptr(),
            _ => panic!("owned base required"),
        }
    }
    #[cfg(test)]
    pub fn as_slice(&self) -> &[T] {
        match self {
            Self::Owned(v) => v,
            _ => panic!("owned base required"),
        }
    }
}
impl<T> Index<usize> for Base<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("base index out of bounds")
    }
}

/// Stable, kernel-owned `leap-splitmix32-v1` hashing. Equal borrowed and owned
/// keys have equal hashes. The on-disk algorithm is independent of crate Hash.
pub trait StableHash {
    fn stable_hash(&self) -> u32;
    fn dense_id(&self) -> Option<usize> {
        None
    }
}
pub fn mix(mut h: u64, word: u64) -> u64 {
    h ^= word;
    h = h.wrapping_mul(0x9e3779b97f4a7c15);
    h ^= h >> 31;
    h = h.wrapping_mul(0xbf58476d1ce4e5b9);
    h ^= h >> 29;
    h.wrapping_mul(0x94d049bb133111eb)
}
pub fn words_hash(words: &[u32]) -> u32 {
    let mut h = 0u64;
    for &word in words {
        h = mix(h, word as u64);
    }
    (h >> 32) as u32
}
impl StableHash for u64 {
    fn stable_hash(&self) -> u32 {
        (mix(0, *self) >> 32) as u32
    }
}
impl StableHash for u32 {
    fn stable_hash(&self) -> u32 {
        (*self as u64).stable_hash()
    }
    fn dense_id(&self) -> Option<usize> {
        Some(*self as usize)
    }
}
impl StableHash for str {
    fn stable_hash(&self) -> u32 {
        let mut h = 0;
        for &b in self.as_bytes() {
            h = mix(h, b as u64);
        }
        (h >> 32) as u32
    }
}
impl StableHash for Arc<str> {
    fn stable_hash(&self) -> u32 {
        (**self).stable_hash()
    }
}
pub fn slot(hash: u32, len: usize) -> usize {
    ((hash as u64).wrapping_mul(0x9e3779b97f4a7c15) >> 32) as usize & (len - 1)
}
pub fn table(hashes: &[u32]) -> Vec<u64> {
    let cap = hashes
        .len()
        .checked_mul(2)
        .and_then(usize::checked_next_power_of_two)
        .expect("table too large")
        .max(16);
    let mut slots = vec![0; cap];
    for (i, &hash) in hashes.iter().enumerate() {
        let id = u32::try_from(i)
            .expect("table exhausted")
            .checked_add(1)
            .expect("table exhausted");
        let mut s = slot(hash, cap);
        while slots[s] != 0 {
            s = (s + 1) & (cap - 1);
        }
        slots[s] = (hash as u64) << 32 | id as u64;
    }
    slots
}

enum Lookup {
    Hash(Arc<Vec<u64>>),
    Dense(Arc<Vec<u32>>),
}
pub struct FlatMap<K, V> {
    entries: Base<(K, V)>,
    lookup: Lookup,
}
pub struct Map<K, V> {
    flat: Option<Arc<FlatMap<K, V>>>,
    local: FxHashMap<K, Option<V>>,
    len: usize,
}
impl<K, V> Default for Map<K, V> {
    fn default() -> Self {
        Self {
            flat: None,
            local: FxHashMap::default(),
            len: 0,
        }
    }
}
impl<K: Clone, V: Clone> Clone for Map<K, V> {
    fn clone(&self) -> Self {
        Self {
            flat: self.flat.clone(),
            local: self.local.clone(),
            len: self.len,
        }
    }
}
impl<K: Hash + Eq + StableHash, V> Map<K, V> {
    pub fn from_flat(entries: Base<(K, V)>, slots: Arc<Vec<u64>>) -> Self {
        let len = entries.len();
        Self {
            flat: Some(Arc::new(FlatMap {
                entries,
                lookup: Lookup::Hash(slots),
            })),
            local: FxHashMap::default(),
            len,
        }
    }
    pub fn from_dense(entries: Base<(K, V)>, index: Arc<Vec<u32>>) -> Self {
        let len = entries.len();
        Self {
            flat: Some(Arc::new(FlatMap {
                entries,
                lookup: Lookup::Dense(index),
            })),
            local: FxHashMap::default(),
            len,
        }
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn capacity(&self) -> usize {
        self.local.capacity()
            + self.flat.as_ref().map_or(0, |f| match &f.lookup {
                Lookup::Hash(s) => s.len(),
                Lookup::Dense(s) => s.len(),
            })
    }
    pub fn get<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        if let Some(value) = self.local.get(key) {
            return value.as_ref();
        }
        self.get_base(key)
    }
    fn get_base<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        let flat = self.flat.as_ref()?;
        let slots = match &flat.lookup {
            Lookup::Hash(slots) => slots,
            Lookup::Dense(index) => {
                let id = *index.get(key.dense_id()?)?;
                if id == 0 {
                    return None;
                }
                let (k, v) = &flat.entries[id as usize - 1];
                return if k.borrow() == key { Some(v) } else { None };
            }
        };
        let hash = key.stable_hash();
        let mut s = slot(hash, slots.len());
        // A malformed trusted file cannot make probing loop forever.
        let mut remaining = slots.len();
        while remaining > 0 {
            let entry = slots[s];
            if entry == 0 {
                return None;
            }
            if (entry >> 32) as u32 == hash {
                let id = (entry as u32).checked_sub(1).expect("invalid flat slot");
                let (k, v) = &flat.entries[id as usize];
                if k.borrow() == key {
                    return Some(v);
                }
            }
            s = (s + 1) & (slots.len() - 1);
            remaining -= 1;
        }
        None
    }
    pub fn contains_key<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.get(key).is_some()
    }
    pub fn insert(&mut self, key: K, value: V) {
        if !self.contains_key(&key) {
            self.len += 1;
        }
        self.local.insert(key, Some(value));
    }
    pub fn remove(&mut self, key: &K) -> bool
    where
        K: Clone,
    {
        if !self.contains_key(key) {
            return false;
        }
        if self.get_base(key).is_some() {
            self.local.insert(key.clone(), None);
        } else {
            self.local.remove(key);
        }
        self.len -= 1;
        true
    }
    /// Enumerating the whole map is a producer operation, not a loading step.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let mut entries = Vec::with_capacity(self.len);
        if let Some(flat) = &self.flat {
            for (k, v) in flat.entries.iter() {
                if !self.local.contains_key(k) {
                    entries.push((k, v));
                }
            }
        }
        for (k, v) in &self.local {
            if let Some(v) = v {
                entries.push((k, v));
            }
        }
        entries.into_iter()
    }
}
impl<K: Hash + Eq + StableHash, Q: Hash + Eq + StableHash + ?Sized, V> Index<&Q> for Map<K, V>
where
    K: Borrow<Q>,
{
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("missing map key")
    }
}
impl<K: Hash + Eq + StableHash, V> FromIterator<(K, V)> for Map<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut map = Self::default();
        for (key, value) in entries {
            map.insert(key, value);
        }
        map
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[derive(Clone, Hash, PartialEq, Eq)]
    struct Key(u32);
    impl StableHash for Key {
        fn stable_hash(&self) -> u32 {
            7
        }
    }
    #[test]
    fn probing_compares_full_keys_and_overlays_shadow_shared_entries() {
        let base = Base::Owned(vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_flat(base, Arc::new(table(&[7, 7, 7])));
        let fork = map.clone();
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(4)), None);
        map.insert(Key(2), 99);
        map.remove(&Key(1));
        map.insert(Key(4), 40);
        assert_eq!(map.get(&Key(2)), Some(&99));
        assert_eq!(map.get(&Key(1)), None);
        assert_eq!(fork.get(&Key(2)), Some(&20));
        assert_eq!(fork.get(&Key(1)), Some(&10));
        assert_eq!(map.len(), 3);
        assert_eq!(map.iter().count(), 3);
        assert!(map.remove(&Key(4)));
        assert!(!map.local.contains_key(&Key(4)));
        assert!(map.local.contains_key(&Key(1)));
    }
}
