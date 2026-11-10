//! Snapshot of an interner and its hint buckets.
use super::{HintBucket, Interner};
use crate::snapshot::{Rd, Snap, W};
use rustc_hash::FxHashMap;
use std::hash::Hash;
use std::sync::Arc;
use crate::storage::{Map, StableHash};

impl<K: Snap + Eq + Hash + StableHash + Clone, V: Snap> Snap for Interner<K, V> {
    fn put(&self, w: &mut W) {
        self.base.as_ref().put(w);
        self.tail.put(w);
        self.private.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let base: Arc<Map<K, V>> = Arc::new(Snap::get(r));
        let tail: FxHashMap<K, V> = Snap::get(r);
        Interner { base, tail, private: bool::get(r) }
    }
}

/// A bucket chain, as the list of its ids.
impl Snap for HintBucket {
    fn put(&self, w: &mut W) {
        let mut ids = vec![self.id];
        let mut b = &self.rest;
        while let Some(x) = b {
            ids.push(x.id);
            b = &x.rest;
        }
        ids.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let ids: Vec<u32> = Vec::get(r);
        let mut rest: Option<Arc<HintBucket>> = None;
        for &id in ids[1..].iter().rev() {
            rest = Some(Arc::new(HintBucket { id, rest }));
        }
        HintBucket { id: ids[0], rest }
    }
}
