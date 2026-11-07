//! Snapshot of a cache.
use super::Cache;
use crate::snapshot::{Rd, Snap, W};

impl Snap for Cache {
    fn put(&self, w: &mut W) {
        self.data.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        Cache { data: Snap::get(r) }
    }
}
