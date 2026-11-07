//! Snapshot of the term store and the universes.
use super::{Terms, Universes};
use crate::scope_backend::Storage;
use crate::snapshot::{Rd, Snap, W};

impl Snap for Storage {
    fn put(&self, w: &mut W) {
        self.nodes.put(w);
        self.meta.put(w);
        self.hints.put(w);
        self.free_names.put(w);
        self.subst_cache.put(w);
        self.abstract_cache.put(w);
        self.block_cache.put(w);
        self.values.put(w);
        self.base_len.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        Storage {
            nodes: Snap::get(r),
            meta: Snap::get(r),
            hints: Snap::get(r),
            free_names: Snap::get(r),
            subst_cache: Snap::get(r),
            abstract_cache: Snap::get(r),
            block_cache: Snap::get(r),
            values: Snap::get(r),
            base_len: Snap::get(r),
        }
    }
}

impl Snap for Universes {
    fn put(&self, w: &mut W) {
        self.levels.put(w);
        self.map.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let levels = Snap::get(r);
        Universes { levels, map: Snap::get(r) }
    }
}

impl Snap for Terms {
    fn put(&self, w: &mut W) {
        self.scope.put(w);
        self.u.put(w);
        self.instantiated.put(w);
        self.instance_params.put(w);
        self.instance_levels.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        Terms {
            scope: Snap::get(r),
            u: Snap::get(r),
            instantiated: Snap::get(r),
            instance_params: Snap::get(r),
            instance_levels: Snap::get(r),
        }
    }
}
