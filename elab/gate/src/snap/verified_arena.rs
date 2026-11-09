//! Snapshot of an arena: its frozen prefix, private suffix and fork flag.
use super::Arena;
use crate::snapshot::{Rd, Snap, W};
use std::sync::Arc;

impl<T: Snap> Snap for Arena<T> {
    fn put(&self, w: &mut W) {
        self.base.as_ref().put(w);
        self.tail.put(w);
        self.private.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let base = Arc::new(Snap::get(r));
        let tail = Vec::get(r);
        Arena { base, tail, private: bool::get(r) }
    }
}
