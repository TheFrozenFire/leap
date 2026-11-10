//! Snapshot of the reader: the trusted environment and the export's index tables. Value stores,
//! which cache evaluation only, start empty in a loaded reader.
use super::{IndexMap, Input};
use crate::snapshot::{Rd, Snap, W};

impl Snap for IndexMap {
    fn put(&self, w: &mut W) {
        self.dense.put(w);
        self.sparse.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let dense = Snap::get(r);
        IndexMap { dense, sparse: Snap::get(r), ..IndexMap::default() }
    }
}

impl Input {
    pub fn put_snapshot(&self, w: &mut W) {
        assert!(self.jobs.is_empty() && self.pending.is_empty(), "snapshot of a reader with pending work");
        self.t.put(w);
        self.env.put(w);
        self.names.put(w);
        self.levels.put(w);
        self.exprs.put(w);
        self.count.put(w);
        self.dependencies.put(w);
    }
    pub fn get_snapshot(r: &mut Rd, threads: std::num::NonZeroUsize) -> Input {
        let mut input = Input::new(threads);
        input.t = Snap::get(r);
        input.env = Snap::get(r);
        input.names = Snap::get(r);
        input.levels = Snap::get(r);
        input.exprs = Snap::get(r);
        input.count = Snap::get(r);
        input.dependencies = Snap::get(r);
        input
    }
}
