//! Hash maps and sets lent to traversals that need an exact memo, so that each traversal does not grow its table
//! from empty. A table that grew large is dropped rather than kept, as clearing costs its capacity.
use super::Meta;
use crate::expr::Expr;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Default)]
pub struct MemoPool {
    maps: Vec<FxHashMap<Expr, Expr>>,
    sets: Vec<FxHashSet<Expr>>,
}

/// The largest capacity a returned table may have to be kept.
const KEEP: usize = 1 << 12;

impl Meta {
    pub(crate) fn take_map(&mut self) -> FxHashMap<Expr, Expr> {
        self.memo_pool.maps.pop().unwrap_or_default()
    }
    pub(crate) fn give_map(&mut self, mut m: FxHashMap<Expr, Expr>) {
        if m.capacity() <= KEEP {
            m.clear();
            self.memo_pool.maps.push(m);
        }
    }
    pub(crate) fn take_set(&mut self) -> FxHashSet<Expr> {
        self.memo_pool.sets.pop().unwrap_or_default()
    }
    pub(crate) fn give_set(&mut self, mut s: FxHashSet<Expr>) {
        if s.capacity() <= KEEP {
            s.clear();
            self.memo_pool.sets.push(s);
        }
    }
}
