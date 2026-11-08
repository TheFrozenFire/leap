//! Constant types and values with their universe parameters instantiated, kept across declarations. Within a
//! declaration they are cached by the constant's type or value and the level list; the same instantiations come
//! back in later declarations, as with the universe parameters every declaration names alike. Instantiations at
//! level lists without metavariables are persisted when their declaration ends, and a later declaration whose
//! level list is lasting reads them: the result is the persisted term that substituting again would intern to.
//! The key assumes a fixed environment, as in the benchmark.
use super::Meta;
use crate::expr::Expr;
use crate::level::Levels;
use rustc_hash::FxHashMap;

#[derive(Default)]
pub struct Lasting {
    /// Instantiations by constant type or value and level list, all persisted.
    map: FxHashMap<(Expr, Levels), Expr>,
    /// This declaration's instantiations at level lists without metavariables, to persist when it ends.
    pending: Vec<(Expr, Levels, Expr)>,
    pub hits: std::cell::Cell<u64>,
    pub stores: u64,
}

impl Meta {
    /// The instantiation of `t` (a constant's type or value) at `us` from an earlier declaration.
    pub(crate) fn lasting_get(&self, t: Expr, us: Levels) -> Option<Expr> {
        if !self.st.lv.list_is_lasting(us) {
            return None;
        }
        let r = *self.lasting.map.get(&(t, us))?;
        self.lasting.hits.set(self.lasting.hits.get() + 1);
        Some(r)
    }

    /// Note the instantiation `r` of `t` at `us`, for later declarations, when `t` outlives the declaration (it is
    /// not the type or value of a constant the declaration itself made).
    pub(crate) fn lasting_note(&mut self, t: Expr, us: Levels, r: Expr) {
        if self.st.lv.list_flags(us) & crate::level::HAS_MVAR == 0 && self.st.ex.is_lasting(t) {
            self.lasting.pending.push((t, us, r));
        }
    }

    /// Persist this declaration's instantiations; before the store forgets its terms.
    pub(super) fn lasting_persist(&mut self) {
        for (t, us, r) in std::mem::take(&mut self.lasting.pending) {
            let (Some(us), Some(r)) = (self.st.lv.persist_list(us), self.st.persist(r)) else { return };
            self.lasting.map.insert((t, us), r);
            self.lasting.stores += 1;
        }
    }
}
