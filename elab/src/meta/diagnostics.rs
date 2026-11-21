//! Reduction events recorded by native Meta operations, independently of metavariable backtracking.
use super::Meta;
use crate::name::Name;
use rustc_hash::FxHashMap;

#[derive(Default)]
pub struct Reduction {
    pub(crate) unfolded: FxHashMap<Name, u64>,
    pub(crate) axioms: FxHashMap<Name, u64>,
}

impl Reduction {
    pub(crate) fn is_empty(&self) -> bool {
        self.unfolded.is_empty() && self.axioms.is_empty()
    }
}

impl Meta {
    #[inline]
    pub(super) fn record_unfold(&mut self, name: Name) {
        if self.opts.diagnostics {
            *self.reduction_diagnostics.unfolded.entry(name).or_default() += 1;
        }
    }

    #[inline]
    pub(super) fn record_unfold_axiom(&mut self, name: Name) {
        if self.opts.diagnostics {
            *self.reduction_diagnostics.axioms.entry(name).or_default() += 1;
        }
    }
}
