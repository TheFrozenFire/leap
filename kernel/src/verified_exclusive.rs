//! The exclusive borrow of a shared allocation whose owner's lease count shows no other family holds it.
use std::sync::Arc;
#[cfg(verus)]
use vstd::prelude::*;

/// The contents of `a`, which its owner's count shows no other family holds: a panic otherwise.
#[cfg(not(verus))]
pub(crate) fn arc_exclusive_mut<T>(a: &mut Arc<T>) -> &mut T {
    Arc::get_mut(a).expect("an allocation no family holds has no other holder")
}

#[cfg(verus)]
verus! {
    /// The contents of `a`, which its owner's count shows no other family holds. The borrow writes back to `a`.
    #[verifier::external_body]
    pub fn arc_exclusive_mut<T>(a: &mut Arc<T>) -> (result: &mut T)
        ensures &*result == &**old(a), &**final(a) == &*final(result),
    {
        Arc::get_mut(a).expect("an allocation no family holds has no other holder")
    }
}
