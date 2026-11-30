//! The exclusive borrow of a shared allocation whose owner's lease count shows no other family holds it. Verus checks
//! its callers against the specification in `verification/verus/std_arc.rs`.

/// The contents of `a`, which its owner's count shows no other family holds: a panic otherwise. What Verus proves of a
/// caller holds under the alias invariant the lease discipline keeps, which Verus does not see: it does not prove the
/// borrow exclusive.
pub(crate) fn arc_exclusive_mut<T>(a: &mut std::sync::Arc<T>) -> &mut T {
    std::sync::Arc::get_mut(a).expect("an allocation no family holds has no other holder")
}
