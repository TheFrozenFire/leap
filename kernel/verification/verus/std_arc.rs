// Trusted standard-library specification, not an assumption about checker code.
// https://doc.rust-lang.org/std/sync/struct.Arc.html#method.get_mut
// Success borrows the original pointee; writes through that borrow update it.
// Failure leaves the pointee unchanged. Uniqueness/liveness is not assumed:
// either outcome is permitted. Rust's ownership and Arc guarantees are trusted.
verus! {
    pub assume_specification<T: ?Sized, A: std::alloc::Allocator>
        [std::sync::Arc::<T,A>::get_mut](a: &mut std::sync::Arc<T,A>)
        -> (result: Option<&mut T>)
        ensures match result {
            Some(value) => &*value == &**old(a) && &**final(a) == &*final(value),
            None => &**final(a) == &**old(a),
        };

    // The kernel's one exclusive borrow of a shared allocation (`src/verified_exclusive.rs`): it panics unless the
    // borrow succeeds, so when it returns the result is the pointee, written back when the borrow ends. That it does
    // return rests on the owner's lease count, which Verus does not see: each caller states the zero count it tested.
    #[verifier::external_body]
    pub fn arc_exclusive_mut<T>(a: &mut std::sync::Arc<T>) -> (result: &mut T)
        ensures &*result == &**old(a), &**final(a) == &*final(result),
    {
        std::sync::Arc::get_mut(a).expect("an allocation no family holds has no other holder")
    }
}
