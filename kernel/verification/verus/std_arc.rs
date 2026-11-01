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
}
