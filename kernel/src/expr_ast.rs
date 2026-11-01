//! Expression constructors shared with the storage metadata proof.
use num_bigint::BigUint;
use std::sync::Arc;
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    #[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Node {
    Bound(u32),
    Free(u32),
    Sort(u32),
    Const(u32, Arc<[u32]>),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    Nat(BigUint),
    Str(Arc<str>),
}
}
