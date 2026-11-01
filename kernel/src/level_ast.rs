//! Syntax shared by the runtime universe store and its semantic proof.
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    #[derive(Clone, Copy)]
    #[derive(Debug, Hash, PartialEq, Eq)]
    pub enum Univ {
        Zero,
        Param(u32),
        Succ(u32),
        Max(u32, u32),
        IMax(u32, u32),
    }
}
