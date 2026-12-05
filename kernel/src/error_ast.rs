//! Verdict error classes and their verified nonzero exit statuses.
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    #[cfg_attr(not(verus),derive(Debug))]
    pub enum Error<E> {Invalid(E),Unsupported(E)}
}
verified_impl! {
    [impl<E> Error<E>] {
        pub(crate) fn exit_code(&self) -> (result:i32)
        [ensures result==match self {Self::Invalid(_)=>1i32,Self::Unsupported(_)=>2i32},result!=0,]
        {match self {Self::Invalid(_)=>1i32,Self::Unsupported(_)=>2i32}}
    }
}
