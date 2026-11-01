//! Opaque external type declaration for the general-purpose bignum library.
use vstd::prelude::*;
use num_bigint::BigUint;
verus! {
    #[verifier::external_body]
    #[verifier::external_type_specification]
    pub struct ExBigUint(BigUint);
}
