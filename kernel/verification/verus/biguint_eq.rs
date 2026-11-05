//! Trusted equality specification for the general-purpose bignum library.
use vstd::prelude::*;
use num_bigint::BigUint;
use crate::biguint_api::number;
verus! {
    pub assume_specification[<BigUint as PartialEq>::eq](a:&BigUint,b:&BigUint) -> (result:bool)
        ensures result==(number(*a)==number(*b));
}
verus! {
    pub assume_specification[<BigUint as Clone>::clone](value:&BigUint) -> (result:BigUint)
        ensures number(result)==number(*value);
}
