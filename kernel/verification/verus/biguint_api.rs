//! Explicit trusted specifications for the general-purpose num-bigint API.
//! No checker algorithm is specified or assumed in this file.
use vstd::prelude::*;
use num_bigint::BigUint;
use num_traits::{Zero,ToPrimitive};
use crate::shift_model::digits_value;
verus! {
    pub uninterp spec fn number(value:BigUint) -> nat;
    pub assume_specification[<BigUint as ToPrimitive>::to_u64](value:&BigUint) -> (result:Option<u64>)
        ensures match result {Some(n)=>number(*value)==n,None=>number(*value)>u64::MAX};
    pub assume_specification[<BigUint as Zero>::zero]() -> (result:BigUint)
        ensures number(result)==0;
    pub assume_specification[BigUint::to_u32_digits](value:&BigUint) -> (result:Vec<u32>)
        ensures digits_value(result@)==number(*value);
    pub assume_specification[BigUint::new](digits:Vec<u32>) -> (result:BigUint)
        ensures number(result)==digits_value(digits@);

}
