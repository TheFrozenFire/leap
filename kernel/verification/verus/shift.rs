//! Production digit shifting with explicit third-party arithmetic API contracts.
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
#[path="shift_model.rs"] mod shift_model;
#[path="biguint_type.rs"] mod biguint_type;
#[path="biguint_api.rs"] mod biguint_api;
#[path="../../src/verified_shift.rs"] mod verified_shift;
fn main(){}
