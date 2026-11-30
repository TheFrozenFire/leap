//! Hint-map access and ownership only; no own-key equality law is assumed.
#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
include!("std_arc.rs");
#[path="fx_type.rs"] mod fx_type;
#[path = "../../src/verified_exclusive.rs"]
mod verified_exclusive;
#[path="../../src/verified_interner.rs"] mod verified_interner;
fn main(){}
