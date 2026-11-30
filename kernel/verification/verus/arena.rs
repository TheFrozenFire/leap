#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("std_arc.rs");
#[path = "../../src/verified_exclusive.rs"]
mod verified_exclusive;
#[path = "../../src/verified_arena.rs"]
mod arena;
fn main() {}
