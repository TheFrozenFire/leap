//! Actual level-scope helper and its natural-assignment meaning.
#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("std_arc.rs");
#[path = "../../src/verified_exclusive.rs"]
mod verified_exclusive;
#[path="../../src/verified_arena.rs"] mod arena;
#[path="../../src/level_ast.rs"] mod level_ast;
#[path="level_reading.rs"] mod level_reading;
#[path="level_scope_model.rs"] mod level_scope_model;
#[path="../../src/verified_level_scope.rs"] mod verified_level_scope;
fn main(){}
