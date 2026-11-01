//! The actual production universe algorithm, with its semantic contracts.
#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
include!("std_arc.rs");
#[path="../../src/verified_arena.rs"]
mod arena;
#[path="../../src/level_ast.rs"]
mod level_ast;
#[path="level_reading.rs"] mod level_reading;
#[path="universe.rs"]
mod comparison;
#[path="normalization_model.rs"]
mod normalization_model;
#[path="../../src/verified_universe.rs"]
mod verified_universe;
fn main(){}
