//! Actual universe allocation, with arbitrary hint values and natural meanings.
#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
include!("std_arc.rs");
#[path="fx_type.rs"] mod fx_type;
#[path="../../src/verified_arena.rs"] mod arena;
#[path="../../src/level_ast.rs"] mod level_ast;
#[path="../../src/verified_interner.rs"] mod verified_interner;
#[path="level_reading.rs"] mod level_reading;
#[path="level_store_model.rs"] mod level_store_model;
#[path="../../src/verified_level_store.rs"] mod verified_level_store;
#[path="universe.rs"] mod comparison;
#[path="normalization_model.rs"] mod normalization_model;
#[path="../../src/verified_universe.rs"] mod verified_universe;
#[path="level_subst_model.rs"] mod level_subst_model;
#[path="../../src/verified_level_subst.rs"] mod verified_level_subst;
fn main(){}
