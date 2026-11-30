//! Expression-view and metadata refinements for the actual Node constructors.
#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
include!("std_arc.rs");
#[path="biguint_type.rs"] mod biguint_type;
#[path = "../../src/verified_exclusive.rs"]
mod verified_exclusive;
#[path="../../src/verified_arena.rs"] mod arena;
#[path="../../src/expr_ast.rs"] mod expr_ast;
#[path="dag.rs"] mod dag;
#[path="abstraction.rs"] mod abstraction;
#[path="../../src/scope_store.rs"] mod scope_store;
#[path="scope.rs"] mod verified_scope;
#[path="metadata_model.rs"] mod metadata_model;
#[path="../../src/verified_metadata.rs"] mod verified_metadata;
fn main(){}
