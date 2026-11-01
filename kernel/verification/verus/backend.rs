//! Actual owned scope backend and its storage/interface refinements.
#![feature(allocator_api)]
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
include!("std_arc.rs");
#[path="biguint_type.rs"] mod biguint_type;
#[path="shift_model.rs"] mod shift_model;
#[path="biguint_api.rs"] mod biguint_api;
#[path="biguint_eq.rs"] mod biguint_eq;
#[path="node_model.rs"] mod node_model;
#[path="../../src/level_ast.rs"] mod level_ast;
#[path="level_reading.rs"] mod level_reading;
#[path="level_scope_model.rs"] mod level_scope_model;
#[path="../../src/verified_level_scope.rs"] mod verified_level_scope;
#[path="factory_model.rs"] mod factory_model;
#[path="../../src/verified_leaf_scope.rs"] mod verified_leaf_scope;
#[path="../../src/verified_node_eq.rs"] mod verified_node_eq;
#[path="fx_type.rs"] mod fx_type;
#[path="../../src/verified_arena.rs"] mod arena;
#[path="../../src/expr_ast.rs"] mod expr_ast;
#[path="../../src/verified_interner.rs"] mod verified_interner;
#[path="cache.rs"] mod cache_model;
#[path="../../src/verified_cache.rs"] mod verified_cache;
#[path="dag.rs"] mod dag;
#[path="abstraction.rs"] mod abstraction;
#[path="scope.rs"] mod verified_scope;
#[path="../../src/scope_store.rs"] mod scope_store;
#[path="metadata_model.rs"] mod metadata_model;
#[path="../../src/verified_metadata.rs"] mod verified_metadata;
#[path="../../src/verified_scope_engine.rs"] mod verified_scope_engine;
#[path="backend_model.rs"] mod backend_model;
#[path="../../src/scope_backend.rs"] mod scope_backend;
fn main(){}
