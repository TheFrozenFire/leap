//! Production immediate-node comparison with explicit bignum equality API.
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
include!("../../src/verified_engine_macros.rs");
#[path="biguint_type.rs"] mod biguint_type;
#[path="shift_model.rs"] mod shift_model;
#[path="biguint_api.rs"] mod biguint_api;
#[path="biguint_eq.rs"] mod biguint_eq;
#[path="../../src/expr_ast.rs"] mod expr_ast;
#[path="node_model.rs"] mod node_model;
#[path="../../src/verified_node_eq.rs"] mod verified_node_eq;
fn main(){}
