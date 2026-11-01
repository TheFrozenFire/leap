//! Thin call adapters. The owned storage implementation is verified separately.
use super::{Expr, Node, Terms};
pub(super) fn close(terms: &mut Terms, e: Expr, var: u32, depth: u32) -> Expr {
    let target = terms.node(Node::Free(var));
    terms
        .scope
        .close(e, target, depth)
        .expect("abstraction exhausted its index representation")
}
pub(super) fn single(terms: &mut Terms, e: Expr, value: Expr, depth: u32) -> Expr {
    terms
        .scope
        .single(e, value, depth)
        .expect("substitution exhausted its index representation")
}
pub(super) fn many(terms: &mut Terms, e: Expr, values: &[Expr]) -> Expr {
    if values.len() == 1 {
        return single(terms, e, values[0], 0);
    }
    terms
        .scope
        .many(e, values.to_vec())
        .expect("substitution exhausted its index representation")
}
