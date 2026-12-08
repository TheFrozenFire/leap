//! Equality of nested occurrences as auxiliary keys: Lean's structural `Expr`
//! equality, with universe levels compared by their structure, not by handle.
use crate::{
    arena::Arena,
    level_ast::Univ,
    scope_backend::{NodeView, Storage},
};

/// Lean's `Level` equality: the same constructor, the same parameter name, and
/// children compared the same way. No normalization: `max u v` and `max v u`
/// differ.
pub(crate) fn same_level(levels: &Arena<Univ>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (&levels[a as usize], &levels[b as usize]) {
        (Univ::Zero, Univ::Zero) => true,
        (Univ::Param(p), Univ::Param(q)) => p == q,
        (Univ::Succ(x), Univ::Succ(y)) => same_level(levels, *x, *y),
        (Univ::Max(x, y), Univ::Max(u, v)) | (Univ::IMax(x, y), Univ::IMax(u, v)) => {
            same_level(levels, *x, *u) && same_level(levels, *y, *v)
        }
        _ => false,
    }
}

/// Pointwise `same_level` on two universe argument lists.
pub(crate) fn same_levels(levels: &Arena<Univ>, a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    while i < a.len() {
        if !same_level(levels, a[i], b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Lean's structural `Expr` equality on `a` and `b`, with `same_level` on the
/// levels of sorts and constants.
pub(crate) fn same_key(storage: &Storage, levels: &Arena<Univ>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (storage.view_node(a), storage.view_node(b)) {
        (NodeView::App(x, y), NodeView::App(u, v))
        | (NodeView::Lam(x, y), NodeView::Lam(u, v))
        | (NodeView::Pi(x, y), NodeView::Pi(u, v)) => {
            same_key(storage, levels, x, u) && same_key(storage, levels, y, v)
        }
        (NodeView::Let(x, y, z), NodeView::Let(u, v, w)) => {
            same_key(storage, levels, x, u)
                && same_key(storage, levels, y, v)
                && same_key(storage, levels, z, w)
        }
        (NodeView::Proj(n, i, x), NodeView::Proj(m, j, y)) => {
            n == m && i == j && same_key(storage, levels, x, y)
        }
        (NodeView::Sort(x), NodeView::Sort(y)) => same_level(levels, x, y),
        (NodeView::Const(n, empty_a), NodeView::Const(m, empty_b)) => {
            if n != m || empty_a != empty_b {
                return false;
            }
            if empty_a {
                return true;
            }
            let x = storage.const_universe_args(a);
            let y = storage.const_universe_args(b);
            same_levels(levels, &x, &y)
        }
        _ => storage.nodes_equal(a, b),
    }
}
