//! Exact syntactic subtree comparison. No reduction or proof irrelevance.
use crate::scope_backend::{NodeView, Storage};

pub(crate) fn same(storage: &Storage, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (storage.view_node(a), storage.view_node(b)) {
        (NodeView::App(x, y), NodeView::App(u, v))
        | (NodeView::Lam(x, y), NodeView::Lam(u, v))
        | (NodeView::Pi(x, y), NodeView::Pi(u, v)) => same(storage, x, u) && same(storage, y, v),
        (NodeView::Let(x, y, z), NodeView::Let(u, v, w)) => {
            same(storage, x, u) && same(storage, y, v) && same(storage, z, w)
        }
        (NodeView::Proj(n, i, x), NodeView::Proj(m, j, y)) => n == m && i == j && same(storage, x, y),
        _ => storage.nodes_equal(a, b),
    }
}

#[allow(dead_code)]
pub(crate) fn sort_telescope(storage: &Storage, e: u32) -> Option<(usize, u32)> {
    let mut body = e;
    let mut count = 0usize;
    while (body as usize) < storage.node_len() {
        match storage.view_node(body) {
            NodeView::Pi(_, tail) => {
                count += 1;
                body = tail;
            }
            NodeView::Sort(level) => return Some((count, level)),
            _ => return None,
        }
    }
    None
}

pub(crate) fn head_arity(storage: &Storage, e: u32) -> (u32, usize) {
    let mut head = e;
    let mut count = 0usize;
    while let NodeView::App(f, _) = storage.view_node(head) {
        head = f;
        count += 1;
    }
    (head, count)
}

pub(crate) fn spine(storage: &Storage, e: u32) -> (u32, crate::small_args::Arguments) {
    let mut head = e;
    let mut args = crate::small_args::Arguments::new();
    while let NodeView::App(f, a) = storage.view_node(head) {
        args.push(a);
        head = f;
    }
    args.reverse();
    (head, args)
}
