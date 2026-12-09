//! Abstraction that skips subterms older than the abstracted free variables. Instantiating a delayed
//! assignment abstracts its pending value over the assignment's free variables; for nested ones, as `obtain`
//! and `intro` make, every level walks the whole value again, though most of it mentions only older free
//! variables (the declaration's parameters). The newest free variable of each term abstracted is remembered for
//! the declaration, and a subterm whose free variables are all older than the abstracted ones is left as is.
use super::Meta;
use crate::env::TCache;
use crate::expr::{E, Expr};

/// One more than the largest free variable of terms with free variables, in an exact entry-bounded map
/// so hits never depend on term numbering (ideas/heartbeats.md, rule 6).
#[derive(Default)]
pub struct FvBound {
    map: rustc_hash::FxHashMap<Expr, u32>,
}

const MAX_ENTRIES: usize = 1 << 16;

impl FvBound {
    pub fn clear(&mut self) {
        crate::shared::clear_map(&mut self.map);
    }
    fn get(&self, e: Expr) -> Option<u32> {
        self.map.get(&e).copied()
    }
    fn put(&mut self, e: Expr, b: u32) {
        if self.map.len() >= MAX_ENTRIES {
            self.map.clear();
        }
        self.map.insert(e, b);
    }
}

impl Meta {
    /// `abstract_fvars`, leaving alone the subterms whose free variables are all older than `xs`.
    #[inline(never)]
    pub(crate) fn abstract_fvars_newer(&mut self, e: Expr, xs: &[u32]) -> Expr {
        // An alias is newer than its root, which the subterms may mention.
        let Some(lo) = xs.iter().map(|&x| self.st.fvar_root(x)).min() else { return e };
        if !self.st.ex.has_fvar(e) {
            return e;
        }
        let lower_bound = xs.iter().map(|&x| self.st.fvar_lower_bound(x)).min().unwrap_or(u32::MAX);
        if e.0 < lower_bound {
            return e;
        }
        let mut cache = self.st.pool.take();
        let r = self.absn_go(e, 0, xs, lo, lower_bound, &mut cache).0;
        self.st.pool.give(cache);
        r
    }
    /// The abstraction of `e` and one more than the largest free variable in `e` (0 without free variables).
    fn absn_go(&mut self, e: Expr, off: u32, xs: &[u32], lo: u32, lower_bound: u32, cache: &mut TCache) -> (Expr, u32) {
        if !self.st.ex.has_fvar(e) {
            return (e, 0);
        }
        if let E::FVar(x) = self.st.get(e) {
            return match self.st.fvar_pos(xs, x) {
                Some(j) => (self.st.bvar(off + (xs.len() - 1 - j) as u32), x + 1),
                None => (e, x + 1),
            };
        }
        if let Some(b) = self.fvbound.get(e) {
            if b <= lo {
                return (e, b);
            }
            if let Some(r) = cache.get(e, off) {
                return (r, b);
            }
        } else if e.0 < lower_bound {
            return (e, u32::MAX);
        } else if let Some(r) = cache.get(e, off) {
            return (r, u32::MAX);
        }
        let (r, b) = match self.st.get(e) {
            E::App(f, a) => {
                let (f2, bf) = self.absn_go(f, off, xs, lo, lower_bound, cache);
                let (a2, ba) = self.absn_go(a, off, xs, lo, lower_bound, cache);
                let r = if f2 == f && a2 == a { e } else { self.st.app(f2, a2) };
                (r, bf.max(ba))
            }
            E::Lam(x, bi, t, b) => {
                let (t2, bt) = self.absn_go(t, off, xs, lo, lower_bound, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lo, lower_bound, cache);
                let r = if t2 == t && b2 == b { e } else { self.st.lam(x, bi, t2, b2) };
                (r, bt.max(bb))
            }
            E::Pi(x, bi, t, b) => {
                let (t2, bt) = self.absn_go(t, off, xs, lo, lower_bound, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lo, lower_bound, cache);
                let r = if t2 == t && b2 == b { e } else { self.st.pi(x, bi, t2, b2) };
                (r, bt.max(bb))
            }
            E::Let(x, t, v, b, nd) => {
                let (t2, bt) = self.absn_go(t, off, xs, lo, lower_bound, cache);
                let (v2, bv) = self.absn_go(v, off, xs, lo, lower_bound, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lo, lower_bound, cache);
                let r = if t2 == t && v2 == v && b2 == b { e } else { self.st.mk(E::Let(x, t2, v2, b2, nd)) };
                (r, bt.max(bv).max(bb))
            }
            E::Proj(n, i, x) => {
                let (x2, bx) = self.absn_go(x, off, xs, lo, lower_bound, cache);
                let r = if x2 == x { e } else { self.st.mk(E::Proj(n, i, x2)) };
                (r, bx)
            }
            E::MData(kv, x) => {
                let (x2, bx) = self.absn_go(x, off, xs, lo, lower_bound, cache);
                let r = if x2 == x { e } else { self.st.mk(E::MData(kv, x2)) };
                (r, bx)
            }
            _ => (e, 0),
        };
        if b != u32::MAX {
            self.fvbound.put(e, b);
        }
        cache.put(e, off, r);
        (r, b)
    }
}
