//! Abstraction that skips subterms older than the abstracted free variables. Instantiating a delayed
//! assignment abstracts its pending value over the assignment's free variables; for nested ones, as `obtain`
//! and `intro` make, every level walks the whole value again, though most of it mentions only older free
//! variables (the declaration's parameters). The newest free variable of each term abstracted is remembered for
//! the declaration, and a subterm whose free variables are all older than the abstracted ones is left as is.
use super::Meta;
use crate::env::TCache;
use crate::expr::{E, Expr};

/// One more than the largest free variable of terms with free variables, by term in a direct-mapped table:
/// a term missing from it is walked again. The table is allocated when first written: most engines, the forks that
/// answer an environment query among them, abstract nothing.
pub struct FvBound {
    slots: Box<[(u32, u32, u32)]>,
    generation: u32,
}

const BITS: u32 = 16;

impl Default for FvBound {
    fn default() -> FvBound {
        FvBound { slots: Box::default(), generation: 1 }
    }
}

impl FvBound {
    pub fn clear(&mut self) {
        if self.slots.is_empty() { return; }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0));
            self.generation = 1;
        }
    }
    fn slot(e: Expr) -> usize {
        (e.0.wrapping_mul(0x9E37_79B9) >> (32 - BITS)) as usize
    }
    fn get(&self, e: Expr) -> Option<u32> {
        let &(x, g, b) = self.slots.get(Self::slot(e))?;
        (x == e.0 && g == self.generation).then_some(b)
    }
    fn put(&mut self, e: Expr, b: u32) {
        if self.slots.is_empty() {
            self.slots = vec![(0, 0, 0); 1 << BITS].into_boxed_slice();
        }
        self.slots[Self::slot(e)] = (e.0, self.generation, b);
    }
}

impl Meta {
    /// `abstract_fvars`, leaving alone the subterms whose free variables are all older than `xs`.
    #[inline(never)]
    pub(crate) fn abstract_fvars_newer(&mut self, e: Expr, xs: &[u32]) -> Expr {
        // An alias is newer than its root, which the subterms may mention.
        let Some(lo) = xs.iter().map(|&x| self.st.fvar_root(x)).min() else { return e };
        let mut cache = self.st.pool.take();
        let r = self.absn_go(e, 0, xs, lo, &mut cache).0;
        self.st.pool.give(cache);
        r
    }
    /// The abstraction of `e` and one more than the largest free variable in `e` (0 without free variables).
    fn absn_go(&mut self, e: Expr, off: u32, xs: &[u32], lo: u32, cache: &mut TCache) -> (Expr, u32) {
        if !self.st.ex.has_fvar(e) {
            return (e, 0);
        }
        if let Some(b) = self.fvbound.get(e) {
            if b <= lo {
                return (e, b);
            }
            if let Some(r) = cache.get(e, off) {
                return (r, b);
            }
        }
        let (r, b) = match self.st.get(e) {
            E::FVar(x) => match self.st.fvar_pos(xs, x) {
                Some(j) => (self.st.bvar(off + (xs.len() - 1 - j) as u32), x + 1),
                None => (e, x + 1),
            },
            E::App(f, a) => {
                let (f2, bf) = self.absn_go(f, off, xs, lo, cache);
                let (a2, ba) = self.absn_go(a, off, xs, lo, cache);
                (self.st.app(f2, a2), bf.max(ba))
            }
            E::Lam(x, bi, t, b) => {
                let (t2, bt) = self.absn_go(t, off, xs, lo, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lo, cache);
                (self.st.lam(x, bi, t2, b2), bt.max(bb))
            }
            E::Pi(x, bi, t, b) => {
                let (t2, bt) = self.absn_go(t, off, xs, lo, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lo, cache);
                (self.st.pi(x, bi, t2, b2), bt.max(bb))
            }
            E::Let(x, t, v, b, nd) => {
                let (t2, bt) = self.absn_go(t, off, xs, lo, cache);
                let (v2, bv) = self.absn_go(v, off, xs, lo, cache);
                let (b2, bb) = self.absn_go(b, off + 1, xs, lo, cache);
                (self.st.mk(E::Let(x, t2, v2, b2, nd)), bt.max(bv).max(bb))
            }
            E::Proj(n, i, x) => {
                let (x2, bx) = self.absn_go(x, off, xs, lo, cache);
                (self.st.mk(E::Proj(n, i, x2)), bx)
            }
            E::MData(kv, x) => {
                let (x2, bx) = self.absn_go(x, off, xs, lo, cache);
                (self.st.mk(E::MData(kv, x2)), bx)
            }
            _ => (e, 0),
        };
        self.fvbound.put(e, b);
        cache.put(e, off, r);
        (r, b)
    }
}
