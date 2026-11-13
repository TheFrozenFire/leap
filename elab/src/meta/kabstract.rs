//! Abstracting occurrences of a term (Lean's `kabstract`).
use super::{Meta, R};
use crate::env::TCache;
use crate::expr::{E, Expr};

impl Meta {
    /// Lean's `toHeadIndex`, through metadata and `let` bodies (`toHeadIndexQuick?`), a `let` whose body's head is
    /// its variable with the value substituted (`toHeadIndexSlow`).
    fn head_index(&mut self, e: Expr) -> (u8, u32) {
        let f = self.st.app_fn(e);
        match self.st.get(f) {
            E::MData(_, x) => self.head_index(x),
            E::Let(_, _, v, b, _) => {
                if matches!(self.st.get(self.st.app_fn(b)), E::BVar(_)) {
                    let b = self.st.instantiate1(b, v);
                    self.head_index(b)
                } else {
                    self.head_index(b)
                }
            }
            E::Const(c, _) => (1, c.0),
            E::FVar(x) => (2, x),
            E::MVar(m) => (3, m),
            E::Proj(s, i, _) => (4, s.0 ^ (i << 24)),
            E::Sort(_) => (5, 0),
            E::Lam(..) => (6, 0),
            E::Pi(..) => (7, 0),
            E::Nat(k) => (8, k as u32),
            E::BigNat(_) | E::Str(_) => (9, 0),
            _ => (0, 0),
        }
    }

    /// Lean's `headNumArgs`, through metadata and `let` bodies.
    fn head_num_args(&self, e: Expr) -> usize {
        let (f, n) = (self.st.app_fn(e), self.st.app_nargs(e));
        match self.st.get(f) {
            E::MData(_, x) | E::Let(_, _, _, x, _) => n + self.head_num_args(x),
            _ => n,
        }
    }

    /// `head_index` and `head_num_args` of `e`.
    pub fn head_index_args(&mut self, e: Expr) -> ((u8, u32), usize) {
        (self.head_index(e), self.head_num_args(e))
    }

    /// `e` with the subterms definitionally equal to `p` (with the same head)
    /// replaced by a loose bound variable.
    pub fn kabstract(&mut self, e: Expr, p: Expr) -> R<Expr> {
        let e = self.instantiate_mvars(e);
        let p = self.instantiate_mvars(p);
        if let E::FVar(x) = self.st.get(p) {
            return Ok(self.st.abstract_fvars(e, &[x]));
        }
        let mut k = Kabs { p, ph: self.head_index(p), pn: self.head_num_args(p), tries: 0, plain: self.st.pool.take() };
        let r = self.kabs_go(e, 0, &mut k);
        self.st.pool.give(k.plain);
        r
    }
    fn kabs_go(&mut self, e: Expr, off: u32, k: &mut Kabs) -> R<Expr> {
        if k.plain.get(e, 0).is_some() {
            return Ok(e);
        }
        let tries = k.tries;
        if self.st.ex.lbr(e) == 0 && self.head_num_args(e) == k.pn && self.head_index(e) == k.ph {
            k.tries += 1;
            if self.is_def_eq(e, k.p)? {
                return Ok(self.st.bvar(off));
            }
        }
        let r = match self.st.get(e) {
            E::App(f, a) => {
                let f2 = self.kabs_go(f, off, k)?;
                let a2 = self.kabs_go(a, off, k)?;
                self.st.app(f2, a2)
            }
            E::Proj(s, i, b) => {
                let b2 = self.kabs_go(b, off, k)?;
                self.st.mk(E::Proj(s, i, b2))
            }
            E::MData(kv, b) => {
                let b2 = self.kabs_go(b, off, k)?;
                self.st.mk(E::MData(kv, b2))
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.kabs_go(t, off, k)?;
                let v2 = self.kabs_go(v, off, k)?;
                let b2 = self.kabs_go(b, off + 1, k)?;
                self.st.mk(E::Let(x, t2, v2, b2, nd))
            }
            E::Lam(x, bi, d, b) => {
                let d2 = self.kabs_go(d, off, k)?;
                let b2 = self.kabs_go(b, off + 1, k)?;
                self.st.lam(x, bi, d2, b2)
            }
            E::Pi(x, bi, d, b) => {
                let d2 = self.kabs_go(d, off, k)?;
                let b2 = self.kabs_go(b, off + 1, k)?;
                self.st.pi(x, bi, d2, b2)
            }
            _ => e,
        };
        if k.tries == tries {
            k.plain.put(e, 0, e);
        }
        Ok(r)
    }
}

/// One abstraction: the pattern, its head and number of arguments, the unifications tried so far, and the
/// subterms visited without trying one, which are left as they are with no effect.
struct Kabs {
    p: Expr,
    ph: (u8, u32),
    pn: usize,
    tries: u64,
    plain: Box<TCache>,
}
