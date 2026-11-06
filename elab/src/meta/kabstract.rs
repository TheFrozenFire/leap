//! Abstracting occurrences of a term (Lean's `kabstract`).
use super::{Meta, R};
use crate::expr::{E, Expr};

impl Meta {
    fn head_index(&self, e: Expr) -> (u8, u32) {
        let f = self.st.app_fn(e);
        match self.st.get(f) {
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

    /// `e` with the subterms definitionally equal to `p` (with the same head)
    /// replaced by a loose bound variable.
    pub fn kabstract(&mut self, e: Expr, p: Expr) -> R<Expr> {
        let e = self.instantiate_mvars(e);
        let p = self.instantiate_mvars(p);
        if let E::FVar(x) = self.st.get(p) {
            return Ok(self.st.abstract_fvars(e, &[x]));
        }
        let ph = self.head_index(p);
        let pn = self.st.app_nargs(p);
        self.kabs_go(e, p, ph, pn, 0)
    }
    fn kabs_go(&mut self, e: Expr, p: Expr, ph: (u8, u32), pn: usize, off: u32) -> R<Expr> {
        let children = |me: &mut Self| -> R<Expr> {
            Ok(match me.st.get(e) {
                E::App(f, a) => {
                    let f2 = me.kabs_go(f, p, ph, pn, off)?;
                    let a2 = me.kabs_go(a, p, ph, pn, off)?;
                    me.st.app(f2, a2)
                }
                E::Proj(s, i, b) => {
                    let b2 = me.kabs_go(b, p, ph, pn, off)?;
                    me.st.mk(E::Proj(s, i, b2))
                }
                E::Let(x, t, v, b, nd) => {
                    let t2 = me.kabs_go(t, p, ph, pn, off)?;
                    let v2 = me.kabs_go(v, p, ph, pn, off)?;
                    let b2 = me.kabs_go(b, p, ph, pn, off + 1)?;
                    me.st.mk(E::Let(x, t2, v2, b2, nd))
                }
                E::Lam(x, bi, d, b) => {
                    let d2 = me.kabs_go(d, p, ph, pn, off)?;
                    let b2 = me.kabs_go(b, p, ph, pn, off + 1)?;
                    me.st.lam(x, bi, d2, b2)
                }
                E::Pi(x, bi, d, b) => {
                    let d2 = me.kabs_go(d, p, ph, pn, off)?;
                    let b2 = me.kabs_go(b, p, ph, pn, off + 1)?;
                    me.st.pi(x, bi, d2, b2)
                }
                _ => e,
            })
        };
        if self.st.ex.lbr(e) > 0 || self.head_index(e) != ph || self.st.app_nargs(e) != pn {
            return children(self);
        }
        if self.is_def_eq(e, p)? {
            return Ok(self.st.bvar(off));
        }
        children(self)
    }
}
