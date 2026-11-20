//! Lean's `Kernel.whnf` and `Kernel.isDefEq`: reduction and conversion of terms in a local context, outside any
//! declaration. A query term carries its local context as its first `n` λ/let binders; let values stay definitions
//! of their locals. Neither the context nor the terms are type checked, as in Lean.
use super::Input;
use crate::check::{Checker, Result};
use crate::expr_ast::Node;
use crate::nbe::Store;
use crate::term::{Expr, Name};

impl Input {
    /// The weak head normal form of `e` under its first `n` binders, closed over them again as λs, with universe
    /// parameters `params`. Queued checks are finished first.
    pub fn whnf_under(&mut self, params: Vec<Name>, e: Expr, n: usize) -> Result<Expr> {
        self.flush()?;
        let mut ck = Checker::new(std::mem::take(&mut self.t), &self.env, Store::default(), params);
        let r = (|| {
            let (locals, bodies) = open(&mut ck, &[e], n)?;
            let w = ck.reduce(bodies[0])?;
            Ok(if locals.is_empty() { w } else { ck.bind(&locals, w, true) })
        })();
        self.t = ck.into_parts().0;
        r
    }
    /// Whether `a` and `b` are definitionally equal under their first `n` binders, which must be the same local
    /// context, with universe parameters `params`. Queued checks are finished first.
    pub fn is_def_eq_under(&mut self, params: Vec<Name>, a: Expr, b: Expr, n: usize) -> Result<bool> {
        self.flush()?;
        let mut ck = Checker::new(std::mem::take(&mut self.t), &self.env, Store::default(), params);
        let r = (|| {
            let (_, bodies) = open(&mut ck, &[a, b], n)?;
            ck.defeq(bodies[0], bodies[1])
        })();
        self.t = ck.into_parts().0;
        r
    }
}

/// Open the first `n` binders of each term in `es` as the same locals, taken from the first term's binders.
fn open(ck: &mut Checker<'_>, es: &[Expr], n: usize) -> Result<(Vec<Expr>, Vec<Expr>)> {
    let mut locals: Vec<Expr> = Vec::new();
    let mut bodies = Vec::new();
    for (q, &e) in es.iter().enumerate() {
        let mut body = e;
        let mut i = 0;
        while i < n {
            body = match ck.en.t.nodes[body as usize] {
                Node::Lam(ty, b) => {
                    if q == 0 {
                        let ty = ck.en.t.subst_many(ty, &locals);
                        locals.push(ck.local(ty, None, None));
                    }
                    b
                }
                Node::Let(ty, v, b) => {
                    if q == 0 {
                        let ty = ck.en.t.subst_many(ty, &locals);
                        let v = ck.en.t.subst_many(v, &locals);
                        locals.push(ck.local(ty, Some(v), None));
                    }
                    b
                }
                _ => return Err(format!("query term {q} has fewer than {n} local binders").into()),
            };
            i += 1;
        }
        bodies.push(ck.en.t.subst_many(body, &locals));
    }
    Ok((locals, bodies))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::{Declaration, Safety, Signature};
    use crate::env::Hints;
    use std::num::NonZeroUsize;

    #[test]
    fn whnf_and_def_eq_in_a_local_context() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.str_name(0, "PropAlias");
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let prop = input.t.node(Node::Sort(0));
        input
            .declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: type0 },
                value: prop,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
        let alias = input.t.constant(name, &[]);
        assert_eq!(input.whnf_under(vec![], alias, 0).unwrap(), prop);
        // `let x : Type := PropAlias; x` reduces to `Prop` under the let, closed over it as a λ.
        let x = input.t.node(Node::Bound(0));
        let under_let = input.t.node(Node::Let(type0, alias, x));
        let expected = input.t.node(Node::Lam(type0, prop));
        assert_eq!(input.whnf_under(vec![], under_let, 1).unwrap(), expected);
        // In `fun (y : Type) => _`, `y` converts with itself and not with `Prop`.
        let y = input.t.node(Node::Lam(type0, x));
        let p = input.t.node(Node::Lam(type0, prop));
        assert!(input.is_def_eq_under(vec![], y, y, 1).unwrap());
        assert!(!input.is_def_eq_under(vec![], y, p, 1).unwrap());
        assert!(input.whnf_under(vec![], alias, 1).is_err());
    }
}
