//! Lean's `WF.preprocess` dsimprocs: `wfParam` marks the parameters of a well-founded definition and is pushed
//! through projections, matches and `let`s, so that the `wf_preprocess` simp set can attach membership proofs to
//! the higher-order calls on them.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::R;

impl<C: Core> Elab<C> {
    /// `x` of `wfParam x` (Lean's `isWfParam?`).
    fn is_wf_param(&mut self, e: Expr) -> Option<Expr> {
        let (f, args) = self.m.st_ref().app_args(e);
        let wp = self.m.n("wfParam");
        (self.m.st_ref().const_name(f) == Some(wp) && args.len() == 2).then(|| args[1])
    }

    /// Lean's `mkWfParam`: `@wfParam α e`.
    pub(super) fn mk_wf_param(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let u = self.m.get_level(t)?;
        let wp = self.m.n("wfParam");
        let c = self.cnst(wp, &[u]);
        Ok(self.m.st().apps(c, &[t, e]))
    }

    /// The pre-step dsimproc `paramMatcher`: `match (wfParam x) with con y => alt[y]` becomes
    /// `match x with con y => alt[wfParam y]`.
    pub(super) fn wf_param_pre(&mut self, e: Expr) -> R<Option<Expr>> {
        let Some(mut ma) = self.match_matcher_app(e, true) else { return Ok(None) };
        if !ma.discrs.clone().into_iter().any(|d| self.is_wf_param(d).is_some()) {
            return Ok(None);
        }
        for k in 0..ma.discrs.len() {
            if let Some(x) = self.is_wf_param(ma.discrs[k]) {
                ma.discrs[k] = x;
            }
        }
        for k in 0..ma.alts.len() {
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, body) = self.lambda_telescope(ma.alts[k]);
                let mut body = body;
                for &x in &xs {
                    let w = self.mk_wf_param(x)?;
                    let i = self.m.fvar_id(x);
                    body = self.replace_fvar(body, i, w);
                }
                self.m.mk_lambda(&xs, body)
            })();
            self.m.set_lctx(saved);
            ma.alts[k] = r?;
        }
        Ok(Some(self.matcher_app_to_expr(&ma)))
    }

    /// The post-step dsimprocs `paramProj` (`f (wfParam x)` becomes `wfParam (f x)` for a projection `f`) and
    /// `paramLet` (`let x := wfParam e; b[x]` becomes `let x := e; b[wfParam x]`, `b[x]` for a proposition).
    pub(super) fn wf_param_post(&mut self, e: Expr) -> R<Option<Expr>> {
        if let E::App(f, a) = self.m.st_ref().get(e)
            && let Some(a2) = self.is_wf_param(a)
            && let Some(c) = self.m.st_ref().const_name(self.m.st_ref().app_fn(f))
            && self.m.info().projections.contains_key(&c)
        {
            let x = self.m.st().app(f, a2);
            return Ok(Some(self.mk_wf_param(x)?));
        }
        if matches!(self.m.st_ref().get(e), E::Let(..)) {
            let r = self.process_param_let(e)?;
            return Ok((r != e).then_some(r));
        }
        Ok(None)
    }

    /// Lean's `processParamLet`.
    fn process_param_let(&mut self, e: Expr) -> R<Expr> {
        let E::Let(n, t, v, b, nd) = self.m.st_ref().get(e) else { return Ok(e) };
        if let Some(v2) = self.is_wf_param(v) {
            if self.m.is_prop(t) {
                let r = self.m.st().mk(E::Let(n, t, v2, b, nd));
                return self.process_param_let(r);
            }
            let u = self.m.get_level(t)?;
            let wp = self.m.n("wfParam");
            let c = self.cnst(wp, &[u]);
            let bv = self.m.st().bvar(0);
            let w = self.m.st().apps(c, &[t, bv]);
            // `b.instantiate1 (wfParam #0)`: the body has no other loose bound variable here.
            let b2 = self.m.st().instantiate1(b, w);
            let r = self.m.st().mk(E::Let(n, t, v2, b2, nd));
            return self.process_param_let(r);
        }
        // The `let`s up to the next one bound to a `wfParam`, then the rest.
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut body = e;
            while let E::Let(n, t, v, b, nd) = self.m.st_ref().get(body) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                if self.is_wf_param(v).is_some() {
                    break;
                }
                xs.push(self.m.push_local(n, t, Some(v), crate::expr::BI::Default, nd));
                body = b;
            }
            let body = self.m.st().instantiate_rev(body, &xs);
            if xs.is_empty() {
                return Ok(e);
            }
            let body = self.process_param_let(body)?;
            self.m.mk_lambda(&xs, body)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The last step of `WF.preprocess`: leftover `wfParam` applications removed.
    pub(super) fn erase_wf_param(&mut self, e: Expr) -> Expr {
        let wp = self.m.n("wfParam");
        if !self.mentions_any(e, &[wp]) {
            return e;
        }
        self.m.st().replace(e, &mut |st, x, _| {
            let (f, args) = st.app_args(x);
            if st.const_name(f) == Some(wp) && args.len() >= 2 {
                let inner = erase_wf_param_store(st, args[1], wp);
                let rest: Vec<Expr> = args[2..].iter().map(|&a| erase_wf_param_store(st, a, wp)).collect();
                Some(st.apps(inner, &rest))
            } else {
                None
            }
        })
    }
}

fn erase_wf_param_store(st: &mut crate::env::Store, e: Expr, wp: crate::name::Name) -> Expr {
    st.replace(e, &mut |st, x, _| {
        let (f, args) = st.app_args(x);
        if st.const_name(f) == Some(wp) && args.len() >= 2 {
            let inner = erase_wf_param_store(st, args[1], wp);
            let rest: Vec<Expr> = args[2..].iter().map(|&a| erase_wf_param_store(st, a, wp)).collect();
            Some(st.apps(inner, &rest))
        } else {
            None
        }
    })
}
