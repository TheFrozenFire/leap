//! Metavariable assignment on values (Lean's `processAssignment`). A solution is stored as a term:
//! the value is quoted, which gives its unreduced form, and Lean's `checkAssignment` checks scope
//! and occurrences on that term.
use super::{H, Head, Nbe, Sp, V, W};
use crate::expr::{BI, E, Expr};
use crate::meta::{Ex, R, Transparency as T};

impl Nbe {
    pub(crate) fn v_process_assignment2(&mut self, m: u32, args: &[V], v: V) -> R<bool> {
        if self.v_process_assignment(m, args, v)? {
            return Ok(true);
        }
        let v2 = self.v_whnf(v);
        if v2 != v {
            if let W::App(Head::MVar(m2), sp) = self.view(v2)
                && m2 == m
                && sp.len() == args.len()
                && sp.iter().zip(args).all(|(&a, &b)| self.v_same(a, b))
            {
                return Ok(true);
            }
            return self.v_process_assignment(m, args, v2);
        }
        Ok(false)
    }

    /// `?m args := v`.
    pub(crate) fn v_process_assignment(&mut self, m: u32, args: &[V], v: V) -> R<bool> {
        let lctx = self.mvars[m as usize].lctx;
        let mut args: Sp = Sp::from_slice(args);
        let mut fvars: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
        let mvar = self.st.mvar(m);
        for i in 0..args.len() {
            let mut a = args[i];
            // A solved metavariable at the head is instantiated, a let-variable followed.
            let x = loop {
                match self.hview(a) {
                    H::App(Head::MVar(n), _) if self.is_assigned(n) => {
                        let val = self.assignment(n).unwrap();
                        let sp = self.spine(a);
                        a = self.apply(V::ex(val), &sp);
                    }
                    H::App(Head::FVar(x), 0) => match self.fvars[x as usize].val {
                        Some(val) if !self.fvars[x as usize].nondep => a = V::ex(val),
                        _ => break Some(x),
                    },
                    _ => break None,
                }
            };
            args[i] = a;
            match x {
                Some(x) if !fvars.contains(&x) && !(self.ctx_contains(lctx, x) && !self.cfg.quasi_pattern_approx) => fvars.push(x),
                _ => return self.v_use_fo(m, &args, i, v),
            }
        }
        let mut w = v;
        while let H::App(Head::MVar(n), _) = self.hview(w) {
            match self.assignment(n) {
                Some(val) => {
                    let sp = self.spine(w);
                    w = self.apply(V::ex(val), &sp);
                }
                None => {
                    if n == m {
                        return self.v_use_fo(m, &args, args.len(), v);
                    }
                    break;
                }
            }
        }
        let xs: smallvec::SmallVec<[Expr; 8]> = fvars.iter().map(|&x| self.st.fvar(x)).collect();
        let val = self.quote(w);
        match self.check_assignment(m, &xs, val)? {
            None => self.v_use_fo(m, &args, args.len(), v),
            Some(v2) => {
                let lam = self.mk_lambda_eta(&xs, v2)?;
                let has_ctx = fvars.iter().any(|&x| self.ctx_contains(lctx, x));
                if has_ctx && !self.is_type_correct(lam) {
                    return self.v_use_fo(m, &args, args.len(), v);
                }
                self.v_check_types_and_assign(mvar, lam)
            }
        }
    }

    fn v_use_fo(&mut self, m: u32, args: &[V], i: usize, v: V) -> R<bool> {
        if self.v_fo_approx(m, args, v)? {
            return Ok(true);
        }
        let mvar = self.st.mvar(m);
        let xs: Vec<Expr> = args.iter().map(|&a| self.quote(a)).collect();
        let ve = self.quote(v);
        self.const_approx(mvar, &xs, i, ve)
    }

    fn v_fo_approx(&mut self, m: u32, args: &[V], v: V) -> R<bool> {
        if !self.cfg.fo_approx {
            return Ok(false);
        }
        let mut v = v;
        loop {
            if self.checkpoint_defeq(true, |me| me.v_fo_approx_aux(m, args, v))? {
                return Ok(true);
            }
            match self.v_unfold(v) {
                Some(v2) => v = v2,
                None => return Ok(false),
            }
        }
    }
    fn v_fo_approx_aux(&mut self, m: u32, args: &[V], v: V) -> R<bool> {
        let (f, sp): (Option<Head>, Sp) = match self.view(v) {
            W::App(h, sp) if !sp.is_empty() => (Some(h), sp),
            W::Proj(_, _, _, sp) if !sp.is_empty() => (None, sp),
            _ => return Ok(false),
        };
        let Some(&last) = args.last() else {
            return Ok(false);
        };
        if !self.v_defeq(last, *sp.last().unwrap())? {
            return Ok(false);
        }
        let lhs = self.mk_app(Head::MVar(m), &args[..args.len() - 1]);
        let rhs = match (f, self.view(v)) {
            (Some(h), _) => self.mk_app(h, &sp[..sp.len() - 1]),
            (None, W::Proj(s, i, x, _)) => self.mk_proj(s, i, x, &sp[..sp.len() - 1]),
            _ => unreachable!(),
        };
        self.v_defeq(lhs, rhs)
    }

    /// Assign `mvar := val` if `val`'s type matches the metavariable's (Lean's
    /// `checkTypesAndAssign`, with the instance-typed rules of `respectTransparency`).
    pub(crate) fn v_check_types_and_assign(&mut self, mvar: Expr, val: Expr) -> R<bool> {
        let E::MVar(m) = self.st.get(mvar) else {
            return Ok(false);
        };
        let mt = self.mvars[m as usize].ty;
        if self.mvars[m as usize].instance_typed {
            let v = self.instantiate_mvars(val);
            if self.spine_mvars_admissible(v) {
                let vt = self.v_infer(V::ex(v))?;
                if self.v_check_types_for_instance_typed(mt, vt, v)? {
                    if !self.is_assigned(m) {
                        self.assign(m, v);
                    }
                    return Ok(true);
                }
            }
            return self.checkpoint_defeq(true, |me| {
                if !me.synth_pending(m)? {
                    return Ok(false);
                }
                let inst = me.instantiate_mvars(mvar);
                me.v_defeq(V::ex(v), V::ex(inst))
            });
        }
        let vt = self.v_infer(V::ex(val))?;
        let t = if self.respect_transparency_at_types() { T::Implicit } else { T::Default };
        if self.with_at_least(t, |me| me.v_defeq(V::ex(mt), vt))? {
            if !self.is_assigned(m) {
                self.assign(m, val);
            }
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn v_check_types_for_instance_typed(&mut self, mt: Expr, vt: V, v: Expr) -> R<bool> {
        if self.with_transparency(T::Instances, |me| me.v_defeq(V::ex(mt), vt))? {
            return Ok(true);
        }
        if !matches!(self.st.get(mt), E::Pi(..)) {
            return Ok(false);
        }
        let t = if self.respect_transparency_at_types() { T::Implicit } else { T::Default };
        if !self.with_at_least(t, |me| me.v_defeq(V::ex(mt), vt))? {
            return Ok(false);
        }
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(mt);
            let vx = self.st.apps(v, &xs);
            let vxt = self.v_infer(V::ex(vx))?;
            self.with_transparency(T::Instances, |me| me.v_defeq(V::ex(body), vxt))
        })();
        self.lctx = saved;
        r
    }

    /// Type-check a term (Lean's `Meta.check`).
    pub(crate) fn v_check(&mut self, e: Expr) -> R<()> {
        let mut seen = rustc_hash::FxHashSet::default();
        self.v_scope(|m| m.v_check_go(e, &mut seen))
    }
    fn v_check_go(&mut self, e: Expr, seen: &mut rustc_hash::FxHashSet<Expr>) -> R<()> {
        if !seen.insert(e) {
            return Ok(());
        }
        match self.st.get(e) {
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                self.v_check_go(f, seen)?;
                for &a in &args {
                    self.v_check_go(a, seen)?;
                }
                let mut ft = self.v_infer(V::ex(f))?;
                for &a in &args {
                    ft = self.v_whnf(ft);
                    let W::Bind(pe, env) = self.view(ft) else {
                        return Err(Ex::Error("function expected".into()));
                    };
                    let E::Pi(_, _, d, b) = self.st.get(pe) else {
                        return Err(Ex::Error("function expected".into()));
                    };
                    let at = self.v_infer(V::ex(a))?;
                    let dv = self.thunk(d, env, false);
                    if !self.v_defeq(at, dv)? {
                        return Err(Ex::Error("application type mismatch".into()));
                    }
                    let env2 = self.cons(V::ex(a), env);
                    ft = self.thunk(b, env2, false);
                }
                Ok(())
            }
            E::Lam(x, bi, d, b) | E::Pi(x, bi, d, b) => {
                self.v_check_go(d, seen)?;
                let saved = self.lctx;
                let h = self.push_local_raw(x, d, None, bi);
                let b2 = self.st.instantiate1(b, h);
                let r = self.v_check_go(b2, &mut rustc_hash::FxHashSet::default());
                self.lctx = saved;
                r
            }
            E::Let(x, t, v, b, _) => {
                self.v_check_go(t, seen)?;
                self.v_check_go(v, seen)?;
                let saved = self.lctx;
                let h = self.push_local_raw(x, t, Some(v), BI::Default);
                let b2 = self.st.instantiate1(b, h);
                let r = self.v_check_go(b2, &mut rustc_hash::FxHashSet::default());
                self.lctx = saved;
                r
            }
            _ => Ok(()),
        }
    }
}
