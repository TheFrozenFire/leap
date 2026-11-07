//! Definitional equality on values (Lean's `ExprDefEq.lean`): the reference's order of quick
//! checks, proof irrelevance, `whnfCore`, eta, projections, literals, lazy delta reduction and the
//! comparison of applications, with unfolding done by evaluation instead of substitution.
use super::{H, Head, Nbe, Sp, V, W};
use crate::env::{Hints, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Levels;
use crate::meta::defeq::LB;
use crate::meta::{Ex, MKind, R, Transparency as T};
use crate::name::Name;

fn lb(b: bool) -> LB {
    if b { LB::True } else { LB::False }
}

enum Step {
    Eq,
    Unknown,
    Cont(V, V),
    Diff,
}

impl Nbe {
    /// The trait's `isDefEq`.
    pub(crate) fn v_is_def_eq_top(&mut self, t: Expr, s: Expr) -> R<bool> {
        self.v_scope(|m| m.v_is_def_eq(V::ex(t), V::ex(s)))
    }
    /// `isDefEq` on values: unify, keeping assignments only on success.
    pub(crate) fn v_is_def_eq(&mut self, t: V, s: V) -> R<bool> {
        self.checkpoint_defeq(true, |m| m.v_defeq(t, s))
    }
    fn v_checkpoint(&mut self, f: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        self.checkpoint_defeq(true, f)
    }

    /// The term of `v` with solved metavariables instantiated, when `v` is a term.
    fn v_zonk(&mut self, v: V) -> V {
        match v.term() {
            Some(e) if self.st.ex.has_any_mvar(e) => V::ex(self.instantiate_mvars(e)),
            _ => v,
        }
    }

    pub(crate) fn v_defeq(&mut self, t: V, s: V) -> R<bool> {
        let t = self.force_thunk(t);
        let s = self.force_thunk(s);
        if self.trace_defeq && !self.v_same(t, s) {
            let (a, b) = (self.quote(t), self.quote(s));
            eprintln!("{:w$}. {} =?= {}", "", crate::pp::pp(self, a, 3), crate::pp::pp(self, b, 3), w = self.defeq_depth);
            self.defeq_depth += 1;
            let r = self.v_defeq_go(t, s);
            self.defeq_depth -= 1;
            eprintln!("{:w$}=> {:?}", "", r, w = self.defeq_depth);
            return r;
        }
        self.v_defeq_go(t, s)
    }
    fn v_defeq_go(&mut self, t: V, s: V) -> R<bool> {
        if self.v_same(t, s) {
            return Ok(true);
        }
        if !self.tick() {
            return Err(Ex::Error("isDefEq: out of fuel".into()));
        }
        // The heads, taken once for the steps below.
        let (mut ht, mut hs) = (self.hview(t), self.hview(s));
        match self.v_quick_h(t, s, ht, hs)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        match self.v_proof_irrel(t, s)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        let t2 = self.v_whnf_core_defeq(t, ht);
        let s2 = self.v_whnf_core_defeq(s, hs);
        if t2 != t || s2 != s {
            return self.v_defeq(t2, s2);
        }
        let t0 = self.v_zonk(t);
        let s0 = self.v_zonk(s);
        let tq = Some(self.quote(t0)).map(|e| self.instantiate_mvars(e));
        let sq = Some(self.quote(s0)).map(|e| self.instantiate_mvars(e));
        // As the reference, go on with the terms with solved metavariables instantiated. Instantiating
        // the arguments of an application keeps its head; other heads are taken again.
        let t2 = tq.map_or(t0, V::ex);
        let s2 = sq.map_or(s0, V::ex);
        if t2 != t && !matches!(ht, H::App(..)) {
            ht = self.hview(t2);
        }
        if s2 != s && !matches!(hs, H::App(..)) {
            hs = self.hview(s2);
        }
        let (t, s) = (t2, s2);
        let key = match (tq, sq) {
            (Some(a), Some(b)) => {
                let perm = !self.st.ex.has_any_mvar(a) && !self.st.ex.has_any_mvar(b);
                if perm {
                    if let Some(&r) = self.caches.defeq.get(&(a, b, self.transparency)) {
                        return Ok(r);
                    }
                } else if let Some(&r) = self.dq.transient.get(&(a, b)) {
                    return Ok(r);
                }
                Some((a, b, perm))
            }
            _ => None,
        };
        let np = self.postponed.len();
        let epoch = self.m.assign_epoch;
        let r = self.v_expensive(t, s, ht, hs)?;
        if np == self.postponed.len()
            && let Some((a, b, perm)) = key
        {
            if perm {
                self.m.caches.defeq.insert((a, b, self.m.transparency), r);
            } else if self.m.assign_epoch == epoch {
                // No assignment was made or undone, so the keys are still the instantiated terms.
                self.dq.transient.insert((a, b), r);
            }
        }
        Ok(r)
    }

    // Quick checks.

    fn v_quick(&mut self, t: V, s: V) -> R<LB> {
        let tw = self.hview(t);
        let sw = self.hview(s);
        self.v_quick_h(t, s, tw, sw)
    }
    fn v_quick_h(&mut self, t: V, s: V, tw: H, sw: H) -> R<LB> {
        match (&tw, &sw) {
            (H::Atom(a), H::Atom(b)) => match (self.st.get(*a), self.st.get(*b)) {
                (E::Nat(_) | E::BigNat(_) | E::Str(_), E::Nat(_) | E::BigNat(_) | E::Str(_)) => {
                    return Ok(lb(a == b));
                }
                (E::Sort(u), E::Sort(v)) => return Ok(lb(self.is_level_defeq(u, v))),
                _ => {}
            },
            (H::Bind(a, _), H::Bind(b, _)) => {
                let same_kind = matches!((self.st.get(*a), self.st.get(*b)), (E::Lam(..), E::Lam(..)) | (E::Pi(..), E::Pi(..)));
                if same_kind {
                    if self.v_same(t, s) {
                        return Ok(LB::True);
                    }
                    return Ok(lb(self.v_binding(t, s)?));
                }
            }
            (H::App(Head::FVar(x), 0), H::App(Head::FVar(y), 0)) => {
                if x == y {
                    return Ok(LB::True);
                }
                if self.fvars[*x as usize].val.is_some() || self.fvars[*y as usize].val.is_some() {
                    return Ok(LB::Undef);
                }
                return self.v_proof_irrel(t, s);
            }
            _ => {}
        }
        self.v_quick_other(t, s, tw, sw)
    }

    fn v_eta_eq(&mut self, t: V, tw: &H, s: V) -> bool {
        let H::Bind(e, env) = *tw else { return false };
        if !matches!(self.st.get(e), E::Lam(..)) {
            return false;
        }
        let te = if env == 0 { e } else { self.quote(t) };
        match self.eta_expanded(te) {
            Some(g) if g != te => match s.term() {
                Some(se) => se == g,
                None => !matches!(self.hview(s), H::Bind(..)) && self.quote(s) == g,
            },
            _ => false,
        }
    }

    fn v_quick_other(&mut self, t: V, s: V, tw: H, sw: H) -> R<LB> {
        if self.v_same(t, s) {
            return Ok(LB::True);
        }
        if self.v_eta_eq(t, &tw, s) || self.v_eta_eq(s, &sw, t) {
            return Ok(LB::True);
        }
        let tm = match tw {
            H::App(Head::MVar(m), _) => Some(m),
            _ => None,
        };
        let sm = match sw {
            H::App(Head::MVar(m), _) => Some(m),
            _ => None,
        };
        if tm.is_none() && sm.is_none() {
            return Ok(LB::Undef);
        }
        let ta1 = if tm.is_some() { self.spine(t) } else { Sp::new() };
        let sa1 = if sm.is_some() { self.spine(s) } else { Sp::new() };
        if let Some(m) = tm
            && let Some(val) = self.assignment(m)
        {
            let t2 = self.apply(V::ex(val), &ta1);
            return self.v_quick(t2, s);
        }
        if let Some(m) = sm
            && let Some(val) = self.assignment(m)
        {
            let s2 = self.apply(V::ex(val), &sa1);
            return self.v_quick(t, s2);
        }
        if let Some(m) = tm
            && let Some(t2) = self.v_expand_delayed(m, &ta1)
        {
            return self.v_quick(t2, s);
        }
        if let Some(m) = sm
            && let Some(s2) = self.v_expand_delayed(m, &sa1)
        {
            return self.v_quick(t, s2);
        }
        if let (Some(a), Some(b)) = (tm, sm)
            && a == b
        {
            return Ok(lb(self.v_mvar_self(a, &ta1, &sa1)?));
        }
        let ta = tm.is_some_and(|m| self.v_mvar_assignable(m));
        let sa = sm.is_some_and(|m| self.v_mvar_assignable(m));
        if ta && !sa {
            return Ok(lb(self.v_process_assignment2(tm.unwrap(), &ta1, s)?));
        }
        if !ta && sa {
            return Ok(lb(self.v_process_assignment2(sm.unwrap(), &sa1, t)?));
        }
        if !ta && !sa {
            return match self.v_proof_irrel(t, s)? {
                LB::Undef => {
                    if self.cfg.stuck_ex {
                        return Err(Ex::Stuck);
                    }
                    Ok(LB::False)
                }
                r => Ok(r),
            };
        }
        // Both assignable.
        let (tmv, smv) = (tm.unwrap(), sm.unwrap());
        if sa1.is_empty() && !ta1.is_empty() {
            if self.v_checkpoint(|me| me.v_process_assignment(smv, &sa1, t))? {
                return Ok(LB::True);
            }
            return Ok(lb(self.v_process_assignment(tmv, &ta1, s)?));
        }
        if self.v_checkpoint(|me| me.v_process_assignment(tmv, &ta1, s))? {
            return Ok(LB::True);
        }
        Ok(lb(self.v_process_assignment(smv, &sa1, t)?))
    }

    pub(crate) fn v_mvar_assignable(&self, m: u32) -> bool {
        self.is_assignable(m) && self.mvars[m as usize].kind != MKind::SyntheticOpaque
    }

    fn v_expand_delayed(&mut self, m: u32, sp: &[V]) -> Option<V> {
        let d = self.dassign.get(&m)?.clone();
        if let Some(r) = self.v_delayed(m, sp) {
            return Some(r);
        }
        if !self.cfg.assign_synthetic_opaque || sp.len() < d.fvars.len() {
            return None;
        }
        Some(self.mk_app(Head::MVar(d.pending), &sp[d.fvars.len()..]))
    }

    fn v_mvar_self(&mut self, m: u32, a1: &[V], a2: &[V]) -> R<bool> {
        if a1.len() != a2.len() {
            return Ok(false);
        }
        let mv = self.st.mvar(m);
        if self.v_args(mv, a1, a2)? {
            return Ok(true);
        }
        if !self.v_mvar_assignable(m) {
            return Ok(false);
        }
        let nsa = self.mvars[m as usize].num_scope_args as usize;
        if nsa == a1.len() || self.cfg.const_approx {
            let app = self.mk_app(Head::MVar(m), a1);
            let ty = self.v_infer(app)?;
            let ty = self.quote(ty);
            let lctx = self.mvars[m as usize].lctx;
            let aux = self.new_mvar_in(ty, lctx, MKind::Natural, Name::ANON);
            return self.assign_const(mv, a1.len(), aux);
        }
        Ok(false)
    }

    fn v_proof_irrel(&mut self, t: V, s: V) -> R<LB> {
        if !self.v_is_proof(t) {
            return Ok(LB::Undef);
        }
        let tt = self.v_infer(t)?;
        let st = self.v_infer(s)?;
        Ok(lb(self.v_defeq(tt, st)?))
    }

    /// `fun`/`∀` against the same binder: the domains with the first side's free variables, then
    /// the bodies.
    fn v_binding(&mut self, t: V, s: V) -> R<bool> {
        let saved = self.lctx;
        let r = (|| {
            let (mut t, mut s) = (t, s);
            let mut ds: Vec<(Expr, V)> = Vec::new();
            loop {
                let (W::Bind(a, ea), W::Bind(b, eb)) = (self.view(t), self.view(s)) else {
                    break;
                };
                let (n, bi, d1, b1, d2, b2) = match (self.st.get(a), self.st.get(b)) {
                    (E::Lam(n, bi, d1, b1), E::Lam(_, _, d2, b2)) | (E::Pi(n, bi, d1, b1), E::Pi(_, _, d2, b2)) => (n, bi, d1, b1, d2, b2),
                    _ => break,
                };
                let d1v = self.thunk(d1, ea, false);
                let d1q = self.quote(d1v);
                let d2v = self.thunk(d2, eb, false);
                let x = self.push_local_raw(n, d1q, None, bi);
                let xv = V::ex(x);
                let ea2 = self.cons(xv, ea);
                let eb2 = self.cons(xv, eb);
                ds.push((d1q, d2v));
                t = self.thunk(b1, ea2, false);
                s = self.thunk(b2, eb2, false);
            }
            for (d1q, d2v) in ds {
                if !self.v_defeq(V::ex(d1q), d2v)? {
                    return Ok(false);
                }
            }
            self.v_defeq(t, s)
        })();
        self.lctx = saved;
        r
    }

    fn v_whnf_core_defeq(&mut self, v: V, h: H) -> V {
        if !self.v_may_whnf_core(h) && !self.v_head_redex(v) {
            return v;
        }
        if matches!(h, H::Proj(..)) {
            let old = self.transparency;
            self.transparency = old.min(T::Instances);
            let r = self.v_whnf_core(v);
            self.transparency = old;
            return r;
        }
        self.v_whnf_core(v)
    }

    // The main steps.

    fn v_expensive(&mut self, t: V, s: V, ht: H, hs: H) -> R<bool> {
        // The heads decide which steps apply; each step takes them again only when it applies.
        let lam = |me: &Self, h: H| matches!(h, H::Bind(e, _) if matches!(me.st.get(e), E::Lam(..)));
        let (lt, ls) = (lam(self, ht), lam(self, hs));
        if lt && !ls {
            match self.v_eta(t, s)? {
                LB::True => return Ok(true),
                LB::False => return Ok(false),
                LB::Undef => {}
            }
        }
        if ls && !lt {
            match self.v_eta(s, t)? {
                LB::True => return Ok(true),
                LB::False => return Ok(false),
                LB::Undef => {}
            }
        }
        if (matches!(ht, H::Proj(_, _, _, 0)) || matches!(hs, H::Proj(_, _, _, 0))) && self.v_defeq_proj(t, s)? {
            return Ok(true);
        }
        if self.v_may_whnf_core(ht) || self.v_may_whnf_core(hs) || self.v_head_redex(t) || self.v_head_redex(s) {
            let t2 = self.v_whnf_core(t);
            let s2 = self.v_whnf_core(s);
            if t2 != t || s2 != s {
                return self.v_defeq(t2, s2);
            }
        }
        let nat_op = |me: &Self, h: H| matches!(h, H::App(Head::Const(c, _), _) if me.st.names.prefix(c) == me.k.nat);
        if nat_op(self, ht) || nat_op(self, hs) {
            match self.v_nat(t, s)? {
                LB::True => return Ok(true),
                LB::False => return Ok(false),
                LB::Undef => {}
            }
        }
        let numeral = |me: &Self, h: H| match h {
            H::App(Head::Const(c, _), _) => c == me.k.nat_succ || c == me.k.nat_add || c == me.k.hadd || c == me.k.of_nat || c == me.k.nat_zero,
            H::Atom(_) => true,
            _ => false,
        };
        if numeral(self, ht) || numeral(self, hs) {
            match self.v_offset(t, s)? {
                LB::True => return Ok(true),
                LB::False => return Ok(false),
                LB::Undef => {}
            }
        }
        match self.v_delta_defeq(t, s, ht, hs)? {
            LB::True => return Ok(true),
            LB::False => return Ok(false),
            LB::Undef => {}
        }
        self.v_after_delta(t, s)
    }

    /// Whether `v` is a term with a beta redex or `let` at its head.
    pub(crate) fn v_head_redex(&self, v: V) -> bool {
        v.term().is_some_and(|e| match self.st.get(e) {
            E::Let(..) => true,
            E::App(..) => matches!(self.st.get(self.st.app_fn(e)), E::Lam(..) | E::Let(..)),
            _ => false,
        })
    }

    fn v_eta(&mut self, a: V, b: V) -> R<LB> {
        let H::Bind(ae, _) = self.hview(a) else {
            return Ok(LB::Undef);
        };
        if !matches!(self.st.get(ae), E::Lam(..)) {
            return Ok(LB::Undef);
        }
        if let H::Bind(be, _) = self.hview(b)
            && matches!(self.st.get(be), E::Lam(..))
        {
            return Ok(LB::Undef);
        }
        let bt = self.v_infer(b)?;
        let bt = self.v_whnf_at(T::Default, bt);
        if let W::Bind(pe, penv) = self.view(bt)
            && let E::Pi(n, bi, d, _) = self.st.get(pe)
        {
            // `fun x : d => b x`, with `b` as the first variable of its environment.
            let d1 = self.st.lift_loose(d, 0, 1);
            let (b1, b0) = (self.st.bvar(1), self.st.bvar(0));
            let body = self.st.app(b1, b0);
            let lam = self.st.lam(n, bi, d1, body);
            let env = self.cons(b, penv);
            let b2 = self.node(super::N::Bind(lam, env));
            return Ok(lb(self.v_defeq(a, b2)?));
        }
        Ok(LB::Undef)
    }

    fn v_nat(&mut self, s: V, t: V) -> R<LB> {
        if self.v_has_fvar_or_mvar(s) || self.v_has_fvar_or_mvar(t) {
            return Ok(LB::Undef);
        }
        let s2 = self.v_reduce_nat(s);
        let t2 = self.v_reduce_nat(t);
        match (s2, t2) {
            (Some(a), Some(b)) => Ok(lb(self.v_defeq(a, b)?)),
            (Some(a), None) => Ok(lb(self.v_defeq(a, t)?)),
            (None, Some(b)) => Ok(lb(self.v_defeq(s, b)?)),
            _ => Ok(LB::Undef),
        }
    }

    fn v_eval_nat(&mut self, v: V) -> Option<u64> {
        if let Some(k) = self.v_nat_lit_value(v) {
            return Some(k);
        }
        let z = self.k.nat_zero;
        self.v_is_const(v, z).then_some(0)
    }
    fn v_mk_offset(&mut self, v: V, k: u64) -> V {
        if k == 0 {
            return v;
        }
        let lit = V::ex(self.st.nat_lit(k));
        self.mk_app(Head::Const(self.k.nat_add, Levels(0)), &[v, lit])
    }
    fn v_is_nat(&mut self, v: V) -> R<bool> {
        let ty = self.v_infer(v)?;
        let nat = V::ex(self.m.st.cnst(self.m.k.nat, &[]));
        Ok(self.new_depth(|me| me.v_defeq(ty, nat)).unwrap_or(false))
    }
    fn v_offset(&mut self, s: V, t: V) -> R<LB> {
        let so = self.v_nat_offset(s).filter(|&(_, k)| k > 0);
        let to = self.v_nat_offset(t).filter(|&(_, k)| k > 0);
        match (so, to) {
            (Some((s1, k1)), Some((t1, k2))) => {
                let (a, b) = if k1 == k2 {
                    (s1, t1)
                } else if k1 < k2 {
                    (s1, self.v_mk_offset(t1, k2 - k1))
                } else {
                    (self.v_mk_offset(s1, k1 - k2), t1)
                };
                if !self.v_is_nat(s)? {
                    return Ok(LB::Undef);
                }
                Ok(lb(self.v_defeq(a, b)?))
            }
            (Some((s1, k1)), None) => match self.v_eval_nat(t) {
                Some(v) => {
                    if !self.v_is_nat(s)? {
                        return Ok(LB::Undef);
                    }
                    if v >= k1 {
                        let lit = V::ex(self.st.nat_lit(v - k1));
                        Ok(lb(self.v_defeq(s1, lit)?))
                    } else {
                        Ok(LB::False)
                    }
                }
                None => Ok(LB::Undef),
            },
            (None, Some((t1, k2))) => match self.v_eval_nat(s) {
                Some(v) => {
                    if !self.v_is_nat(t)? {
                        return Ok(LB::Undef);
                    }
                    if v >= k2 {
                        let lit = V::ex(self.st.nat_lit(v - k2));
                        Ok(lb(self.v_defeq(lit, t1)?))
                    } else {
                        Ok(LB::False)
                    }
                }
                None => Ok(LB::Undef),
            },
            (None, None) => {
                let raw = |me: &mut Self, v: V| matches!(me.view(v), W::Atom(e) if matches!(me.st.get(e), E::Nat(_)));
                match (self.v_eval_nat(s), self.v_eval_nat(t)) {
                    (Some(a), Some(b)) if raw(self, s) || raw(self, t) => {
                        if !self.v_is_nat(s)? {
                            return Ok(LB::Undef);
                        }
                        Ok(lb(a == b))
                    }
                    _ => Ok(LB::Undef),
                }
            }
        }
    }

    // Lazy delta reduction.

    fn v_delta_candidate(&mut self, v: V) -> Option<(Name, Hints)> {
        let h = self.hview(v);
        self.v_delta_candidate_h(h)
    }
    fn v_delta_candidate_h(&mut self, h: H) -> Option<(Name, Hints)> {
        let H::App(Head::Const(c, _), _) = h else {
            return None;
        };
        self.unfoldable_value(c)?;
        match self.find(c)?.kind {
            Kind::Def { hints, .. } => Some((c, hints)),
            Kind::Thm { .. } => Some((c, Hints::Opaque)),
            _ => None,
        }
    }

    fn v_try_heuristic(&mut self, t: V, s: V) -> R<bool> {
        let (W::App(Head::Const(c, us), a1), W::App(Head::Const(_, vs), a2)) = (self.view(t), self.view(s)) else {
            return Ok(false);
        };
        if !matches!(self.find(c).map(|x| &x.kind), Some(Kind::Def { .. })) {
            return Ok(false);
        }
        if !self.is_non_trivial_regular(c) && !self.info.matchers.contains_key(&c) && !self.v_has_mvar(t) && !self.v_has_mvar(s) {
            return Ok(false);
        }
        let f = self.st.cnst_l(c, us);
        let us = self.st.lv.list_get(us).to_vec();
        let vs = self.st.lv.list_get(vs).to_vec();
        self.v_checkpoint(|me| Ok(me.v_args(f, &a1, &a2)? && me.is_levels_defeq(&us, &vs)))
    }

    fn v_unfold_both(&mut self, t: V, s: V) -> R<LB> {
        let (tw, sw) = (self.view(t), self.view(s));
        match (&tw, &sw) {
            (W::App(Head::Const(_, us), a1), W::App(Head::Const(_, vs), a2)) if a1.is_empty() && a2.is_empty() => {
                let us = self.st.lv.list_get(*us).to_vec();
                let vs = self.st.lv.list_get(*vs).to_vec();
                let save = self.save();
                if self.is_levels_defeq(&us, &vs) {
                    return Ok(LB::True);
                }
                self.restore(save);
                let (Some(t2), Some(s2)) = (self.v_unfold(t), self.v_unfold(s)) else {
                    return Ok(LB::Undef);
                };
                Ok(lb(self.v_defeq(t2, s2)?))
            }
            (W::App(_, a1), W::App(_, a2)) if !a1.is_empty() && !a2.is_empty() => {
                if self.v_try_heuristic(t, s)? {
                    return Ok(LB::True);
                }
                match self.v_unfold(t) {
                    None => match self.v_unfold(s) {
                        None => Ok(LB::Undef),
                        Some(s2) => Ok(lb(self.v_defeq(t, s2)?)),
                    },
                    Some(t2) => match self.v_unfold(s) {
                        None => Ok(lb(self.v_defeq(t2, s)?)),
                        Some(s2) => Ok(lb(self.v_defeq(t2, s2)?)),
                    },
                }
            }
            _ => Ok(LB::False),
        }
    }

    fn v_same_head(&mut self, t: V, s: V) -> bool {
        match (self.hview(t), self.hview(s)) {
            (H::App(Head::Const(a, _), _), H::App(Head::Const(b, _), _)) => a == b,
            _ => false,
        }
    }

    fn v_unfold_comparing_heads(&mut self, t: V, s: V) -> R<LB> {
        match self.v_unfold(t) {
            None => match self.v_unfold(s) {
                None => Ok(LB::Undef),
                Some(s2) => Ok(lb(self.v_defeq(t, s2)?)),
            },
            Some(t2) => {
                if self.v_same_head(t2, s) {
                    return Ok(lb(self.v_defeq(t2, s)?));
                }
                match self.v_unfold(s) {
                    None => Ok(lb(self.v_defeq(t2, s)?)),
                    Some(s2) => {
                        if self.v_same_head(t, s2) {
                            Ok(lb(self.v_defeq(t, s2)?))
                        } else {
                            Ok(lb(self.v_defeq(t2, s2)?))
                        }
                    }
                }
            }
        }
    }

    fn v_unfold_defeq(&mut self, th: Hints, sh: Hints, t: V, s: V) -> R<LB> {
        if !self.v_has_mvar(t) && !self.v_has_mvar(s) {
            if crate::meta::Meta::hints_lt(th, sh) {
                return match self.v_unfold(t) {
                    Some(t2) => Ok(lb(self.v_defeq(t2, s)?)),
                    None => self.v_unfold_comparing_heads(t, s),
                };
            }
            if crate::meta::Meta::hints_lt(sh, th) {
                return match self.v_unfold(s) {
                    Some(s2) => Ok(lb(self.v_defeq(t, s2)?)),
                    None => self.v_unfold_comparing_heads(t, s),
                };
            }
        }
        self.v_unfold_comparing_heads(t, s)
    }

    fn v_unfold_reducible(&mut self, tc: Name, th: Hints, sc: Name, sh: Hints, t: V, s: V) -> R<LB> {
        if self.transparency == T::Reducible {
            return self.v_unfold_defeq(th, sh, t, s);
        }
        let tr = self.info.red(tc) == crate::info::Red::Reducible;
        let sr = self.info.red(sc) == crate::info::Red::Reducible;
        if tr && !sr {
            return match self.v_unfold(t) {
                Some(t2) => Ok(lb(self.v_defeq(t2, s)?)),
                None => self.v_unfold_defeq(th, sh, t, s),
            };
        }
        if !tr && sr {
            return match self.v_unfold(s) {
                Some(s2) => Ok(lb(self.v_defeq(t, s2)?)),
                None => self.v_unfold_defeq(th, sh, t, s),
            };
        }
        self.v_unfold_defeq(th, sh, t, s)
    }

    fn v_packed_instance_of(&mut self, c: Name, v: V, target: Name) -> Option<V> {
        let p = *self.info.projections.get(&c)?;
        if !p.from_class {
            return None;
        }
        let v = self.v_unfold(v)?;
        let v = self.v_whnf_core(v);
        let H::App(Head::Const(c2, _), _) = self.hview(v) else {
            return None;
        };
        if c2 == target {
            return Some(v);
        }
        self.v_packed_instance_of(c2, v, target)
    }

    fn v_unfold_non_proj(&mut self, tc: Name, th: Hints, sc: Name, sh: Hints, t: V, s: V) -> R<LB> {
        if let Some(t2) = self.v_packed_instance_of(tc, t, sc) {
            return Ok(lb(self.v_defeq(t2, s)?));
        }
        if let Some(s2) = self.v_packed_instance_of(sc, s, tc) {
            return Ok(lb(self.v_defeq(t, s2)?));
        }
        let tp = self.info.projections.contains_key(&tc);
        let sp = self.info.projections.contains_key(&sc);
        match (tp, sp) {
            (true, false) => match self.v_unfold(s) {
                Some(s2) => Ok(lb(self.v_defeq(t, s2)?)),
                None => self.v_unfold_defeq(th, sh, t, s),
            },
            (false, true) => match self.v_unfold(t) {
                Some(t2) => Ok(lb(self.v_defeq(t2, s)?)),
                None => self.v_unfold_defeq(th, sh, t, s),
            },
            _ => self.v_unfold_reducible(tc, th, sc, sh, t, s),
        }
    }

    fn v_delta_defeq(&mut self, t: V, s: V, ht: H, hs: H) -> R<LB> {
        let ti = self.v_delta_candidate_h(ht);
        let si = self.v_delta_candidate_h(hs);
        match (ti, si) {
            (None, None) => Ok(LB::Undef),
            (Some(_), None) => match self.v_unfold(t) {
                Some(t2) => Ok(lb(self.v_defeq(t2, s)?)),
                None => Ok(LB::Undef),
            },
            (None, Some(_)) => match self.v_unfold(s) {
                Some(s2) => Ok(lb(self.v_defeq(t, s2)?)),
                None => Ok(LB::Undef),
            },
            (Some((tc, th)), Some((sc, sh))) => {
                if tc == sc {
                    self.v_unfold_both(t, s)
                } else {
                    self.v_unfold_non_proj(tc, th, sc, sh, t, s)
                }
            }
        }
    }

    fn v_delta_step(&mut self, t: V, s: V) -> R<Step> {
        let ti = self.v_delta_candidate(t);
        let si = self.v_delta_candidate(s);
        let k = |me: &mut Self, t: V, s: V| -> R<Step> {
            let t = me.v_whnf_core(t);
            let s = me.v_whnf_core(s);
            Ok(match me.v_quick(t, s)? {
                LB::True => Step::Eq,
                LB::False => Step::Diff,
                LB::Undef => Step::Cont(t, s),
            })
        };
        match (ti, si) {
            (None, None) => Ok(Step::Unknown),
            (Some(_), None) => match self.v_unfold(t) {
                Some(t2) => k(self, t2, s),
                None => Ok(Step::Unknown),
            },
            (None, Some(_)) => match self.v_unfold(s) {
                Some(s2) => k(self, t, s2),
                None => Ok(Step::Unknown),
            },
            (Some((tc, th)), Some((sc, sh))) => {
                if crate::meta::Meta::hints_lt(th, sh) {
                    match self.v_unfold(t) {
                        Some(t2) => k(self, t2, s),
                        None => Ok(Step::Unknown),
                    }
                } else if crate::meta::Meta::hints_lt(sh, th) {
                    match self.v_unfold(s) {
                        Some(s2) => k(self, t, s2),
                        None => Ok(Step::Unknown),
                    }
                } else if tc == sc && self.v_is_app(t) && self.v_is_app(s) && self.v_try_heuristic(t, s)? {
                    Ok(Step::Eq)
                } else {
                    match self.v_unfold(t) {
                        None => match self.v_unfold(s) {
                            None => Ok(Step::Unknown),
                            Some(s2) => k(self, t, s2),
                        },
                        Some(t2) => match self.v_unfold(s) {
                            None => k(self, t2, s),
                            Some(s2) => k(self, t2, s2),
                        },
                    }
                }
            }
        }
    }
    fn v_is_app(&mut self, v: V) -> bool {
        match self.hview(v) {
            H::App(_, n) | H::Proj(_, _, _, n) => n > 0,
            _ => false,
        }
    }

    // Projections.

    fn v_proj_delta(&mut self, a: V, b: V, i: u32) -> R<bool> {
        let mut t = self.v_whnf_core(a);
        let mut s = self.v_whnf_core(b);
        if self.v_quick(t, s)? == LB::True {
            return Ok(true);
        }
        loop {
            match self.v_delta_step(t, s)? {
                Step::Cont(a, b) => {
                    t = a;
                    s = b;
                }
                Step::Eq => return Ok(true),
                Step::Unknown | Step::Diff => {
                    return match (self.v_project(t, i), self.v_project(s, i)) {
                        (Some(x), Some(y)) => self.v_defeq(x, y),
                        _ => self.v_defeq(t, s),
                    };
                }
            }
        }
    }

    fn v_defeq_proj(&mut self, t: V, s: V) -> R<bool> {
        match (self.hview(t), self.hview(s)) {
            (H::Proj(m, i, a, 0), H::Proj(n, j, b, 0)) => {
                let from_class = self.info.is_class(m);
                let go = |me: &mut Self| -> R<bool> {
                    if me.cfg.in_tc {
                        Ok(i == j && m == n && me.v_defeq(a, b)?)
                    } else if i == j && m == n {
                        me.v_proj_delta(a, b, i)
                    } else {
                        Ok(false)
                    }
                };
                if from_class { self.with_at_least(T::Implicit, go) } else { go(self) }
            }
            (H::Proj(sn, 0, x, 0), _) => self.v_defeq_singleton(sn, x, s),
            (_, H::Proj(sn, 0, x, 0)) => self.v_defeq_singleton(sn, x, t),
            _ => Ok(false),
        }
    }

    fn v_defeq_singleton(&mut self, sn: Name, x: V, v: V) -> R<bool> {
        if self.info.is_class(sn) {
            return Ok(false);
        }
        let Some((ctor, _, nf)) = self.is_structure_like(sn) else {
            return Ok(false);
        };
        if nf != 1 {
            return Ok(false);
        }
        let xt = self.v_infer(x)?;
        let xt = self.v_whnf(xt);
        let W::App(Head::Const(c, us), xargs) = self.view(xt) else {
            return Ok(false);
        };
        if c != sn {
            return Ok(false);
        }
        let x = self.v_whnf(x);
        let W::App(Head::MVar(m), xsp) = self.view(x) else {
            return Ok(false);
        };
        if !self.v_mvar_assignable(m) {
            return Ok(false);
        }
        let mut args: Sp = xargs;
        args.push(v);
        let app = self.mk_app(Head::Const(ctor, us), &args);
        self.v_process_assignment2(m, &xsp, app)
    }

    // After lazy delta reduction.

    fn v_after_delta(&mut self, t: V, s: V) -> R<bool> {
        if self.v_eta_struct(t, s)? || self.v_eta_struct(s, t)? {
            return Ok(true);
        }
        let (tw, sw) = (self.view(t), self.view(s));
        match (&tw, &sw) {
            (W::App(Head::Const(c, us), a1), W::App(Head::Const(d, vs), a2)) if a1.is_empty() && a2.is_empty() => {
                if c == d {
                    let us = self.st.lv.list_get(*us).to_vec();
                    let vs = self.st.lv.list_get(*vs).to_vec();
                    Ok(self.is_levels_defeq(&us, &vs))
                } else {
                    Ok(false)
                }
            }
            _ if self.app_like(&tw) && self.app_like(&sw) => {
                if self.v_defeq_app(t, s, tw, sw)? {
                    return Ok(true);
                }
                self.v_app_fallback(t, s)
            }
            _ => match self.v_late_special(t, s)? {
                LB::True => Ok(true),
                LB::False => Ok(false),
                LB::Undef => self.v_on_failure(t, s),
            },
        }
    }
    fn app_like(&self, w: &W) -> bool {
        match w {
            W::App(_, sp) | W::Proj(_, _, _, sp) => !sp.is_empty(),
            _ => false,
        }
    }
    /// The head of an application, as a value and as a term, and its arguments.
    fn app_parts(&mut self, w: W) -> (V, Expr, Sp) {
        match w {
            W::App(h, sp) => {
                let f = self.head_expr(h);
                (V::ex(f), f, sp)
            }
            W::Proj(s, i, x, sp) => {
                let p = self.mk_proj(s, i, x, &[]);
                let pq = self.quote(p);
                (p, pq, sp)
            }
            _ => unreachable!(),
        }
    }

    fn v_defeq_app(&mut self, _t: V, _s: V, tw: W, sw: W) -> R<bool> {
        if let (W::App(Head::Const(c, us), a1), W::App(Head::Const(d, vs), a2)) = (&tw, &sw)
            && c == d
        {
            let f = self.st.cnst_l(*c, *us);
            let us = self.st.lv.list_get(*us).to_vec();
            let vs = self.st.lv.list_get(*vs).to_vec();
            let (a1, a2) = (a1.clone(), a2.clone());
            return self.v_checkpoint(|me| Ok(me.v_args(f, &a1, &a2)? && me.is_levels_defeq(&us, &vs)));
        }
        let (h1, f1, a1) = self.app_parts(tw);
        let (h2, _, a2) = self.app_parts(sw);
        self.v_checkpoint(|me| Ok(me.v_defeq(h1, h2)? && me.v_args(f1, &a1, &a2)?))
    }

    /// The arguments of `f`: explicit ones first, implicit ones after at `.implicit` transparency
    /// (instance arguments synthesized first if pending), higher-order output parameters last.
    pub(crate) fn v_args(&mut self, f: Expr, a1: &[V], a2: &[V]) -> R<bool> {
        if a1.len() != a2.len() {
            return Ok(false);
        }
        let fi = self.fun_info(f, a1.len());
        let mut post_impl: smallvec::SmallVec<[usize; 8]> = smallvec::SmallVec::new();
        let mut post_ho: smallvec::SmallVec<[usize; 4]> = smallvec::SmallVec::new();
        for (i, info) in fi.iter().enumerate() {
            let (x, y) = (a1[i], a2[i]);
            if info.dep_ho_out || info.ho_out {
                post_ho.push(i);
            } else if info.bi.is_explicit() {
                if info.is_prop && !self.v_abstracted_mvar(x) && !self.v_abstracted_mvar(y) {
                    continue;
                }
                if !self.v_defeq(x, y)? {
                    return Ok(false);
                }
            } else if self.v_eta_mvar(x) || self.v_eta_mvar(y) {
                let ok = if self.opts.respect_transparency { self.with_at_least(T::Implicit, |m| m.v_defeq(x, y))? } else { self.v_defeq(x, y)? };
                if !ok {
                    return Ok(false);
                }
            } else {
                if info.is_prop && !self.v_abstracted_mvar(x) && !self.v_abstracted_mvar(y) {
                    continue;
                }
                post_impl.push(i);
            }
        }
        for i in fi.len()..a1.len() {
            if !self.v_defeq(a1[i], a2[i])? {
                return Ok(false);
            }
        }
        for i in post_impl {
            let (x, y) = (a1[i], a2[i]);
            if fi[i].bi == BI::Inst {
                self.v_try_synth_pending(x)?;
                self.v_try_synth_pending(y)?;
            }
            let t = if self.opts.respect_transparency { T::Implicit } else { T::Default };
            if !self.with_at_least(t, |m| m.v_defeq(x, y))? {
                return Ok(false);
            }
        }
        for i in post_ho {
            let (x, y) = (a1[i], a2[i]);
            let ok = if self.opts.respect_transparency {
                self.with_at_least(T::Implicit, |m| m.v_defeq(x, y))?
            } else if fi[i].is_inst {
                self.with_at_least(T::Default, |m| m.v_defeq(x, y))?
            } else {
                self.v_defeq(x, y)?
            };
            if !ok {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lean's `isAbstractedUnassignedMVar`: `fun xs => ?m ys` with `?m` assignable.
    pub(crate) fn v_abstracted_mvar(&mut self, v: V) -> bool {
        if let Some(e) = v.term() {
            return self.is_abstracted_unassigned_mvar(e);
        }
        match self.view(v) {
            W::App(Head::MVar(m), _) => self.is_assignable(m) && self.mvars[m as usize].kind != MKind::SyntheticOpaque && !self.is_assigned(m),
            W::Bind(e, env) if matches!(self.st.get(e), E::Lam(..)) => {
                let mut b = e;
                let mut k = 0;
                while let E::Lam(_, _, _, body) = self.st.get(b) {
                    b = body;
                    k += 1;
                }
                let f = self.st.app_fn(b);
                match self.st.get(f) {
                    E::MVar(_) => self.is_abstracted_unassigned_mvar(f),
                    E::BVar(i) if i >= k => {
                        let x = self.lookup(env, i - k);
                        self.v_abstracted_mvar(x)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
    /// Lean's `isEtaUnassignedMVar`: `?m` or an eta-expansion of it, with `?m` assignable.
    fn v_eta_mvar(&mut self, v: V) -> bool {
        if let Some(e) = v.term() {
            return self.is_eta_unassigned_mvar(e);
        }
        match self.view(v) {
            W::App(Head::MVar(m), sp) if sp.is_empty() => self.is_assignable(m) && self.mvars[m as usize].kind != MKind::SyntheticOpaque && !self.is_assigned(m),
            W::Bind(e, _) if matches!(self.st.get(e), E::Lam(..)) => {
                let q = self.quote(v);
                self.is_eta_unassigned_mvar(q)
            }
            _ => false,
        }
    }

    fn v_eta_struct(&mut self, a: V, b: V) -> R<bool> {
        let H::App(Head::Const(c, _), _) = self.hview(b) else {
            return Ok(false);
        };
        let Some(Kind::Ctor { induct, nparams, nfields, .. }) = self.find(c).map(|x| x.kind.clone()) else {
            return Ok(false);
        };
        let bargs = self.spine(b);
        if let H::App(Head::Const(ac, _), _) = self.hview(a)
            && matches!(self.find(ac).map(|x| &x.kind), Some(Kind::Ctor { .. }))
        {
            return Ok(false);
        }
        if (nparams + nfields) as usize != bargs.len() {
            return Ok(false);
        }
        if self.is_structure_like(induct).is_none() {
            return Ok(false);
        }
        let at = self.v_infer(a)?;
        let bt = self.v_infer(b)?;
        if !self.v_defeq(at, bt)? {
            return Ok(false);
        }
        self.v_checkpoint(|me| {
            for i in nparams as usize..bargs.len() {
                let j = (i - nparams as usize) as u32;
                let proj = me.mk_proj(induct, j, a, &[]);
                if me.v_is_proof(proj) && !me.v_abstracted_mvar(bargs[i]) {
                    continue;
                }
                if !me.v_defeq(proj, bargs[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    fn v_unit_like(&mut self, t: V, s: V) -> R<bool> {
        let tt = self.v_infer(t)?;
        let tt = self.v_whnf(tt);
        let H::App(Head::Const(c, _), _) = self.hview(tt) else {
            return Ok(false);
        };
        let Some((_, _, nf)) = self.is_structure_like(c) else {
            return Ok(false);
        };
        if nf != 0 {
            return Ok(false);
        }
        let st = self.v_infer(s)?;
        self.v_defeq(tt, st)
    }

    fn v_unfold_proj_inst_any(&mut self, v: V) -> Option<V> {
        let H::App(Head::Const(c, us), _) = self.hview(v) else {
            return None;
        };
        if !self.is_proj_inst(c) {
            return None;
        }
        let sp = self.spine(v);
        self.v_unfold_proj_inst(c, us, &sp)
    }

    fn v_late_special(&mut self, t: V, s: V) -> R<LB> {
        if matches!(self.transparency, T::Instances | T::Implicit) {
            let t2 = self.v_unfold_proj_inst_any(t);
            let s2 = self.v_unfold_proj_inst_any(s);
            if t2.is_some() || s2.is_some() {
                return Ok(lb(self.v_defeq(t2.unwrap_or(t), s2.unwrap_or(s))?));
            }
        }
        Ok(if self.v_unit_like(t, s)? { LB::True } else { LB::Undef })
    }

    fn v_unstuck(&mut self, v: V) -> R<bool> {
        if let Some(m) = self.v_get_stuck_mvar(v) {
            if self.synth_pending(m)? {
                return Ok(true);
            }
            if self.cfg.stuck_ex && self.mvars[m as usize].depth < self.depth {
                return Err(Ex::Stuck);
            }
        }
        Ok(false)
    }

    fn v_on_failure(&mut self, t: V, s: V) -> R<bool> {
        if self.v_unstuck(t)? {
            return self.v_defeq(t, s);
        }
        if self.v_unstuck(s)? {
            return self.v_defeq(t, s);
        }
        Ok(false)
    }

    fn v_app_fallback(&mut self, t: V, s: V) -> R<bool> {
        let saved = self.save();
        let r = match self.v_on_failure(t, s) {
            Ok(b) => Some(b),
            Err(Ex::Stuck) => {
                self.restore(saved);
                None
            }
            Err(e) => return Err(e),
        };
        if r == Some(true) {
            return Ok(true);
        }
        if self.v_late_special(t, s)? == LB::True {
            return Ok(true);
        }
        if r.is_none() {
            return Err(Ex::Stuck);
        }
        Ok(false)
    }
}
