//! Weak head normalization on values (Lean's `whnfCore`, `unfoldDefinition?` and `whnf`).
use super::{H, Head, Nbe, Sp, V, W};
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::info::Red;
use crate::level::{Level, Levels};
use crate::meta::Transparency as T;
use crate::name::Name;
use num_bigint::BigUint;
use num_traits::ToPrimitive;

pub(crate) enum MatchV {
    Reduced(V),
    Stuck,
    Partial,
    NotMatcher,
}

impl Nbe {
    /// `whnfCore`: beta, zeta, solved metavariables, let-variables, matchers, recursors, quotients
    /// and projections, no delta.
    pub(crate) fn v_whnf_core(&mut self, v: V) -> V {
        let mut v = v;
        loop {
            v = self.whnf_redex(v);
            // Only these heads reduce: the spine is made for them alone.
            let h = self.hview(v);
            if !self.v_may_whnf_core(h) {
                return v;
            }
            match self.view(v) {
                W::App(Head::MVar(m), sp) => {
                    if let Some(val) = self.assignment(m) {
                        v = self.apply(V::ex(val), &sp);
                        continue;
                    }
                    match self.v_delayed(m, &sp) {
                        Some(r) => v = r,
                        None => return v,
                    }
                }
                W::App(Head::FVar(x), sp) => match self.fvars[x as usize].val {
                    Some(val) if !self.fvars[x as usize].nondep => v = self.apply(V::ex(val), &sp),
                    _ => return v,
                },
                W::App(Head::Const(c, us), sp) if !sp.is_empty() => match self.v_reduce_const(c, us, &sp) {
                    Some(r) => v = r,
                    None => return v,
                },
                W::Proj(_, i, x, sp) => {
                    let xw = self.v_whnf(x);
                    match self.v_project(xw, i) {
                        Some(f) => v = self.apply(f, &sp),
                        None => return v,
                    }
                }
                _ => return v,
            }
        }
    }

    /// Whether `whnf` may change a value with head `h` (one whose head is no redex): `whnfCore`, a
    /// delta step or `Nat` literal arithmetic.
    pub(crate) fn v_may_whnf(&mut self, h: H) -> bool {
        if self.v_may_whnf_core(h) {
            return true;
        }
        match h {
            H::App(Head::Const(c, _), _) => {
                self.unfoldable_value(c).is_some()
                    || (matches!(self.transparency, T::Instances | T::Implicit) && self.is_proj_inst(c))
                    || self.st.names.prefix(c) == self.k.nat
            }
            _ => false,
        }
    }
    /// Whether `whnfCore` may reduce a value with head `h` (one whose head is no redex).
    pub(crate) fn v_may_whnf_core(&mut self, h: H) -> bool {
        match h {
            H::App(Head::MVar(_), _) | H::Proj(..) => true,
            H::App(Head::FVar(x), _) => self.fvars[x as usize].val.is_some() && !self.fvars[x as usize].nondep,
            H::App(Head::Const(c, _), n) => n > 0 && self.v_whnf_core_head(c),
            _ => false,
        }
    }
    /// Whether `whnfCore` may reduce an application of `c`: a matcher, recursor, quotient
    /// operation or auxiliary recursor.
    /// It only routes to the reduction, which looks the constant up, so it reads the declaration's
    /// auxiliary constants and the environment directly; it is memoized for the declaration, whose
    /// auxiliary constants may shadow others.
    fn v_whnf_core_head(&mut self, c: Name) -> bool {
        const BITS: u32 = 12;
        if self.a.core_heads.is_empty() {
            self.a.core_heads = vec![(u32::MAX, 0, false); 1 << BITS];
        }
        let slot = (c.0.wrapping_mul(0x9E37_79B9) >> (32 - BITS)) as usize;
        let (k, d, r) = self.a.core_heads[slot];
        if k == c.0 && d == self.a.decl {
            return r;
        }
        let r = self.info.matchers.contains_key(&c)
            || self.info.aux_recursors.contains(&c)
            || matches!(self.aux_const(c).or_else(|| self.env.get(c)).map(|ci| &ci.kind), Some(Kind::Rec { .. } | Kind::Quot(_)));
        self.a.core_heads[slot] = (c.0, self.a.decl, r);
        r
    }

    /// A delayed assignment applied to enough arguments, once its pending metavariable is solved.
    pub(crate) fn v_delayed(&mut self, m: u32, sp: &[V]) -> Option<V> {
        let d = self.dassign.get(&m)?.clone();
        if d.fvars.len() > sp.len() {
            return None;
        }
        let pend = self.st.mvar(d.pending);
        let val = self.instantiate_mvars(pend);
        if self.st.has_mvar(val) {
            return None;
        }
        let body = self.m.abstract_fvars_newer(val, &d.fvars);
        let mut env = 0;
        for &a in &sp[..d.fvars.len()] {
            env = self.cons(a, env);
        }
        let r = self.eval(body, env);
        Some(self.apply(r, &sp[d.fvars.len()..]))
    }

    /// The `whnfCore` step of a constant applied to `sp`.
    fn v_reduce_const(&mut self, c: Name, us: Levels, sp: &[V]) -> Option<V> {
        if self.info.matchers.contains_key(&c) {
            return match self.v_reduce_matcher(c, us, sp) {
                MatchV::Reduced(r) => Some(r),
                MatchV::Partial | MatchV::Stuck => None,
                MatchV::NotMatcher => self.v_reduce_const_kind(c, us, sp),
            };
        }
        self.v_reduce_const_kind(c, us, sp)
    }
    fn v_reduce_const_kind(&mut self, c: Name, us: Levels, sp: &[V]) -> Option<V> {
        let ci = self.find(c)?;
        match &ci.kind {
            Kind::Rec { .. } => self.v_reduce_rec(c, us, sp),
            Kind::Quot(k) => {
                let k = *k;
                self.v_reduce_quot(k, sp)
            }
            Kind::Def { .. } if self.info.aux_recursors.contains(&c) => self.v_delta(c, us, sp),
            _ => None,
        }
    }

    /// The value of `c` applied to `sp`.
    /// Universe levels with metavariables are seldom unfolded twice, so instantiating the value with
    /// them is wasted: the levels and the arguments go in in one pass, cached by the application, as the
    /// reference's `delta_beta`.
    pub(crate) fn v_delta(&mut self, c: Name, us: Levels, sp: &[V]) -> Option<V> {
        if self.st.lv.list_flags(us) & crate::level::HAS_MVAR != 0 && sp.iter().all(|&a| self.vflags(a) & super::VF_ALT == 0) {
            let args: smallvec::SmallVec<[Expr; 8]> = sp.iter().map(|&a| self.quote(a)).collect();
            let f = self.st.cnst_l(c, us);
            let app = self.st.apps(f, &args);
            return self.delta_beta(c, us, &args, app).map(V::ex);
        }
        let val = self.instantiate_value(c, us)?;
        Some(self.apply(V::ex(val), sp))
    }

    /// Field `i` of a constructor application (a literal counts as one).
    pub(crate) fn v_project(&mut self, v: V, i: u32) -> Option<V> {
        match self.hview(v) {
            H::App(Head::Const(c, _), _) => {
                let Kind::Ctor { nparams, .. } = self.find(c)?.kind else {
                    return None;
                };
                self.spine(v).get((nparams + i) as usize).copied()
            }
            H::Atom(e) => {
                let e2 = self.to_ctor_if_lit(e);
                if e2 == e {
                    return None;
                }
                self.v_project(V::ex(e2), i)
            }
            _ => None,
        }
    }

    fn v_reduce_rec(&mut self, rec: Name, us: Levels, sp: &[V]) -> Option<V> {
        let ci = self.find(rec)?;
        let Kind::Rec { nparams, nindices, nmotives, nminors, k, ref all, .. } = ci.kind else {
            return None;
        };
        let nlp = ci.lparams.len();
        let all = all.clone();
        let major_idx = (nparams + nmotives + nminors + nindices) as usize;
        if major_idx >= sp.len() || self.st.lv.list_get(us).len() != nlp {
            return None;
        }
        let induct = self.rec_major_induct(rec, &all);
        let mut major = sp[major_idx];
        let wf = rec == self.k.acc_rec || rec == self.k.wf_rec;
        major = if wf && self.transparency == T::Default { self.with_transparency(T::All, |m| m.v_whnf(major)) } else { self.v_whnf(major) };
        if k {
            major = self.v_to_ctor_when_k(nparams, induct, major);
        }
        major = self.v_to_ctor_if_lit(major);
        major = self.v_cleanup_nat_offset(major);
        if let Some(ind) = induct {
            major = self.v_to_ctor_when_structure(ind, major);
        }
        let W::App(Head::Const(ctor, _), margs) = self.view(major) else {
            return None;
        };
        let ci = self.find(rec)?;
        let Kind::Rec { ref rules, .. } = ci.kind else {
            return None;
        };
        let rule = rules.iter().find(|r| r.ctor == ctor)?.clone();
        let rhs = match self.a.rhs.get(&(rule.rhs, us)) {
            Some(&r) => r,
            None => {
                let ps = self.find(rec)?.lparams.clone();
                let usv: Vec<Level> = self.st.lv.list_get(us).to_vec();
                let r = self.st.instantiate_lparams(rule.rhs, &ps, &usv);
                self.a.rhs.insert((rule.rhs, us), r);
                r
            }
        };
        let pre = (nparams + nmotives + nminors) as usize;
        let np = margs.len().checked_sub(rule.nfields as usize)?;
        let mut args: Sp = Sp::from_slice(&sp[..pre]);
        args.extend_from_slice(&margs[np..]);
        args.extend_from_slice(&sp[major_idx + 1..]);
        Some(self.apply(V::ex(rhs), &args))
    }

    fn v_to_ctor_if_lit(&mut self, v: V) -> V {
        match self.hview(v) {
            H::Atom(e) => {
                let e2 = self.to_ctor_if_lit(e);
                if e2 == e { v } else { V::ex(e2) }
            }
            _ => v,
        }
    }

    /// `n + k` with a literal `k > 0` as `Nat.succ (n + (k-1))`.
    fn v_cleanup_nat_offset(&mut self, v: V) -> V {
        let Some((a, k)) = self.v_nat_offset(v) else {
            return v;
        };
        if k == 0 {
            return v;
        }
        let succ = Head::Const(self.k.nat_succ, Levels(0));
        let inner = if k == 1 {
            a
        } else {
            let lit = V::ex(self.st.nat_lit(k - 1));
            self.mk_app(Head::Const(self.k.nat_add, Levels(0)), &[a, lit])
        };
        self.mk_app(succ, &[inner])
    }

    /// `v` as `a + k` for a literal `k` (`Nat.succ`, `Nat.add`, `HAdd.hAdd` on `Nat`).
    pub(crate) fn v_nat_offset(&mut self, v: V) -> Option<(V, u64)> {
        let H::App(Head::Const(c, _), _) = self.hview(v) else {
            return None;
        };
        if c != self.k.nat_succ && c != self.k.nat_add && c != self.k.hadd {
            return None;
        }
        let sp = self.spine(v);
        if c == self.k.nat_succ && sp.len() == 1 {
            let (a, k) = self.v_nat_offset(sp[0]).unwrap_or((sp[0], 0));
            return Some((a, k + 1));
        }
        let (a, b) = if c == self.k.nat_add && sp.len() == 2 {
            (sp[0], sp[1])
        } else if c == self.k.hadd && sp.len() == 6 {
            if !self.v_is_const(sp[0], self.k.nat) {
                return None;
            }
            (sp[4], sp[5])
        } else {
            return None;
        };
        let k = self.v_nat_lit_value(b)?;
        let (a2, k2) = self.v_nat_offset(a).unwrap_or((a, 0));
        Some((a2, k2 + k))
    }
    pub(crate) fn v_is_const(&mut self, v: V, n: Name) -> bool {
        matches!(self.hview(v), H::App(Head::Const(c, _), 0) if c == n)
    }
    /// A raw literal or `OfNat.ofNat Nat k _`.
    pub(crate) fn v_nat_lit_value(&mut self, v: V) -> Option<u64> {
        match self.hview(v) {
            H::Atom(e) => match self.st.get(e) {
                E::Nat(k) => Some(k),
                _ => None,
            },
            H::App(Head::Const(c, _), 3) if c == self.k.of_nat => {
                let x = self.spine(v)[1];
                match self.hview(x) {
                    H::Atom(e) => match self.st.get(e) {
                        E::Nat(k) => Some(k),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn v_to_ctor_when_k(&mut self, nparams: u32, induct: Option<Name>, major: V) -> V {
        let Ok(t) = self.v_infer(major) else {
            return major;
        };
        let t = self.v_whnf(t);
        let W::App(Head::Const(d, us), targs) = self.view(t) else {
            return major;
        };
        if Some(d) != induct {
            return major;
        }
        if targs[nparams as usize..].iter().any(|&a| self.v_has_mvar(a)) {
            return major;
        }
        let Some(Kind::Induct { ctors, .. }) = self.find(d).map(|c| c.kind.clone()) else {
            return major;
        };
        let Some(&ctor) = ctors.first() else {
            return major;
        };
        let new = self.mk_app(Head::Const(ctor, us), &targs[..nparams as usize]);
        let Ok(nt) = self.v_infer(new) else {
            return major;
        };
        let ok = self.with_transparency(self.transparency.max(T::Default), |m| m.new_depth(|m| m.v_is_def_eq(t, nt)));
        if ok.unwrap_or(false) { new } else { major }
    }

    pub(crate) fn v_is_ctor_app(&mut self, v: V) -> Option<Name> {
        match self.hview(v) {
            H::Atom(e) => match self.st.get(e) {
                E::Nat(k) => Some(if k == 0 { self.k.nat_zero } else { self.k.nat_succ }),
                E::BigNat(_) => Some(self.k.nat_succ),
                _ => None,
            },
            H::App(Head::Const(c, _), n) => {
                let Kind::Ctor { nparams, nfields, .. } = self.find(c)?.kind else {
                    return None;
                };
                (n == nparams + nfields).then_some(c)
            }
            _ => None,
        }
    }

    fn v_to_ctor_when_structure(&mut self, ind: Name, major: V) -> V {
        let Some((ctor, nparams, nfields)) = self.is_structure_like(ind) else {
            return major;
        };
        if self.v_is_ctor_app(major).is_some() {
            return major;
        }
        let Ok(t) = self.v_infer(major) else {
            return major;
        };
        let t = self.v_whnf(t);
        let W::App(Head::Const(d, us), targs) = self.view(t) else {
            return major;
        };
        if d != ind {
            return major;
        }
        if let Ok(tt) = self.v_infer(t) {
            let tt = self.with_transparency(T::Default, |m| m.v_whnf(tt));
            if let W::Atom(e) = self.view(tt)
                && let E::Sort(l) = self.st.get(e)
                && l == Level(0)
            {
                return major;
            }
        }
        let mut args: Sp = Sp::from_slice(&targs[..nparams as usize]);
        for i in 0..nfields {
            args.push(self.mk_proj(ind, i, major, &[]));
        }
        self.mk_app(Head::Const(ctor, us), &args)
    }

    fn v_reduce_quot(&mut self, kind: u8, sp: &[V]) -> Option<V> {
        let (major_pos, arg_pos) = match kind {
            2 => (5, 3),
            3 => (4, 3),
            _ => return None,
        };
        if major_pos >= sp.len() {
            return None;
        }
        let major = self.v_whnf(sp[major_pos]);
        let W::App(Head::Const(c, _), margs) = self.view(major) else {
            return None;
        };
        if !matches!(self.find(c)?.kind, Kind::Quot(1)) || margs.len() != 3 {
            return None;
        }
        let mut args: Sp = Sp::new();
        args.push(margs[2]);
        args.extend_from_slice(&sp[major_pos + 1..]);
        Some(self.apply(sp[arg_pos], &args))
    }

    /// Lean's `reduceMatcher?`: the matcher's body applied to markers for its alternatives, reduced at
    /// default transparency until an alternative is at the head.
    pub(crate) fn v_reduce_matcher(&mut self, c: Name, us: Levels, sp: &[V]) -> MatchV {
        let Some(mi) = self.info.matchers.get(&c) else {
            return MatchV::NotMatcher;
        };
        if self.is_hidden(c) {
            return MatchV::NotMatcher;
        }
        let prefix = (mi.num_params + 1 + mi.num_discrs) as usize;
        let nalts = mi.alt_num_params.len();
        if sp.len() < prefix + nalts {
            return MatchV::Partial;
        }
        let Some(mut fv) = self.instantiate_value(c, us) else {
            return MatchV::NotMatcher;
        };
        if matches!(self.transparency, T::Reducible | T::Instances | T::Implicit) {
            fv = match self.a.dite.get(&fv) {
                Some(&r) => r,
                None => {
                    let r = self.unfold_nested_dite(fv);
                    self.a.dite.insert(fv, r);
                    r
                }
            };
        }
        let aux = self.apply(V::ex(fv), &sp[..prefix]);
        let set = self.a.alt_sets.len() as u32;
        self.a.used = true;
        self.a.alt_sets.push((aux, nalts as u32, None));
        let base = self.a.alts.len() as u32;
        let mut alts: Sp = Sp::new();
        for j in 0..nalts {
            self.a.alts.push((set, j as u32));
            alts.push(self.mk_app(Head::Alt(base + j as u32), &[]));
        }
        let app = self.apply(aux, &alts);
        // Lean's `whnfMatcher`: below default transparency, the transparency stays and
        // `canUnfoldAtMatcher` also unfolds (`at_matcher`).
        let old = self.at_matcher;
        self.at_matcher = matches!(self.transparency, T::Reducible | T::Instances | T::Implicit);
        let r = self.v_whnf(app);
        self.at_matcher = old;
        if let W::App(Head::Alt(a), rargs) = self.view(r) {
            let j = a.wrapping_sub(base) as usize;
            if j < nalts {
                let mut all: Sp = rargs;
                all.extend_from_slice(&sp[prefix + nalts..]);
                return MatchV::Reduced(self.apply(sp[prefix + j], &all));
            }
        }
        MatchV::Stuck
    }

    /// `whnf`: `whnfCore`, literal arithmetic and delta steps.
    pub(crate) fn v_whnf(&mut self, v: V) -> V {
        // Match reduction's unfolding predicate bypasses the caches, which are by transparency.
        if self.at_matcher {
            return self.v_whnf_go(v);
        }
        if let Some(e) = v.term()
            && !self.st.has_mvar(e)
        {
            let key = (e, self.transparency);
            if let Some(&r) = self.caches.whnf.get(&key) {
                return V::ex(r);
            }
            let r = self.v_whnf_go(v);
            let q = self.quote(r);
            self.caches.whnf.insert(key, q);
            return V::ex(q);
        }
        // Other values: memoized for the arena's lifetime, in the assignment epoch when metavariables
        // may occur.
        let key = (v.0, self.transparency);
        let epoch = if self.vflags(v) & super::VF_MVAR != 0 { self.assign_epoch } else { 0 };
        if let Some(&(r, ep)) = self.a.whnf.get(&key)
            && ep == epoch
        {
            return r;
        }
        let r = self.v_whnf_go(v);
        self.a.used = true;
        self.a.whnf.insert(key, (r, epoch));
        r
    }
    fn v_whnf_go(&mut self, v: V) -> V {
        let mut v = v;
        loop {
            if !self.tick() {
                return v;
            }
            v = self.v_whnf_core(v);
            if let Some(r) = self.v_reduce_nat(v) {
                return r;
            }
            // Unfolding takes no cache by term here: quoting each step for its key costs more than
            // the hits save. An unfolded term goes through the caches by term, as the reference's
            // `whnf` recursion, so chains of unfoldings that meet share their rest.
            match self.v_unfold_go(v) {
                Some(v2) if v2.term().is_some() => return self.v_whnf(v2),
                Some(v2) => v = v2,
                None => return v,
            }
        }
    }
    pub(crate) fn v_whnf_at(&mut self, t: T, v: V) -> V {
        self.with_transparency(t, |m| m.v_whnf(v))
    }

    /// One delta step (Lean's `unfoldDefinition?`).
    pub(crate) fn v_unfold(&mut self, v: V) -> Option<V> {
        // A term without metavariables unfolds the same way every time: cached by term, as the
        // reference's `unfoldDefinition?`, but for match reduction's unfolding predicate.
        if let Some(e) = v.term()
            && !self.at_matcher
            && !self.st.ex.has_any_mvar(e)
        {
            let key = (e, self.transparency);
            if let Some(&r) = self.caches.unfold.get(&key) {
                return r.map(V::ex);
            }
            let r = self.v_unfold_go(v);
            let q = r.map(|x| self.quote(x));
            self.caches.unfold.insert(key, q);
            return q.map(V::ex);
        }
        self.v_unfold_go(v)
    }
    fn v_unfold_go(&mut self, v: V) -> Option<V> {
        let H::App(Head::Const(c, us), n) = self.hview(v) else {
            return None;
        };
        if n == 0 {
            self.unfoldable_value(c)?;
            if self.smart_unfolding(c).is_some() {
                return None;
            }
            return self.instantiate_value(c, us).map(V::ex);
        }
        if self.unfoldable_value(c).is_none() {
            if matches!(self.transparency, T::Instances | T::Implicit) && self.is_proj_inst(c) {
                let sp = self.spine(v);
                return self.v_unfold_proj_inst(c, us, &sp);
            }
            return None;
        }
        let sp = self.spine(v);
        if self.info.matchers.contains_key(&c) {
            return None;
        }
        if let Some(sc) = self.smart_unfolding(c) {
            return self.v_smart_unfold(c, sc, us, &sp);
        }
        let r = self.v_delta(c, us, &sp)?;
        if self.transparency == T::Reducible
            && self.is_proj_inst(c)
            && let W::Proj(_, i, s, rsp) = self.view(r)
        {
            let s2 = self.v_whnf_at(T::Instances, s);
            if let Some(p) = self.v_project(s2, i) {
                return Some(self.apply(p, &rsp));
            }
        }
        Some(r)
    }

    /// Smart unfolding: the `_sunfold` body applied to the arguments, its marked matchers reduced.
    fn v_smart_unfold(&mut self, c: Name, sc: Name, us: Levels, sp: &[V]) -> Option<V> {
        let args: Vec<Expr> = sp.iter().map(|&a| self.quote(a)).collect();
        let f = self.st.cnst_l(c, us);
        let app = self.st.apps(f, &args);
        // The result is syntactic: cached by term, as the reference's `unfoldDefinition?`.
        if self.at_matcher || self.st.ex.has_any_mvar(app) {
            return self.v_smart_unfold_go(c, sc, us, sp, &args, app);
        }
        let key = (app, self.transparency);
        if let Some(&r) = self.caches.unfold.get(&key) {
            return r.map(V::ex);
        }
        let r = self.v_smart_unfold_go(c, sc, us, sp, &args, app);
        let q = r.map(|v| self.quote(v));
        self.caches.unfold.insert(key, q);
        r
    }
    fn v_smart_unfold_go(&mut self, c: Name, sc: Name, us: Levels, sp: &[V], args: &[Expr], app: Expr) -> Option<V> {
        let r = self.delta_beta(sc, us, args, app)?;
        let pos = *self.info.structural_rec.get(&c)? as usize;
        let r = self.v_sunfold_go(r, c, pos)?;
        if let Some(&pos) = self.info.structural_rec.get(&c) {
            let pos = pos as usize;
            if pos >= sp.len() {
                return None;
            }
            let t = self.transparency.max(T::Default);
            let a = self.v_whnf_at(t, sp[pos]);
            self.v_is_ctor_app(a)?;
        }
        Some(V::ex(r))
    }

    /// Lean's `smartUnfoldingReduce?` on an unfolded `f._sunfold` application: its marked matchers
    /// (recomputed as `addSmartUnfoldingDef` places them, see the reference) reduced, each on values.
    /// Whether a term holds a marked matcher is syntactic, so it is memoized per term.
    fn v_sunfold_go(&mut self, e: Expr, f: Name, pos: usize) -> Option<Expr> {
        match self.st.get(e) {
            E::Let(n, t, v, b, nd) => {
                let v2 = self.v_sunfold_go(v, f, pos)?;
                let b2 = self.v_sunfold_go(b, f, pos)?;
                Some(self.st.mk(E::Let(n, t, v2, b2, nd)))
            }
            E::Lam(n, bi, t, b) => {
                let b2 = self.v_sunfold_go(b, f, pos)?;
                Some(self.st.mk(E::Lam(n, bi, t, b2)))
            }
            E::App(..) => {
                if self.v_sunfold_marked(e, f, pos) {
                    let r = self.v_sunfold_match(e)?;
                    return if self.v_sunfold_contains_marked(r, f, pos) { self.v_sunfold_go(r, f, pos) } else { Some(r) };
                }
                let (h, args) = self.st.app_args(e);
                let mut r = self.v_sunfold_go(h, f, pos)?;
                for a in args {
                    let a2 = self.v_sunfold_go(a, f, pos)?;
                    r = self.st.app(r, a2);
                }
                Some(r)
            }
            E::Proj(n, i, x) => {
                let x2 = self.v_sunfold_go(x, f, pos)?;
                Some(self.st.mk(E::Proj(n, i, x2)))
            }
            _ => Some(e),
        }
    }
    /// A marked matcher application, reduced.
    fn v_sunfold_match(&mut self, e: Expr) -> Option<Expr> {
        if self.st.ex.lbr(e) > 0 {
            return match self.reduce_matcher(e) {
                crate::meta::whnf::Matcher::Reduced(r) => Some(r),
                _ => None,
            };
        }
        let W::App(Head::Const(c, us), sp) = self.view(V::ex(e)) else { return None };
        match self.v_reduce_matcher(c, us, &sp) {
            MatchV::Reduced(r) => Some(self.quote(r)),
            _ => None,
        }
    }
    fn v_sunfold_marked(&mut self, e: Expr, f: Name, pos: usize) -> bool {
        if let Some(&r) = self.a.sunfold_marked.get(&(e, f)) {
            return r;
        }
        let r = self.sunfold_marked(e, f, pos);
        self.a.sunfold_marked.insert((e, f), r);
        r
    }
    fn v_sunfold_contains_marked(&mut self, e: Expr, f: Name, pos: usize) -> bool {
        if let Some(&r) = self.a.sunfold_contains.get(&(e, f)) {
            return r;
        }
        let r = match self.st.get(e) {
            E::App(..) => {
                self.v_sunfold_marked(e, f, pos) || {
                    let (h, args) = self.st.app_args(e);
                    self.v_sunfold_contains_marked(h, f, pos) || args.iter().any(|&a| self.v_sunfold_contains_marked(a, f, pos))
                }
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => self.v_sunfold_contains_marked(t, f, pos) || self.v_sunfold_contains_marked(b, f, pos),
            E::Let(_, t, v, b, _) => self.v_sunfold_contains_marked(t, f, pos) || self.v_sunfold_contains_marked(v, f, pos) || self.v_sunfold_contains_marked(b, f, pos),
            E::Proj(_, _, x) => self.v_sunfold_contains_marked(x, f, pos),
            _ => false,
        };
        self.a.sunfold_contains.insert((e, f), r);
        r
    }

    /// A class projection applied to an instance that reduces to a constructor.
    pub(crate) fn v_unfold_proj_inst(&mut self, c: Name, us: Levels, sp: &[V]) -> Option<V> {
        if !self.is_proj_inst(c) || self.info.red(c) == Red::Irreducible {
            return None;
        }
        let r = self.v_delta(c, us, sp)?;
        let W::Proj(_, i, s, rsp) = self.view(r) else {
            return None;
        };
        let s2 = self.v_whnf_at(T::Instances, s);
        let p = self.v_project(s2, i)?;
        Some(self.apply(p, &rsp))
    }

    /// Literal arithmetic on `Nat` (Lean's `reduceNat?`).
    pub(crate) fn v_reduce_nat(&mut self, v: V) -> Option<V> {
        let H::App(Head::Const(c, _), _) = self.hview(v) else {
            return None;
        };
        if self.st.names.prefix(c) != self.k.nat {
            return None;
        }
        let sp = self.spine(v);
        let k = &self.k;
        let op = if c == k.nat_succ {
            0
        } else if c == k.nat_add {
            1
        } else if c == k.nat_sub {
            2
        } else if c == k.nat_mul {
            3
        } else if c == k.nat_div {
            4
        } else if c == k.nat_mod {
            5
        } else if c == k.nat_pow {
            6
        } else if c == k.nat_gcd {
            7
        } else if c == k.nat_beq {
            8
        } else if c == k.nat_ble {
            9
        } else if c == k.nat_land {
            10
        } else if c == k.nat_lor {
            11
        } else if c == k.nat_xor {
            12
        } else if c == k.nat_shl {
            13
        } else if c == k.nat_shr {
            14
        } else {
            return None;
        };
        if !(op == 0 && sp.len() == 1 || op != 0 && sp.len() == 2) {
            return None;
        }
        let mut vals: smallvec::SmallVec<[BigUint; 2]> = smallvec::SmallVec::new();
        for &a in &sp {
            if self.v_has_fvar_or_mvar(a) {
                return None;
            }
            let a = self.v_whnf(a);
            let n = match self.view(a) {
                W::App(Head::Const(z, _), s) if z == self.k.nat_zero && s.is_empty() => BigUint::from(0u32),
                W::Atom(e) => self.nat_value(e)?,
                _ => return None,
            };
            vals.push(n);
        }
        let b = |me: &mut Self, x: bool| {
            let n = if x { me.k.bool_true } else { me.k.bool_false };
            V::ex(me.st.cnst(n, &[]))
        };
        let zero = BigUint::from(0u32);
        let r = match (op, vals.as_slice()) {
            (0, [a]) => a + 1u32,
            (1, [a, x]) => a + x,
            (2, [a, x]) => {
                if a >= x {
                    a - x
                } else {
                    zero
                }
            }
            (3, [a, x]) => a * x,
            (4, [a, x]) => {
                if *x == zero {
                    zero
                } else {
                    a / x
                }
            }
            (5, [a, x]) => {
                if *x == zero {
                    a.clone()
                } else {
                    a % x
                }
            }
            (6, [a, x]) => {
                let x = x.to_u32()?;
                if x > (1 << 24) {
                    return None;
                }
                a.pow(x)
            }
            (7, [a, x]) => num_integer::Integer::gcd(a, x),
            (8, [a, x]) => return Some(b(self, a == x)),
            (9, [a, x]) => return Some(b(self, a <= x)),
            (10, [a, x]) => a & x,
            (11, [a, x]) => a | x,
            (12, [a, x]) => a ^ x,
            (13, [a, x]) => a << x.to_usize()?,
            (14, [a, x]) => a >> x.to_usize()?,
            _ => return None,
        };
        Some(V::ex(self.mk_nat_big(r)))
    }

    /// The metavariable blocking reduction of `v`, if any (Lean's `getStuckMVar?`).
    pub(crate) fn v_get_stuck_mvar(&mut self, v: V) -> Option<u32> {
        // Most heads decide without the spine.
        match self.hview(v) {
            H::Proj(_, _, x, _) => {
                let x = self.v_whnf(x);
                return self.v_get_stuck_mvar(x);
            }
            H::App(Head::MVar(m), _) if self.assignment(m).is_none() => return Some(m),
            H::App(Head::MVar(_), _) => {}
            H::App(Head::Const(c, _), n) if n > 0 => match self.find(c).map(|ci| &ci.kind) {
                Some(Kind::Rec { .. } | Kind::Quot(_)) => {}
                Some(_) if self.info.projections.get(&c).is_some_and(|p| p.from_class) => {}
                _ => return None,
            },
            _ => return None,
        }
        match self.view(v) {
            W::Proj(_, _, x, _) => {
                let x = self.v_whnf(x);
                self.v_get_stuck_mvar(x)
            }
            W::App(Head::MVar(m), sp) => match self.assignment(m) {
                Some(val) => {
                    let r = self.apply(V::ex(val), &sp);
                    self.v_get_stuck_mvar(r)
                }
                None => Some(m),
            },
            W::App(Head::Const(c, us), sp) if !sp.is_empty() => {
                let ci = self.find(c)?;
                match ci.kind {
                    Kind::Rec { k, nparams, nmotives, nminors, nindices, .. } => {
                        if k {
                            return None;
                        }
                        let a = *sp.get((nparams + nmotives + nminors + nindices) as usize)?;
                        let a = self.v_whnf(a);
                        self.v_get_stuck_mvar(a)
                    }
                    Kind::Quot(k) => {
                        let idx = match k {
                            2 => 5,
                            3 => 4,
                            _ => return None,
                        };
                        let a = *sp.get(idx)?;
                        let a = self.v_whnf(a);
                        self.v_get_stuck_mvar(a)
                    }
                    _ => {
                        if !self.v_has_mvar(v) {
                            return None;
                        }
                        let pi = *self.info.projections.get(&c)?;
                        if !pi.from_class {
                            return None;
                        }
                        if let Some(&major) = sp.get(pi.nparams as usize) {
                            let major = self.v_whnf(major);
                            if let Some(m) = self.v_get_stuck_mvar(major) {
                                return Some(m);
                            }
                        }
                        // Explicit arguments, as in `OfNat.ofNat Nat 2 ?m`.
                        let f = self.st.cnst_l(c, us);
                        let ft = self.infer(f).ok()?;
                        let bis = self.binder_infos(ft, sp.len());
                        for (i, &a) in sp.iter().enumerate() {
                            if bis.get(i).is_some_and(|b| b.is_explicit())
                                && let Some(m) = self.v_get_stuck_mvar(a)
                            {
                                return Some(m);
                            }
                        }
                        None
                    }
                }
            }
            _ => None,
        }
    }

    pub(crate) fn v_try_synth_pending(&mut self, v: V) -> crate::meta::R<bool> {
        match self.v_get_stuck_mvar(v) {
            Some(m) => self.synth_pending(m),
            None => Ok(false),
        }
    }

    /// Whether the term of `v`, with solved metavariables instantiated, has metavariables.
    pub(crate) fn v_has_mvar(&mut self, v: V) -> bool {
        self.v_flags(v, true)
    }
    /// Whether the term of `v`, with solved metavariables instantiated, has free variables or
    /// metavariables.
    pub(crate) fn v_has_fvar_or_mvar(&mut self, v: V) -> bool {
        self.v_flags(v, false)
    }
    fn term_flags(&mut self, e: Expr, only_mvar: bool) -> bool {
        if !self.st.has_mvar(e) {
            return !only_mvar && self.st.has_fvar(e);
        }
        let e2 = self.instantiate_mvars(e);
        self.st.has_mvar(e2) || (!only_mvar && self.st.has_fvar(e2))
    }
    fn v_flags(&mut self, v: V, only_mvar: bool) -> bool {
        let f = self.vflags(v);
        if f & super::VF_MVAR == 0 && (only_mvar || f & super::VF_FVAR == 0) {
            return false;
        }
        if let Some(e) = v.term() {
            return self.term_flags(e, only_mvar);
        }
        let key = (v.0, only_mvar);
        if let Some(&(r, ep)) = self.a.flag_memo.get(&key)
            && ep == self.assign_epoch
        {
            return r;
        }
        let r = self.v_flags_go(v, only_mvar);
        self.a.used = true;
        self.a.flag_memo.insert(key, (r, self.assign_epoch));
        r
    }
    fn v_flags_go(&mut self, v: V, only_mvar: bool) -> bool {
        match self.a.nodes[v.idx()] {
            super::N::App(h, a, n) => {
                match h {
                    Head::MVar(m) => match self.assignment(m) {
                        None => return true,
                        Some(val) => {
                            if self.term_flags(val, only_mvar) {
                                return true;
                            }
                        }
                    },
                    Head::FVar(_) | Head::Alt(_) if !only_mvar => return true,
                    _ => {}
                }
                (a..a + n).any(|i| {
                    let x = self.a.spine[i as usize];
                    self.v_flags(x, only_mvar)
                })
            }
            super::N::Bind(e, env) | super::N::Thunk(e, env, _) | super::N::Forced(e, env, _, _) => {
                if self.term_flags(e, only_mvar) {
                    return true;
                }
                let k = self.st.ex.lbr(e);
                let mut c = env;
                for _ in 0..k {
                    let (x, next) = self.a.envs[c as usize];
                    if self.v_flags(x, only_mvar) {
                        return true;
                    }
                    c = next;
                }
                false
            }
            super::N::Proj(_, _, x, a, n) => {
                self.v_flags(x, only_mvar)
                    || (a..a + n).any(|i| {
                        let y = self.a.spine[i as usize];
                        self.v_flags(y, only_mvar)
                    })
            }
        }
    }
}
