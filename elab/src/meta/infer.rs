//! Type inference (Lean's `InferType.lean`).
use super::{Ex, Meta, R, err};
use super::defeq::Cfg;
use crate::env::{Kind, TCache};
use crate::expr::{E, Expr, BI};
use crate::level::{Level, LNode};
use crate::name::Name;
use smallvec::SmallVec;

impl Meta {
    /// `instantiateBetaRevRange`: instantiate loose bvars with `args`
    /// (`#0` is the last), beta-reducing applications whose head is a
    /// substituted variable.
    pub fn instantiate_beta_rev(&mut self, e: Expr, args: &[Expr]) -> Expr {
        if args.is_empty() || self.st.ex.closed(e) {
            return e;
        }
        if !args.iter().any(|&a| matches!(self.st.get(a), E::Lam(..))) {
            return self.st.instantiate_rev(e, args);
        }
        let mut cache = self.st.pool.take();
        let r = self.ibr(e, 0, args, &mut cache);
        self.st.pool.give(cache);
        r
    }
    fn ibr(&mut self, e: Expr, off: u32, args: &[Expr], cache: &mut TCache) -> Expr {
        if self.st.ex.lbr(e) <= off {
            return e;
        }
        if let Some(r) = cache.get(e, off) {
            return r;
        }
        let n = args.len() as u32;
        let r = match self.st.get(e) {
            E::BVar(i) => {
                if i < off + n {
                    let v = args[(n - 1 - (i - off)) as usize];
                    self.st.lift_loose(v, 0, off)
                } else {
                    self.st.bvar(i - n)
                }
            }
            E::App(..) => {
                let (f, xs) = self.st.app_args(e);
                if let E::BVar(_) = self.st.get(f) {
                    let f2 = self.ibr(f, off, args, cache);
                    let xs2: Vec<Expr> = xs.iter().map(|&x| self.ibr(x, off, args, cache)).collect();
                    self.st.beta(f2, &xs2)
                } else {
                    let f2 = self.ibr(f, off, args, cache);
                    let xs2: Vec<Expr> = xs.iter().map(|&x| self.ibr(x, off, args, cache)).collect();
                    self.st.apps(f2, &xs2)
                }
            }
            E::Lam(x, bi, t, b) => {
                let t2 = self.ibr(t, off, args, cache);
                let b2 = self.ibr(b, off + 1, args, cache);
                self.st.lam(x, bi, t2, b2)
            }
            E::Pi(x, bi, t, b) => {
                let t2 = self.ibr(t, off, args, cache);
                let b2 = self.ibr(b, off + 1, args, cache);
                self.st.pi(x, bi, t2, b2)
            }
            E::Let(x, t, v, b, nd) => {
                let t2 = self.ibr(t, off, args, cache);
                let v2 = self.ibr(v, off, args, cache);
                let b2 = self.ibr(b, off + 1, args, cache);
                self.st.mk(E::Let(x, t2, v2, b2, nd))
            }
            E::Proj(s, i, x) => {
                let x2 = self.ibr(x, off, args, cache);
                self.st.mk(E::Proj(s, i, x2))
            }
            E::MData(kv, x) => {
                let x2 = self.ibr(x, off, args, cache);
                self.st.mdata(kv, x2)
            }
            _ => e,
        };
        cache.put(e, off, r);
        r
    }

    pub fn infer(&mut self, e: Expr) -> R<Expr> {
        if let Some(r) = self.q_infer(e) {
            return r;
        }
        // `inferType`'s `withIncRecDepth`.
        self.with_inc_rec_depth(|me| me.infer_go(e))
    }

    fn infer_go(&mut self, e: Expr) -> R<Expr> {
        match self.st.get(e) {
            E::BVar(_) => err("unexpected bound variable"),
            E::FVar(x) if self.fvars[x as usize].home == super::UNDECLARED => {
                err(format!("unknown free variable '{}'", self.st.names.display(self.fvars[x as usize].name)))
            }
            E::FVar(x) => Ok(self.fvars[x as usize].ty),
            E::MVar(m) if self.mvars[m as usize].lctx == super::UNDECLARED => {
                err(format!("unknown metavariable '?{}'", self.st.names.display(self.mvars[m as usize].user_name)))
            }
            E::MVar(m) => Ok(self.mvars[m as usize].ty),
            E::Sort(l) => {
                let l2 = self.st.lv.succ(l);
                Ok(self.st.sort(l2))
            }
            E::Nat(_) | E::BigNat(_) => {
                let n = self.k.nat;
                Ok(self.st.cnst(n, &[]))
            }
            E::Str(_) => {
                let n = self.k.string;
                Ok(self.st.cnst(n, &[]))
            }
            E::Const(c, us) => match self.instantiate_type(c, us) {
                Some(t) => Ok(t),
                None => err(format!("unknown constant {}", self.st.names.display(c))),
            },
            _ => {
                // A free variable can depend on assignments through its declaration.
                let cache = !self.st.ex.has_any_mvar(e) && !self.st.ex.has_fvar(e);
                let slot = (e.0.wrapping_mul(0x9E37_79B9) >> (32 - super::IMV_MEMO_BITS)) as usize;
                if cache {
                    if let Some(&t) = self.caches.infer.get(&e) {
                        return Ok(t);
                    }
                } else {
                    let (k, t, ep) = self.infer_memo[slot];
                    if k == e.0 && ep == self.assign_epoch {
                        return Ok(Expr(t));
                    }
                }
                let old = self.transparency;
                if old < super::Transparency::Default {
                    self.transparency = super::Transparency::Default;
                }
                // Lean's `withInferTypeConfig`: `beta`, `iota`, `zeta`, `zetaHave` and `zetaDelta` on,
                // `proj := .yesWithDelta`, `etaStruct := .all`.
                let cfg = self.cfg;
                self.cfg = Cfg { eta_not_classes: false, ..cfg.full_reduction() };
                let r = self.with_eta_struct(true, |m| {
                    if m.zeta_delta { m.infer_core(e) } else { m.with_zeta_delta(true, Default::default(), |m| m.infer_core(e)) }
                });
                self.cfg = cfg;
                self.transparency = old;
                let t = r?;
                if cache && !self.st.ex.has_any_mvar(t) && !self.st.ex.has_fvar(t) {
                    self.caches.infer.insert(e, t);
                } else if !cache {
                    self.infer_memo[slot] = (e.0, t.0, self.assign_epoch);
                }
                Ok(t)
            }
        }
    }

    fn infer_core(&mut self, e: Expr) -> R<Expr> {
        match self.st.get(e) {
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                self.infer_app(f, &args)
            }
            E::Pi(..) => self.infer_pi(e),
            E::Lam(..) | E::Let(..) => self.infer_lambda(e),
            E::Proj(s, i, x) => self.infer_proj(s, i, x),
            E::MData(_, x) => self.infer(x),
            _ => unreachable!(),
        }
    }

    pub fn infer_app(&mut self, f: Expr, args: &[Expr]) -> R<Expr> {
        let mut ft = self.infer(f)?;
        let mut j = 0;
        for i in 0..args.len() {
            match self.st.get(ft) {
                E::Pi(_, _, _, b) => ft = b,
                _ => {
                    let t = self.instantiate_beta_rev(ft, &args[j..i]);
                    let t = self.whnf(t);
                    match self.st.get(t) {
                        E::Pi(_, _, _, b) => {
                            j = i;
                            ft = b;
                        }
                        _ => return err("function expected"),
                    }
                }
            }
        }
        Ok(self.instantiate_beta_rev(ft, &args[j..]))
    }

    pub(crate) fn infer_pi(&mut self, e: Expr) -> R<Expr> {
        let saved = self.lctx;
        let r = (|| {
            let mut lvls = Vec::new();
            let mut xs: Vec<Expr> = Vec::new();
            let mut body = e;
            while let E::Pi(x, bi, d, b) = self.st.get(body) {
                let d = self.st.instantiate_rev(d, &xs);
                let l = self.get_level(d)?;
                lvls.push(l);
                let h = self.push_local_raw(x, d, None, bi);
                xs.push(h);
                body = b;
            }
            let t = self.st.instantiate_rev(body, &xs);
            let mut l = self.get_level(t)?;
            for &u in lvls.iter().rev() {
                l = self.st.lv.imax(u, l);
            }
            let l = self.normalize_level(l);
            Ok(self.st.sort(l))
        })();
        self.lctx = saved;
        r
    }

    pub(crate) fn infer_lambda(&mut self, e: Expr) -> R<Expr> {
        let saved = self.lctx;
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut ids = Vec::new();
            let mut body = e;
            loop {
                match self.st.get(body) {
                    E::Lam(x, bi, d, b) => {
                        let d = self.st.instantiate_rev(d, &xs);
                        let h = self.push_local_raw(x, d, None, bi);
                        ids.push(self.fvar_id(h));
                        xs.push(h);
                        body = b;
                    }
                    E::Let(x, ty, v, b, nd) => {
                        let ty = self.st.instantiate_rev(ty, &xs);
                        let v = self.st.instantiate_rev(v, &xs);
                        let h = self.push_local(x, ty, Some(v), BI::Default, nd);
                        ids.push(self.fvar_id(h));
                        xs.push(h);
                        body = b;
                    }
                    _ => break,
                }
            }
            let t = self.st.instantiate_rev(body, &xs);
            let ty = self.infer(t)?;
            self.mk_binding_ext(false, &ids, ty, false, true, false)
        })();
        self.lctx = saved;
        r
    }

    fn infer_proj(&mut self, s: Name, i: u32, x: Expr) -> R<Expr> {
        let t = self.infer(x)?;
        let t = self.whnf(t);
        let (tf, targs) = self.st.app_args(t);
        let E::Const(c, us) = self.st.get(tf) else { return err("invalid projection") };
        if c != s {
            return err("invalid projection: structure mismatch");
        }
        let Some((ctor, nparams, _)) = self.is_structure_like(c) else { return err("invalid projection: not a structure") };
        // The constructor's type starts with a binder for each parameter, so this is substitution alone.
        let mut ct = match self.caches.ctor_type.get(&t) {
            Some(&ct) => ct,
            None => {
                let cf = self.st.cnst_l(ctor, us);
                let ct = self.infer_app(cf, &targs[..nparams as usize])?;
                self.caches.ctor_type.insert(t, ct);
                ct
            }
        };
        for k in 0..i {
            ct = self.whnf(ct);
            let E::Pi(_, _, _, b) = self.st.get(ct) else { return err("invalid projection") };
            ct = if self.st.ex.closed(b) {
                b
            } else {
                let p = self.st.mk(E::Proj(s, k, x));
                self.st.instantiate1(b, p)
            };
        }
        ct = self.whnf(ct);
        let E::Pi(_, _, d, _) = self.st.get(ct) else { return err("invalid projection") };
        Ok(self.consume_type_annotations(d))
    }

    /// Strip `optParam`, `autoParam`, `outParam` and `semiOutParam`.
    pub fn consume_type_annotations(&mut self, mut e: Expr) -> Expr {
        loop {
            let (f, args) = self.st.app_args(e);
            let Some(c) = self.st.const_name(f) else { return e };
            if (c == self.k.opt_param || c == self.k.auto_param) && args.len() == 2 {
                e = args[0];
            } else if (c == self.k.out_param || c == self.k.semi_out_param) && args.len() == 1 {
                e = args[0];
            } else {
                return e;
            }
        }
    }

    /// The universe of a type.
    pub fn get_level(&mut self, ty: Expr) -> R<Level> {
        let tt = self.infer(ty)?;
        let tt = self.whnf_d(tt);
        match self.st.get(tt) {
            E::Sort(l) => Ok(l),
            E::MVar(m) if self.is_assignable(m) && self.mvars[m as usize].kind != super::MKind::SyntheticOpaque => {
                let l = self.new_lmvar();
                let s = self.st.sort(l);
                self.assign(m, s);
                Ok(l)
            }
            _ => Err(Ex::Error("type expected".into())),
        }
    }

    pub fn is_always_zero(&mut self, l: Level) -> bool {
        let l = self.instantiate_level(l);
        fn go(m: &Meta, l: Level) -> bool {
            match m.st.lv.get(l) {
                LNode::Zero => true,
                LNode::Max(a, b) => go(m, a) && go(m, b),
                LNode::IMax(_, b) => go(m, b),
                _ => false,
            }
        }
        go(self, l)
    }

    /// Whether `e` is a proposition.
    pub fn is_prop(&mut self, e: Expr) -> bool {
        match self.is_prop_quick(e) {
            LB3::True => return true,
            LB3::False => return false,
            LB3::Undef => {}
        }
        let Ok(t) = self.infer(e) else { return false };
        let t = self.whnf_d(t);
        match self.st.get(t) {
            E::Sort(l) => self.is_always_zero(l),
            _ => false,
        }
    }
    /// Whether `e` is a proof.
    pub fn is_proof(&mut self, e: Expr) -> bool {
        match self.is_proof_quick(e) {
            LB3::True => return true,
            LB3::False => return false,
            LB3::Undef => {}
        }
        let Ok(t) = self.infer(e) else { return false };
        self.is_prop(t)
    }

    /// The type of an application head that `isProofQuick`/`isPropQuick` inspect, with the universe substitution
    /// still to be applied to it.
    fn quick_head_type(&mut self, e: Expr) -> Option<(Expr, LSub)> {
        match self.st.get(e) {
            E::Const(c, us) => {
                let ci = self.find(c)?;
                let (ty, ps) = (ci.ty, SmallVec::from_slice(&ci.lparams));
                let us = SmallVec::from_slice(self.st.lv.list_get(us));
                (ps.len() == us.len()).then_some((ty, LSub(ps, us)))
            }
            E::FVar(x) if self.fvars[x as usize].home != super::UNDECLARED => Some((self.fvars[x as usize].ty, LSub::default())),
            E::MVar(m) if self.mvars[m as usize].lctx != super::UNDECLARED => Some((self.mvars[m as usize].ty, LSub::default())),
            _ => None,
        }
    }
    fn sub_level(&mut self, l: Level, sub: &LSub) -> Level {
        if sub.0.is_empty() { l } else { self.st.lv.instantiate(l, &sub.0, &sub.1) }
    }
    /// The head of `e` with `sub` applied to the universe levels of a constant head.
    fn sub_head(&mut self, e: Expr, sub: &LSub) -> Expr {
        match self.st.get(e) {
            E::Const(c, us) if !sub.0.is_empty() => {
                let v: Vec<Level> = self.st.lv.list_get(us).to_vec();
                let v: Vec<Level> = v.into_iter().map(|l| self.st.lv.instantiate(l, &sub.0, &sub.1)).collect();
                self.st.cnst(c, &v)
            }
            _ => e,
        }
    }
    /// Lean's `isArrowProp`: whether `t` is `A₁ → … → Aₙ → Prop`.
    fn is_arrow_prop(&mut self, t: Expr, n: u32, sub: &LSub) -> LB3 {
        match self.st.get(t) {
            E::Sort(l) if n == 0 => {
                let l = self.sub_level(l, sub);
                if self.is_always_zero(l) { LB3::True } else { LB3::False }
            }
            E::Pi(..) if n == 0 => LB3::False,
            E::Pi(_, _, _, b) => self.is_arrow_prop(b, n - 1, sub),
            E::Let(_, _, _, b, _) => self.is_arrow_prop(b, n, sub),
            E::MData(_, x) => self.is_arrow_prop(x, n, sub),
            _ => LB3::Undef,
        }
    }
    pub(crate) fn is_prop_quick_app(&mut self, f: Expr, n: u32, sub: &LSub) -> LB3 {
        match self.st.get(f) {
            E::Const(..) | E::FVar(_) | E::MVar(_) => {
                let f = self.sub_head(f, sub);
                match self.quick_head_type(f) {
                    Some((t, s2)) => self.is_arrow_prop(t, n, &s2),
                    None => LB3::Undef,
                }
            }
            E::App(g, _) => self.is_prop_quick_app(g, n + 1, sub),
            E::Let(_, _, _, b, _) => self.is_prop_quick_app(b, n, sub),
            E::Lam(..) if n == 0 => LB3::False,
            E::Lam(_, _, _, b) => self.is_prop_quick_app(b, n - 1, sub),
            E::MData(_, x) => self.is_prop_quick_app(x, n, sub),
            _ => LB3::Undef,
        }
    }
    /// Lean's `isPropQuick`.
    pub fn is_prop_quick(&mut self, e: Expr) -> LB3 {
        self.is_prop_quick_sub(e, &LSub::default())
    }
    fn is_prop_quick_sub(&mut self, e: Expr, sub: &LSub) -> LB3 {
        match self.st.get(e) {
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Sort(_) | E::Lam(..) => LB3::False,
            E::Let(_, _, _, b, _) | E::Pi(_, _, _, b) => self.is_prop_quick_sub(b, sub),
            E::Const(..) | E::FVar(_) | E::MVar(_) => {
                let e = self.sub_head(e, sub);
                match self.quick_head_type(e) {
                    Some((t, s2)) => self.is_arrow_prop(t, 0, &s2),
                    None => LB3::Undef,
                }
            }
            E::App(f, _) => self.is_prop_quick_app(f, 1, sub),
            E::MData(_, x) => self.is_prop_quick_sub(x, sub),
            E::BVar(_) | E::Proj(..) => LB3::Undef,
        }
    }
    /// Lean's `isArrowProposition'`: `Ok(r)`, or `Err(i)` for a result that is the `i`-th enclosing binder's type.
    fn is_arrow_proposition(&mut self, t: Expr, n: u32, sub: &LSub) -> Result<LB3, u32> {
        let r = match self.st.get(t) {
            E::Pi(_, _, d, b) if n > 0 => (self.is_arrow_proposition(b, n - 1, sub), d),
            E::Let(_, d, _, b, _) => (self.is_arrow_proposition(b, n, sub), d),
            E::MData(_, x) => return self.is_arrow_proposition(x, n, sub),
            E::BVar(i) if n == 0 => return Err(i),
            _ if n == 0 => return Ok(self.is_prop_quick_sub(t, sub)),
            _ => return Ok(LB3::Undef),
        };
        match r {
            (Err(0), d) => Ok(self.check_prop(d, sub)),
            (Err(i), _) => Err(i - 1),
            (r, _) => r,
        }
    }
    fn check_prop(&mut self, e: Expr, sub: &LSub) -> LB3 {
        match self.st.get(e) {
            E::Sort(l) => {
                let l = self.sub_level(l, sub);
                if self.st.lv.is_never_zero(l) {
                    LB3::False
                } else if self.st.lv.is_zero(l) {
                    LB3::True
                } else {
                    LB3::Undef
                }
            }
            E::App(f, a) if self.st.is_const_of(f, self.k.out_param) => self.check_prop(a, sub),
            _ => LB3::Undef,
        }
    }
    pub(crate) fn is_proof_quick_app(&mut self, f: Expr, n: u32) -> LB3 {
        match self.st.get(f) {
            E::Const(..) | E::FVar(_) | E::MVar(_) => match self.quick_head_type(f) {
                Some((t, s2)) => self.is_arrow_proposition(t, n, &s2).unwrap_or(LB3::Undef),
                None => LB3::Undef,
            },
            E::App(g, _) => self.is_proof_quick_app(g, n + 1),
            E::Let(_, _, _, b, _) => self.is_proof_quick_app(b, n),
            E::Lam(_, _, _, b) if n == 0 => self.is_proof_quick(b),
            E::Lam(_, _, _, b) => self.is_proof_quick_app(b, n - 1),
            E::MData(_, x) => self.is_proof_quick_app(x, n),
            _ => LB3::Undef,
        }
    }
    /// Lean's `isProofQuick`.
    pub fn is_proof_quick(&mut self, e: Expr) -> LB3 {
        match self.st.get(e) {
            E::BVar(_) | E::Proj(..) => LB3::Undef,
            E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Sort(_) | E::Pi(..) => LB3::False,
            E::Lam(_, _, _, b) | E::Let(_, _, _, b, _) => self.is_proof_quick(b),
            E::Const(..) | E::FVar(_) | E::MVar(_) => match self.quick_head_type(e) {
                Some((t, s2)) => self.is_arrow_proposition(t, 0, &s2).unwrap_or(LB3::Undef),
                None => LB3::Undef,
            },
            E::App(f, _) => self.is_proof_quick_app(f, 1),
            E::MData(_, x) => self.is_proof_quick(x),
        }
    }
    /// Whether `e` is a type (its type is a sort).
    pub fn is_type(&mut self, e: Expr) -> bool {
        let Ok(t) = self.infer(e) else { return false };
        let t = self.whnf_d(t);
        matches!(self.st.get(t), E::Sort(_))
    }

    /// The class at the head of `ty` (after binders), if any (Lean's `isClass?`).
    pub fn is_class(&mut self, ty: Expr) -> Option<Name> {
        if let Some(&r) = self.caches.is_class.get(&ty) {
            return r;
        }
        let r = self.is_class_go(ty, 0);
        if !self.st.has_mvar(ty) {
            self.caches.is_class.insert(ty, r);
        }
        r
    }
    fn is_class_go(&mut self, ty: Expr, depth: u32) -> Option<Name> {
        if depth > 64 {
            return None;
        }
        match self.st.get(ty) {
            E::Pi(_, _, _, b) => self.is_class_go(b, depth + 1),
            E::Sort(_) | E::Lam(..) | E::Nat(_) | E::BigNat(_) | E::Str(_) => None,
            E::MVar(m) => {
                let v = self.assignment(m)?;
                self.is_class_go(v, depth + 1)
            }
            _ => {
                let f = self.st.app_fn(ty);
                if let E::Const(c, _) = self.st.get(f) {
                    if self.info.is_class(c) {
                        return Some(c);
                    }
                    if self.st.ex.closed(ty) {
                        let t2 = self.whnf_r(ty);
                        if t2 != ty {
                            return self.is_class_go(t2, depth + 1);
                        }
                    }
                    // A reducible definition may unfold to a class even
                    // under binders (loose bvars): unfold the head.
                    let (f, args) = self.st.app_args(ty);
                    if let E::Const(c, us) = self.st.get(f)
                        && self.info.red(c) == crate::info::Red::Reducible
                        && let Some(v) = self.instantiate_value(c, us)
                    {
                        let t2 = self.st.beta(v, &args);
                        return self.is_class_go(t2, depth + 1);
                    }
                    None
                } else if let E::MVar(m) = self.st.get(f) {
                    let v = self.assignment(m)?;
                    let e2 = self.instantiate_mvars(ty);
                    if e2 == ty {
                        let _ = v;
                        return None;
                    }
                    self.is_class_go(e2, depth + 1)
                } else {
                    None
                }
            }
        }
    }

    /// A local declaration that is not registered as a local instance.
    pub fn push_local_raw(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI) -> Expr {
        let id = self.fvars.len() as u32;
        self.fvars.push(super::FVarDecl { name, ty, val, bi, nondep: false, home: super::Ctx(0), inst: false, impl_detail: false });
        let c = self.push_node_pub(self.lctx, id);
        self.fvars[id as usize].home = c;
        self.lctx = c;
        self.st.fvar(id)
    }

    /// The type of a constant, if it is one.
    pub fn const_kind(&self, n: Name) -> Option<&Kind> {
        self.find(n).map(|c| &c.kind)
    }
}

/// A three-valued answer of the quick checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LB3 {
    True,
    False,
    Undef,
}

/// A universe substitution (parameters, levels) still to be applied to a constant's type.
#[derive(Default)]
pub struct LSub(SmallVec<[Name; 4]>, SmallVec<[Level; 4]>);
