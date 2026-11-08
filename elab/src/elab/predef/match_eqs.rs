//! Lean's `Meta/Match/MatchEqs`: the conditional equations `M.eq_i` of a matcher `M` and its splitter, realized
//! on demand with Lean's statements.
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::info::MatcherInfo;
use crate::meta::{R, err};
use crate::name::Name;


/// A matcher's equations and splitter (Lean's `MatchEqns`).
#[derive(Clone, Debug)]
pub struct MatchEqns {
    pub eqn_names: Vec<Name>,
    /// The splitter, realized when the matcher is its own splitter; one that needs a matcher of its own (with
    /// overlapping alternatives or named patterns) awaits `mk_matcher`'s splitters.
    pub splitter: Option<Name>,
    pub splitter_info: MatcherInfo,
    /// The splitter's type: the matcher's, with each alternative taking its fields and the hypotheses that the
    /// alternatives it overlaps do not match.
    pub splitter_type: Expr,
}

impl<C: Core> Elab<C> {
    /// Lean's `mkPrivateName`: `_private.<module>.0.n` for the user name of `n`.
    pub fn mk_private_name(&mut self, n: Name) -> Name {
        let n = self.private_to_user(n);
        let p = self.m.k().private_prefix;
        let p = self.m.st().names.append(p, self.module);
        let p = self.m.st().names.num(p, 0);
        self.m.st().names.append(p, n)
    }

    /// Lean's `Match.unfoldNamedPattern`: `namedPattern x p h` replaced by `p` throughout.
    pub(in crate::elab) fn unfold_named_pattern(&mut self, e: Expr) -> Expr {
        let np = self.m.n("namedPattern");
        if !self.mentions_any(e, &[np]) {
            return e;
        }
        self.m.st().replace(e, &mut |st, x, _| {
            let (h, args) = st.app_args(x);
            (st.const_name(h) == Some(np) && args.len() == 4).then(|| args[2])
        })
    }

    /// Lean's `forallAltVarsTelescope` and `forallAltTelescope`: the locals `ys` of an alternative's pattern
    /// variables (the equations of named patterns eliminated, a `Unit` thunk instantiated), its discriminant
    /// equations `eqs`, the arguments that apply the alternative, and the alternative's result type.
    fn forall_alt_telescope(&mut self, alt_type: Expr, num_fields: usize, has_unit_thunk: bool, num_discr_eqs: usize) -> R<(Vec<Expr>, Vec<Expr>, Vec<Expr>, Expr)> {
        let mut ys: Vec<Expr> = Vec::new();
        let mut args: Vec<Expr> = Vec::new();
        let mut ty;
        if has_unit_thunk {
            let t = self.m.whnf_forall(alt_type);
            let t = self.unfold_named_pattern(t);
            let unit = self.m.n("Unit.unit");
            let unit = self.cnst(unit, &[]);
            ty = self.instantiate_forall(t, &[unit])?;
            args.push(unit);
        } else {
            ty = alt_type;
            let mut subst: Vec<(Expr, Expr)> = Vec::new();
            for _ in 0..num_fields {
                let t = self.m.whnf_forall(ty);
                let E::Pi(n, _, d, b) = self.m.st_ref().get(t) else { return err("expecting more alternative parameters") };
                let mut d = self.unfold_named_pattern(d);
                for &(x, v) in &subst {
                    let i = self.m.fvar_id(x);
                    d = self.replace_fvar(d, i, v);
                }
                let y = self.m.push_local(n, d, None, BI::Default, false);
                let mut ty_new = self.m.st().instantiate1(b, y);
                // A named pattern's equation `h : x = p` eliminates `x` (`x := p`, `h := rfl`).
                if let Some((_, lhs, rhs)) = self.match_eq(d)
                    && matches!(self.m.st_ref().get(lhs), E::FVar(_))
                    && ys.contains(&lhs)
                    && args.contains(&lhs)
                    && self.is_named_pattern_proof(ty_new, y)
                {
                    ys.retain(|&z| z != lhs);
                    for a in args.iter_mut() {
                        if *a == lhs {
                            *a = rhs;
                        }
                    }
                    let refl = self.mk_eq_refl(rhs)?;
                    let li = self.m.fvar_id(lhs);
                    ty_new = self.replace_fvar(ty_new, li, rhs);
                    let yi = self.m.fvar_id(y);
                    ty_new = self.replace_fvar(ty_new, yi, refl);
                    subst.push((lhs, rhs));
                    subst.push((y, refl));
                    args.push(refl);
                    ty = ty_new;
                    continue;
                }
                ys.push(y);
                args.push(y);
                ty = ty_new;
            }
            ty = self.unfold_named_pattern(ty);
        }
        let mut eqs = Vec::new();
        for _ in 0..num_discr_eqs {
            let t = self.m.whnf_forall(ty);
            let E::Pi(n, _, d, b) = self.m.st_ref().get(t) else { return err("expecting discriminant equations") };
            let arg = if let Some((_, _, rhs)) = self.match_eq(d) {
                self.mk_eq_refl(rhs)?
            } else {
                let (h, hargs) = self.m.st_ref().app_args(d);
                let heq = self.m.n("HEq");
                if self.m.st_ref().const_name(h) != Some(heq) || hargs.len() != 4 {
                    return err("unexpected match alternative type");
                }
                let u = self.m.get_level(hargs[2])?;
                let c = self.m.n("HEq.refl");
                let c = self.cnst(c, &[u]);
                self.m.st().apps(c, &[hargs[2], hargs[3]])
            };
            let eq = self.m.push_local(n, d, None, BI::Default, false);
            ty = self.m.st().instantiate1(b, eq);
            eqs.push(eq);
            args.push(arg);
        }
        let ty = self.unfold_named_pattern(ty);
        Ok((ys, eqs, args, ty))
    }

    /// Whether `ty` mentions `namedPattern _ _ _ h`.
    fn is_named_pattern_proof(&mut self, ty: Expr, h: Expr) -> bool {
        let np = self.m.n("namedPattern");
        let st = self.m.st_ref();
        let mut stack = vec![ty];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (f, args) = st.app_args(e);
            if st.const_name(f) == Some(np) && args.len() == 4 && args[3] == h {
                return true;
            }
            match st.get(e) {
                E::App(a, b) => stack.extend([a, b]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([t, b]),
                E::Let(_, t, v, b, _) => stack.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => stack.push(x),
                _ => {}
            }
        }
        false
    }

    /// Lean's `getEquationsFor`: the equations and splitter of the matcher `m`, realized when missing.
    pub fn match_eqns(&mut self, m: Name) -> R<MatchEqns> {
        let Some(mi) = self.m.info().matchers.get(&m).cloned() else { return err("not a matcher") };
        let base = self.mk_private_name(m);
        let splitter = self.m.st().names.str(base, "splitter");
        let n_alts = mi.alt_num_params.len();
        let eqn_names: Vec<Name> = (1..=n_alts).map(|i| self.m.st().names.str(base, &format!("eq_{i}"))).collect();
        let Some(c) = self.m.find(m).cloned() else { return err("unknown matcher") };
        if self.m.find(splitter).is_some() {
            return Ok(MatchEqns { eqn_names, splitter: Some(splitter), splitter_info: mi, splitter_type: c.ty });
        }
        let num_discr_eqs = mi.discr_hnames.iter().filter(|h| h.is_some()).count();
        let us: Vec<crate::level::Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(c.ty);
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let discrs = xs[np + 1..np + 1 + nd].to_vec();
            let alts = xs[xs.len() - n_alts..].to_vec();
            let mut types = Vec::new();
            let mut not_alts: Vec<Expr> = Vec::new();
            let mut splitter_alts = Vec::new();
            let mut alt_infos = Vec::new();
            for i in 0..n_alts {
                let ai = &mi.alt_infos[i];
                let alt_ty = self.m.fdecl(self.m.fvar_id(alts[i])).ty;
                let overlapping: Vec<usize> = mi.overlaps.iter().filter(|(k, _)| *k as usize == i).flat_map(|(_, v)| v.iter().map(|&j| j as usize)).collect();
                let saved2 = self.m.lctx();
                let r = (|| {
                    let (ys, _eqs, rhs_args, alt_result) = self.forall_alt_telescope(alt_ty, ai.num_fields as usize, ai.has_unit_thunk, num_discr_eqs)?;
                    let (_, patterns) = self.m.st_ref().app_args(alt_result);
                    let patterns = patterns.to_vec();
                    // The hypotheses that the overlapping earlier alternatives do not match.
                    let mut hs = Vec::new();
                    for j in overlapping {
                        let h = self.instantiate_forall(not_alts[j], &patterns)?;
                        if let Some(h) = self.simp_h(h, patterns.len())? {
                            hs.push(h);
                        }
                    }
                    // `notAlt`: the discriminants do not match this alternative's patterns.
                    let fls = self.m.n("False");
                    let mut not_alt = self.cnst(fls, &[]);
                    for (&d, &p) in discrs.iter().zip(&patterns).rev() {
                        let e = self.mk_eq_heq(d, p)?;
                        not_alt = self.mk_arrow(e, not_alt)?;
                    }
                    let mut bs = discrs.clone();
                    bs.extend(ys.iter().copied());
                    let not_alt = self.m.mk_forall(&bs, not_alt)?;
                    // `withNewAlts`: with discriminant equations, the alternatives' types at the patterns.
                    let alts2: Vec<Expr> = if num_discr_eqs == 0 {
                        alts.clone()
                    } else {
                        let mut v = Vec::new();
                        for &a in &alts {
                            let d = self.m.fdecl(self.m.fvar_id(a)).clone();
                            let mut t = d.ty;
                            for (&x, &p) in discrs.iter().zip(&patterns) {
                                let xi = self.m.fvar_id(x);
                                t = self.replace_fvar(t, xi, p);
                            }
                            v.push(self.m.push_local(d.name, t, None, d.bi, false));
                        }
                        v
                    };
                    let f = self.cnst(m, &us);
                    let mut lhs_args = params.clone();
                    lhs_args.push(motive);
                    lhs_args.extend(patterns.iter().copied());
                    lhs_args.extend(alts2.iter().copied());
                    let lhs = self.m.st().apps(f, &lhs_args);
                    let rhs = self.m.st().apps(alts2[i], &rhs_args);
                    let mut t = self.mk_eq(lhs, rhs)?;
                    for &h in hs.iter().rev() {
                        t = self.mk_arrow(h, t)?;
                    }
                    let mut bs = params.clone();
                    bs.push(motive);
                    bs.extend(ys.iter().copied());
                    bs.extend(alts2.iter().copied());
                    let t = self.m.mk_forall(&bs, t)?;
                    let has_unit_thunk = ys.is_empty() && hs.is_empty() && num_discr_eqs == 0;
                    let info = crate::info::AltInfo { num_fields: ys.len() as u32, num_overlaps: hs.len() as u32, has_unit_thunk };
                    let mut st = alt_result;
                    for &h in hs.iter().rev() {
                        st = self.mk_arrow(h, st)?;
                    }
                    let st = if has_unit_thunk {
                        let unit = self.m.n("Unit");
                        let unit = self.cnst(unit, &[]);
                        self.mk_arrow(unit, st)?
                    } else {
                        self.m.mk_forall(&ys, st)?
                    };
                    Ok::<_, crate::meta::Ex>((self.unfold_named_pattern(t), not_alt, st, info))
                })();
                self.m.set_lctx(saved2);
                let (t, na, st, info) = r?;
                types.push(t);
                not_alts.push(na);
                splitter_alts.push(st);
                alt_infos.push(info);
            }
            // The splitter's type, over new alternatives of the splitter's alternative types.
            let mut hs = Vec::new();
            for (&a, &st) in alts.iter().zip(&splitter_alts) {
                let d = self.m.fdecl(self.m.fvar_id(a)).clone();
                hs.push(self.m.push_local(d.name, st, None, d.bi, false));
            }
            let mut res = self.m.st().apps(motive, &discrs);
            let mut bs = params.clone();
            bs.push(motive);
            bs.extend(discrs.iter().copied());
            bs.extend(hs);
            res = self.m.mk_forall(&bs, res)?;
            let res = self.unfold_named_pattern(res);
            Ok::<_, crate::meta::Ex>((types, res, alt_infos))
        })();
        self.m.set_lctx(saved);
        let (types, splitter_type, alt_infos) = r?;
        for (n, t) in eqn_names.iter().zip(types) {
            self.add_realized(Const { name: *n, lparams: c.lparams.clone(), ty: t, kind: Kind::Axiom, unsafe_: false });
        }
        // Without overlaps or named patterns the matcher is its own splitter.
        let np = self.m.n("namedPattern");
        let splitter_info = MatcherInfo { alt_infos, ..mi.clone() };
        if !mi.overlaps.is_empty() || self.mentions_any(c.ty, &[np]) {
            return Ok(MatchEqns { eqn_names, splitter: None, splitter_info, splitter_type });
        }
        let value = self.cnst(m, &us);
        self.add_realized(Const { name: splitter, lparams: c.lparams.clone(), ty: c.ty, kind: Kind::Def { value, hints: crate::env::Hints::Abbrev }, unsafe_: false });
        Ok(MatchEqns { eqn_names, splitter: Some(splitter), splitter_info, splitter_type: c.ty })
    }

    /// Lean's `simpH?` on the statement `∀ xs, eqs → False` with `num_eqs` equations: the hypothesis that an
    /// earlier alternative does not match, simplified as Lean's tactics do (equations whose sides agree dropped,
    /// pattern variables substituted, `HEq` made `Eq`, constructor equations split into their fields), `None` when
    /// it holds trivially (an equation between different constructors).
    pub(in crate::elab) fn simp_h(&mut self, h: Expr, num_eqs: usize) -> R<Option<Expr>> {
        let saved = self.m.lctx();
        let r = self.simp_h_core(h, num_eqs);
        self.m.set_lctx(saved);
        r
    }

    fn simp_h_core(&mut self, h: Expr, num_eqs: usize) -> R<Option<Expr>> {
        let (all, _) = self.m.forall_telescope(h);
        let (xs, eqs0) = all.split_at(all.len() - num_eqs);
        let mut xs: Vec<Expr> = xs.to_vec();
        let mut eqs: std::collections::VecDeque<Expr> = eqs0.iter().map(|&e| self.m.fdecl(self.m.fvar_id(e)).ty).collect();
        let mut eqs_new: Vec<Expr> = Vec::new();
        let heq = self.m.n("HEq");
        while let Some(t) = eqs.pop_front() {
            if let Some((_, lhs, rhs)) = self.match_eq(t) {
                if self.m.with_transparency(crate::meta::Transparency::Default, |m| m.is_def_eq(lhs, rhs))? {
                    continue;
                }
                if matches!(self.m.st_ref().get(rhs), E::FVar(_)) && xs.contains(&rhs) {
                    let ri = self.m.fvar_id(rhs);
                    for e in eqs.iter_mut().chain(eqs_new.iter_mut()) {
                        *e = self.replace_fvar(*e, ri, lhs);
                    }
                    xs.retain(|&x| x != rhs);
                    let mut ys = Vec::new();
                    for &x in &xs {
                        let d = self.m.fdecl(self.m.fvar_id(x)).clone();
                        if self.has_local(d.ty, rhs) {
                            let t = self.replace_fvar(d.ty, ri, lhs);
                            let y = self.m.push_local(d.name, t, None, d.bi, false);
                            let xi = self.m.fvar_id(x);
                            for e in eqs.iter_mut().chain(eqs_new.iter_mut()) {
                                *e = self.replace_fvar(*e, xi, y);
                            }
                            ys.push(y);
                        } else {
                            ys.push(x);
                        }
                    }
                    xs = ys;
                    continue;
                }
            }
            let (f, args) = self.m.st_ref().app_args(t);
            if self.m.st_ref().const_name(f) == Some(heq) && args.len() == 4 {
                if self.m.is_def_eq(args[0], args[2])? {
                    let e = self.mk_eq(args[1], args[3])?;
                    eqs.push_front(e);
                    continue;
                }
                eqs_new.push(t);
                continue;
            }
            // `injection`: an equation between constructor applications.
            if let Some((_, a, b)) = self.match_eq(t)
                && let (Some((ca, aa)), Some((cb, ba))) = (self.ctor_args(a), self.ctor_args(b))
            {
                if ca != cb {
                    return Ok(None);
                }
                let Some(crate::env::Const { kind: Kind::Ctor { nparams, .. }, .. }) = self.m.find(ca).cloned() else { return err("injection: not a constructor") };
                let np = nparams as usize;
                let mut new = Vec::new();
                for (&x, &y) in aa[np..].iter().zip(&ba[np..]) {
                    let xt = self.m.infer(x)?;
                    if self.m.is_prop(xt) {
                        continue;
                    }
                    new.push(self.mk_eq_heq(x, y)?);
                }
                for e in new.into_iter().rev() {
                    eqs.push_front(e);
                }
                continue;
            }
            eqs_new.push(t);
        }
        let fls = self.m.n("False");
        let mut r = self.cnst(fls, &[]);
        for &e in eqs_new.iter().rev() {
            r = self.mk_arrow(e, r)?;
        }
        let used: Vec<Expr> = xs.iter().copied().filter(|&x| self.has_local(r, x)).collect();
        Ok(Some(self.m.mk_forall(&used, r)?))
    }

    /// Lean's `constructorApp'?`: the constructor and arguments of `e`, a `Nat` offset `x + k` as
    /// `Nat.succ (x + (k-1))`, a numeral `n` as `Nat.succ (n-1)` (`litToCtor`), otherwise after `whnf`.
    fn ctor_args(&mut self, e: Expr) -> Option<(Name, Vec<Expr>)> {
        if let Some((base, k)) = self.is_offset(e) {
            if k == 0 {
                return None;
            }
            let arg = if k == 1 { base } else { let kk = self.mk_nat_lit_of(k - 1); self.mk_nat_add(base, kk) };
            return Some((self.m.k().nat_succ, vec![arg]));
        }
        if let Some(r) = self.constructor_app(e) {
            return Some(r);
        }
        let w = self.m.whnf(e);
        self.constructor_app(w)
    }

    /// Lean's `constructorApp?` with `litToCtor`.
    fn constructor_app(&mut self, e: Expr) -> Option<(Name, Vec<Expr>)> {
        let e = self.m.instantiate_mvars(e);
        if let Some(n) = self.nat_value(e) {
            if n == 0 {
                return Some((self.m.k().nat_zero, Vec::new()));
            }
            let p = self.mk_nat_lit_of(n - 1);
            return Some((self.m.k().nat_succ, vec![p]));
        }
        if let Some(i) = self.lit_int_value(e) {
            return Some(if i < 0 {
                let p = self.mk_nat_lit_of((-(i + 1)) as u64);
                (self.m.n("Int.negSucc"), vec![p])
            } else {
                let p = self.mk_nat_lit_of(i as u64);
                (self.m.n("Int.ofNat"), vec![p])
            });
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        let Some(Const { kind: Kind::Ctor { nparams, nfields, .. }, .. }) = self.m.find(c) else { return None };
        ((*nparams + *nfields) as usize == args.len()).then(|| (c, args.to_vec()))
    }

    /// Lean's `isOffset?`: `(s, k)` for `e` an offset `s + k` with `k > 0` syntactically (`Nat.succ`, `Nat.add`,
    /// `+` at `Nat`).
    fn is_offset(&mut self, e: Expr) -> Option<(Expr, u64)> {
        let (f, args) = self.m.st_ref().app_args(e);
        let n = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c))?;
        let get_offset = |me: &mut Self, a: Expr| me.is_offset(a).unwrap_or((a, 0));
        match (n.as_str(), args.len()) {
            ("Nat.succ", 1) => {
                let (s, k) = get_offset(self, args[0]);
                Some((s, k + 1))
            }
            ("Nat.add", 2) | ("Add.add", 4) | ("HAdd.hAdd", 6) => {
                let (a, b) = (args[args.len() - 2], args[args.len() - 1]);
                if n != "Nat.add" {
                    let nat = self.m.k().nat;
                    let t = args[0];
                    if self.m.st_ref().const_name(t) != Some(nat) {
                        return None;
                    }
                }
                let v = self.nat_value(b)?;
                let (s, k) = get_offset(self, a);
                Some((s, k + v))
            }
            _ => None,
        }
    }

    /// `a + b` at `Nat` (Lean's `mkNatAdd`).
    fn mk_nat_add(&mut self, a: Expr, b: Expr) -> Expr {
        let nat = self.m.k().nat;
        let nat = self.cnst(nat, &[]);
        let inst = self.m.n("instAddNat");
        let inst = self.cnst(inst, &[]);
        let hinst = self.m.n("instHAdd");
        let hinst = self.cnst(hinst, &[crate::level::Level(0)]);
        let hinst = self.m.st().apps(hinst, &[nat, inst]);
        let f = self.m.n("HAdd.hAdd");
        let f = self.cnst(f, &[crate::level::Level(0), crate::level::Level(0), crate::level::Level(0)]);
        self.m.st().apps(f, &[nat, nat, nat, hinst, a, b])
    }

    /// Lean's `getIntValue?`: `OfNat.ofNat Int n _`, or its negation.
    fn lit_int_value(&mut self, e: Expr) -> Option<i128> {
        let int = self.m.n("Int");
        let of_nat = |me: &mut Self, x: Expr| -> Option<i128> {
            let (f, args) = me.m.st_ref().app_args(x);
            let ofn = me.m.n("OfNat.ofNat");
            if me.m.st_ref().const_name(f) != Some(ofn) || args.len() != 3 || me.m.st_ref().const_name(args[0]) != Some(int) {
                return None;
            }
            match me.m.st_ref().get(args[1]) {
                E::Nat(k) => Some(k as i128),
                _ => None,
            }
        };
        if let Some(n) = of_nat(self, e) {
            return Some(n);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let neg = self.m.n("Neg.neg");
        if self.m.st_ref().const_name(f) == Some(neg) && args.len() == 3 {
            return of_nat(self, args[2]).map(|n| -n);
        }
        None
    }
}
