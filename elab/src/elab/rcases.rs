//! `rcases`, `obtain`, `rintro` (Lean's `Elab/Tactic/RCases.lean`) and Batteries' `by_contra`, on Lean's `MVarId.cases`
//! (`Meta/Tactic/Cases.lean` and the `casesOn` instance of `MVarId.induction`).
use super::Elab;
use super::goal::FVarSubst;
use super::tactic::Goals;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Lean's `RCasesPatt`.
#[derive(Clone, Debug)]
pub(super) enum Pat {
    One(Name),
    Clear,
    Explicit(Box<Pat>),
    /// A pattern with its type, the type's syntax and, once `rcases` elaborated it for its target, the type.
    Typed(Box<Pat>, Syntax, Option<Expr>),
    Tuple(Vec<Pat>),
    Alts(Vec<Pat>),
    Paren(Box<Pat>),
}

impl Pat {
    fn blank(e: &mut impl FnMut(&str) -> Name) -> Pat {
        Pat::One(e("_"))
    }
    /// Lean's `RCasesPatt.name?`.
    fn name(&self, underscore: Name, rfl: Name) -> Option<Name> {
        match self {
            Pat::One(n) if *n != underscore && *n != rfl => Some(*n),
            Pat::Paren(p) | Pat::Typed(p, _, _) => p.name(underscore, rfl),
            Pat::Alts(ps) if ps.len() == 1 => ps[0].name(underscore, rfl),
            _ => None,
        }
    }
    fn as_tuple(&self) -> (bool, Vec<Pat>) {
        match self {
            Pat::Paren(p) => p.as_tuple(),
            Pat::Explicit(p) => (true, p.as_tuple().1),
            Pat::Tuple(ps) => (false, ps.clone()),
            p => (false, vec![p.clone()]),
        }
    }
    fn as_alts(&self) -> Vec<Pat> {
        match self {
            Pat::Paren(p) => p.as_alts(),
            Pat::Alts(ps) => ps.clone(),
            p => vec![p.clone()],
        }
    }
}

impl<C: Core> Elab<C> {
    pub(super) fn last_kind(&self, s: &Syntax) -> String {
        let n = s.kind();
        self.m.st_ref().names.last_str(n).unwrap_or("").to_string()
    }

    /// Lean's `RCasesPatt.parse`.
    fn parse_pat(&mut self, s: &Syntax) -> R<Pat> {
        match self.last_kind(s).as_str() {
            "rcasesPatLo" => {
                let p = self.parse_pat(&s.arg(0))?;
                Ok(if s.arg(1).nargs() > 0 { Pat::Typed(Box::new(p), s.arg(1).arg(1), None) } else { p })
            }
            "rcasesPatMed" => {
                let ps: Vec<Pat> = s.arg(0).args().iter().filter(|a| a.atom_val().is_none()).map(|a| self.parse_pat(a)).collect::<R<_>>()?;
                Ok(if ps.len() == 1 { ps.into_iter().next().unwrap() } else { Pat::Alts(ps) })
            }
            "one" => Ok(Pat::One(s.arg(0).ident_name().unwrap_or_else(|| self.m.n("_")))),
            "ignore" => Ok(Pat::One(self.m.n("_"))),
            "clear" => Ok(Pat::Clear),
            "explicit" => Ok(Pat::Explicit(Box::new(self.parse_pat(&s.arg(1))?))),
            "tuple" => {
                let ps = s.arg(1).args().iter().filter(|a| a.atom_val().is_none()).map(|a| self.parse_pat(a)).collect::<R<_>>()?;
                Ok(Pat::Tuple(ps))
            }
            "paren" => Ok(Pat::Paren(Box::new(self.parse_pat(&s.arg(1))?))),
            k => err(format!("rcases: unsupported pattern {k}")),
        }
    }

    /// Lean's `processConstructor`: the names `cases` gives the fields and the patterns they are
    /// matched against.
    fn process_constructor(&mut self, infos: &[BI], explicit: bool, idx: usize, ps: &[Pat]) -> (Vec<Name>, Vec<Pat>) {
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        if idx >= infos.len() {
            return (Vec::new(), Vec::new());
        }
        if !explicit && infos[idx] != BI::Default {
            let (mut ns, mut tl) = self.process_constructor(infos, explicit, idx + 1, ps);
            ns.insert(0, us);
            tl.insert(0, Pat::One(us));
            return (ns, tl);
        }
        if idx + 1 < infos.len() {
            let p = ps.first().cloned().unwrap_or(Pat::One(us));
            let rest = if ps.is_empty() { &[][..] } else { &ps[1..] };
            let (mut ns, mut tl) = self.process_constructor(infos, explicit, idx + 1, rest);
            ns.insert(0, p.name(us, rfl).unwrap_or(us));
            tl.insert(0, p);
            return (ns, tl);
        }
        match ps {
            [] => (vec![us], vec![Pat::One(us)]),
            [p] => (vec![p.name(us, rfl).unwrap_or(us)], vec![p.clone()]),
            ps => {
                let t = Pat::Tuple(ps.to_vec());
                (vec![us], vec![if explicit { Pat::Explicit(Box::new(t)) } else { t }])
            }
        }
    }

    /// The binder infos of a constructor's parameters and fields.
    fn ctor_infos(&mut self, c: Name) -> Vec<BI> {
        let Some(ci) = self.m.find(c) else { return Vec::new() };
        let mut t = ci.ty;
        let mut out = Vec::new();
        while let E::Pi(_, bi, _, b) = self.m.st_ref().get(t) {
            out.push(bi);
            t = b;
        }
        out
    }

    /// Lean's `processConstructors`.
    fn process_constructors(&mut self, params: usize, ctors: &[Name], ps: &[Pat]) -> (Vec<(bool, Vec<Name>)>, Vec<(Name, Vec<Pat>)>) {
        let mut names = Vec::new();
        let mut r = Vec::new();
        let us = self.m.n("_");
        let mut ps = ps.to_vec();
        for (i, &c) in ctors.iter().enumerate() {
            let infos = self.ctor_infos(c);
            let last = i + 1 == ctors.len();
            let (explicit, h) = if last && ps.len() > 1 {
                let all = std::mem::take(&mut ps);
                (false, vec![Pat::Alts(all)])
            } else {
                let p = if ps.is_empty() { Pat::One(us) } else { ps.remove(0) };
                p.as_tuple()
            };
            let (ns, pats) = self.process_constructor(&infos, explicit, params, &h);
            names.push((true, ns));
            r.push((c, pats));
        }
        (names, r)
    }

    /// Whether `cases` on `x` closes `g`, leaving no alternatives.
    pub(super) fn cases_closes(&mut self, g: u32, x: u32) -> bool {
        self.meta_cases(g, x, &[], false, None).is_ok_and(|subs| subs.is_empty())
    }


    fn apply_subst(&mut self, fs: &FVarSubst, e: Expr) -> Expr {
        let mut e = e;
        while let E::FVar(x) = self.m.st_ref().get(e) {
            match fs.get(&x) {
                Some(&v) if v != e => e = v,
                _ => break,
            }
        }
        e
    }

    /// Lean's `rcasesContinue` with `finish` as the final continuation.
    fn rc_continue(&mut self, g: u32, fs: FVarSubst, clears: Vec<u32>, mut pats: Vec<(Pat, Expr)>) -> R<Goals> {
        if pats.is_empty() {
            return self.rc_finish(g, &fs, &clears);
        }
        let (p, e) = pats.remove(0);
        self.rc_core(g, fs, clears, e, p, pats)
    }

    /// Lean's `RCases.finish`: clear the `-` hypotheses (and what depends on them).
    fn rc_finish(&mut self, g: u32, fs: &FVarSubst, clears: &[u32]) -> R<Goals> {
        let mut g = g;
        let mut xs: Vec<u32> = Vec::new();
        for &c in clears {
            let ce = self.m.st().fvar(c);
            let ce = self.apply_subst(fs, ce);
            if let E::FVar(y) = self.m.st_ref().get(ce) {
                xs.push(y);
            }
        }
        if !xs.is_empty() {
            self.goal_type(g);
            let all = self.m.ctx_fvars(self.m.lctx());
            for y in all {
                let d = self.m.fdecl(y);
                let (t, v) = (d.ty, d.val);
                let mut f = self.fvars_of(t);
                if let Some(v) = v {
                    f.extend(self.fvars_of(v));
                }
                if !xs.contains(&y) && f.iter().any(|z| xs.contains(z)) {
                    xs.push(y);
                }
            }
            for &x in xs.iter().rev() {
                g = self.try_clear(g, x);
            }
        }
        Ok(vec![g])
    }

    /// Lean's `rcasesCore`.
    fn rc_core(&mut self, g: u32, fs: FVarSubst, mut clears: Vec<u32>, e: Expr, pat: Pat, rest: Vec<(Pat, Expr)>) -> R<Goals> {
        let e = self.apply_subst(&fs, e);
        self.goal_type(g);
        let rfl = self.m.n("rfl");
        match pat {
            Pat::One(n) if n == rfl => {
                self.synthesize(super::Postpone::No)?;
                let E::FVar(x) = self.m.st_ref().get(e) else { return err("rcases: not a free variable") };
                let (fs, g) = self.subst_eq(g, x, fs)?;
                self.rc_continue(g, fs, clears, rest)
            }
            Pat::One(_) => self.rc_continue(g, fs, clears, rest),
            Pat::Clear => {
                if let E::FVar(x) = self.m.st_ref().get(e) {
                    clears.push(x);
                }
                self.rc_continue(g, fs, clears, rest)
            }
            Pat::Typed(p, ty, elaborated) => {
                let expected = match elaborated {
                    Some(t) => t,
                    None => self.elab_type(&ty)?,
                };
                let et = self.m.infer(e)?;
                if !self.m.is_def_eq(et, expected)? {
                    return err("rcases: type mismatch of the scrutinee");
                }
                if let E::FVar(x) = self.m.st_ref().get(e) {
                    let expected = self.m.instantiate_mvars(expected);
                    if self.m.fdecl(x).ty != expected {
                        let (subst, g) = self.replace_local_defeq(g, x, expected)?;
                        let mut fs = fs;
                        fs.extend(subst);
                        return self.rc_core(g, fs, clears, e, *p, rest);
                    }
                }
                self.rc_core(g, fs, clears, e, *p, rest)
            }
            Pat::Paren(p) => self.rc_core(g, fs, clears, e, *p, rest),
            Pat::Alts(ps) if ps.len() == 1 => {
                let p = ps.into_iter().next().unwrap();
                self.rc_core(g, fs, clears, e, p, rest)
            }
            pat => {
                let E::FVar(x) = self.m.st_ref().get(e) else { return err("rcases: not a free variable") };
                self.synthesize(super::Postpone::No)?;
                let t = self.m.infer(e)?;
                let t = self.m.whnf(t);
                let f = self.m.st_ref().app_fn(t);
                let Some(ind) = self.m.st_ref().const_name(f) else { return err("rcases: not an inductive datatype") };
                let Some(crate::env::Kind::Induct { nparams, ctors, .. }) = self.m.const_kind(ind).cloned() else {
                    return err("rcases: not an inductive datatype");
                };
                let (names, mut r) = self.process_constructors(nparams as usize, &ctors, &pat.as_alts());
                let subs = self.meta_cases(g, x, &names, true, None)?;
                let mut out = Vec::new();
                for s in subs {
                    // `align`: the first remaining pattern for this constructor.
                    let Some(i) = r.iter().position(|(c, _)| Some(*c) == s.ctor) else { continue };
                    let (_, ps) = r.remove(i);
                    let mut fs2 = fs.clone();
                    fs2.extend(s.subst);
                    let mut pats: Vec<(Pat, Expr)> = ps.into_iter().zip(s.fields).collect();
                    pats.extend(rest.iter().cloned());
                    out.extend(self.rc_continue(s.g, fs2, clears.clone(), pats)?);
                }
                Ok(out)
            }
        }
    }

    /// Lean's `generalize` of a term that is not a variable: the goal `∀ x, target[x/e]` applied to
    /// `e`, then `x` introduced.
    fn generalize_term(&mut self, g: u32, e: Expr, name: Name) -> R<(u32, u32)> {
        let target = self.goal_type(g);
        let et = self.m.infer(e)?;
        let abst = self.m.kabstract(target, e)?;
        let t = self.m.st().pi(name, BI::Default, et, abst);
        let ng = self.new_goal_of(g, t);
        let v = self.m.st().app(ng, e);
        self.m.assign(g, v);
        let ng = self.mvar_id(ng);
        let (xs, g2) = self.intro_n(ng, 1, &[name], false, true)?;
        Ok((xs[0], g2))
    }

    /// Lean's `RCases.rcases`.
    /// Lean's `RCases.rcases`: the targets elaborated, those that are not variables or are named
    /// `h : e` generalized (`generalizeExceptFVar`, the variable named by its pattern), then the
    /// patterns matched.
    fn rcases_targets(&mut self, g: u32, tgts: &[(Option<Name>, Syntax)], pat: Pat) -> R<Goals> {
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let pats: Vec<Pat> = match tgts.len() {
            0 => return Ok(vec![g]),
            1 => vec![pat],
            n => {
                let infos = vec![BI::Default; n];
                self.process_constructor(&infos, false, 0, &pat.as_tuple().1).1
            }
        };
        let mut g = g;
        let mut pairs = Vec::new();
        for ((h, t), p) in tgts.iter().zip(pats) {
            self.goal_type(g);
            // The type and the target are synthesized together (Lean's `rcases` runs in one
            // `withSynthesize`), so the type's tactic blocks run.
            // A typed pattern keeps the type elaborated here (`exprToSyntax`).
            let (p, ty_stx) = match p {
                Pat::Typed(p2, ty_stx, _) => (*p2, Some(ty_stx)),
                p => (p, None),
            };
            let (e, ty) = self.with_synthesize(|el| {
                let ty = match &ty_stx {
                    Some(s) => Some(el.elab_type(s)?),
                    None => None,
                };
                Ok((el.elab_ensuring(t, ty)?, ty))
            })?;
            let p = match (ty_stx, ty) {
                (Some(s), Some(ty)) => Pat::Typed(Box::new(p), s, Some(self.m.instantiate_mvars(ty))),
                _ => p,
            };
            let e = self.m.instantiate_mvars(e);
            let x = match (self.m.st_ref().get(e), h) {
                (E::FVar(x), None) => x,
                (_, Some(h)) => {
                    let n = p.name(us, rfl);
                    let (vars, g2) = self.generalize(g, &[(e, n, Some(*h))])?;
                    g = g2;
                    vars[0]
                }
                _ => {
                    let n = p.name(us, rfl).unwrap_or_else(|| {
                        let x = self.m.n("x");
                        self.inaccessible(x)
                    });
                    let (x, g2) = self.generalize_term(g, e, n)?;
                    g = g2;
                    x
                }
            };
            let xe = self.m.st().fvar(x);
            pairs.push((p, xe));
        }
        self.rc_continue(g, FVarSubst::default(), Vec::new(), pairs)
    }

    /// `rcases e,* (with pat)?`.
    pub(super) fn tac_rcases(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let pat = if stx.arg(2).nargs() > 0 { self.parse_pat(&stx.arg(2).arg(1))? } else { Pat::Tuple(Vec::new()) };
        let mut tgts = Vec::new();
        for t in stx.arg(1).args().iter().filter(|a| a.atom_val().is_none()) {
            // `h : e`, the name a `binderIdent`.
            let h = (t.arg(0).nargs() > 0).then(|| t.arg(0).arg(0).arg(0).ident_name().unwrap_or_else(|| {
                let h = self.m.n("h");
                self.inaccessible(h)
            }));
            tgts.push((h, t.arg(1)));
        }
        let gs = self.rcases_targets(g, &tgts, pat)?;
        goals.splice(0..1, gs);
        Ok(())
    }

    /// `obtain pat (: ty)? (:= vals)?`.
    pub(super) fn tac_obtain(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let pat = if stx.arg(1).nargs() > 0 { Some(self.parse_pat(&stx.arg(1).arg(0))?) } else { None };
        let ty = (stx.arg(2).nargs() > 0).then(|| stx.arg(2).arg(1));
        if stx.arg(3).nargs() > 0 {
            let mut p = pat.unwrap_or_else(|| Pat::blank(&mut |s| self.m.n(s)));
            if let Some(t) = ty {
                p = Pat::Typed(Box::new(p), t, None);
            }
            let vals: Vec<(Option<Name>, Syntax)> = stx.arg(3).arg(1).args().iter().filter(|a| a.atom_val().is_none()).map(|a| (None, a.clone())).collect();
            let gs = self.rcases_targets(g, &vals, p)?;
            goals.splice(0..1, gs);
            return Ok(());
        }
        let Some(t) = ty else { return err("obtain requires either an expected type or a value") };
        // `obtainNone`: a goal for the type first, then the match on the new hypothesis.
        self.goal_type(g);
        let tye = self.with_synthesize(|el| el.elab_type(&t))?;
        let this = self.m.n("this");
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let p = pat.unwrap_or(Pat::One(this));
        let g1 = self.m.new_mvar(tye, MKind::SyntheticOpaque);
        let name = p.name(us, rfl).unwrap_or(this);
        let g2 = self.assert_hyp(g, name, tye, g1)?;
        let (v, g3) = self.intro_n(g2, 1, &[], false, false)?;
        let ve = self.m.st().fvar(v[0]);
        let gs = self.rc_core(g3, FVarSubst::default(), Vec::new(), ve, p, Vec::new())?;
        let mut all = vec![self.mvar_id(g1)];
        all.extend(gs);
        goals.splice(0..1, all);
        Ok(())
    }

    /// `rintro pats* (: ty)?`.
    pub(super) fn tac_rintro(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let ty = (stx.arg(2).nargs() > 0).then(|| stx.arg(2).arg(1));
        let pats = self.expand_rintro_patterns(stx.arg(1).args(), ty.as_ref())?;
        let g = self.main_goal_pub(goals)?;
        let mut cur = vec![g];
        for p in pats {
            let mut next = Vec::new();
            for g in cur {
                next.extend(self.rintro_one(g, p.clone())?);
            }
            cur = next;
        }
        goals.splice(0..1, cur);
        Ok(())
    }

    /// Lean's `expandRIntroPats`: flatten grouped binders, applying the nearest enclosing type to each pattern.
    pub(super) fn expand_rintro_patterns(&mut self, pats: &[Syntax], ty: Option<&Syntax>) -> R<Vec<Pat>> {
        let mut out = Vec::new();
        for p in pats {
            match self.last_kind(p).as_str() {
                "one" => {
                    let pat = self.parse_pat(&p.arg(0))?;
                    out.push(match ty {
                        Some(ty) => Pat::Typed(Box::new(pat), ty.clone(), None),
                        None => pat,
                    });
                }
                "binder" => {
                    let inner_ty = (p.arg(2).nargs() > 0).then(|| p.arg(2).arg(1));
                    out.extend(self.expand_rintro_patterns(p.arg(1).args(), inner_ty.as_ref().or(ty))?);
                }
                _ => return err("rintro: unsupported binder pattern"),
            }
        }
        Ok(out)
    }

    /// `rintro p` for one binder of the target of `g`.
    pub(super) fn rintro_one(&mut self, g: u32, p: Pat) -> R<Goals> {
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let name = p.name(us, rfl).unwrap_or(us);
        let (v, g2) = self.intro_n(g, 1, &[name], false, false)?;
        let ve = self.m.st().fvar(v[0]);
        self.rc_core(g2, FVarSubst::default(), Vec::new(), ve, p, Vec::new())
    }

    /// Batteries' `by_contra pat? (: ty)?`: `by_contra_core; rintro (pat (: ty)?)`, where
    /// `by_contra_core` turns `¬q` into `q → False`, else refines `@Decidable.byContradiction _ _ ?_`
    /// when the target is decidable, else `@Classical.byContradiction _ ?_`.
    pub(super) fn tac_by_contra(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let target = self.goal_type(g);
        let fls = self.mk_const_app("False", &[], &[]);
        // `falseOrByContra` reads the target at reducible transparency: `a ≠ b` is `¬ a = b`.
        let tw = self.m.whnf_r(target);
        let (f, args) = self.m.st_ref().app_args(tw);
        let new_ty = if self.m.st_ref().const_name(f) == Some(self.m.n("Not")) && args.len() == 1 {
            let x = self.m.n("a");
            self.m.st().pi(x, BI::Default, args[0], fls)
        } else {
            let not = self.mk_const_app("Not", &[], &[target]);
            let x = self.m.n("a");
            self.m.st().pi(x, BI::Default, not, fls)
        };
        let ng = self.m.new_mvar(new_ty, MKind::SyntheticOpaque);
        let v = if self.m.st_ref().const_name(f) == Some(self.m.n("Not")) && args.len() == 1 {
            ng
        } else {
            let dec = self.mk_const_app("Decidable", &[], &[target]);
            match self.m.synth_instance(dec)? {
                Some(inst) => self.mk_const_app("Decidable.byContradiction", &[], &[target, inst, ng]),
                None => self.mk_const_app("Classical.byContradiction", &[], &[target, ng]),
            }
        };
        self.m.assign(g, v);
        let g = self.mvar_id(ng);
        let this = self.m.n("this");
        let mut p = if stx.arg(1).nargs() > 0 { self.parse_pat(&stx.arg(1).arg(0))? } else { Pat::One(this) };
        if stx.arg(2).nargs() > 0 {
            p = Pat::Typed(Box::new(p), stx.arg(2).arg(1), None);
        }
        let us = self.m.n("_");
        let rfl = self.m.n("rfl");
        let name = p.name(us, rfl).unwrap_or(us);
        let (v, g2) = self.intro_n(g, 1, &[name], false, false)?;
        let ve = self.m.st().fvar(v[0]);
        let gs = self.rc_core(g2, FVarSubst::default(), Vec::new(), ve, p, Vec::new())?;
        goals.splice(0..1, gs);
        Ok(())
    }
}
