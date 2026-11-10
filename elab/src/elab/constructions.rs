//! Lean's auxiliary constructions of an inductive type from its recursor (`Lean.Meta.Constructions`): `casesOn`
//! (Lean's `mkCasesOn`, through the projections for a structure-like proposition), `recOn` (`mkRecOn`) and
//! `ctorIdx` (`mkCtorIdx`).
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Hints, Kind};
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// The binders of `t` as locals, with the body under them.
    fn telescope_locals(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let mut t = t;
        while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        (xs, t)
    }

    /// The recursor of `ind` with its counts: parameters, motives, minor premises and indices.
    fn recursor(&mut self, ind: Name) -> R<(Const, usize, usize, usize, usize)> {
        let rec_name = self.m.st().names.str(ind, "rec");
        let Some(rec) = self.m.env().get(rec_name).cloned() else {
            return err(format!("unknown recursor of '{}'", self.m.st_ref().names.display(ind)));
        };
        let Kind::Rec { nparams, nmotives, nminors, nindices, .. } = rec.kind else { unreachable!("a recursor") };
        Ok((rec, nparams as usize, nmotives as usize, nminors as usize, nindices as usize))
    }

    /// Lean's `isCasesOnViaProjs`: `ind` is a structure-like proposition (one constructor, no indices, not
    /// recursive) that eliminates into every universe, so its fields are proofs its projections give.
    fn is_cases_on_via_projs(&mut self, ind: Name) -> bool {
        let Some(c) = self.m.env().get(ind).cloned() else { return false };
        let Kind::Induct { nindices, ctors, is_rec, .. } = c.kind else { return false };
        if ctors.len() != 1 || nindices != 0 || is_rec {
            return false;
        }
        let mut t = c.ty;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            t = b;
        }
        if !matches!(self.m.st_ref().get(t), E::Sort(l) if l == crate::level::LevelStore::ZERO) {
            return false;
        }
        // Large elimination: the recursor has a universe of its own for the motive.
        let rec_name = self.m.st().names.str(ind, "rec");
        self.m.env().get(rec_name).is_some_and(|r| r.lparams.len() > c.lparams.len())
    }

    /// Lean's `mkCasesOnViaProjs?`: `I.casesOn` of a structure-like proposition, its minor premise applied to the
    /// projections of the major premise; parameters, motive, major premise, minor premise.
    fn mk_cases_on_via_projs(&mut self, ind: Name) -> R<Const> {
        let (rec, np, _, _, _) = self.recursor(ind)?;
        let Some(Kind::Induct { ctors, .. }) = self.m.env().get(ind).map(|c| c.kind.clone()) else { unreachable!("an inductive type") };
        let Some(Kind::Ctor { nfields, .. }) = self.m.env().get(ctors[0]).map(|c| c.kind.clone()) else { unreachable!("a constructor") };
        let lctx = self.m.lctx();
        let mut xs = Vec::new();
        let mut t = rec.ty;
        for _ in 0..np + 2 {
            let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { unreachable!("the recursor's binders") };
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        let E::Pi(mn, mbi, self_ty, _) = self.m.st_ref().get(t) else { unreachable!("the major premise") };
        let major = self.m.push_local(mn, self_ty, None, mbi, false);
        let motive = xs[np];
        let minor = xs[np + 1];
        let fields: Vec<Expr> = (0..nfields).map(|i| self.m.st().mk(E::Proj(ind, i, major))).collect();
        let mut ys = xs[..np].to_vec();
        ys.extend([motive, major, minor]);
        let body = self.m.st().app(motive, major);
        let ty = self.m.mk_forall(&ys, body)?;
        let app = self.m.st().apps(minor, &fields);
        let value = self.m.mk_lambda(&ys, app)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "casesOn");
        Ok(Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: rec.unsafe_ })
    }

    /// Lean's `mkCasesOn`: `I.casesOn`, the recursor of `ind` on one motive with its minor premises' inductive
    /// hypotheses dropped, its indices and major premise before the minor premises.
    pub fn mk_cases_on(&mut self, ind: Name) -> R<Const> {
        if self.is_cases_on_via_projs(ind) {
            return self.mk_cases_on_via_projs(ind);
        }
        let (rec, np, nmotives, nminors, nindices) = self.recursor(ind)?;
        let Some(Kind::Induct { ctors, .. }) = self.m.env().get(ind).map(|c| c.kind.clone()) else {
            return err("not an inductive type");
        };
        let lctx = self.m.lctx();
        let (xs, body) = self.telescope_locals(rec.ty);
        let params = xs[..np].to_vec();
        let motives = xs[np..np + nmotives].to_vec();
        let minors = xs[np + nmotives..np + nmotives + nminors].to_vec();
        let indices = xs[np + nmotives + nminors..np + nmotives + nminors + nindices].to_vec();
        let major = xs[np + nmotives + nminors + nindices];
        // This type's motive, the head of the recursor's result; the others of a mutual or nested block are
        // constantly `PUnit` at the elimination universe, their minor premises `PUnit.unit`.
        let motive = self.m.st().app_args(body).0;
        let u = {
            let mut t = self.m.fdecl(self.m.fvar_id(motive)).ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                t = b;
            }
            let E::Sort(u) = self.m.st_ref().get(t) else { unreachable!("a motive's sort") };
            u
        };
        let punit = self.m.n("PUnit");
        let punit = self.m.st().cnst(punit, &[u]);
        let unit = self.m.n("PUnit.unit");
        let unit = self.m.st().cnst(unit, &[u]);
        let mut others: Vec<(u32, Expr)> = Vec::new();
        for &m in &motives {
            if m != motive {
                let mt = self.m.fdecl(self.m.fvar_id(m)).ty;
                let inner = self.m.lctx();
                let (ys, _) = self.telescope_locals(mt);
                let lam = self.m.mk_lambda(&ys, punit)?;
                self.m.set_lctx(inner);
                others.push((self.m.fvar_id(m), lam));
            }
        }
        let mut new_minors = Vec::new();
        let mut rec_minors = Vec::new();
        let mut cidx = 0;
        for &mi in &minors {
            let (mname, mbi, mt) = {
                let d = self.m.fdecl(self.m.fvar_id(mi));
                (d.name, d.bi, d.ty)
            };
            let inner = self.m.lctx();
            let (ys, mbody) = self.telescope_locals(mt);
            if self.m.st().app_args(mbody).0 != motive {
                let lam = self.m.mk_lambda(&ys, unit)?;
                self.m.set_lctx(inner);
                rec_minors.push(lam);
                continue;
            }
            let nfields = match self.m.env().get(ctors[cidx]).map(|c| c.kind.clone()) {
                Some(Kind::Ctor { nfields, .. }) => nfields as usize,
                _ => return err("not a constructor"),
            };
            cidx += 1;
            // The minor premise without its inductive hypotheses.
            let ty = self.m.mk_forall(&ys[..nfields], mbody)?;
            self.m.set_lctx(inner);
            let nm = self.m.push_local(mname, ty, None, mbi, false);
            new_minors.push(nm);
            // The recursor's minor premise: `fun fields ihs => minor fields`.
            let inner = self.m.lctx();
            let (ys, _) = self.telescope_locals(mt);
            let app = self.m.st().apps(nm, &ys[..nfields]);
            let lam = self.m.mk_lambda(&ys, app)?;
            self.m.set_lctx(inner);
            rec_minors.push(lam);
        }
        let us: Vec<Level> = rec.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let r = self.m.st().cnst(rec.name, &us);
        let mut args = params.clone();
        args.extend(&motives);
        args.extend(&rec_minors);
        args.extend(&indices);
        args.push(major);
        let mut value = self.m.st().apps(r, &args);
        // The other motives substituted, their applications beta-reduced (`instantiateBetaRev`).
        value = self.m.st().replace(value, &mut |st, x, _| {
            let (h, args) = st.app_args(x);
            let E::FVar(f) = st.get(h) else { return None };
            let &(_, lam) = others.iter().find(|o| o.0 == f)?;
            Some(st.beta(lam, &args))
        });
        let mut bs = params;
        bs.push(motive);
        bs.extend(&indices);
        bs.push(major);
        bs.extend(&new_minors);
        let ty = self.m.mk_forall(&bs, body)?;
        let value = self.m.mk_lambda(&bs, value)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "casesOn");
        Ok(Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: rec.unsafe_ })
    }

    /// Lean's `mkRecOn`: `I.recOn`, the recursor of `ind` with its minor premises after its major premise; for a
    /// structure-like proposition, its `casesOn` (`mkRecOnViaCasesOn?`).
    pub fn mk_rec_on(&mut self, ind: Name) -> R<Const> {
        if self.is_cases_on_via_projs(ind) {
            let c = self.mk_cases_on_via_projs(ind)?;
            let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let value = self.m.st().cnst(c.name, &us);
            let name = self.m.st().names.str(ind, "recOn");
            return Ok(Const { name, lparams: c.lparams, ty: c.ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: c.unsafe_ });
        }
        let (rec, np, nmotives, nminors, nindices) = self.recursor(ind)?;
        let lctx = self.m.lctx();
        let (xs, body) = self.telescope_locals(rec.ty);
        let pm = np + nmotives;
        let minors = xs[pm..pm + nminors].to_vec();
        let rest = xs[pm + nminors..pm + nminors + nindices + 1].to_vec();
        let us: Vec<Level> = rec.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let r = self.m.st().cnst(rec.name, &us);
        let value = self.m.st().apps(r, &xs);
        let mut bs = xs[..pm].to_vec();
        bs.extend(&rest);
        bs.extend(&minors);
        let ty = self.m.mk_forall(&bs, body)?;
        let value = self.m.mk_lambda(&bs, value)?;
        self.m.set_lctx(lctx);
        let name = self.m.st().names.str(ind, "recOn");
        Ok(Const { name, lparams: rec.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: rec.unsafe_ })
    }
}

impl<C: Core> Elab<C> {
    /// Lean's `mkCtorIdx`: `I.ctorIdx : ∀ {params indices}, I params indices → Nat`, the constructor index of a
    /// value through `casesOn`, the literal `0` with one constructor; none for a proposition or a type that
    /// eliminates only into propositions.
    pub fn mk_ctor_idx(&mut self, ind: Name) -> R<Option<Const>> {
        let Some(c) = self.m.env().get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, nindices, ctors, .. } = c.kind.clone() else { return err("not an inductive type") };
        let mut t = c.ty;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            t = b;
        }
        if matches!(self.m.st_ref().get(t), E::Sort(l) if l == crate::level::LevelStore::ZERO) {
            return Ok(None);
        }
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(cases) = self.m.env().get(cases_on).cloned() else { return err("casesOn first") };
        if cases.lparams.len() <= c.lparams.len() {
            return Ok(None);
        }
        let (np, ni) = (nparams as usize, nindices as usize);
        let us: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let lctx = self.m.lctx();
        // `withImplicitBinderInfos`: the parameters and indices implicit.
        let mut xs = Vec::new();
        let mut t = c.ty;
        for _ in 0..np + ni {
            let E::Pi(x, _, d, b) = self.m.st_ref().get(t) else { unreachable!("the type's binders") };
            let h = self.m.push_local(x, d, None, crate::expr::BI::Implicit, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        let k = self.m.st().cnst(ind, &us);
        let ind_ty = self.m.st().apps(k, &xs);
        let nat = self.m.n("Nat");
        let nat = self.m.st().cnst(nat, &[]);
        let xn = self.m.n("x");
        let x = self.m.push_local(xn, ind_ty, None, crate::expr::BI::Default, false);
        let value = if ctors.len() == 1 {
            self.m.st().nat_lit(0)
        } else {
            let mut ixs = xs[np..].to_vec();
            ixs.push(x);
            let motive = self.m.mk_lambda(&ixs, nat)?;
            let mut cus = vec![self.m.st().lv.succ(crate::level::LevelStore::ZERO)];
            cus.extend(&us);
            let f = self.m.st().cnst(cases_on, &cus);
            let mut args = xs[..np].to_vec();
            args.push(motive);
            args.extend(&xs[np..]);
            args.push(x);
            for &ctor in &ctors {
                let Some(Kind::Ctor { cidx, nfields, .. }) = self.m.env().get(ctor).map(|k| k.kind.clone()) else { unreachable!("a constructor") };
                let cty = self.m.env().get(ctor).map(|k| k.ty).expect("a constructor");
                let cty = self.m.st().instantiate_lparams(cty, &c.lparams, &us);
                let inner = self.m.lctx();
                let mut cty = cty;
                for &p in &xs[..np] {
                    let E::Pi(_, _, _, b) = self.m.st_ref().get(cty) else { unreachable!("the constructor's parameters") };
                    cty = self.m.st().instantiate1(b, p);
                }
                let mut ys = Vec::new();
                for _ in 0..nfields {
                    let E::Pi(y, bi, d, b) = self.m.st_ref().get(cty) else { unreachable!("the constructor's fields") };
                    let h = self.m.push_local(y, d, None, bi, false);
                    ys.push(h);
                    cty = self.m.st().instantiate1(b, h);
                }
                let lit = self.m.st().nat_lit(cidx as u64);
                let alt = self.m.mk_lambda(&ys, lit)?;
                self.m.set_lctx(inner);
                args.push(alt);
            }
            self.m.st().apps(f, &args)
        };
        let arrow = self.m.st().pi(xn, crate::expr::BI::Default, ind_ty, nat);
        let ty = self.m.mk_forall(&xs, arrow)?;
        let mut all = xs.clone();
        all.push(x);
        let value = self.m.mk_lambda(&all, value)?;
        self.m.set_lctx(lctx);
        let hints = self.regular_hints(value);
        let name = self.m.st().names.str(ind, "ctorIdx");
        Ok(Some(Const { name, lparams: c.lparams.clone(), ty, kind: Kind::Def { value, hints }, unsafe_: c.unsafe_ }))
    }
}

/// `constructions-check ENV`: `casesOn` and `recOn` made for every inductive type of the environment against the
/// stock ones: type and value up to binder names, binder kinds, universe parameters.
pub fn constructions_check<C: Core>(e: &mut Elab<C>) {
    let show = std::env::var_os("LEAP_CONSTR_SHOW").is_some();
    let only = std::env::var("LEAP_CONSTR_ONLY").ok();
    let n = e.m.st_ref().names.len() as u32;
    let mut inds = Vec::new();
    for i in 0..n {
        let c = Name(i);
        if matches!(e.m.env().get(c).map(|k| &k.kind), Some(Kind::Induct { .. })) {
            inds.push(c);
        }
    }
    inds.sort_by_key(|&d| e.m.st_ref().names.display(d));
    for which in ["casesOn", "recOn", "ctorIdx"] {
        let (mut same, mut differ, mut failed, mut absent) = (0, 0, 0, 0);
        let mut reasons: rustc_hash::FxHashMap<String, usize> = Default::default();
        for &ind in &inds {
            if only.as_ref().is_some_and(|o| *o != e.m.st_ref().names.display(ind)) {
                continue;
            }
            let sn = e.m.st().names.str(ind, which);
            let Some(stock) = e.m.env().get(sn).cloned() else {
                absent += 1;
                continue;
            };
            e.reset();
            let ours = match which {
                "casesOn" => e.mk_cases_on(ind),
                "recOn" => e.mk_rec_on(ind),
                _ => match e.mk_ctor_idx(ind) {
                    Ok(Some(c)) => Ok(c),
                    Ok(None) => crate::meta::err("no ctorIdx for this type"),
                    Err(x) => Err(x),
                },
            };
            let ours = match ours {
                Ok(c) => c,
                Err(x) => {
                    failed += 1;
                    let s = format!("{x:?}");
                    *reasons.entry(s[..s.len().min(100)].to_string()).or_default() += 1;
                    continue;
                }
            };
            let sv = stock.value();
            let ok = ours.lparams == stock.lparams
                && super::predef::dev::alpha_eq_levels(e, ours.ty, stock.ty, &mut Default::default())
                && same_binders(e, ours.ty, stock.ty)
                && match (ours.value(), sv) {
                    (Some(a), Some(b)) => super::predef::dev::alpha_eq_levels(e, a, b, &mut Default::default()),
                    _ => false,
                };
            if ok {
                same += 1;
            } else {
                differ += 1;
                if show {
                    eprintln!("{which} {}: differs", e.m.st_ref().names.display(ind));
                    eprintln!("  ours:  {}", crate::pp::pp(&e.m, ours.ty, 30));
                    eprintln!("  stock: {}", crate::pp::pp(&e.m, stock.ty, 30));
                    if let (Some(a), Some(b)) = (ours.value(), sv) {
                        eprintln!("  ours  := {}", crate::pp::pp(&e.m, a, 30));
                        eprintln!("  stock := {}", crate::pp::pp(&e.m, b, 30));
                    }
                }
            }
        }
        println!("{which}: {same} same, {differ} differ, {failed} failed, {absent} without a stock one");
        let mut rs: Vec<_> = reasons.into_iter().collect();
        rs.sort_by(|a, b| b.1.cmp(&a.1));
        for (r, k) in rs.iter().take(10) {
            println!("  {k} {r}");
        }
    }
}

/// Whether the binders of `a` and `b` have the same kinds, in order.
fn same_binders<C: Core>(e: &Elab<C>, a: Expr, b: Expr) -> bool {
    let st = e.m.st_ref();
    let (mut a, mut b) = (a, b);
    loop {
        match (st.get(a), st.get(b)) {
            (E::Pi(_, x, _, p), E::Pi(_, y, _, q)) => {
                if x != y {
                    return false;
                }
                a = p;
                b = q;
            }
            (E::Pi(..), _) | (_, E::Pi(..)) => return false,
            _ => return true,
        }
    }
}
