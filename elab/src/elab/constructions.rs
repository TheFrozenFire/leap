//! Lean's auxiliary constructions of an inductive type from its recursor (`Lean.Meta.Constructions`): `casesOn`
//! (Lean's `mkCasesOn`, through the projections for a structure-like proposition), `recOn` (`mkRecOn`) and
//! `ctorIdx` (`mkCtorIdx`), and `ctorElimType`, `ctorElim` and each constructor's `elim` (`mkCtorElim`).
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


impl<C: Core> Elab<C> {
    fn cnst_named(&mut self, n: &str, us: &[Level]) -> Expr {
        let n = self.m.n(n);
        self.m.st().cnst(n, us)
    }

    /// The universe parameters of `c` as levels.
    fn lparam_levels(&mut self, c: &Const) -> Vec<Level> {
        c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect()
    }

    /// Lean's `reassocMax`: the arguments of a nest of `max`, nested to the right.
    fn reassoc_max(&mut self, l: Level) -> Level {
        fn args(lv: &crate::level::LevelStore, l: Level, out: &mut Vec<Level>) {
            match lv.get(l) {
                crate::level::LNode::Max(a, b) => {
                    args(lv, a, out);
                    args(lv, b, out);
                }
                _ => out.push(l),
            }
        }
        let mut xs = Vec::new();
        args(&self.m.st_ref().lv, l, &mut xs);
        let mut r = xs.pop().expect("a level");
        for &x in xs.iter().rev() {
            r = self.m.st().lv.max_raw(x, r);
        }
        r
    }

    /// Lean's `mkNatLookupTableLifting`: `es[i]` for `i < es.size`, each lifted to the greatest of their universes
    /// (`PULift`), by a binary search on `n` (`mkNatLookupTable`).
    fn nat_lookup_table_lifting(&mut self, n: Expr, es: &[Expr]) -> R<Expr> {
        let mut u = self.m.get_level(es[0])?;
        for &e in &es[1..] {
            let l = self.m.get_level(e)?;
            u = self.m.st().lv.max(u, l);
        }
        let u = self.m.normalize_level(u);
        let u = self.reassoc_max(u);
        let one = self.m.st().lv.one();
        let u1 = self.m.st().lv.max(u, one);
        let u1 = self.m.normalize_level(u1);
        let u1 = self.reassoc_max(u1);
        let mut lifted = Vec::new();
        for &e in es {
            let s = self.m.get_level(e)?;
            let f = self.cnst_named("PULift", &[u, s]);
            lifted.push(self.m.st().app(f, e));
        }
        let ty = self.m.st().sort(u1);
        let tu = self.m.get_level(ty)?;
        Ok(self.nat_lookup(n, ty, tu, &lifted, 0, lifted.len()))
    }

    fn nat_lookup(&mut self, n: Expr, ty: Expr, u: Level, es: &[Expr], start: usize, stop: usize) -> Expr {
        if start + 1 == stop {
            return es[start];
        }
        let mid = (start + stop) / 2;
        let low = self.nat_lookup(n, ty, u, es, start, mid);
        let high = self.nat_lookup(n, ty, u, es, mid, stop);
        let ble = self.cnst_named("Nat.ble", &[]);
        let lit = self.m.st().nat_lit((mid - 1) as u64);
        let c = self.m.st().apps(ble, &[n, lit]);
        let cond = self.cnst_named("cond", &[u]);
        self.m.st().apps(cond, &[ty, c, low, high])
    }

    /// Lean's `mkEq`: `a = b`.
    fn eq_of(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        let eq = self.cnst_named("Eq", &[u]);
        Ok(self.m.st().apps(eq, &[t, a, b]))
    }

    /// The type `α` and sides of the equation `h` proves.
    fn eq_sides(&mut self, h: Expr) -> R<(Expr, Expr, Expr)> {
        let t = self.m.infer(h)?;
        let t = self.m.whnf(t);
        let (f, args) = self.m.st().app_args(t);
        match self.m.st_ref().get(f) {
            E::Const(n, _) if self.m.st_ref().names.display(n) == "Eq" && args.len() == 3 => Ok((args[0], args[1], args[2])),
            _ => err("equality proof expected"),
        }
    }

    /// Lean's `mkEqSymm`.
    fn eq_symm_of(&mut self, h: Expr) -> R<Expr> {
        let (a, x, y) = self.eq_sides(h)?;
        let u = self.m.get_level(a)?;
        let f = self.cnst_named("Eq.symm", &[u]);
        Ok(self.m.st().apps(f, &[a, x, y, h]))
    }

    /// Lean's `mkEqNDRec motive h1 h2`.
    fn eq_ndrec_of(&mut self, motive: Expr, h1: Expr, h2: Expr) -> R<Expr> {
        let (a, x, y) = self.eq_sides(h2)?;
        let u2 = self.m.get_level(a)?;
        let mt = self.m.infer(motive)?;
        let E::Pi(_, _, _, b) = self.m.st_ref().get(mt) else { return err("invalid motive") };
        let E::Sort(u1) = self.m.st_ref().get(b) else { return err("invalid motive") };
        let f = self.cnst_named("Eq.ndrec", &[u1, u2]);
        Ok(self.m.st().apps(f, &[a, x, motive, h1, y, h2]))
    }

    /// The argument and levels of `t` reduced to `PULift t'`.
    fn pulift_of(&mut self, t: Expr) -> R<(Expr, crate::level::Levels)> {
        let t = self.m.whnf(t);
        let (f, args) = self.m.st().app_args(t);
        match self.m.st_ref().get(f) {
            E::Const(n, us) if self.m.st_ref().names.display(n) == "PULift" && args.len() == 1 => Ok((args[0], us)),
            _ => err("expected a PULift type"),
        }
    }

    /// Lean's `mkCtorElim`: for a type that is not a proposition, eliminates into every universe and has more than
    /// one constructor, `I.ctorElimType` (the minor premise of constructor `i` by a lookup on `i`), `I.ctorElim`
    /// (`casesOn` for the constructor `I.ctorIdx` says) and each constructor's `C.elim`; nothing otherwise.
    pub fn mk_ctor_elims(&mut self, ind: Name) -> R<Vec<Const>> {
        let ctor_idx = self.m.st().names.str(ind, "ctorIdx");
        let Some(info) = self.m.env().get(ind).cloned() else { return err("not an inductive type") };
        let Kind::Induct { nparams, nindices, ctors, .. } = info.kind.clone() else { return err("not an inductive type") };
        if self.m.env().get(ctor_idx).is_none() || ctors.len() <= 1 {
            return Ok(Vec::new());
        }
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(cases) = self.m.env().get(cases_on).cloned() else { return err("casesOn first") };
        if cases.lparams.len() <= info.lparams.len() {
            return Ok(Vec::new());
        }
        let (np, ni) = (nparams as usize, nindices as usize);
        let lv = self.lparam_levels(&cases);
        let us = lv[1..].to_vec();
        let nat = self.cnst_named("Nat", &[]);
        let one = self.m.st().lv.one();
        let ty_name = self.m.st().names.str(ind, "ctorElimType");
        let elim_name = self.m.st().names.str(ind, "ctorElim");
        let mut out = Vec::new();
        // `ctorElimType`.
        {
            let lctx = self.m.lctx();
            let (xs, _) = self.telescope_locals(cases.ty);
            let alts = xs[np + 1 + ni + 1..].to_vec();
            let ci = self.m.n("ctorIdx");
            let k = self.m.push_local(ci, nat, None, crate::expr::BI::Default, false);
            let mut es = Vec::new();
            for &a in &alts {
                es.push(self.m.fdecl(self.m.fvar_id(a)).ty);
            }
            let table = self.nat_lookup_table_lifting(k, &es)?;
            let mut bs = xs[..np + 1].to_vec();
            bs.push(k);
            let value = self.m.mk_lambda(&bs, table)?;
            let ty = self.m.infer(value)?;
            self.m.set_lctx(lctx);
            let c = Const { name: ty_name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: cases.unsafe_ };
            self.m.add_aux(c.clone());
            out.push(c);
        }
        // `ctorElim`.
        {
            let lctx = self.m.lctx();
            let (xs, _) = self.telescope_locals(cases.ty);
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let mut ism = xs[np + 1..np + 1 + ni + 1].to_vec();
            let ci = self.m.n("ctorIdx");
            let k = self.m.push_local(ci, nat, None, crate::expr::BI::Default, false);
            let ktf = self.m.st().cnst(ty_name, &lv);
            let mut pm = params.clone();
            pm.push(motive);
            let ktf = self.m.st().apps(ktf, &pm);
            let ktype = self.m.st().app(ktf, k);
            let cidx = self.m.st().cnst(ctor_idx, &us);
            let mut pi = params.clone();
            pi.extend(&ism);
            let ctor_app = self.m.st().apps(cidx, &pi);
            let htype = self.eq_of(k, ctor_app)?;
            let hn = self.m.n("h");
            let h = self.m.push_local(hn, htype, None, crate::expr::BI::Default, false);
            let kn = self.m.n("k");
            let kk = self.m.push_local(kn, ktype, None, crate::expr::BI::Default, false);
            let mi = self.m.st().apps(motive, &ism);
            let xn = self.m.n("x");
            let arrow = self.m.st().pi(xn, crate::expr::BI::Default, htype, mi);
            let motive2 = self.m.mk_lambda(&ism, arrow)?;
            let f = self.m.st().cnst(cases_on, &lv);
            let mut args = params.clone();
            args.push(motive2);
            args.extend(&ism);
            for (i, &ctor) in ctors.iter().enumerate() {
                let cf = self.m.st().cnst(ctor, &us);
                let capp = self.m.st().apps(cf, &params);
                let ct = self.m.infer(capp)?;
                let inner = self.m.lctx();
                let (zs, _) = self.telescope_locals(ct);
                let eqn = self.cnst_named("Eq", &[one]);
                let lit = self.m.st().nat_lit(i as u64);
                let heq = self.m.st().apps(eqn, &[nat, k, lit]);
                let h2 = self.m.push_local(hn, heq, None, crate::expr::BI::Default, false);
                let e1 = self.eq_ndrec_of(ktf, kk, h2)?;
                let e1t = self.m.infer(e1)?;
                let (t1, pus) = self.pulift_of(e1t)?;
                let pus: Vec<Level> = self.m.st_ref().lv.list_get(pus).to_vec();
                let down = self.cnst_named("PULift.down", &pus);
                let e2 = self.m.st().apps(down, &[t1, e1]);
                let e3 = self.m.st().apps(e2, &zs);
                let mut zh = zs.clone();
                zh.push(h2);
                let alt = self.m.mk_lambda(&zh, e3)?;
                self.m.set_lctx(inner);
                args.push(alt);
            }
            args.push(h);
            let body = self.m.st().apps(f, &args);
            let mut bs = params.clone();
            bs.extend([motive, k]);
            bs.append(&mut ism);
            bs.extend([h, kk]);
            let value = self.m.mk_lambda(&bs, body)?;
            let ty = self.m.infer(value)?;
            self.m.set_lctx(lctx);
            let c = Const { name: elim_name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: cases.unsafe_ };
            self.m.add_aux(c.clone());
            out.push(c);
        }
        // Each constructor's `elim`, named as privately as the type (`asPrivateAs`).
        for (i, &ctor) in ctors.iter().enumerate() {
            let lctx = self.m.lctx();
            let (xs, _) = self.telescope_locals(cases.ty);
            let params = xs[..np].to_vec();
            let motive = xs[np];
            let ism = xs[np + 1..np + 1 + ni + 1].to_vec();
            let alt = xs[np + 1 + ni + 1 + i];
            let cidx = self.m.st().cnst(ctor_idx, &us);
            let mut pi = params.clone();
            pi.extend(&ism);
            let ctor_app = self.m.st().apps(cidx, &pi);
            let lit = self.m.st().nat_lit(i as u64);
            let htype = self.eq_of(ctor_app, lit)?;
            let hn = self.m.n("h");
            let h = self.m.push_local(hn, htype, None, crate::expr::BI::Default, false);
            let f = self.m.st().cnst(elim_name, &lv);
            let mut args = params.clone();
            args.extend([motive, lit]);
            args.extend(&ism);
            args.push(self.eq_symm_of(h)?);
            let tf = self.m.st().cnst(ty_name, &lv);
            let mut targs = params.clone();
            targs.extend([motive, lit]);
            let tapp = self.m.st().apps(tf, &targs);
            let (t1, pus) = self.pulift_of(tapp)?;
            let pus: Vec<Level> = self.m.st_ref().lv.list_get(pus).to_vec();
            let up = self.cnst_named("PULift.up", &pus);
            let lifted = self.m.st().apps(up, &[t1, alt]);
            args.push(lifted);
            let body = self.m.st().apps(f, &args);
            let mut bs = params.clone();
            bs.push(motive);
            bs.extend(&ism);
            bs.extend([h, alt]);
            let value = self.m.mk_lambda(&bs, body)?;
            let ty = self.m.infer(value)?;
            self.m.set_lctx(lctx);
            let elim = self.m.st().names.str(ctor, "elim");
            let name = self.as_private_as(elim, ind);
            out.push(Const { name, lparams: cases.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: cases.unsafe_ });
        }
        Ok(out)
    }

    /// Lean's `asPrivateAs n1 n2`: `n1` under `n2`'s private prefix, or public when `n2` is.
    fn as_private_as(&mut self, n1: Name, n2: Name) -> Name {
        let parts1 = self.m.st().names.parts(n1);
        let user: Vec<crate::name::Part> = match parts1.iter().position(|p| matches!(p, crate::name::Part::Num(0))) {
            Some(k) if self.m.st_ref().names.display(self.m.st_ref().names.root(n1)) == "_private" => parts1[k + 1..].to_vec(),
            _ => parts1,
        };
        let parts2 = self.m.st().names.parts(n2);
        let mut out = Name::ANON;
        if self.m.st_ref().names.display(self.m.st_ref().names.root(n2)) == "_private"
            && let Some(k) = parts2.iter().position(|p| matches!(p, crate::name::Part::Num(0)))
        {
            for &p in &parts2[..=k] {
                out = self.m.st().names.mk(out, p);
            }
        }
        for p in user {
            out = self.m.st().names.mk(out, p);
        }
        out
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
    // `ctorElimType`, `ctorElim` and the constructors' `elim`s, each against the stock constant of its name.
    {
        let (mut same, mut differ, mut failed, mut missing) = (0, 0, 0, 0);
        for &ind in &inds {
            if only.as_ref().is_some_and(|o| *o != e.m.st_ref().names.display(ind)) {
                continue;
            }
            e.reset();
            let ours = match e.mk_ctor_elims(ind) {
                Ok(v) => v,
                Err(x) => {
                    failed += 1;
                    if show {
                        eprintln!("ctorElim {}: {x:?}", e.m.st_ref().names.display(ind));
                    }
                    continue;
                }
            };
            let sn = e.m.st().names.str(ind, "ctorElim");
            if ours.is_empty() && e.m.env().get(sn).is_some() {
                missing += 1;
            }
            for c in ours {
                let Some(stock) = e.m.env().get(c.name).cloned() else {
                    missing += 1;
                    continue;
                };
                let ok = c.lparams == stock.lparams
                    && super::predef::dev::alpha_eq_levels(e, c.ty, stock.ty, &mut Default::default())
                    && same_binders(e, c.ty, stock.ty)
                    && matches!((c.value(), stock.value()), (Some(a), Some(b)) if super::predef::dev::alpha_eq_levels(e, a, b, &mut Default::default()));
                if ok {
                    same += 1;
                } else {
                    differ += 1;
                    if show {
                        eprintln!("ctorElim {}: differs", e.m.st_ref().names.display(c.name));
                        eprintln!("  ours:  {}", crate::pp::pp(&e.m, c.ty, 30));
                        eprintln!("  stock: {}", crate::pp::pp(&e.m, stock.ty, 30));
                        if let (Some(a), Some(b)) = (c.value(), stock.value()) {
                            eprintln!("  ours  := {}", crate::pp::pp(&e.m, a, 30));
                            eprintln!("  stock := {}", crate::pp::pp(&e.m, b, 30));
                        }
                    }
                }
            }
        }
        println!("ctorElim and elim: {same} same, {differ} differ, {failed} failed, {missing} missing or extra");
    }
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
