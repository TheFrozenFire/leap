//! Lean's `IndPredBelow` (`Meta/IndPredBelow`): for a recursive inductive predicate `I`, the inductive predicate
//! `I.below` and the theorem `I.brecOn`. A proof of an inductive predicate cannot eliminate into a proposition
//! holding nested proofs, so `I.below` is an inductive with one constructor per constructor of `I`, which carries,
//! for each recursive argument, its `below` proof and its motive proof.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{err, R};
use crate::modules::Exported;
use crate::name::Name;

/// Lean's `IndPredBelow.Context`.
struct Ctx {
    lparams: Vec<Name>,
    large_elim: bool,
    params: Vec<Expr>,
    motives: Vec<Expr>,
    minors: Vec<Expr>,
    rec_names: Vec<Name>,
    below_names: Vec<Name>,
    brec_on_names: Vec<Name>,
}

impl<C: Core> Elab<C> {
    /// Lean's `IndPredBelow.mkBelow` for the type `ind` of a block just declared: `I.below` (with its `casesOn`) and
    /// `I.brecOn` for each type of the block, when `ind` is a safe, recursive inductive predicate.
    pub(super) fn add_ind_pred_below(&mut self, ind: Name, exported: Exported) -> R<()> {
        if !self.is_inductive_predicate_name(ind) {
            return Ok(());
        }
        let Some(k) = self.m.find(ind).cloned() else { return Ok(()) };
        let Kind::Induct { all, is_rec, nnested, .. } = k.kind.clone() else { return Ok(()) };
        if k.unsafe_ || !is_rec {
            return Ok(());
        }
        let rec_name = self.m.st().names.str(ind, "rec");
        let Some(rec) = self.m.find(rec_name).cloned() else { return err("IndPredBelow: no recursor") };
        let Kind::Rec { nparams, nmotives, nminors, .. } = rec.kind.clone() else { return err("IndPredBelow: not a recursor") };
        let large_elim = rec.lparams.len() > k.lparams.len();
        // A large-eliminating predicate's recursor at `Prop`.
        let t = if large_elim {
            let us: Vec<Level> = std::iter::once(crate::level::LevelStore::ZERO)
                .chain(rec.lparams[1..].iter().map(|&p| self.m.st().lv.param(p))).collect();
            self.m.st().instantiate_lparams(rec.ty, &rec.lparams, &us)
        } else {
            rec.ty
        };
        let saved = self.m.lctx();
        let r = (|| {
            let n = (nparams + nmotives + nminors) as usize;
            let mut xs = Vec::new();
            let mut t = t;
            for _ in 0..n {
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { return err("IndPredBelow: recursor binders") };
                let h = self.m.push_local(x, d, None, bi, false);
                xs.push(h);
                t = self.m.st().instantiate1(b, h);
            }
            let (np, nm) = (nparams as usize, nmotives as usize);
            let indexed = |me: &mut Self, base: &str| -> Vec<Name> {
                let mut v: Vec<Name> = all.iter().map(|&a| me.m.st().names.str(a, base)).collect();
                let first = me.m.st().names.str(all[0], base);
                for i in 1..=nnested as usize {
                    v.push(me.append_index_after(first, i));
                }
                v
            };
            let ctx = Ctx {
                lparams: k.lparams.clone(),
                large_elim,
                params: xs[..np].to_vec(),
                motives: xs[np..np + nm].to_vec(),
                minors: xs[np + nm..].to_vec(),
                rec_names: indexed(self, "rec"),
                below_names: indexed(self, "below"),
                brec_on_names: indexed(self, "brecOn"),
            };
            self.mk_below_inductives(&ctx, exported)?;
            self.mk_ind_pred_brec_on(&ctx, exported)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The index of the motive heading `ty`'s conclusion, under its binders (Lean's `isIH`).
    fn ih_motive(&self, ctx: &Ctx, ty: Expr) -> Option<usize> {
        let st = self.m.st_ref();
        let mut t = ty;
        while let E::Pi(_, _, _, b) = st.get(t) {
            t = b;
        }
        while let E::App(f, _) = st.get(t) {
            t = f;
        }
        ctx.motives.iter().position(|&m| m == t)
    }

    /// `@B params… motives…` for the `below` of motive `i` (Lean's `mkBelowAppOfIdx`).
    fn below_app(&mut self, ctx: &Ctx, i: usize) -> Expr {
        let us: Vec<Level> = ctx.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let c = self.m.st().cnst(ctx.below_names[i], &us);
        let c = self.m.st().apps(c, &ctx.params);
        self.m.st().apps(c, &ctx.motives)
    }

    /// The motive application in `ty`, under its binders and arguments, replaced by its `below` (Lean's
    /// `ihTypeToBelowType`).
    fn ih_type_to_below_type(&mut self, ctx: &Ctx, ty: Expr) -> R<Expr> {
        match self.m.st_ref().get(ty) {
            E::FVar(_) => {
                let Some(i) = ctx.motives.iter().position(|&m| m == ty) else { return err("IndPredBelow: not a motive") };
                Ok(self.below_app(ctx, i))
            }
            E::App(f, a) => {
                let f = self.ih_type_to_below_type(ctx, f)?;
                Ok(self.m.st().app(f, a))
            }
            E::Pi(x, bi, d, b) => {
                let b = self.ih_type_to_below_type(ctx, b)?;
                Ok(self.m.st().pi(x, bi, d, b))
            }
            _ => err("IndPredBelow: unexpected induction hypothesis type"),
        }
    }

    /// Every binder of `t` but the last implicit (Lean's `toImplicit`).
    fn to_implicit(&mut self, t: Expr) -> Expr {
        match self.m.st_ref().get(t) {
            E::Pi(x, _, d, b) if matches!(self.m.st_ref().get(b), E::Pi(..)) => {
                let b = self.to_implicit(b);
                self.m.st().pi(x, BI::Implicit, d, b)
            }
            _ => t,
        }
    }

    /// The locals of `t`'s binders (not reducing), as `forallTelescope` makes them.
    fn telescope_locals_all(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let mut t = t;
        while let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) {
            let h = self.m.push_local(x, d, None, bi, false);
            xs.push(h);
            t = self.m.st().instantiate1(b, h);
        }
        (xs, t)
    }

    /// Lean's `mkBelowInductives`: the `below` inductives, one per motive, declared as one block, and their
    /// `casesOn`.
    fn mk_below_inductives(&mut self, ctx: &Ctx, exported: Exported) -> R<()> {
        let mut params_and_motives = ctx.params.clone();
        params_and_motives.extend(&ctx.motives);
        let nparams = params_and_motives.len() as u32;
        let mut block = Vec::new();
        let mut ctor_consts = Vec::new();
        let mut minor_idx = 0;
        for (mi, &motive) in ctx.motives.iter().enumerate() {
            let name = ctx.below_names[mi];
            let motive_ty = self.m.infer(motive)?;
            let implicit = self.to_implicit(motive_ty);
            let ty = self.m.mk_forall(&params_and_motives, implicit)?;
            let nindices = {
                let mut n = 0;
                let mut t = motive_ty;
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                    n += 1;
                    t = b;
                }
                n
            };
            let mut ctors = Vec::new();
            while minor_idx < ctx.minors.len() {
                let minor = ctx.minors[minor_idx];
                let minor_ty = self.m.infer(minor)?;
                if self.ih_motive(ctx, minor_ty) != Some(mi) {
                    break;
                }
                let minor_name = self.m.fdecl(self.m.fvar_id(minor)).name;
                let ctor_name = self.m.st().names.append(name, minor_name);
                let saved = self.m.lctx();
                let r = (|| {
                    let (args, body) = self.telescope_locals_all(minor_ty);
                    let mut vars = params_and_motives.clone();
                    for &a in &args {
                        let aty = self.m.infer(a)?;
                        if self.ih_motive(ctx, aty).is_some() {
                            let bty = self.ih_type_to_below_type(ctx, aty)?;
                            let ih = self.fresh_user_name_of("ih");
                            let below = self.m.push_local(ih, bty, None, BI::Default, false);
                            vars.push(below);
                        }
                        vars.push(a);
                    }
                    let body = self.ih_type_to_below_type(ctx, body)?;
                    let t = self.m.mk_forall(&vars, body)?;
                    Ok::<_, crate::meta::Ex>((t, (vars.len() - params_and_motives.len()) as u32))
                })();
                self.m.set_lctx(saved);
                let (cty, nfields) = r?;
                ctor_consts.push(Const {
                    name: ctor_name,
                    lparams: ctx.lparams.clone(),
                    ty: cty,
                    kind: Kind::Ctor { induct: name, cidx: ctors.len() as u32, nparams, nfields },
                    unsafe_: false,
                });
                ctors.push(ctor_name);
                minor_idx += 1;
            }
            block.push(Const {
                name,
                lparams: ctx.lparams.clone(),
                ty,
                kind: Kind::Induct { nparams, nindices, all: ctx.below_names.clone(), ctors, is_rec: false, reflexive: false, nnested: 0 },
                unsafe_: false,
            });
        }
        block.extend(ctor_consts);
        // `addDecl` registers the namespaces of the block's names.
        for k in &block {
            self.register_name_prefixes(k.name)?;
            if matches!(k.kind, Kind::Induct { .. }) {
                let rec = self.m.st().names.str(k.name, "rec");
                self.register_name_prefixes(rec)?;
            }
        }
        self.m.declare_inductive(&block, exported).map_err(crate::meta::Ex::Error)?;
        let mut names: Vec<Name> = block.iter().map(|c| c.name).collect();
        for &b in &ctx.below_names {
            names.push(self.m.st().names.str(b, "rec"));
        }
        for n in names {
            let added = self.m.env().get(n).cloned().expect("a constant declare_inductive added");
            self.effects.consts.push(added);
        }
        for &b in &ctx.below_names {
            let c = self.mk_cases_on(b)?;
            self.add_derived(c, exported, &["reducible", "auxRecursor"])?;
        }
        Ok(())
    }

    /// Lean's `IndPredBelow.mkBRecOn`: for each motive, the theorem `brecOn` proving it from functionals `F_i` that
    /// prove it given the `below` proof (`withBRecOnArgs`).
    fn mk_ind_pred_brec_on(&mut self, ctx: &Ctx, exported: Exported) -> R<()> {
        // The functionals `F_i : (majors) → below majors → motive majors`.
        let mut new_minors = Vec::new();
        for (i, &motive) in ctx.motives.iter().enumerate() {
            let motive_ty = self.m.infer(motive)?;
            let saved = self.m.lctx();
            let r = (|| {
                let (majors, _) = self.telescope_locals_all(motive_ty);
                let below = self.below_app(ctx, i);
                let below = self.m.st().apps(below, &majors);
                let goal = self.m.st().apps(motive, &majors);
                // `mkArrow`: a binder named `x` with a fresh macro scope.
                let x = self.fresh_user_name_of("x");
                let arrow = self.m.st().pi(x, BI::Default, below, goal);
                self.m.mk_forall(&majors, arrow)
            })();
            self.m.set_lctx(saved);
            let fty = r?;
            let f = self.m.st().names.of(&format!("F_{}", i + 1));
            new_minors.push(self.m.push_local(f, fty, None, BI::Default, false));
        }
        // The recursor's arguments: the parameters, the `below`s as motives, and the minors building `below` proofs.
        let mut proof_args = ctx.params.clone();
        for i in 0..ctx.motives.len() {
            let b = self.below_app(ctx, i);
            proof_args.push(b);
        }
        for &minor in &ctx.minors {
            let minor_ty = self.m.infer(minor)?;
            let Some(i) = self.ih_motive(ctx, minor_ty) else { return err("IndPredBelow: minor without motive") };
            let minor_name = self.m.fdecl(self.m.fvar_id(minor)).name;
            let below_ctor = self.m.st().names.append(ctx.below_names[i], minor_name);
            let saved = self.m.lctx();
            let r = (|| {
                let (args, _) = self.telescope_locals_all(minor_ty);
                let mut vars = Vec::new();
                let mut cargs = Vec::new();
                for &a in &args {
                    let aty = self.m.infer(a)?;
                    if let Some(i2) = self.ih_motive(ctx, aty) {
                        let bty = self.ih_type_to_below_type(ctx, aty)?;
                        let ih = self.fresh_user_name_of("ih");
                        let new_ih = self.m.push_local(ih, bty, None, BI::Default, false);
                        // `fun a => F_i2 (f a) (newIH a)`.
                        let saved = self.m.lctx();
                        let pr = (|| {
                            let (ys, body) = self.telescope_locals_all(aty);
                            let (_, body_args) = self.m.st().app_args(body);
                            let f = self.m.st().apps(new_minors[i2], &body_args);
                            let ih_app = self.m.st().apps(new_ih, &ys);
                            let p = self.m.st().app(f, ih_app);
                            self.m.mk_lambda(&ys, p)
                        })();
                        self.m.set_lctx(saved);
                        let proof = pr?;
                        vars.push(new_ih);
                        cargs.push(new_ih);
                        cargs.push(proof);
                    } else {
                        vars.push(a);
                        cargs.push(a);
                    }
                }
                let us: Vec<Level> = ctx.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
                let c = self.m.st().cnst(below_ctor, &us);
                let c = self.m.st().apps(c, &ctx.params);
                let c = self.m.st().apps(c, &ctx.motives);
                let c = self.m.st().apps(c, &cargs);
                self.m.mk_lambda(&vars, c)
            })();
            self.m.set_lctx(saved);
            proof_args.push(r?);
        }
        let mut us: Vec<Level> = ctx.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        if ctx.large_elim {
            us.insert(0, crate::level::LevelStore::ZERO);
        }
        for (i, &motive) in ctx.motives.iter().enumerate() {
            let motive_ty = self.m.infer(motive)?;
            let saved = self.m.lctx();
            let r = (|| {
                // The majors implicit but the last.
                let mut majors = Vec::new();
                let mut t = motive_ty;
                while let E::Pi(x, _, d, b) = self.m.st_ref().get(t) {
                    let last = !matches!(self.m.st_ref().get(b), E::Pi(..));
                    let h = self.m.push_local(x, d, None, if last { BI::Default } else { BI::Implicit }, false);
                    majors.push(h);
                    t = self.m.st().instantiate1(b, h);
                }
                let rec = self.m.st().cnst(ctx.rec_names[i], &us);
                let rec = self.m.st().apps(rec, &proof_args);
                let rec = self.m.st().apps(rec, &majors);
                let f = self.m.st().apps(new_minors[i], &majors);
                let proof = self.m.st().app(f, rec);
                let goal = self.m.st().apps(motive, &majors);
                let mut vars = ctx.params.clone();
                vars.extend(&ctx.motives);
                vars.extend(&majors);
                vars.extend(&new_minors);
                let value = self.m.mk_lambda(&vars, proof)?;
                let ty = self.m.mk_forall(&vars, goal)?;
                Ok::<_, crate::meta::Ex>((ty, value))
            })();
            self.m.set_lctx(saved);
            let (ty, value) = r?;
            let c = Const { name: ctx.brec_on_names[i], lparams: ctx.lparams.clone(), ty, kind: Kind::Thm { value }, unsafe_: false };
            self.add_derived(c, exported, &[])?;
        }
        Ok(())
    }

    /// Lean's `mkFreshUserName`: `base` with a fresh macro scope.
    fn fresh_user_name_of(&mut self, base: &str) -> Name {
        let n = self.m.n(base);
        self.inaccessible(n)
    }
}
