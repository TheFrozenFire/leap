//! Lean's `MatcherApp` (`Meta/Match/MatcherApp/Basic` and `Transform`): matcher applications taken apart and put
//! back together, with arguments threaded through their alternatives.
use super::super::Elab;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::Name;

/// A matcher application (Lean's `MatcherApp`).
#[derive(Clone, Debug)]
pub struct MatcherApp {
    pub num_params: usize,
    pub num_discrs: usize,
    pub alt_num_params: Vec<usize>,
    pub uelim_pos: Option<usize>,
    pub matcher_name: Name,
    pub matcher_levels: Vec<Level>,
    pub params: Vec<Expr>,
    pub motive: Expr,
    pub discrs: Vec<Expr>,
    pub alts: Vec<Expr>,
    pub remaining: Vec<Expr>,
}

impl<C: Core> Elab<C> {
    /// Lean's `matchMatcherApp?`, with `casesOn` applications as matchers when `also_cases_on`.
    pub fn match_matcher_app(&mut self, e: Expr, also_cases_on: bool) -> Option<MatcherApp> {
        let (f, args) = self.m.st_ref().app_args(e);
        if args.is_empty() {
            return None;
        }
        let E::Const(name, us) = self.m.st_ref().get(f) else { return None };
        let levels: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
        if let Some(mi) = self.m.info().matchers.get(&name) {
            let np = mi.num_params as usize;
            let nd = mi.num_discrs as usize;
            let alt_num_params: Vec<usize> = mi.alt_num_params.iter().map(|&k| k as usize).collect();
            let na = alt_num_params.len();
            if args.len() < np + 1 + nd + na {
                return None;
            }
            return Some(MatcherApp {
                num_params: np,
                num_discrs: nd,
                uelim_pos: mi.uelim_pos.map(|p| p as usize),
                alt_num_params,
                matcher_name: name,
                matcher_levels: levels,
                params: args[..np].to_vec(),
                motive: args[np],
                discrs: args[np + 1..np + 1 + nd].to_vec(),
                alts: args[np + 1 + nd..np + 1 + nd + na].to_vec(),
                remaining: args[np + 1 + nd + na..].to_vec(),
            });
        }
        if !also_cases_on || self.m.st_ref().names.last_str(name) != Some("casesOn") {
            return None;
        }
        let ind = self.m.st_ref().names.prefix(name);
        let Some(c) = self.m.find(ind) else { return None };
        let Kind::Induct { nparams, nindices, ctors, .. } = &c.kind else { return None };
        let ind_lparams = c.lparams.len();
        let (np, ni, ctors) = (*nparams as usize, *nindices as usize, ctors.clone());
        if args.len() < np + 1 + ni + 1 + ctors.len() {
            return None;
        }
        let mut alt_num_params = Vec::new();
        for ctor in &ctors {
            let Some(Kind::Ctor { nfields, .. }) = self.m.find(*ctor).map(|c| &c.kind) else { return None };
            alt_num_params.push(*nfields as usize);
        }
        let nd = ni + 1;
        let na = ctors.len();
        Some(MatcherApp {
            num_params: np,
            num_discrs: nd,
            uelim_pos: if ind_lparams == levels.len() { None } else { Some(0) },
            alt_num_params,
            matcher_name: name,
            matcher_levels: levels,
            params: args[..np].to_vec(),
            motive: args[np],
            discrs: args[np + 1..np + 1 + nd].to_vec(),
            alts: args[np + 1 + nd..np + 1 + nd + na].to_vec(),
            remaining: args[np + 1 + nd + na..].to_vec(),
        })
    }

    /// Lean's `MatcherApp.toExpr`.
    pub fn matcher_app_to_expr(&mut self, a: &MatcherApp) -> Expr {
        let f = self.m.st().cnst(a.matcher_name, &a.matcher_levels);
        let mut args = a.params.clone();
        args.push(a.motive);
        args.extend_from_slice(&a.discrs);
        args.extend_from_slice(&a.alts);
        args.extend_from_slice(&a.remaining);
        self.m.st().apps(f, &args)
    }

    /// Lean's `MatcherApp.addArg?`: `e : B[discrs]` threaded through the alternatives as an extra argument, the
    /// discriminants that are locals abstracted in its type; `None` where Lean's `addArg` throws.
    pub fn matcher_app_add_arg(&mut self, a: &MatcherApp, e: Expr) -> Option<MatcherApp> {
        let s = self.m.save();
        let saved = self.m.lctx();
        let r = self.add_arg_core(a, e);
        self.m.set_lctx(saved);
        match r {
            Ok(r) => Some(r),
            Err(_) => {
                self.m.restore(s);
                None
            }
        }
    }

    fn add_arg_core(&mut self, a: &MatcherApp, e: Expr) -> R<MatcherApp> {
        let (motive_args, motive_body) = self.lambda_telescope(a.motive);
        if motive_args.len() != a.discrs.len() {
            return err(format!("unexpected matcher application, motive must be lambda expression with #{} arguments", a.discrs.len()));
        }
        let e_type = self.m.infer(e)?;
        let mut e_type_abst = e_type;
        for i in (0..a.discrs.len()).rev() {
            let d = a.discrs[i];
            if matches!(self.m.st_ref().get(d), E::FVar(_)) {
                let x = self.m.fvar_id(d);
                e_type_abst = self.replace_fvar(e_type_abst, x, motive_args[i]);
            }
        }
        let motive_body = self.mk_arrow(e_type_abst, motive_body)?;
        let mut levels = a.matcher_levels.clone();
        if let Some(pos) = a.uelim_pos {
            levels[pos] = self.m.get_level(motive_body)?;
        }
        let motive = self.m.mk_lambda(&motive_args, motive_body)?;
        let f = self.m.st().cnst(a.matcher_name, &levels);
        let mut aux = self.m.st().apps(f, &a.params);
        aux = self.m.st().app(aux, motive);
        aux = self.m.st().apps(aux, &a.discrs);
        if !self.m.is_type_correct(aux) {
            return err("failed to add argument to matcher application, type error when constructing the new motive");
        }
        let aux_type = self.m.infer(aux)?;
        let alts = self.update_alts(e_type, aux_type, &a.alt_num_params, &a.alts)?;
        let mut remaining = vec![e];
        remaining.extend_from_slice(&a.remaining);
        Ok(MatcherApp { matcher_levels: levels, motive, alts, remaining, ..a.clone() })
    }

    /// Lean's `updateAlts`.
    fn update_alts(&mut self, unrefined: Expr, type_new: Expr, alt_num_params: &[usize], alts: &[Expr]) -> R<Vec<Expr>> {
        let mut out = alts.to_vec();
        let mut refined = false;
        let mut type_new = type_new;
        for i in 0..alts.len() {
            let num = alt_num_params[i];
            let t = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.whnf(type_new));
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { return err("unexpected type at MatcherApp.addArg") };
            let saved = self.m.lctx();
            let r = (|| {
                let (xs, alt_body) = self.lambda_bounded(alts[i], num);
                if xs.len() != num {
                    return err(format!("unexpected matcher application, alternative must have {num} parameters"));
                }
                let d = self.instantiate_forall(d, &xs)?;
                let (x, _) = self.forall_bounded(d, 1);
                let alt = self.m.mk_lambda(&x, alt_body)?;
                let r = if refined {
                    true
                } else {
                    let xt = self.m.infer(x[0])?;
                    !self.m.is_def_eq(unrefined, xt)?
                };
                Ok((self.m.mk_lambda(&xs, alt)?, r))
            })();
            self.m.set_lctx(saved);
            let (alt, r) = r?;
            refined = r;
            out[i] = alt;
            type_new = self.m.st().instantiate1(b, alt);
        }
        if !refined {
            return err("failed to add argument to matcher application, argument type was not refined by `casesOn`");
        }
        Ok(out)
    }

    /// Lean's `MatcherApp.refineThrough?`: for `B[discrs]`, each alternative's `fun ys => B[C_i[ys]]`; `None`
    /// where Lean's `refineThrough` throws.
    pub fn matcher_app_refine_through(&mut self, a: &MatcherApp, e: Expr) -> Option<Vec<Expr>> {
        let s = self.m.save();
        let saved = self.m.lctx();
        let r = self.refine_through_core(a, e);
        self.m.set_lctx(saved);
        match r {
            Ok(r) => Some(r),
            Err(_) => {
                self.m.restore(s);
                None
            }
        }
    }

    fn refine_through_core(&mut self, a: &MatcherApp, e: Expr) -> R<Vec<Expr>> {
        let (motive_args, _) = self.lambda_telescope(a.motive);
        if motive_args.len() != a.discrs.len() {
            return err("failed to transfer argument through matcher application, motive must be lambda expression");
        }
        let mut e_abst = e;
        for i in (0..a.discrs.len()).rev() {
            let ab = self.m.kabstract(e_abst, a.discrs[i])?;
            e_abst = self.m.st().instantiate1(ab, motive_args[i]);
        }
        let e_eq = self.mk_eq(e_abst, e_abst)?;
        let mut levels = a.matcher_levels.clone();
        if let Some(pos) = a.uelim_pos {
            levels[pos] = Level(0);
        }
        let motive = self.m.mk_lambda(&motive_args, e_eq)?;
        let f = self.m.st().cnst(a.matcher_name, &levels);
        let mut aux = self.m.st().apps(f, &a.params);
        aux = self.m.st().app(aux, motive);
        aux = self.m.st().apps(aux, &a.discrs);
        if !self.m.is_type_correct(aux) {
            return err("failed to transfer argument through matcher application, type error when constructing the new motive");
        }
        let aux_type = self.m.infer(aux)?;
        let (alt_auxs, _) = self.m.forall_telescope(aux_type);
        let mut out = Vec::new();
        for (k, &x) in alt_auxs.iter().enumerate().take(a.alt_num_params.len()) {
            let t = self.m.fdecl(self.m.fvar_id(x)).ty;
            let n = a.alt_num_params[k];
            let (fvs, body) = self.forall_bounded(t, n);
            if fvs.len() != n {
                return err("failed to transfer argument through matcher application, alt type must be a telescope");
            }
            let (_, args) = self.m.st_ref().app_args(body);
            if args.len() != 3 {
                return err("failed to transfer argument through matcher application: unexpected alternative type");
            }
            out.push(self.m.mk_lambda(&fvs, args[2])?);
        }
        Ok(out)
    }

    /// Lean's `mkArrow`.
    pub(in crate::elab) fn mk_arrow(&mut self, a: Expr, b: Expr) -> R<Expr> {
        let x = self.m.n("x");
        let b = self.m.st().lift_loose(b, 0, 1);
        Ok(self.m.st().pi(x, crate::expr::BI::Default, a, b))
    }
}
