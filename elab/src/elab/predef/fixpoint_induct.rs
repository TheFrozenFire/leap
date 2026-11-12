//! Lean's `PartialFixpoint.Induction` for lattice-theoretic fixpoints: the (co)induction principle of predicates
//! defined by `inductive_fixpoint` (`f.induct`) or `coinductive_fixpoint` (`f.coinduct`), and of a clique of them
//! (`f.mutual_induct`), from Park induction (`lfp_le_of_le_monotone`).
use super::partial_fixpoint::{EqnInfo, FixpointType};
use super::super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::LevelStore;
use crate::meta::{R, err};
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// Lean's `isInductName` for lattice-theoretic fixpoints: `f.coinduct` of a `coinductive_fixpoint`, `f.induct` of an
    /// `inductive_fixpoint`, `f.mutual_induct` of the first function of a clique of them. The name's function and
    /// whether the principle is the clique's.
    pub(in crate::elab) fn reserved_fixpoint_induct_name(&self, name: Name) -> Option<(Name, bool)> {
        let names = &self.m.st_ref().names;
        let s = names.last_str(name)?;
        let p = names.prefix(name);
        let info = self.pf_eqn_infos.get(&p)?;
        let idx = info.decl_names.iter().position(|&d| d == p)?;
        match s {
            "coinduct" => (info.types[idx] == FixpointType::Coinductive).then_some((p, false)),
            "induct" => (info.types[idx] == FixpointType::Inductive).then_some((p, false)),
            "mutual_induct" => (info.decl_names[0] == p && info.decl_names.len() > 1 && info.types.iter().all(|&t| t != FixpointType::Partial)).then_some((p, true)),
            _ => None,
        }
    }

    /// Lean's `deriveInduction` (not `strong`) for a lattice-theoretic fixpoint.
    pub(in crate::elab) fn derive_fixpoint_induction(&mut self, name: Name, mutual: bool) -> R<()> {
        let Some(info) = self.pf_eqn_infos.get(&name).cloned() else {
            return err(format!("{} is not defined by partial_fixpoint", self.m.st_ref().names.display(name)));
        };
        let idx = info.decl_names.iter().position(|&d| d == name).expect("a clique function");
        let suffix = match (info.types[idx], mutual) {
            (_, true) => "mutual_induct",
            (FixpointType::Coinductive, false) => "coinduct",
            (FixpointType::Inductive, false) => "induct",
            (FixpointType::Partial, false) => return err("fixpoint_induct is not supported yet"),
        };
        let induct = self.m.st().names.str(name, suffix);
        self.realize_const(induct, |me| me.fixpoint_induction(&info, idx, induct, mutual))
    }

    fn fixpoint_induction(&mut self, info: &EqnInfo, idx: usize, induct: Name, mutual: bool) -> R<()> {
        let n = info.decl_names.len();
        let mut infos = Vec::with_capacity(n);
        for &d in &info.decl_names {
            match self.m.find(d) {
                Some(c @ Const { kind: Kind::Def { .. }, .. }) => infos.push(c.clone()),
                _ => return err(format!("{} is not a definition", self.m.st_ref().names.display(d))),
            }
        }
        let saved = self.m.lctx();
        let r = self.fixpoint_induction_value(info, idx, &infos, mutual);
        self.m.set_lctx(saved);
        let value = r.map_err(|e| match e {
            crate::meta::Ex::Error(m) => crate::meta::Ex::Error(format!("Cannot derive fixpoint induction principle (please report this issue)\n{m}")),
            e => e,
        })?;
        let ty = self.m.infer(value)?;
        let ty = self.elim_opt_param(ty);
        let mut used = Vec::new();
        self.collect_lparams_pub(ty, &mut used);
        let lparams: Vec<Name> = infos[0].lparams.iter().copied().filter(|p| used.contains(p)).collect();
        self.add_realized_const(info.decl_names[idx], Const { name: induct, lparams, ty, kind: Kind::Thm { value }, unsafe_: false })
    }

    /// The principle's value: Park induction on the packed fixpoint, its premise and conclusion unfolded into
    /// quantified implications per predicate.
    fn fixpoint_induction_value(&mut self, info: &EqnInfo, idx: usize, infos: &[Const], mutual: bool) -> R<Expr> {
        let n = infos.len();
        let xs = self.fixed_forall_telescope(&info.perms.perms[0], infos[0].ty)?;
        let v0 = infos[0].value().expect("a definition");
        let body = self.fixed_instantiate_lambda(&info.perms.perms[0], v0, &xs)?;
        let body = self.eta_expr(body);
        let body = self.strip_pprod_projs(body);
        let lfp = self.m.n("Lean.Order.lfp_monotone");
        let Some(fix) = self.whnf_until_head(body, lfp) else {
            return err(format!("Unexpected function body {}, could not whnfUntil lfp_monotone", self.show(body)));
        };
        let (_, fargs) = self.m.st_ref().app_args(fix);
        let [alpha, inst, f, hmono] = fargs[..] else {
            return err(format!("Unexpected function body {}, not an application of lfp_monotone", self.show(body)));
        };
        // The definitions of the clique, eta-expanded and folded.
        let mut finsts = Vec::with_capacity(n);
        for (i, d) in infos.iter().enumerate() {
            let us: Vec<_> = d.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let c = self.cnst(d.name, &us);
            let saved = self.m.lctx();
            let (ys, _) = self.lambda_telescope(d.value().expect("a definition"));
            let app = self.m.st().apps(c, &ys);
            let expanded = self.m.mk_lambda(&ys, app);
            self.m.set_lctx(saved);
            let fi = self.fixed_instantiate_lambda(&info.perms.perms[i], expanded?, &xs)?;
            finsts.push(self.eta_expr(fi));
        }
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let packed_conclusion = self.pprod_mk(one, &finsts)?;
        let pred_types = self.pprod_unpack(alpha, n);
        let mut preds = Vec::with_capacity(n);
        for (i, &t) in pred_types.iter().enumerate() {
            let nm = self.number_name(n, i, "pred");
            preds.push(self.m.push_local(nm, t, None, BI::Default, false));
        }
        let pred = self.pprod_mk(LevelStore::ZERO, &preds)?;
        let e = self.app_opt_m("Lean.Order.lfp_le_of_le_monotone", &[Some(alpha), Some(inst), Some(f), Some(hmono)])?;
        // The type, its conclusion about the clique's functions.
        let et = self.m.infer(e)?;
        let saved = self.m.lctx();
        let et = (|| {
            let (args, b) = self.m.forall_telescope(et);
            let (h, rargs) = self.m.st_ref().app_args(b);
            let rel = self.m.n("Lean.Order.PartialOrder.rel");
            let [a, pord, _, p] = rargs[..] else { return err(format!("Unexpected function type {}, not an application of PartialOrder.rel", self.show(b))) };
            if self.m.st_ref().const_name(h) != Some(rel) {
                return err(format!("Unexpected function type {}, not an application of PartialOrder.rel", self.show(b)));
            }
            let new_body = self.app_opt_m("Lean.Order.PartialOrder.rel", &[Some(a), Some(pord), Some(packed_conclusion), Some(p)])?;
            let unfolded = self.unfold_pred_rel_mutual(info, new_body, false)?;
            let unfolded: Vec<Expr> = unfolded.into_iter().map(|u| self.beta_reduce(u)).collect();
            let new_body = self.pprod_pack(LevelStore::ZERO, &unfolded)?;
            self.m.mk_forall(&args, new_body)
        })();
        self.m.set_lctx(saved);
        let et = et?;
        let e = self.fixpoint_type_hint(e, et)?;
        // The premises of the principle.
        let saved = self.m.lctx();
        let motives = (|| {
            let (args, _) = self.m.forall_telescope(et);
            let premise = self.m.infer(args[1])?;
            let ms = self.unfold_pred_rel_mutual(info, premise, true)?;
            ms.into_iter().map(|m| self.m.mk_forall(&args[..1], m)).collect::<R<Vec<_>>>()
        })();
        self.m.set_lctx(saved);
        let mut hyps = Vec::with_capacity(n);
        for (i, m) in motives?.into_iter().enumerate() {
            let m = self.instantiate_forall(m, &[pred])?;
            let m = self.reduce_pprod_projs(m);
            let nm = self.number_name(n, i, "hyp");
            hyps.push(self.m.push_local(nm, m, None, BI::Default, false));
        }
        let e = self.m.st().app(e, pred);
        let et = self.m.infer(e)?;
        let et = self.reduce_pprod_projs(et);
        let e = self.fixpoint_type_hint(e, et)?;
        let packed = self.pprod_mk(LevelStore::ZERO, &hyps)?;
        let mut e = self.m.st().app(e, packed);
        if !mutual {
            e = self.pprod_proj_m(n, idx, e)?;
        }
        let e = self.m.mk_lambda(&hyps, e)?;
        let e = self.m.mk_lambda(&preds, e)?;
        let ids: Vec<u32> = xs.iter().map(|&x| self.m.fvar_id(x)).collect();
        let e = self.m.mk_binding(true, &ids, e, true)?;
        Ok(self.m.instantiate_mvars(e))
    }

    /// Lean's `unfoldPredRelMutual`: `PartialOrder.rel α _ lhs rhs` between tuples of predicates as one quantified
    /// implication per predicate, `lhs`'s component reduced to weak head normal form when `reduce`.
    fn unfold_pred_rel_mutual(&mut self, info: &EqnInfo, body: Expr, reduce: bool) -> R<Vec<Expr>> {
        let (h, args) = self.m.st_ref().app_args(body);
        let rel = self.m.n("Lean.Order.PartialOrder.rel");
        let [alpha, _, lhs, rhs] = args[..] else { return err(format!("{} is not an application of partial order", self.show(body))) };
        if self.m.st_ref().const_name(h) != Some(rel) {
            return err(format!("{} is not an application of partial order", self.show(body)));
        }
        let n = info.decl_names.len();
        let pred_types = self.pprod_unpack(alpha, n);
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.pf_proj(n, i, lhs)?;
            let l = self.reduce_pprod_projs(l);
            let r = self.pf_proj(n, i, rhs)?;
            out.push(self.unfold_pred_rel(pred_types[i], l, r, info.types[i], reduce)?);
        }
        Ok(out)
    }

    /// Lean's `unfoldPredRel`: `∀ ts, lhs ts → rhs ts` for an inductive fixpoint, `∀ ts, rhs ts → lhs ts` for a
    /// coinductive one.
    fn unfold_pred_rel(&mut self, pred_type: Expr, lhs: Expr, rhs: Expr, ty: FixpointType, reduce: bool) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let (ts, _) = self.m.forall_telescope_reducing(pred_type);
            let mut l = self.m.st().apps(lhs, &ts);
            let r = self.m.st().apps(rhs, &ts);
            if reduce {
                l = self.m.whnf(l);
            }
            let imp = match ty {
                FixpointType::Inductive => self.mk_arrow(l, r)?,
                FixpointType::Coinductive => self.mk_arrow(r, l)?,
                FixpointType::Partial => return err("Cannot apply lattice induction to a non-lattice fixpoint"),
            };
            self.m.mk_forall(&ts, imp)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `mkExpectedTypeHint`.
    fn fixpoint_type_hint(&mut self, e: Expr, t: Expr) -> R<Expr> {
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("id", &[u], &[t, e]))
    }

    /// `base`, or `base_i` (from 1) in a clique of more than one.
    fn number_name(&mut self, n: usize, i: usize, base: &str) -> Name {
        if n == 1 { self.m.n(base) } else { self.m.n(&format!("{base}_{}", i + 1)) }
    }

    /// Lean's `whnfUntil`: `e` reduced head first (`whnfCore`, then one unfolding) until its head is `c`.
    fn whnf_until_head(&mut self, e: Expr, c: Name) -> Option<Expr> {
        let mut e = e;
        loop {
            let w = self.m.whnf_core(e);
            if self.m.st_ref().const_name(self.m.st_ref().app_fn(w)) == Some(c) {
                return Some(w);
            }
            e = self.m.unfold_definition(w)?;
        }
    }

    /// Lean's `Expr.eta`.
    fn eta_expr(&mut self, e: Expr) -> Expr {
        let E::Lam(_, _, _, b) = self.m.st_ref().get(e) else { return e };
        let b2 = self.eta_expr(b);
        if let E::App(f, a) = self.m.st_ref().get(b2)
            && matches!(self.m.st_ref().get(a), E::BVar(0))
            && !self.m.st_ref().has_loose_bvar(f, 0)
        {
            return self.m.st().lower_loose(f, 0, 1);
        }
        if b2 == b {
            e
        } else {
            let E::Lam(x, bi, t, _) = self.m.st_ref().get(e) else { unreachable!() };
            self.m.st().lam(x, bi, t, b2)
        }
    }

    /// Lean's `PProdN.stripProjs`: `e` without its outer `PProd` and `And` projections.
    fn strip_pprod_projs(&mut self, e: Expr) -> Expr {
        let (pprod, and) = (self.m.n("PProd"), self.m.n("And"));
        let mut e = e;
        while let E::Proj(s, _, x) = self.m.st_ref().get(e)
            && (s == pprod || s == and)
        {
            e = x;
        }
        e
    }

    /// Lean's `PProdN.unpack`: up to `n` components of the `PProd` type `t`.
    fn pprod_unpack(&mut self, t: Expr, n: usize) -> Vec<Expr> {
        let (tr, pu, pprod) = (self.m.n("True"), self.m.n("PUnit"), self.m.n("PProd"));
        if matches!(self.m.st_ref().get(t), E::Const(c, _) if c == tr || c == pu) {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut t = t;
        while out.len() < n {
            let (h, args) = self.m.st_ref().app_args(t);
            if args.len() != 2 || !matches!(self.m.st_ref().get(h), E::Const(c, _) if c == pprod) {
                out.push(t);
                return out;
            }
            out.push(args[0]);
            t = args[1];
        }
        out
    }

    /// Lean's `PProdN.reduceProjs`: `⟨x, y⟩.1` and `⟨x, y⟩.fst` redexes of `PProd` and `And` reduced, bottom-up.
    fn reduce_pprod_projs(&mut self, e: Expr) -> Expr {
        let ns = ["PProd.fst", "And.left", "PProd.snd", "And.right", "PProd.mk", "And.intro"].map(|s| self.m.n(s));
        let mut cache = rustc_hash::FxHashMap::default();
        self.reduce_pprod_projs_go(e, &ns, &mut cache)
    }

    fn reduce_pprod_projs_go(&mut self, e: Expr, ns: &[Name; 6], cache: &mut rustc_hash::FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let e2 = match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let (f, a) = (self.reduce_pprod_projs_go(f, ns, cache), self.reduce_pprod_projs_go(a, ns, cache));
                self.m.st().app(f, a)
            }
            E::Lam(x, bi, t, b) => {
                let (t, b) = (self.reduce_pprod_projs_go(t, ns, cache), self.reduce_pprod_projs_go(b, ns, cache));
                self.m.st().lam(x, bi, t, b)
            }
            E::Pi(x, bi, t, b) => {
                let (t, b) = (self.reduce_pprod_projs_go(t, ns, cache), self.reduce_pprod_projs_go(b, ns, cache));
                self.m.st().pi(x, bi, t, b)
            }
            E::Let(x, t, v, b, nd) => {
                let (t, v, b) = (self.reduce_pprod_projs_go(t, ns, cache), self.reduce_pprod_projs_go(v, ns, cache), self.reduce_pprod_projs_go(b, ns, cache));
                self.m.st().mk(E::Let(x, t, v, b, nd))
            }
            E::MData(kv, b) => {
                let b = self.reduce_pprod_projs_go(b, ns, cache);
                self.m.st().mdata(kv, b)
            }
            E::Proj(s, i, b) => {
                let b = self.reduce_pprod_projs_go(b, ns, cache);
                self.m.st().mk(E::Proj(s, i, b))
            }
            _ => e,
        };
        // The redex: a projection (function or primitive) of a pair.
        let (h, args) = self.m.st_ref().app_args(e2);
        let target = match (self.m.st_ref().const_name(h), args.len(), self.m.st_ref().get(e2)) {
            (Some(c), 3, _) if c == ns[0] || c == ns[1] => Some((args[2], 0)),
            (Some(c), 3, _) if c == ns[2] || c == ns[3] => Some((args[2], 1)),
            (_, _, E::Proj(_, i, b)) => Some((b, i as usize)),
            _ => None,
        };
        let r = match target {
            Some((p, i)) => {
                let (ph, pargs) = self.m.st_ref().app_args(p);
                let pair = match self.m.st_ref().const_name(ph) {
                    Some(c) if c == ns[4] && pargs.len() == 4 => Some((pargs[2], pargs[3])),
                    Some(c) if c == ns[5] && pargs.len() == 2 => Some((pargs[0], pargs[1])),
                    _ => None,
                };
                match pair {
                    Some((x, y)) => if i == 0 { x } else { y },
                    None => e2,
                }
            }
            None => e2,
        };
        cache.insert(e, r);
        r
    }
}
