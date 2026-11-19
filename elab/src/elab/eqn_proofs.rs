//! Proofs of the lemmas Lean proves by tactics for equation lemmas, built directly (no comparison reads a theorem's
//! proof): the constants realized on demand (a matcher's equations and splitter, `match_N._arg_pusher`) as constants
//! of the module in a file build, and the push of matchers' extra arguments back into their alternatives that the
//! unfolding equation of a function by well-founded recursion needs (`WF.mkUnfoldProof`).
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{R, Transparency, err};
use crate::modules::Exported;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// A constant realized on demand: in a file build a constant of the module (one an imported module realized too
    /// is adopted, as Lean merges realizations on import; one that mentions the declaration's own auxiliary
    /// declarations is added with them), elsewhere visible for the rest of the declaration only. Its name's prefixes
    /// do not become namespaces: `realizeConst` keeps only the constants it adds.
    pub(in crate::elab) fn add_realized_const(&mut self, for_const: Name, c: Const) -> R<()> {
        self.add_realized_const_with_reservation(for_const, c, false)
    }

    /// Add a realization whose name may also be reserved by a Lean predicate.
    pub(in crate::elab) fn add_realized_const_with_reservation(&mut self, for_const: Name, c: Const, lean_reserved: bool) -> R<()> {
        self.note_realized(c.name);
        if !self.in_file {
            self.add_realized(c);
            return Ok(());
        }
        let name = c.name;
        let exported = self.realized_export(for_const, &c, lean_reserved);
        let pending: Vec<Name> = self.aux_decls.iter().map(|d| d.name).collect();
        let value = c.value();
        if self.mentions_any(c.ty, &pending) || value.is_some_and(|v| self.mentions_any(v, &pending)) {
            let (value, kind) = match c.kind {
                Kind::Thm { value } => (value, super::decl::AuxKind::Thm),
                Kind::Def { value, hints } => (value, super::decl::AuxKind::Def(hints)),
                _ => return err("a realized constant is a theorem or a definition"),
            };
            // `realizeConst` adds it in a context of its own: the declaration's name generator does not move.
            let idx = self.aux_name_idx;
            self.branch_aux.insert(name);
            self.add_aux_decl(super::decl::AuxDecl { name, lparams: c.lparams, ty: c.ty, value, kind, exported, unsafe_: c.unsafe_ }, None, None);
            self.aux_name_idx = idx;
            return Ok(());
        }
        // Our own modules' realizations are identical; a stock stand-in's is taken when ours equals it up to
        // binder names (a measurement on stand-ins).
        if self.m.env().get(name).is_some() && !self.m.adopt_const(&c, exported) && !self.m.adopt_stand_in_realization(&c, exported) {
            return err(format!("{} differs from the one another module realized", self.m.st_ref().names.display(name)));
        }
        if self.m.env().get(name).is_none() {
            self.m.add_const(c, exported);
        }
        let added = self.m.env().get(name).cloned().expect("a realized constant");
        self.effects.consts.push(added);
        Ok(())
    }

    /// Lean's `realizeConst` keyed on `n` realizes, rather than finding `n` on the branch, when `n` is missing or was
    /// realized only on an earlier declaration's asynchronous proof branch.
    pub(in crate::elab) fn realizes(&mut self, n: Name) -> bool {
        self.m.find(n).is_none() || (self.async_realized.contains(&n) && !self.branch_realized.contains(&n))
    }

    /// `n` realized on the current branch.
    pub(in crate::elab) fn note_realized(&mut self, n: Name) {
        let old = (self.branch_realized.contains(&n), self.async_realized.contains(&n));
        self.branch_realized.insert(n);
        if self.async_proof {
            self.async_realized.insert(n);
        } else if !self.in_example && self.async_realized.remove(&n) {
            self.branch_only_realized.remove(&n);
            // Realized again on the main branch: its public view is this realization's (`asyncConstsMap.public`),
            // found before the asynchronous one's original info (`allRealizations`). Not in an `example`, whose
            // environment is discarded.
            if self.in_file
                && self.module_file
                && !self.m.st_ref().names.is_private(n)
                && let Some(c) = self.m.env().get(n).cloned()
                && matches!(c.kind, Kind::Thm { .. })
            {
                self.m.adopt_const(&c, Exported::Axiom);
            }
        }
        if old != (self.branch_realized.contains(&n), self.async_realized.contains(&n)) {
            self.realized_undo.push((n, old.0, old.1));
        }
    }

    /// Lean's `isFunInductName` through the well-founded recursion information of imported definitions
    /// (`WF.eqnInfoExt`), which the native reserved names, made from the build's own recursion metadata, leave out.
    fn wf_fun_ind_name(&self, n: Name) -> bool {
        let names = &self.m.st_ref().names;
        let Some(s) = names.last_str(n) else { return false };
        let p = names.prefix(n);
        if !self.m.find(p).is_some_and(|c| !c.unsafe_ && matches!(c.kind, Kind::Def { .. })) {
            return false;
        }
        let Some(decls) = self.m.wf_decl_names(p) else { return false };
        match s {
            "induct" | "induct_unfolding" => true,
            "mutual_induct" | "mutual_induct_unfolding" => decls.len() > 1 && decls[0] == p,
            _ => false,
        }
    }

    /// Nested realizations merge their public constant views. Private reserved names, which `addDecl` keeps out of
    /// the public view, and reserved names escaping an asynchronous theorem proof are found with their original info
    /// through `allRealizations`. Non-reserved realizations made in an asynchronous proof stay on that proof branch.
    pub(super) fn realized_export(&mut self, for_const: Name, c: &Const, lean_reserved: bool) -> Exported {
        if !self.module_file {
            return Exported::AsIs;
        }
        let congr = self.m.st_ref().names.prefix(c.name) == for_const
            && self.m.st_ref().names.last_str(c.name).is_some_and(|s|
                s == "congr_simp" || s.strip_prefix("hcongr_").is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            );
        let action = self.reserved_name(c.name);
        let wf_induct = action.is_none() && self.wf_fun_ind_name(c.name);
        let reserved = lean_reserved || action.is_some() || wf_induct
            || (congr && self.m.contains_public(for_const));
        let private = self.m.st_ref().names.is_private(c.name);
        let original_view = private || self.async_proof;
        if self.async_proof && !reserved {
            // Congruence names under private parents are reserved in the private environment, where
            // map-declaration extensions export their entries even though the public constant is absent.
            if !(congr && self.m.find(for_const).is_some()) {
                self.branch_only_realized.insert(c.name);
            }
            Exported::Absent
        } else if original_view && reserved {
            // The public environment consults allRealizations only for names reserved
            // in that view. isFunInductName and isFunCasesName require a definition.
            let fun_principle = matches!(action, Some(Reserved::FunInd(..) | Reserved::FunCases(..))) || wf_induct;
            if fun_principle && !self.has_exposed_body(self.m.st_ref().names.prefix(c.name)) {
                Exported::Absent
            } else {
                Exported::AsIs
            }
        } else if private {
            Exported::Absent
        } else if matches!(c.kind, Kind::Thm { .. }) {
            Exported::Axiom
        } else if self.m.module_of(for_const).is_some() && matches!(c.kind, Kind::Def { .. } | Kind::Opaque { .. }) {
            // `addDeclCore` in the realization environment of an imported constant, the one just after importing,
            // which is not exporting: a definition is exported as an axiom.
            Exported::Axiom
        } else {
            Exported::AsIs
        }
    }

    /// A matcher's equation `name : ty` (`∀ xs, hs → m … = alt …`): in a file build a constant of the module proved as
    /// `proveCondEqThm` proves it (`prove_by_cases`), otherwise realized as its statement.
    pub(in crate::elab) fn add_match_eqn(&mut self, for_const: Name, name: Name, lparams: Vec<Name>, ty: Expr) -> R<()> {
        if !self.in_file {
            self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
            return Ok(());
        }
        let saved = self.m.lctx();
        self.m.set_lctx(crate::meta::Ctx::default());
        let r = self.prove_by_cases(ty, 0);
        self.m.set_lctx(saved);
        match r? {
            Some(value) => self.add_realized_const(for_const, Const { name, lparams, ty, kind: Kind::Thm { value }, unsafe_: false }),
            None => {
                self.add_realized(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: false });
                Ok(())
            }
        }
    }

    /// `mkArrow`: its binder named by `mkFreshUserName`.
    fn mk_arrow_fresh(&mut self, a: Expr, b: Expr) -> Expr {
        let x = self.fresh_size_of_name("x");
        let b = self.m.st().lift_loose(b, 0, 1);
        self.m.st().pi(x, BI::Default, a, b)
    }

    /// A matcher's or a `casesOn`'s information as `splitMatchOrCasesOn` reads it, and what splits on it: the
    /// matcher's splitter (`splitMatch` realizes it and the matcher's equations) or the `casesOn` itself.
    fn split_info(&mut self, m: Name) -> R<(crate::info::MatcherInfo, Name)> {
        if let Some(mi) = self.m.info().matchers.get(&m).cloned() {
            let splitter = self.match_eqns(m)?.splitter;
            return Ok((mi, splitter));
        }
        let ind = self.m.st_ref().names.prefix(m);
        let (Some(c), Some(k)) = (self.m.find(ind).cloned(), self.m.find(m).cloned()) else { return err("arg pusher: neither a matcher nor a casesOn") };
        let Kind::Induct { nparams, nindices, ctors, .. } = c.kind else { return err("arg pusher: neither a matcher nor a casesOn") };
        let mut alt_num_params = Vec::new();
        for ctor in &ctors {
            let Some(Kind::Ctor { nfields, .. }) = self.m.find(*ctor).map(|c| c.kind.clone()) else { return err("arg pusher: a constructor expected") };
            alt_num_params.push(nfields);
        }
        let nd = nindices + 1;
        let mi = crate::info::MatcherInfo {
            num_params: nparams,
            num_discrs: nd,
            alt_infos: alt_num_params.iter().map(|&k| crate::info::AltInfo { num_fields: k, num_overlaps: 0, has_unit_thunk: false }).collect(),
            alt_num_params,
            uelim_pos: (k.lparams.len() > c.lparams.len()).then_some(0),
            discr_hnames: vec![None; nd as usize],
            overlaps: Vec::new(),
        };
        Ok((mi, m))
    }

    /// Lean's `mkMatchArgPusher`: `_private.….m._arg_pusher : ∀ params motive α β f rel discrs alts, m params (fun xs
    /// => ((y : α) → rel xs y → β y) → motive xs) discrs alts (fun y _ => f y) = m params motive discrs (fun zs => alt
    /// zs (fun y _ => f y)) …` for a matcher or a `casesOn` `m`, realized when missing.
    pub(in crate::elab) fn mk_match_arg_pusher(&mut self, m: Name) -> R<Name> {
        let base = self.mk_private_name(m);
        let name = self.m.st().names.str(base, "_arg_pusher");
        if self.m.find(name).is_some() {
            return Ok(name);
        }
        // `realizeConst` gives the pusher its own branch. Matcher equations realized while proving it
        // escape through `allRealizations`, including when the enclosing definition is synchronous.
        let saved = self.async_branch;
        self.async_branch = true;
        let r = self.realize_const(name, |me| me.mk_match_arg_pusher_core(m, name));
        self.async_branch = saved;
        r
    }

    fn mk_match_arg_pusher_core(&mut self, m: Name, name: Name) -> R<Name> {
        let (mi, splitter) = self.split_info(m)?;
        let Some(c) = self.m.find(m).cloned() else { return err("arg pusher: unknown matcher") };
        let (np, nd, na) = (mi.num_params as usize, mi.num_discrs as usize, mi.alt_num_params.len());
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, _) = self.forall_bounded(c.ty, np + 1);
            let params = xs[..np].to_vec();
            let motive_p = xs[np];
            let (u, v) = (self.fresh_size_of_name("u"), self.fresh_size_of_name("v"));
            let (lu, lv) = (self.m.st().lv.param(u), self.m.st().lv.param(v));
            let alpha_ty = self.m.st().sort(lu);
            let an = self.m.n("α");
            let alpha = self.m.push_local(an, alpha_ty, None, BI::Default, false);
            let sv = self.m.st().sort(lv);
            let beta_ty = self.mk_arrow_fresh(alpha, sv);
            let bn = self.m.n("β");
            let beta = self.m.push_local(bn, beta_ty, None, BI::Default, false);
            let b0 = self.m.st().bvar(0);
            let beta_x = self.m.st().app(beta, b0);
            let xn = self.m.n("x");
            let f_ty = self.m.st().pi(xn, BI::Default, alpha, beta_x);
            let fname = self.m.n("f");
            let f = self.m.push_local(fname, f_ty, None, BI::Default, false);
            let motive_ty = self.m.infer(motive_p)?;
            let rel_ty = {
                let s = self.m.lctx();
                let (ys, _) = self.m.forall_telescope(motive_ty);
                let prop = self.m.st().sort(LevelStore::ZERO);
                let b = self.m.st().pi(xn, BI::Default, alpha, prop);
                let t = self.m.mk_forall(&ys, b);
                self.m.set_lctx(s);
                t?
            };
            let reln = self.m.n("rel");
            let rel = self.m.push_local(reln, rel_ty, None, BI::Default, false);
            let motive = {
                let s = self.m.lctx();
                let (ys, _) = self.m.forall_telescope(motive_ty);
                let body = self.m.st().apps(motive_p, &ys);
                let mut rel_args = ys.clone();
                rel_args.push(self.m.st().bvar(0));
                let h_dom = self.m.st().apps(rel, &rel_args);
                let b1 = self.m.st().bvar(1);
                let beta_y = self.m.st().app(beta, b1);
                let hn = self.m.n("h");
                let h_pi = self.m.st().pi(hn, BI::Default, h_dom, beta_y);
                let yn = self.m.n("y");
                let extra = self.m.st().pi(yn, BI::Default, alpha, h_pi);
                let body = self.mk_arrow_fresh(extra, body);
                let t = self.m.mk_lambda(&ys, body);
                self.m.set_lctx(s);
                t?
            };
            let u_elim = {
                let s = self.m.lctx();
                let (_, body) = self.lambda_bounded(motive, nd);
                let l = self.m.get_level(body);
                self.m.set_lctx(s);
                l?
            };
            let ms: Vec<Level> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let mut lhs_levels = ms.clone();
            let mut split_levels = ms.clone();
            match mi.uelim_pos {
                Some(pos) => {
                    lhs_levels[pos as usize] = u_elim;
                    split_levels[pos as usize] = LevelStore::ZERO;
                }
                None if u_elim != LevelStore::ZERO => return err("arg pusher: the matcher's motive is not a proposition"),
                None => {}
            }
            let lhs_c = self.m.st().cnst(m, &lhs_levels);
            let rhs_c = self.m.st().cnst(m, &ms);
            let lhs = self.m.st().apps(lhs_c, &params);
            let lhs = self.m.st().app(lhs, motive);
            let rhs = self.m.st().apps(rhs_c, &params);
            let rhs = self.m.st().app(rhs, motive_p);
            let lt = self.m.infer(lhs)?;
            let (discrs, _) = self.forall_bounded(lt, nd);
            let lhs = self.m.st().apps(lhs, &discrs);
            let mut rhs = self.m.st().apps(rhs, &discrs);
            let lt = self.m.infer(lhs)?;
            let (alts, _) = self.forall_bounded(lt, na);
            let lhs = self.m.st().apps(lhs, &alts);
            for (&alt, &anp) in alts.iter().zip(&mi.alt_num_params) {
                let s = self.m.lctx();
                let alt2 = (|| {
                    let at = self.m.infer(alt)?;
                    let (ys, body_ty) = self.forall_bounded(at, anp as usize);
                    let body_ty = self.m.whnf(body_ty);
                    let E::Pi(_, _, dom, _) = self.m.st_ref().get(body_ty) else { return err("arg pusher: an alternative without the extra argument") };
                    let s2 = self.m.lctx();
                    let (zs, _) = self.forall_bounded(dom, 2);
                    let fz = self.m.st().app(f, zs[0]);
                    let arg = self.m.mk_lambda(&zs, fz);
                    self.m.set_lctx(s2);
                    let mut args = ys.clone();
                    args.push(arg?);
                    let app = self.m.st().apps(alt, &args);
                    self.m.mk_lambda(&ys, app)
                })();
                self.m.set_lctx(s);
                rhs = self.m.st().app(rhs, alt2?);
            }
            let mut rel_args = discrs.clone();
            rel_args.push(self.m.st().bvar(0));
            let h_dom = self.m.st().apps(rel, &rel_args);
            let b1 = self.m.st().bvar(1);
            let fy = self.m.st().app(f, b1);
            let hn = self.m.n("h");
            let inner = self.m.st().lam(hn, BI::Default, h_dom, fy);
            let yn = self.m.n("y");
            let extra = self.m.st().lam(yn, BI::Default, alpha, inner);
            let lhs = self.m.st().app(lhs, extra);
            let goal = self.mk_eq(lhs, rhs)?;
            let proof = if mi.overlaps.is_empty() {
                // On disjoint patterns both matcher applications reduce definitionally in every splitter case.
                let split_motive = self.m.mk_lambda(&discrs, goal)?;
                let sp = self.m.st().cnst(splitter, &split_levels);
                let mut proof = self.m.st().apps(sp, &params);
                proof = self.m.st().app(proof, split_motive);
                proof = self.m.st().apps(proof, &discrs);
                for &anp in &mi.alt_num_params {
                    let pt = self.m.infer(proof)?;
                    let pt = self.m.whnf(pt);
                    let E::Pi(_, _, alt_ty, _) = self.m.st_ref().get(pt) else { return err("arg pusher: the splitter's type") };
                    let s = self.m.lctx();
                    let alt_proof = (|| {
                        let (ws, case) = self.forall_bounded(alt_ty, anp as usize);
                        let case_goal = self.m.st().head_beta(case);
                        let Some((alpha, _, r)) = self.match_eq(case_goal) else { return err("arg pusher: a case is not an equation") };
                        let u = self.m.get_level(alpha)?;
                        let refl = self.mk_const_app("Eq.refl", &[u], &[alpha, r]);
                        self.m.mk_lambda(&ws, refl)
                    })();
                    self.m.set_lctx(s);
                    proof = self.m.st().app(proof, alt_proof?);
                }
                proof
            } else {
                // The conditional matcher equations use the splitter's hypotheses excluding earlier alternatives.
                let ctx = self.m.lctx();
                let root = self.m.new_mvar(goal, crate::meta::MKind::SyntheticOpaque);
                let mut cases = self.split_match(self.mvar_id(root), rhs)?;
                while !cases.is_empty() {
                    self.tac_eq_refl(&mut cases)?;
                }
                self.m.set_lctx(ctx);
                self.m.instantiate_mvars(root)
            };
            let mut bs = params.clone();
            bs.extend([motive_p, alpha, beta, f, rel]);
            bs.extend(&discrs);
            bs.extend(&alts);
            let ty = self.m.mk_forall(&bs, goal)?;
            let value = self.m.mk_lambda(&bs, proof)?;
            let mut lparams = c.lparams.clone();
            lparams.extend([u, v]);
            Ok(Const { name, lparams, ty, kind: Kind::Thm { value }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        self.add_realized_const(m, r?)?;
        Ok(name)
    }

    /// `WF.mkUnfoldProof`'s single pass of `simp` with the `matcherPushArg` simproc: every matcher application whose
    /// first extra argument is `fun y _ => f y` (`MatcherApp.addArg` made it) rewritten by the matcher's arg pusher to
    /// the matcher with that argument in its alternatives, top down, the congruence theorems of the heads it continues
    /// into realized as `simp` realizes them (`congrConsts`). `e` rewritten and the proof of `e = e'`, `None` when
    /// nothing is rewritten; `let`s on the way are unfolded (`zeta`).
    pub(in crate::elab) fn push_matcher_args(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let e = self.m.st().head_beta(e);
        if let Some((r, h)) = self.push_matcher_arg_step(e)? {
            return Ok(Some(match self.push_matcher_args(r)? {
                Some((r2, h2)) => (r2, self.push_eq_trans(e, r, r2, h, h2)?),
                None => (r, h),
            }));
        }
        match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                // `congrDefault`'s `mkCongrSimp?` on the head, as `simp` asks for it at an application it continues into.
                self.realize_congr_simp(f)?;
                let mut cur = f;
                let mut cur_new = f;
                let mut proof: Option<Expr> = None;
                for &a in &args {
                    let ft = self.m.infer(cur)?;
                    let ft = self.m.whnf(ft);
                    let E::Pi(_, bi, d, b) = self.m.st_ref().get(ft) else { return err("push_matcher_args: a function type expected") };
                    let dependent = self.m.st_ref().has_loose_bvar(b, 0);
                    // `congrArgs` does not visit an instance argument (`ParamInfo.isInstance`: an instance of a class
                    // in a binder that is not explicit), `instances` being off.
                    let instance = bi != BI::Default && self.m.is_class(d).is_some();
                    let changed = if dependent || instance || self.m.is_proof(a) || self.is_type_like(a)? { None } else { self.push_matcher_args(a)? };
                    let next = self.m.st().app(cur, a);
                    proof = match (proof, changed) {
                        (None, None) => None,
                        (Some(p), None) => Some(self.congr_fun(cur, cur_new, p, a)?),
                        (None, Some((a2, ha))) => Some(self.congr_arg(cur, a, a2, ha)?),
                        (Some(p), Some((a2, ha))) => Some(self.congr(cur, cur_new, a, a2, p, ha)?),
                    };
                    cur_new = match changed {
                        Some((a2, _)) => self.m.st().app(cur_new, a2),
                        None => self.m.st().app(cur_new, a),
                    };
                    cur = next;
                }
                Ok(proof.map(|p| (cur_new, p)))
            }
            E::Lam(x, bi, d, b) => {
                let s = self.m.lctx();
                let r = (|| {
                    let xv = self.m.push_local(x, d, None, bi, false);
                    let body = self.m.st().instantiate1(b, xv);
                    let Some((b2, hb)) = self.push_matcher_args(body)? else { return Ok(None) };
                    let bt = self.m.infer(body)?;
                    let u = self.m.get_level(d)?;
                    let v = self.m.get_level(bt)?;
                    let beta = self.m.mk_lambda(&[xv], bt)?;
                    let g = self.m.mk_lambda(&[xv], b2)?;
                    let hfun = self.m.mk_lambda(&[xv], hb)?;
                    Ok(Some((g, self.mk_const_app("funext", &[u, v], &[d, beta, e, g, hfun]))))
                })();
                self.m.set_lctx(s);
                r
            }
            E::Let(_, _, v, b, _) => {
                let body = self.m.st().instantiate1(b, v);
                self.push_matcher_args(body)
            }
            E::MData(_, x) => self.push_matcher_args(x),
            _ => Ok(None),
        }
    }

    /// Whether `e` is a type or a type family (whose type ends in a sort).
    fn is_type_like(&mut self, e: Expr) -> R<bool> {
        let t = self.m.infer(e)?;
        let s = self.m.lctx();
        let (_, body) = self.m.forall_telescope_reducing(t);
        let body = self.m.whnf(body);
        self.m.set_lctx(s);
        Ok(matches!(self.m.st_ref().get(body), E::Sort(_)))
    }

    /// `matcherPushArg` at `e`: the arg pusher's right side and the proof, with the matcher's further arguments.
    fn push_matcher_arg_step(&mut self, e: Expr) -> R<Option<(Expr, Expr)>> {
        let Some(ma) = self.match_matcher_app(e, true) else { return Ok(None) };
        let Some(&farg) = ma.remaining.first() else { return Ok(None) };
        // `fun (y : α) _ => f y`, `f` mentioning neither binder.
        let E::Lam(_, _, _, b1) = self.m.st_ref().get(farg) else { return Ok(None) };
        let E::Lam(_, _, _, b2) = self.m.st_ref().get(b1) else { return Ok(None) };
        let E::App(fx, y) = self.m.st_ref().get(b2) else { return Ok(None) };
        if !matches!(self.m.st_ref().get(y), E::BVar(1)) || self.m.st_ref().has_loose_bvar(fx, 0) || self.m.st_ref().has_loose_bvar(fx, 1) {
            return Ok(None);
        }
        let f_expr = self.m.st().lower_loose(fx, 2, 2);
        let ft = self.m.infer(f_expr)?;
        let ft = self.m.with_transparency(crate::meta::Transparency::All, |m| m.whnf(ft));
        let E::Pi(bn, _, alpha, bb) = self.m.st_ref().get(ft) else { return Ok(None) };
        let beta = self.m.st().lam(bn, BI::Default, alpha, bb);
        // `isForallMotive`: the motive's body an arrow from the extra argument's type.
        let nd = ma.num_discrs;
        let s = self.m.lctx();
        let shapes = (|| {
            let (xs, t) = self.lambda_bounded(ma.motive, nd);
            let E::Pi(_, _, dom, body) = self.m.st_ref().get(t) else { return Ok(None) };
            if xs.len() != nd || self.m.st_ref().has_loose_bvar(body, 0) {
                return Ok(None);
            }
            let body = self.m.st().lower_loose(body, 1, 1);
            let motive2 = self.m.mk_lambda(&xs, body)?;
            let u_elim = self.m.get_level(body)?;
            let E::Pi(yn, _, ydom, hb) = self.m.st_ref().get(dom) else { return Ok(None) };
            let E::Pi(_, _, hdom, _) = self.m.st_ref().get(hb) else { return Ok(None) };
            let rel_body = self.m.st().lam(yn, BI::Default, ydom, hdom);
            let rel = self.m.mk_lambda(&xs, rel_body)?;
            Ok::<_, crate::meta::Ex>(Some((motive2, rel, u_elim)))
        })();
        self.m.set_lctx(s);
        let Some((motive2, rel, u_elim)) = shapes? else { return Ok(None) };
        let pusher = self.mk_match_arg_pusher(ma.matcher_name)?;
        let mut levels = ma.matcher_levels.clone();
        if let Some(pos) = ma.uelim_pos {
            levels[pos] = u_elim;
        }
        let u = self.m.get_level(alpha)?;
        let v = {
            let s = self.m.lctx();
            let yn = self.m.n("y");
            let yv = self.m.push_local(yn, alpha, None, BI::Default, false);
            let by = self.m.st().app(beta, yv);
            let by = self.m.st().head_beta(by);
            let l = self.m.get_level(by);
            self.m.set_lctx(s);
            l?
        };
        levels.extend([u, v]);
        let pc = self.m.st().cnst(pusher, &levels);
        let mut proof = self.m.st().apps(pc, &ma.params);
        proof = self.m.st().apps(proof, &[motive2, alpha, beta, f_expr, rel]);
        proof = self.m.st().apps(proof, &ma.discrs);
        proof = self.m.st().apps(proof, &ma.alts);
        let pt = self.m.infer(proof)?;
        let pt = self.m.instantiate_mvars(pt);
        let Some((_, lhs, mut rhs)) = self.match_eq(pt) else { return err("matcherPushArg: an equation expected") };
        let mut lhs = lhs;
        for &a in &ma.remaining[1..] {
            proof = self.congr_fun(lhs, rhs, proof, a)?;
            lhs = self.m.st().app(lhs, a);
            rhs = self.m.st().app(rhs, a);
        }
        Ok(Some((rhs, proof)))
    }

    pub(in crate::elab) fn push_eq_trans(&mut self, a: Expr, b: Expr, c: Expr, h1: Expr, h2: Expr) -> R<Expr> {
        let t = self.m.infer(a)?;
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("Eq.trans", &[u], &[t, a, b, c, h1, h2]))
    }

    /// `congrFun h a : f a = g a` for `h : f = g`.
    fn congr_fun(&mut self, f: Expr, g: Expr, h: Expr, a: Expr) -> R<Expr> {
        let ft = self.m.infer(f)?;
        let ft = self.m.whnf(ft);
        let E::Pi(x, _, d, b) = self.m.st_ref().get(ft) else { return err("congrFun: a function expected") };
        let beta = self.m.st().lam(x, BI::Default, d, b);
        let u = self.m.get_level(d)?;
        let s = self.m.lctx();
        let xv = self.m.push_local(x, d, None, BI::Default, false);
        let bx = self.m.st().instantiate1(b, xv);
        let v = self.m.get_level(bx);
        self.m.set_lctx(s);
        Ok(self.mk_const_app("congrFun", &[u, v?], &[d, beta, f, g, h, a]))
    }

    /// `congrArg f h : f a = f b` for `h : a = b`, `f` not dependent.
    fn congr_arg(&mut self, f: Expr, a: Expr, b: Expr, h: Expr) -> R<Expr> {
        let (d, cod) = self.arrow_parts(f)?;
        let (u, v) = (self.m.get_level(d)?, self.m.get_level(cod)?);
        Ok(self.mk_const_app("congrArg", &[u, v], &[d, cod, a, b, f, h]))
    }

    /// `congr h₁ h₂ : f a = g b` for `h₁ : f = g` and `h₂ : a = b`, `f` not dependent.
    fn congr(&mut self, f: Expr, g: Expr, a: Expr, b: Expr, h1: Expr, h2: Expr) -> R<Expr> {
        let (d, cod) = self.arrow_parts(f)?;
        let (u, v) = (self.m.get_level(d)?, self.m.get_level(cod)?);
        Ok(self.mk_const_app("congr", &[u, v], &[d, cod, f, g, a, b, h1, h2]))
    }

    /// The domain and codomain of the non-dependent function `f`.
    fn arrow_parts(&mut self, f: Expr) -> R<(Expr, Expr)> {
        let ft = self.m.infer(f)?;
        let ft = self.m.whnf(ft);
        let E::Pi(_, _, d, b) = self.m.st_ref().get(ft) else { return err("congruence: a function expected") };
        Ok((d, self.m.st().lower_loose(b, 1, 1)))
    }
}

impl<C: Core> Elab<C> {
    /// The proof of a structural unfolding equation `∀ xs, f xs = body` that one case split on the recursive
    /// argument (at `pos`) proves: its `casesOn`, each case by `Eq.refl` (the left side unrolls `brecOn` on the
    /// constructor, the right side reduces on it). `None` where a case is not definitional, or the argument's type
    /// has indices.
    /// Lean's structural `mkProof` of `c`'s unfolding equation `ty` (`∀ xs, c xs = body`): reflexivity, or `c`
    /// unfolded on the left, its `.brecOn` application rewritten once by `brecOn.eq`, and the goal that leaves proved
    /// by cases (`prove_by_cases`).
    pub(in crate::elab) fn structural_unfold_proof(&mut self, c: Name, ty: Expr) -> R<Option<Expr>> {
        let saved = self.m.lctx();
        let exporting = self.replace_exporting(false);
        let zeta = self.m.enter_zeta_delta(true, Default::default());
        let r = self.structural_unfold_proof_core(c, ty);
        self.m.exit_zeta_delta(zeta);
        self.set_exporting(exporting);
        self.m.set_lctx(saved);
        r
    }

    fn structural_unfold_proof_core(&mut self, c: Name, ty: Expr) -> R<Option<Expr>> {
        let (xs, goal) = self.m.forall_telescope(ty);
        let Some((alpha, lhs, rhs)) = self.match_eq(goal) else { return Ok(None) };
        // `tryURefl`.
        let refl = self.m.with_smart_unfolding(false, |m| m.with_transparency(Transparency::Default, |m| m.is_def_eq(lhs, rhs))).unwrap_or(false);
        if refl {
            let u = self.m.get_level(alpha)?;
            let p = self.mk_const_app("Eq.refl", &[u], &[alpha, lhs]);
            return Ok(Some(self.m.mk_lambda(&xs, p)?));
        }
        // `deltaLHS`.
        let (f, args) = self.m.st_ref().app_args(lhs);
        let args = args.to_vec();
        let E::Const(n, us) = self.m.st_ref().get(f) else { return Ok(None) };
        if n != c {
            return Ok(None);
        }
        let Some(v) = self.m.instantiate_value(c, us) else { return Ok(None) };
        let lhs = self.m.st().beta(v, &args);
        // `findBRecOnLHS`: the `.brecOn` application under projections, with extra arguments.
        let Some((brec, wrap)) = self.find_brecon(lhs) else { return Ok(None) };
        let (bf, bargs) = self.m.st_ref().app_args(brec);
        let bargs = bargs.to_vec();
        let E::Const(bn, bus) = self.m.st_ref().get(bf) else { return Ok(None) };
        let eq_name = self.m.st().names.str(bn, "eq");
        if self.m.find(eq_name).is_none() {
            return Ok(None);
        }
        let thm = self.m.st().cnst_l(eq_name, bus);
        let thm_type = self.m.infer(thm)?;
        let tt = self.instantiate_forall(thm_type, &bargs)?;
        let thm = self.m.st().apps(thm, &bargs);
        let Some((bt, _, rw_rhs)) = self.match_eq(tt) else { return Ok(None) };
        // The goal with the application rewritten, proved by cases; the original from it through `congrArg`.
        let new_lhs = self.rewrap(&wrap, rw_rhs);
        let new_goal = self.mk_eq(new_lhs, rhs)?;
        // `goUnfold` keeps the below dictionary let-bound, so rewriting the goal
        // cannot simplify away the recursive calls it shares with the right side.
        let E::App(rw_fn, rec_arg) = self.m.st_ref().get(rw_rhs) else { return Ok(None) };
        let rec_ty = self.m.infer(rec_arg)?;
        let r_name = self.m.n("r");
        let ctx = self.m.lctx();
        let r = self.m.push_local(r_name, rec_ty, Some(rec_arg), crate::expr::BI::Default, false);
        let goal_lhs = self.m.st().app(rw_fn, r);
        let goal_lhs = self.rewrap(&wrap, goal_lhs);
        let goal = self.mk_eq(goal_lhs, rhs)?;
        let rec_ctx = self.m.lctx();
        let saved = self.save_elab();
        let mv = self.m.new_mvar(goal, crate::meta::MKind::SyntheticOpaque);
        let g = self.mvar_id(mv);
        if !self.eqn_proof_go(g, 0)? {
            self.restore_elab(&saved);
            return Ok(None);
        }
        self.m.set_lctx(rec_ctx);
        let p2 = self.m.instantiate_mvars(mv);
        let p2 = self.m.mk_lambda(&[r], p2)?;
        self.m.set_lctx(ctx);
        let x = self.m.n("x");
        let xv = self.m.push_local(x, bt, None, crate::expr::BI::Default, false);
        let ctx_lhs = self.rewrap(&wrap, xv);
        let ctx_body = self.mk_eq(ctx_lhs, rhs)?;
        let ctx = self.m.mk_lambda(&[xv], ctx_body)?;
        let u = self.m.get_level(bt)?;
        let one = self.m.st().lv.succ(LevelStore::ZERO);
        let prop = self.m.st().sort(LevelStore::ZERO);
        let congr = self.mk_const_app("congrArg", &[u, one], &[bt, prop, brec, rw_rhs, ctx, thm]);
        let old_goal = self.mk_eq(lhs, rhs)?;
        let p = self.mk_const_app("Eq.mpr", &[LevelStore::ZERO], &[old_goal, new_goal, congr, p2]);
        Ok(Some(self.m.mk_lambda(&xs, p)?))
    }

    /// Lean's `findBRecOnLHS.go`: the `.brecOn` application `e` reaches through projections and applications, and
    /// the projections and extra arguments around it, innermost first.
    fn find_brecon(&mut self, e: Expr) -> Option<(Expr, Vec<(Option<(Name, u32)>, Vec<Expr>)>)> {
        let (f, xs) = self.m.st_ref().app_args(e);
        let xs = xs.to_vec();
        if let E::Proj(t, i, b) = self.m.st_ref().get(f) {
            let (brec, mut wrap) = self.find_brecon(b)?;
            wrap.push((Some((t, i)), xs));
            return Some((brec, wrap));
        }
        let E::Const(n, _) = self.m.st_ref().get(f) else { return None };
        if self.m.st_ref().names.last_str(n) != Some("brecOn") {
            return None;
        }
        let ft = self.m.infer(f).ok()?;
        let saved = self.m.lctx();
        let (ps, _) = self.m.forall_telescope(ft);
        self.m.set_lctx(saved);
        let arity = ps.len();
        if arity > xs.len() {
            return None;
        }
        let brec = self.m.st().apps(f, &xs[..arity]);
        Some((brec, vec![(None, xs[arity..].to_vec())]))
    }

    /// `x` put back in the projections and arguments `find_brecon` found around the `.brecOn` application.
    fn rewrap(&mut self, wrap: &[(Option<(Name, u32)>, Vec<Expr>)], x: Expr) -> Expr {
        let mut e = x;
        for (proj, args) in wrap {
            if let Some((t, i)) = proj {
                e = self.m.st().mk(E::Proj(*t, *i, e));
            }
            e = self.m.st().apps(e, args);
        }
        e
    }
}

impl<C: Core> Elab<C> {
    /// A proof of the closed statement `ty` (`∀ xs, a = b`) as Lean's `proveCondEqThm` makes one: `Eq.refl` when the
    /// sides are definitionally equal, a hypothesis that an overlapping alternative does not match applied to
    /// reflexivity where it does (`contradiction`), else `casesOn` of the local the left side's reduction is stuck on,
    /// each case proved again. `None` when no step applies.
    pub(in crate::elab) fn prove_by_cases(&mut self, ty: Expr, depth: usize) -> R<Option<Expr>> {
        let saved = self.m.lctx();
        let r = self.prove_by_cases_core(ty, depth);
        self.m.set_lctx(saved);
        r
    }

    fn prove_by_cases_core(&mut self, ty: Expr, depth: usize) -> R<Option<Expr>> {
        let base = self.m.lctx();
        let (xs, body) = self.m.forall_telescope(ty);
        let Some((alpha, lhs, rhs)) = self.match_eq(body) else { return Ok(None) };
        // `tryURefl`.
        if self.m.with_smart_unfolding(false, |m| m.with_transparency(Transparency::Default, |m| m.is_def_eq(lhs, rhs)))? {
            let u = self.m.get_level(alpha)?;
            let refl = self.mk_const_app("Eq.refl", &[u], &[alpha, lhs]);
            return Ok(Some(self.m.mk_lambda(&xs, refl)?));
        }
        for x in self.local_hyps().into_iter().rev() {
            let h = self.m.st().fvar(x);
            if let Some(f) = self.refute(h)? {
                let p = self.mk_const_app("False.elim", &[LevelStore::ZERO], &[body, f]);
                return Ok(Some(self.m.mk_lambda(&xs, p)?));
            }
        }
        if depth >= 16 {
            return Ok(None);
        }
        // The local the left side's reduction is stuck on: the major premise of the recursor it reaches, through the
        // matchers it is stuck at.
        let mut w = self.m.whnf_core(lhs);
        loop {
            let (h, args) = self.m.st_ref().app_args(w);
            let E::Const(c, us) = self.m.st_ref().get(h) else { break };
            if self.m.info().matchers.contains_key(&c) {
                let Some(v) = self.m.instantiate_value(c, us) else { break };
                let b = self.m.st().beta(v, &args);
                w = self.m.whnf_core(b);
            } else if self.m.info().sparse_cases_on.contains_key(&c) {
                break;
            } else {
                let next = self.m.whnf(w);
                if next == w { break }
                w = next;
            }
        }
        if let Some(sparse) = self.m.st_ref().head_const(w).and_then(|n| self.m.info().sparse_cases_on.get(&n)).cloned() {
            let proof = self.prove_sparse_equation(w, rhs, &sparse, depth)?;
            return proof.map(|p| self.m.mk_lambda(&xs, p)).transpose();
        }
        let (rf, rargs) = self.m.st_ref().app_args(w);
        let rec_kind = self.m.st_ref().const_name(rf).and_then(|rec| self.m.find(rec).map(|k| k.kind.clone()));
        let Some(Kind::Rec { nparams, nindices, nmotives, nminors, .. }) = rec_kind else {
            // Not stuck on a recursor: `splitIfTarget?` on the left side's `if`.
            self.m.set_lctx(base);
            return self.prove_by_split_if(ty, depth);
        };
        let major_pos = (nparams + nmotives + nminors + nindices) as usize;
        let Some(&major) = rargs.get(major_pos) else { return Ok(None) };
        let Some(i) = xs.iter().position(|&x| x == major) else {
            // A variable of the context (a field of an earlier case): `cases` on it, as `casesOnStuckLHS` does.
            self.m.set_lctx(base);
            if let E::FVar(m) = self.m.st_ref().get(major) {
                return self.prove_by_context_cases(ty, m, depth);
            }
            // Stuck on a term (a decision procedure's result): `splitIfTarget?`.
            return self.prove_by_split_if(ty, depth);
        };
        let x = xs[i];
        let xt = self.m.infer(x)?;
        let xt = self.m.whnf(xt);
        let (ih, iargs) = self.m.st_ref().app_args(xt);
        let E::Const(ind, ius) = self.m.st_ref().get(ih) else { return Ok(None) };
        let Some(Kind::Induct { nparams: inp, nindices: ini, ctors, .. }) = self.m.find(ind).map(|k| k.kind.clone()) else { return Ok(None) };
        if ini != 0 {
            // An indexed family: `cases` on the argument, its indices unified in each case.
            return self.prove_by_indexed_cases(&xs, i, body, depth);
        }
        if iargs.len() != inp as usize {
            return Ok(None);
        }
        let ius = self.m.st_ref().lv.list_get(ius).to_vec();
        let cases_on = self.m.st().names.str(ind, "casesOn");
        let Some(co) = self.m.find(cases_on).cloned() else { return Ok(None) };
        let mut levels = Vec::new();
        if co.lparams.len() > ius.len() {
            levels.push(LevelStore::ZERO);
        }
        levels.extend(&ius);
        let later = xs[i + 1..].to_vec();
        let rest = self.m.mk_forall(&later, body)?;
        let motive = self.m.mk_lambda(&[x], rest)?;
        let xid = self.m.fvar_id(x);
        let rest_abs = self.m.st().abstract_fvars(rest, &[xid]);
        let co_c = self.m.st().cnst(cases_on, &levels);
        let mut proof = self.m.st().apps(co_c, &iargs);
        proof = self.m.st().apps(proof, &[motive, x]);
        for ctor in ctors {
            let Some(ck) = self.m.find(ctor).cloned() else { return Ok(None) };
            let s = self.m.lctx();
            let minor = (|| {
                let mut t = self.m.st().instantiate_lparams(ck.ty, &ck.lparams, &ius);
                for &p in &iargs {
                    let tw = self.m.whnf(t);
                    let E::Pi(_, _, _, b) = self.m.st_ref().get(tw) else { return Ok(None) };
                    t = self.m.st().instantiate1(b, p);
                }
                let (fields, _) = self.m.forall_telescope(t);
                let cc = self.m.st().cnst(ctor, &ius);
                let mut e = self.m.st().apps(cc, &iargs);
                e = self.m.st().apps(e, &fields);
                let case = self.m.st().instantiate1(rest_abs, e);
                let Some(p) = self.prove_by_cases(case, depth + 1)? else { return Ok(None) };
                Ok(Some(self.m.mk_lambda(&fields, p)?))
            })();
            self.m.set_lctx(s);
            let Some(minor) = minor? else { return Ok(None) };
            proof = self.m.st().app(proof, minor);
        }
        proof = self.m.st().apps(proof, &later);
        Ok(Some(self.m.mk_lambda(&xs, proof)?))
    }

    /// Reduce a sparse casesOn at a constructor or split its variable major into the selected constructors
    /// and the catch-all. The catch-all's hypothesis supplies the last argument of `else_eq`.
    fn prove_sparse_equation(&mut self, lhs: Expr, rhs: Expr, info: &crate::info::SparseCasesOnInfo, depth: usize) -> R<Option<Expr>> {
        let (head, args) = self.m.st_ref().app_args(lhs);
        let arity = info.arity as usize;
        if args.len() < arity { return Ok(None) }
        let major = args[info.major_pos as usize];
        let normalized = self.m.whnf(major);
        if let Some(ctor) = self.m.st_ref().head_const(normalized)
            && let Some(Kind::Ctor { cidx, .. }) = self.m.const_kind(ctor)
        {
            let cidx = *cidx;
            if info.ctors.contains(&ctor) {
                let Some(unfolded) = self.m.unfold_definition(lhs) else { return Ok(None) };
                let target = self.mk_eq(unfolded, rhs)?;
                return self.prove_by_cases(target, depth + 1);
            }
            let mut indices = Vec::with_capacity(info.ctors.len());
            for &ctor in &info.ctors {
                let Some(Kind::Ctor { cidx, .. }) = self.m.const_kind(ctor) else { return Ok(None) };
                indices.push(*cidx as usize);
            }
            let lit = self.m.st().nat_lit(cidx as u64);
            let h = self.mk_has_not_bit_proof(lit, &indices)?;
            return self.prove_sparse_else(head, &args, arity, h, rhs, depth);
        }
        let E::FVar(x) = self.m.st_ref().get(major) else { return Ok(None) };
        let target = self.mk_eq(lhs, rhs)?;
        let mv = self.m.new_mvar(target, crate::meta::MKind::SyntheticOpaque);
        let g = self.mvar_id(mv);
        let lctx = self.m.lctx();
        let saved = self.m.save();
        let result = (|| {
            for sg in self.meta_cases(g, x, &[], false, Some(&info.ctors))? {
                let target = self.goal_type(sg.g);
                let proof = if sg.ctor.is_some() {
                    self.prove_by_cases(target, depth + 1)?
                } else {
                    let Some((_, lhs, rhs)) = self.match_eq(target) else { return Ok(None) };
                    let (f, args) = self.m.st_ref().app_args(lhs);
                    let [h] = sg.fields[..] else { return Ok(None) };
                    if f != head || args.len() < arity { return Ok(None) }
                    self.prove_sparse_else(f, &args, arity, h, rhs, depth)?
                };
                let Some(p) = proof else { return Ok(None) };
                self.m.assign(sg.g, p);
            }
            Ok(Some(self.m.instantiate_mvars(mv)))
        })();
        self.m.set_lctx(lctx);
        if !matches!(result, Ok(Some(_))) { self.m.restore(saved); }
        result
    }

    fn prove_sparse_else(&mut self, head: Expr, args: &[Expr], arity: usize, h: Expr, rhs: Expr, depth: usize) -> R<Option<Expr>> {
        let E::Const(s, us) = self.m.st_ref().get(head) else { return Ok(None) };
        let eq = self.m.st().names.str(s, "else_eq");
        self.realize_reserved(eq)?;
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let c = self.m.st().cnst(eq, &us);
        let p = self.m.st().apps(c, &args[..arity]);
        let mut step = self.m.st().app(p, h);
        for &arg in &args[arity..] {
            step = self.mk_congr_fun(step, arg)?;
        }
        let t = self.m.infer(step)?;
        let Some((_, _, reduced)) = self.match_eq(t) else { return Ok(None) };
        let target = self.mk_eq(reduced, rhs)?;
        let Some(rest) = self.prove_by_cases(target, depth + 1)? else { return Ok(None) };
        Ok(Some(self.mk_eq_trans(step, rest)?))
    }

    /// `ty` by `splitIfTarget?` (Lean's `proveCondEqThm` step): its binders introduced, `by_cases` on the condition of
    /// the first `if` of the equation's left side and the `if`s simplified by it (`simpIf`), the new hypothesis
    /// substituted where it is an equation with a variable side (`trySubst`), each case proved by `prove_by_cases`.
    fn prove_by_split_if(&mut self, ty: Expr, depth: usize) -> R<Option<Expr>> {
        let base = self.m.lctx();
        let base_len = self.m.ctx_fvars(base).len();
        let mv = self.m.new_mvar(ty, crate::meta::MKind::SyntheticOpaque);
        let g = self.mvar_id(mv);
        let saved = self.m.save();
        let r = (|| {
            let mut n = 0;
            let mut t = ty;
            while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                n += 1;
                t = b;
            }
            let (_, g) = self.intro_n(g, n, &[], false, true)?;
            let target = self.goal_type(g);
            let target = self.m.instantiate_mvars(target);
            let Some((_, lhs, rhs)) = self.match_eq(target) else { return Ok(false) };
            // `deltaTarget` of the matchers and `modifyTargetEqLHS whnfCore`: the goal over the unfolded left side.
            let mut lhs = self.m.whnf_core(lhs);
            loop {
                let (f, args) = self.m.st_ref().app_args(lhs);
                let E::Const(c, us) = self.m.st_ref().get(f) else { break };
                if !self.m.info().matchers.contains_key(&c) {
                    // `reduceSparseCasesOn`: an explicit constructor arm can expose an if on one of its fields.
                    let Some(si) = self.m.info().sparse_cases_on.get(&c) else { break };
                    let Some(&major) = args.get(si.major_pos as usize) else { break };
                    let Some(ctor) = self.m.is_constructor_app(major) else { break };
                    if !self.m.info().sparse_cases_on[&c].ctors.contains(&ctor) { break; }
                }
                let Some(v) = self.m.instantiate_value(c, us) else { break };
                let b = self.m.st().beta(v, &args);
                lhs = self.m.whnf_core(b);
            }
            let unfolded = self.mk_eq(lhs, rhs)?;
            let ng = self.new_goal_of(g, unfolded);
            self.m.assign(g, ng);
            let g = self.mvar_id(ng);
            let Some(c) = self.find_ite_cond(lhs) else { return Ok(false) };
            let h = self.m.n("h");
            let h = self.inaccessible(h);
            let tags = self.by_cases_dec_tags(g);
            let (gp, gn) = self.by_cases_core(g, c, h, tags)?;
            for (k, sg) in [gp, gn].into_iter().enumerate() {
                let mut gs = vec![sg];
                self.simp_if(None, &mut gs)?;
                let mut sg = gs[0];
                if k == 0 {
                    self.goal_type(sg);
                    if let Some(&hx) = self.m.ctx_fvars(self.m.lctx()).last() {
                        let s = self.save_elab();
                        match self.subst(sg, hx) {
                            Ok(g2) => sg = g2,
                            Err(_) => self.restore_elab(&s),
                        }
                    }
                }
                // The case's goal with its hypotheses as binders again, proved in the context of `ty`.
                let t = self.goal_type(sg);
                let t = self.m.instantiate_mvars(t);
                let locals: Vec<Expr> = self.m.ctx_fvars(self.m.lctx())[base_len..].iter().map(|&x| self.m.st().fvar(x)).collect();
                let closed = self.m.mk_forall(&locals, t)?;
                let inner = self.m.lctx();
                self.m.set_lctx(base);
                let p = self.prove_by_cases(closed, depth + 1)?;
                self.m.set_lctx(inner);
                let Some(p) = p else { return Ok(false) };
                let v = self.m.st().apps(p, &locals);
                self.m.assign(sg, v);
            }
            Ok(true)
        })();
        self.m.set_lctx(base);
        if !matches!(r, Ok(true)) {
            self.m.restore(saved);
            return r.map(|_| None);
        }
        Ok(Some(self.m.instantiate_mvars(mv)))
    }

    /// `ty` by `cases` on the context variable `x` (a goal of `ty` in the current context), each case proved by
    /// `prove_by_cases` on its goal.
    fn prove_by_context_cases(&mut self, ty: Expr, x: u32, depth: usize) -> R<Option<Expr>> {
        let mv = self.m.new_mvar(ty, crate::meta::MKind::SyntheticOpaque);
        let g = self.mvar_id(mv);
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let r = (|| {
            for sg in self.meta_cases(g, x, &[], false, None)? {
                let t = self.goal_type(sg.g);
                let t = self.m.instantiate_mvars(t);
                let Some(p) = self.prove_by_cases(t, depth + 1)? else { return Ok(false) };
                self.m.assign(sg.g, p);
            }
            Ok(true)
        })();
        self.m.set_lctx(lctx);
        if !matches!(r, Ok(true)) {
            self.m.restore(saved);
            return r.map(|_| None);
        }
        Ok(Some(self.m.instantiate_mvars(mv)))
    }

    /// `∀ xs, lhs = rhs` by `cases` on `xs[i]` of an indexed family (the goal `∀ xs[i+1..], body` in the context of
    /// `xs`), each case proved by `prove_by_cases` on its goal.
    fn prove_by_indexed_cases(&mut self, xs: &[Expr], i: usize, body: Expr, depth: usize) -> R<Option<Expr>> {
        let later = xs[i + 1..].to_vec();
        let rest = self.m.mk_forall(&later, body)?;
        let mv = self.m.new_mvar(rest, crate::meta::MKind::SyntheticOpaque);
        let g = self.mvar_id(mv);
        let x = self.m.fvar_id(xs[i]);
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let r = (|| {
            for sg in self.meta_cases(g, x, &[], false, None)? {
                let t = self.goal_type(sg.g);
                let t = self.m.instantiate_mvars(t);
                let Some(p) = self.prove_by_cases(t, depth + 1)? else { return Ok(false) };
                self.m.assign(sg.g, p);
            }
            Ok(true)
        })();
        self.m.set_lctx(lctx);
        if !matches!(r, Ok(true)) {
            self.m.restore(saved);
            return r.map(|_| None);
        }
        let proof = self.m.instantiate_mvars(mv);
        let proof = self.m.st().apps(proof, &later);
        Ok(Some(self.m.mk_lambda(xs, proof)?))
    }

    /// A proof of `False` from the local `h : ∀ ys, a₁ = b₁ → … → False` (or `¬ a = b`) whose equations hold by
    /// reflexivity for some `ys`.
    fn refute(&mut self, h: Expr) -> R<Option<Expr>> {
        let t = self.m.fdecl(self.m.fvar_id(h)).ty;
        let s = self.m.save();
        let r = (|| {
            let mut t = self.m.whnf(t);
            let mut e = h;
            loop {
                let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { break };
                let d = self.m.instantiate_mvars(d);
                let dw = self.m.whnf(d);
                let (ef, eargs) = self.m.st_ref().app_args(dw);
                let refl = match self.m.st_ref().const_name(ef).map(|n| self.m.st_ref().names.display(n)) {
                    Some(n) if n == "Eq" && eargs.len() == 3 => {
                        if !self.m.is_def_eq(eargs[1], eargs[2])? {
                            return Ok(None);
                        }
                        let u = self.m.get_level(eargs[0])?;
                        self.mk_const_app("Eq.refl", &[u], &[eargs[0], eargs[1]])
                    }
                    Some(n) if n == "HEq" && eargs.len() == 4 => {
                        if !self.m.is_def_eq(eargs[0], eargs[2])? || !self.m.is_def_eq(eargs[1], eargs[3])? {
                            return Ok(None);
                        }
                        let u = self.m.get_level(eargs[0])?;
                        self.mk_const_app("HEq.refl", &[u], &[eargs[0], eargs[1]])
                    }
                    _ => self.m.new_mvar(d, crate::meta::MKind::Natural),
                };
                e = self.m.st().app(e, refl);
                t = self.m.st().instantiate1(b, refl);
                t = self.m.whnf(t);
            }
            let fls = self.m.n("False");
            if !self.m.st_ref().is_const_of(t, fls) {
                return Ok(None);
            }
            let e = self.m.instantiate_mvars(e);
            if self.m.st_ref().ex.has_any_mvar(e) {
                return Ok(None);
            }
            Ok(Some(e))
        })();
        if !matches!(r, Ok(Some(_))) {
            self.m.restore(s);
        }
        r
    }
}

/// Lean's reserved names: definition equations, matcher equations and splitters, and functional principles.
#[derive(Clone, Copy)]
pub(in crate::elab) enum Reserved {
    Eqn(Name),
    UnfoldEqn(Name),
    MatchEqn(Name),
    MatchCongrEq(Name),
    FunInd(Name, bool),
    FunCases(Name, bool),
    /// A lattice-theoretic fixpoint's (co)induction principle, the clique's when `true`.
    FixpointInduct(Name, bool),
    /// A sparse `casesOn`'s `else_eq` (`SparseCasesOnEq.isName`).
    SparseCasesOnEq(Name),
    /// A spec theorem of an instance with `@[method_specs]` (`isSpecThmNameFor`).
    MethodSpec(Name),
}

impl<C: Core> Elab<C> {
    /// `n` as a reserved name not yet realized: `f.eq_N` and `f.eq_def` exactly as `mkEqLikeNameFor` names them
    /// (`declFromEqLikeName`), `m.eq_N` and `m.splitter` of a matcher `m` (`isMatchEqName?`), or a functional principle.
    pub(in crate::elab) fn reserved_name(&mut self, n: Name) -> Option<Reserved> {
        if let Some(r) = self.reserved_fun_ind_name(n) {
            return Some(r);
        }
        if let Some((d, mutual)) = self.reserved_fixpoint_induct_name(n) {
            return Some(Reserved::FixpointInduct(d, mutual));
        }
        if let Some(i) = self.spec_theorem_instance(n) {
            return Some(Reserved::MethodSpec(i));
        }
        let names = &self.m.st_ref().names;
        let s = names.last_str(n)?.to_string();
        let p = names.prefix(n);
        if s == "else_eq" {
            return self.m.info().sparse_cases_on.contains_key(&p).then_some(Reserved::SparseCasesOnEq(p));
        }
        if s.strip_prefix("congr_eq_").is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit())) {
            return self.m.info().matchers.contains_key(&p).then_some(Reserved::MatchCongrEq(p));
        }
        let eqn = s.strip_prefix("eq_").is_some_and(|k| k.parse::<u32>().is_ok_and(|k| k > 0) && !k.starts_with('0'));
        if !eqn && s != "eq_def" && s != "splitter" {
            return None;
        }
        // The declaration: `p`, or the user name of a private `p` (an equation lemma of a definition whose body is
        // not exposed is private).
        let user = self.private_to_user(p);
        for d in [p, user] {
            if self.m.info().matchers.contains_key(&d) {
                // `isMatchEqName?` checks matcher info only after stripping the private prefix.
                // A private matcher has no such public matcher; its helper names are not reserved.
                if d != user {
                    continue;
                }
                if s == "eq_def" {
                    return None;
                }
                let base = self.mk_private_name(d);
                return (self.m.st().names.str(base, &s) == n).then_some(Reserved::MatchEqn(d));
            }
            if s == "splitter" || !matches!(self.m.find(d).map(|k| &k.kind), Some(Kind::Def { .. })) {
                continue;
            }
            if self.eq_like_name(d, &s) == n {
                return Some(if s == "eq_def" { Reserved::UnfoldEqn(d) } else { Reserved::Eqn(d) });
            }
        }
        None
    }

    /// Lean's reserved name actions for `n` when it is not a constant yet: realize the lemmas it names.
    pub(in crate::elab) fn realize_reserved(&mut self, n: Name) -> R<()> {
        if self.m.find(n).is_some() {
            return Ok(());
        }
        match self.reserved_name(n) {
            Some(Reserved::Eqn(d)) => {
                self.eqns_for(d)?;
            }
            Some(Reserved::UnfoldEqn(d)) => {
                self.unfold_eqn_for(d, true)?;
            }
            Some(Reserved::MatchEqn(m)) => {
                self.match_eqns(m)?;
            }
            Some(Reserved::MatchCongrEq(m)) => {
                self.match_congr_eqns(m)?;
            }
            Some(Reserved::FunInd(d, unfolding)) => {
                self.derive_induction(unfolding, d)?;
            }
            Some(Reserved::FunCases(d, unfolding)) => {
                self.derive_cases(unfolding, d)?;
            }
            Some(Reserved::FixpointInduct(d, mutual)) => {
                self.derive_fixpoint_induction(d, mutual)?;
            }
            Some(Reserved::SparseCasesOnEq(s)) => {
                // `getSparseCasesOnEq`'s `realizeConst`.
                self.realize_const(n, |me| {
                    let c = me.sparse_cases_on_eq_decl(s)?;
                    let crate::env::Kind::Thm { value } = c.kind else { unreachable!("a theorem") };
                    let kind = super::decl::AuxKind::Thm;
                    let d = super::decl::AuxDecl { name: c.name, lparams: c.lparams, ty: c.ty, value, kind, exported: me.aux_export(c.name, kind), unsafe_: false };
                    me.add_aux_decl(d, None, None);
                    Ok(())
                })?;
            }
            Some(Reserved::MethodSpec(i)) => {
                self.gen_specs(i)?;
            }
            None => {}
        }
        Ok(())
    }
}
