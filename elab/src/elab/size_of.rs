//! Lean's `mkSizeOfInstances` (`Meta/SizeOf`): for an inductive block, the functions `T₁._sizeOf_1`, … over the
//! recursors (nested occurrences' auxiliary recursors included), each type's instance `T._sizeOf_inst` and each
//! constructor's `C.sizeOf_spec`, with their simp and `grind =` entries.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Hints, Kind};
use crate::expr::{BI, E, Expr};
use crate::level::Level;
use crate::meta::{R, err};
use crate::modules::Exported;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `mkSizeOfInstances` for the block of `ty`, its constants exported as `exported`.
    pub(super) fn add_size_of_instances(&mut self, ty: Name, exported: Exported) -> R<()> {
        let size_of = self.m.n("SizeOf");
        if self.m.find(size_of).is_none() {
            return Ok(());
        }
        let Some(k) = self.m.find(ty).cloned() else { return err("unknown inductive type") };
        let Kind::Induct { all, nnested, .. } = &k.kind else { return Ok(()) };
        let (all, nnested) = (all.clone(), *nnested);
        // The command's constants so far: Lean enables realizations for them after `mkSizeOfInstances`.
        let block: std::rc::Rc<Vec<Name>> = std::rc::Rc::new(self.effects.consts.iter().map(|c| c.name).collect());
        if k.unsafe_ || self.is_inductive_predicate_name(ty) || !self.is_large_eliminating(ty) {
            return Ok(());
        }
        // `mkSizeOfFns`.
        let base = self.m.st().names.str(all[0], "_sizeOf");
        let mut fns = Vec::new();
        let mut i = 1;
        let mut recs: Vec<Name> = all.iter().map(|&t| self.m.st().names.str(t, "rec")).collect();
        for j in 1..=nnested {
            recs.push(self.m.st().names.str(all[0], &format!("rec_{j}")));
        }
        for rec in recs {
            let name = self.append_index_after(base, i);
            self.mk_size_of_fn(rec, name, exported)?;
            fns.push(name);
            i += 1;
        }
        for (&t, &f) in all.iter().zip(&fns) {
            self.mk_size_of_inst(t, f, exported)?;
        }
        for &t in &all {
            let ctors = match self.m.find(t).map(|c| c.kind.clone()) {
                Some(Kind::Induct { ctors, .. }) => ctors,
                _ => Vec::new(),
            };
            for c in ctors {
                self.mk_size_of_spec(t, c, nnested > 0, &block)?;
            }
        }
        Ok(())
    }

    /// `Name.appendIndexAfter`: `n_i`.
    fn append_index_after(&mut self, n: Name, i: usize) -> Name {
        let names = &mut self.m.st().names;
        match names.part(n) {
            crate::name::Part::Str(s) => {
                let s = format!("{}_{i}", names.sym_str(s));
                let p = names.prefix(n);
                names.str(p, &s)
            }
            crate::name::Part::Num(_) => names.str(n, &format!("_{i}")),
        }
    }

    /// `isInductivePredicate`: a type family into `Prop`.
    pub(super) fn is_inductive_predicate_name(&mut self, t: Name) -> bool {
        let Some(ty) = self.m.find(t).map(|c| c.ty) else { return false };
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope_reducing(ty);
        let body = self.m.whnf(body);
        let r = matches!(self.m.st_ref().get(body), E::Sort(l) if l == crate::level::LevelStore::ZERO);
        self.m.set_lctx(saved);
        r
    }

    /// `isLargeEliminating`: the recursor has a universe parameter more than the type.
    fn is_large_eliminating(&mut self, t: Name) -> bool {
        let rec = self.m.st().names.str(t, "rec");
        match (self.m.find(t), self.m.find(rec)) {
            (Some(i), Some(r)) => r.lparams.len() > i.lparams.len(),
            _ => false,
        }
    }

    /// `mkLocalInstances`: a `SizeOf` instance local for each parameter `SizeOf` applies to (under the parameter's own
    /// binders), the locals pushed.
    fn size_of_local_instances(&mut self, params: &[Expr]) -> R<Vec<Expr>> {
        let mut insts = Vec::new();
        for &p in params {
            let pt = self.m.infer(p)?;
            let saved = self.m.lctx();
            let ty = (|| {
                let (xs, _) = self.m.forall_telescope_reducing(pt);
                let t = self.m.st().apps(p, &xs);
                let s = self.mk_app_m("SizeOf", &[t]).ok()?;
                self.m.mk_forall(&xs, s).ok()
            })();
            self.m.set_lctx(saved);
            if let Some(ty) = ty {
                let n = self.fresh_size_of_name("inst");
                insts.push(self.m.push_local(n, ty, None, BI::Inst, false));
            }
        }
        Ok(insts)
    }

    pub(super) fn fresh_size_of_name(&mut self, base: &str) -> Name {
        let n = self.m.n(base);
        self.inaccessible(n)
    }

    /// `e` with the instance-implicit binders among its first `n` made implicit (`withInstImplicitAsImplicit`).
    fn inst_as_implicit(&mut self, e: Expr, n: usize) -> Expr {
        if n == 0 {
            return e;
        }
        match self.m.st_ref().get(e) {
            E::Pi(x, bi, t, b) => {
                let b = self.inst_as_implicit(b, n - 1);
                let bi = if bi == BI::Inst { BI::Implicit } else { bi };
                self.m.st().pi(x, bi, t, b)
            }
            E::Lam(x, bi, t, b) => {
                let b = self.inst_as_implicit(b, n - 1);
                let bi = if bi == BI::Inst { BI::Implicit } else { bi };
                self.m.st().lam(x, bi, t, b)
            }
            _ => e,
        }
    }

    fn nat_lit_one(&mut self) -> Expr {
        let nat = self.mk_const_app("Nat", &[], &[]);
        let one = self.m.st().mk(E::Nat(1));
        let inst = self.mk_const_app("instOfNatNat", &[], &[one]);
        self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, one, inst])
    }

    /// `mkAdd a b` on `Nat`.
    fn nat_add(&mut self, a: Expr, b: Expr) -> Expr {
        let z = crate::level::LevelStore::ZERO;
        let nat = self.mk_const_app("Nat", &[], &[]);
        let add = self.mk_const_app("instAddNat", &[], &[]);
        let inst = self.mk_const_app("instHAdd", &[z], &[nat, add]);
        self.mk_const_app("HAdd.hAdd", &[z, z, z], &[nat, nat, nat, inst, a, b])
    }

    /// `ignoreFieldType`: a function field (other than `Unit → …` chains) has no size.
    fn ignore_field_type(&mut self, t: Expr) -> bool {
        let t = self.m.whnf(t);
        match self.m.st_ref().get(t) {
            E::Pi(_, _, d, b) => {
                let unit = self.m.n("Unit");
                if !self.m.st_ref().has_loose_bvar(b, 0) && self.m.st_ref().const_name(d) == Some(unit) && matches!(self.m.st_ref().get(d), E::Const(..)) {
                    self.ignore_field_type(b)
                } else {
                    true
                }
            }
            _ => false,
        }
    }

    /// `isInductiveHypothesis?`: the argument `t` of `… → motive … t` when `x`'s type is that for one of `motives`.
    fn ih_target(&mut self, motives: &[Expr], x: Expr) -> R<Option<Expr>> {
        let t = self.m.infer(x)?;
        let saved = self.m.lctx();
        let (_, body) = self.m.forall_telescope_reducing(t);
        self.m.set_lctx(saved);
        let st = self.m.st_ref();
        let r = matches!(st.get(body), E::App(..)) && motives.contains(&st.app_fn(body));
        Ok(r.then(|| match st.get(body) {
            E::App(_, a) => a,
            _ => unreachable!(),
        }))
    }

    /// `mkSizeOfFn`: `name`, the size of the major premise of recursor `rec`, by the recursor with motives `Nat`.
    fn mk_size_of_fn(&mut self, rec: Name, name: Name, exported: Exported) -> R<()> {
        let Some(r) = self.m.find(rec).cloned() else { return err("unknown recursor") };
        let Kind::Rec { nparams, nindices, nmotives, nminors, .. } = r.kind else { return err("not a recursor") };
        let (np, ni, nmo, nmi) = (nparams as usize, nindices as usize, nmotives as usize, nminors as usize);
        let saved = self.m.lctx();
        let res = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(r.ty);
            let params = xs[..np].to_vec();
            let motive_fvars = xs[np..np + nmo].to_vec();
            let minor_fvars = xs[np + nmo..np + nmo + nmi].to_vec();
            let indices = xs[np + nmo + nmi..np + nmo + nmi + ni].to_vec();
            let major = xs[np + nmo + nmi + ni];
            let lparams = r.lparams[1..].to_vec();
            let insts = self.size_of_local_instances(&params)?;
            let nat = self.mk_const_app("Nat", &[], &[]);
            let mut motives = Vec::new();
            for &m in &motive_fvars {
                let mt = self.m.infer(m)?;
                let s = self.m.lctx();
                let (ys, _) = self.m.forall_telescope_reducing(mt);
                let v = self.m.mk_lambda(&ys, nat);
                self.m.set_lctx(s);
                motives.push(v?);
            }
            let mut us: Vec<Level> = vec![self.m.st().lv.succ(crate::level::LevelStore::ZERO)];
            us.extend(lparams.iter().map(|&p| self.m.st().lv.param(p)));
            let rec_fn = self.m.st().cnst(rec, &us);
            let mut val = self.m.st().apps(rec_fn, &params);
            val = self.m.st().apps(val, &motives);
            // The minor premises' types with the motives instantiated.
            let vt = self.m.infer(val)?;
            let mut minors_inst = Vec::new();
            let mut t = vt;
            for _ in 0..nmi {
                let tw = self.m.whnf(t);
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(tw) else { return err("sizeOf: recursor type") };
                let v = self.m.push_local(x, d, None, bi, false);
                minors_inst.push(v);
                t = self.m.st().instantiate1(b, v);
            }
            let mut minors = Vec::new();
            for i in 0..nmi {
                let s = self.m.lctx();
                let mt = self.m.infer(minor_fvars[i])?;
                let (fs, _) = self.m.forall_telescope_reducing(mt);
                let mt2 = self.m.infer(minors_inst[i])?;
                let mut fs2 = Vec::new();
                let mut t2 = mt2;
                for _ in 0..fs.len() {
                    let tw = self.m.whnf(t2);
                    let E::Pi(x, bi, d, b) = self.m.st_ref().get(tw) else { break };
                    let v = self.m.push_local(x, d, None, bi, false);
                    fs2.push(v);
                    t2 = self.m.st().instantiate1(b, v);
                }
                let mut minor = self.nat_lit_one();
                for (j, (&x, &x2)) in fs.iter().zip(&fs2).enumerate() {
                    let _ = j;
                    if self.ih_target(&motive_fvars, x)?.is_some() {
                        continue;
                    }
                    let xt = self.m.infer(x)?;
                    if self.ignore_field_type(xt) {
                        continue;
                    }
                    // `isRecField?`: the induction hypothesis about this field.
                    let mut rec_idx = None;
                    for (k, &y) in fs.iter().enumerate() {
                        if let Some(a) = self.ih_target(&motive_fvars, y)?
                            && self.m.st_ref().app_fn(a) == x
                        {
                            rec_idx = Some(k);
                            break;
                        }
                    }
                    let term = match rec_idx {
                        Some(k) => {
                            // `mkSizeOfRecFieldFormIH`.
                            let mut ih = fs2[k];
                            loop {
                                let ty = self.m.infer(ih)?;
                                let ty = self.m.whnf(ty);
                                if !matches!(self.m.st_ref().get(ty), E::Pi(..)) {
                                    break;
                                }
                                let u = self.mk_const_app("Unit.unit", &[], &[]);
                                ih = self.m.st().app(ih, u);
                            }
                            ih
                        }
                        None => self.mk_app_m("SizeOf.sizeOf", &[x2])?,
                    };
                    minor = self.nat_add(minor, term);
                }
                let v = self.m.mk_lambda(&fs2, minor);
                self.m.set_lctx(s);
                minors.push(v?);
            }
            let mut size_params = params.clone();
            size_params.extend(&insts);
            size_params.extend(&indices);
            size_params.push(major);
            let ty = self.m.mk_forall(&size_params, nat)?;
            let ty = self.inst_as_implicit(ty, np);
            val = self.m.st().apps(val, &minors);
            val = self.m.st().apps(val, &indices);
            val = self.m.st().app(val, major);
            let value = self.m.mk_lambda(&size_params, val)?;
            let value = self.inst_as_implicit(value, np);
            Ok(Const { name, lparams, ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        self.add_derived(res?, exported, &[])
    }

    /// `T._sizeOf_inst : ∀ params indices insts, SizeOf (T params indices)`, `SizeOf.mk` of `fn`, an instance.
    fn mk_size_of_inst(&mut self, t: Name, f: Name, exported: Exported) -> R<()> {
        let Some(k) = self.m.find(t).cloned() else { return err("unknown inductive type") };
        let Kind::Induct { nparams, .. } = k.kind else { return err("not an inductive type") };
        let np = nparams as usize;
        let name = self.m.st().names.str(t, "_sizeOf_inst");
        let saved = self.m.lctx();
        let res = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(k.ty);
            let params = xs[..np].to_vec();
            let indices = xs[np..].to_vec();
            let insts = self.size_of_local_instances(&params)?;
            let us: Vec<Level> = k.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let ind = self.m.st().cnst(t, &us);
            let ind_ty = self.m.st().apps(ind, &xs);
            let cls = self.mk_app_m("SizeOf", &[ind_ty])?;
            let mn = self.m.n("m");
            let m = self.m.push_local(mn, ind_ty, None, BI::Default, false);
            let fc = self.m.st().cnst(f, &us);
            let mut app = self.m.st().apps(fc, &params);
            app = self.m.st().apps(app, &insts);
            app = self.m.st().apps(app, &indices);
            app = self.m.st().app(app, m);
            let v = self.m.mk_lambda(&[m], app)?;
            let mk = self.mk_app_m("SizeOf.mk", &[v])?;
            let mut bs = xs.clone();
            bs.extend(&insts);
            let ty = self.m.mk_forall(&bs, cls)?;
            let ty = self.inst_as_implicit(ty, np);
            let value = self.m.mk_lambda(&bs, mk)?;
            let value = self.inst_as_implicit(value, np);
            Ok(Const { name, lparams: k.lparams.clone(), ty, kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        // The instance is exposed, so that the spec theorems are definitional publicly.
        let exported = if exported == Exported::Absent { Exported::Absent } else { Exported::AsIs };
        self.add_derived(res?, exported, &[])?;
        // `registerInstance`, in force at once for the block's spec theorems.
        let nj = crate::run::name_json(&self.m.st_ref().names, name);
        let red = serde_json::json!({ "reducibility": nj, "status": "instanceReducible", "scope": null });
        self.m.add_entry(&red);
        self.effects.entries.push(red);
        let rec = self.instance_record(name, 1000)?;
        self.m.add_entry(&rec);
        self.effects.entries.push(rec);
        Ok(())
    }

    /// `mkSizeOfSpecTheorem`: `C.sizeOf_spec : ∀ params insts fields, sizeOf (C params fields) = 1 + sizeOf f₁ + …`,
    /// by reflexivity, with its simp entry and `grind =`, which Lean adds before it enables realizations for the
    /// `block`'s constants.
    fn mk_size_of_spec(&mut self, t: Name, c: Name, nested: bool, block: &std::rc::Rc<Vec<Name>>) -> R<()> {
        if nested {
            return err("sizeOf specification theorems of nested inductive types not supported yet");
        }
        let Some(ci) = self.m.find(c).cloned() else { return err("unknown constructor") };
        let Kind::Ctor { nparams, .. } = ci.kind else { return err("not a constructor") };
        let Some(Kind::Induct { nparams: inp, .. }) = self.m.find(t).map(|k| k.kind.clone()) else { return err("not an inductive type") };
        let np = nparams as usize;
        let name = self.m.st().names.str(c, "sizeOf_spec");
        let saved = self.m.lctx();
        let res = (|| {
            let (xs, _) = self.m.forall_telescope_reducing(ci.ty);
            let params = xs[..np].to_vec();
            let fields = xs[np..].to_vec();
            let us: Vec<Level> = ci.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let cc = self.m.st().cnst(c, &us);
            let ctor_app = self.m.st().apps(cc, &xs);
            let insts = self.size_of_local_instances(&params)?;
            let app_ty = self.m.infer(ctor_app)?;
            let (_, targs) = self.m.st_ref().app_args(app_ty);
            let indices: Vec<Expr> = targs[inp as usize..].to_vec();
            let inst_name = self.m.st().names.str(t, "_sizeOf_inst");
            let mut inst = self.m.st().cnst(inst_name, &us);
            inst = self.m.st().apps(inst, &params);
            inst = self.m.st().apps(inst, &indices);
            inst = self.m.st().apps(inst, &insts);
            let u = self.m.get_level(app_ty)?;
            let lhs = self.mk_const_app("SizeOf.sizeOf", &[u], &[app_ty, inst, ctor_app]);
            let mut rhs = self.nat_lit_one();
            for &f in &fields {
                let ft = self.m.infer(f)?;
                if self.ignore_field_type(ft) {
                    continue;
                }
                let s = self.mk_app_m("SizeOf.sizeOf", &[f])?;
                rhs = self.nat_add(rhs, s);
            }
            let target = self.mk_eq(lhs, rhs)?;
            let mut bs = params.clone();
            bs.extend(&insts);
            bs.extend(&fields);
            let ty = self.m.mk_forall(&bs, target)?;
            let nat = self.mk_const_app("Nat", &[], &[]);
            let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
            let refl = self.mk_const_app("Eq.refl", &[one], &[nat, rhs]);
            let value = self.m.mk_lambda(&bs, refl)?;
            Ok(Const { name, lparams: ci.lparams.clone(), ty, kind: Kind::Thm { value }, unsafe_: false })
        })();
        self.m.set_lctx(saved);
        let c = res?;
        let exported = if self.module_file { Exported::Axiom } else { Exported::AsIs };
        let private = self.m.st_ref().names.display(self.m.st_ref().names.root(name)) == "_private";
        let exported = if private && self.module_file { Exported::Absent } else { exported };
        self.add_derived(c, exported, &[])?;
        let simp = self.m.n("simp");
        self.add_simp_theorem(simp, name, true, false, 1000, super::instances::AttrKind::Global)?;
        if !private {
            let shown = self.m.st_ref().names.display(name);
            self.effects.commands.push(format!("attribute [grind =] _root_.{shown}"));
            self.realizations_off.insert(name, block.clone());
        }
        Ok(())
    }
}
