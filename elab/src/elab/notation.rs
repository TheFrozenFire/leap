//! Dispatch on syntax kinds, and the builtin notations: literals, sorts,
//! ascriptions, anonymous constructors, coercion arrows and the `binop%`
//! family (Lean's `BuiltinNotation.lean` and `Extra.lean`).
use crate::core::Core;
use super::app::Arg;
use super::{Elab, Postpone};
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{Ex, MKind, R, Transparency as T, err};
use crate::name::{Name, Part};
use crate::syntax::Syntax;

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpKind {
    Regular,
    LeftAct,
    RightAct,
}

enum Tree {
    Term(Expr),
    BinOp(OpKind, Expr, Box<Tree>, Box<Tree>),
    UnOp(Expr, Box<Tree>),
}

#[derive(Default)]
struct Analysis {
    max: Option<Expr>,
    uncomparable: bool,
    unknown: bool,
}

impl<C: Core> Elab<C> {
    /// Lean's `toExpr` for names: `Name.mkStrN` for up to 8 string components, else `Name.str`/`Name.num`.
    pub(super) fn name_to_expr(&mut self, n: Name) -> Expr {
        let parts = self.m.st().names.parts(n);
        let simple = (1..=8).contains(&parts.len()) && parts.iter().all(|p| matches!(p, Part::Str(_)));
        let mut args = Vec::new();
        let mut f = if simple { self.m.n(&format!("Lean.Name.mkStr{}", parts.len())) } else { self.m.n("Lean.Name.anonymous") };
        if simple {
            for p in &parts {
                let Part::Str(i) = *p else { unreachable!() };
                let s = self.m.st().names.sym_str(i).to_string();
                args.push(self.str_lit(s));
            }
            let f = self.m.st().cnst(f, &[]);
            return self.m.st().apps(f, &args);
        }
        let mut e = self.m.st().cnst(f, &[]);
        for p in parts {
            let (c, a) = match p {
                Part::Str(i) => {
                    let s = self.m.st().names.sym_str(i).to_string();
                    ("Lean.Name.str", self.str_lit(s))
                }
                Part::Num(k) => ("Lean.Name.num", self.mk_nat_lit_expr(k)),
            };
            f = self.m.n(c);
            let fc = self.m.st().cnst(f, &[]);
            e = self.m.st().apps(fc, &[e, a]);
        }
        e
    }

    fn str_lit(&mut self, s: String) -> Expr {
        let i = self.m.st().ex.strs.intern(s.into());
        self.m.st().mk(E::Str(i))
    }

    pub fn elab_dispatch(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let k = stx.kind();
        let kk = &self.k;
        if stx.is_ident()
            || k == kk.app
            || k == kk.proj
            || k == kk.explicit
            || k == kk.dot_ident
            || k == kk.explicit_univ
            || k == kk.choice
            || k == kk.pipe_proj
        {
            if k == kk.app {
                return self.elab_app_stx(stx, expected);
            }
            if k == kk.explicit && !stx.arg(1).is_ident() && stx.arg(1).kind() != kk.explicit_univ && stx.arg(1).kind() != kk.proj {
                return self.elab_term(&stx.arg(1), expected, true, false);
            }
            return self.elab_atom(stx, expected);
        }
        self.elab_dispatch_nonapp(stx, expected)
    }

    /// Elaborators for everything but identifiers and applications.
    pub fn elab_dispatch_nonapp(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let k = stx.kind();
        let kk = &self.k;
        if stx.is_ident() || k == kk.proj || k == kk.dot_ident || k == kk.explicit_univ || k == kk.app || k == kk.choice {
            return self.elab_dispatch(stx, expected);
        }
        if k == kk.explicit {
            return self.elab_term(&stx.arg(1), expected, true, false);
        }
        if k == kk.hole {
            let ty = match expected {
                Some(t) => t,
                None => self.m.new_type_mvar(),
            };
            return Ok(self.m.new_mvar(ty, MKind::Natural));
        }
        if k == kk.synthetic_hole {
            if !self.in_pattern
                && let Some(id) = stx.arg(1).ident_name()
                && let Some(&(_, mv)) = self.named_mvars.iter().rev().find(|(n, _)| *n == id)
            {
                return Ok(mv);
            }
            let ty = match expected {
                Some(t) => t,
                None => self.m.new_type_mvar(),
            };
            if self.in_pattern {
                return Ok(self.m.new_mvar(ty, MKind::Natural));
            }
            // Lean's `elabSyntheticHole`: `?x` is a goal tagged `x`, and later `?x` are the same.
            return Ok(match stx.arg(1).ident_name() {
                Some(id) => {
                    let mv = self.m.new_mvar_named(ty, MKind::SyntheticOpaque, id);
                    self.named_mvars.push((id, mv));
                    mv
                }
                None => self.m.new_mvar(ty, MKind::SyntheticOpaque),
            });
        }
        if k == kk.inaccessible {
            let e = self.elab_term(&stx.arg(1), expected, true, true)?;
            let ia = self.m.n("_inaccessible");
            return Ok(self.mk_annotation(ia, e));
        }
        if k == kk.num {
            return self.elab_num(stx, expected);
        }
        if k == kk.str {
            let s = stx.arg(0).atom_val().unwrap_or("\"\"").to_string();
            let s = super::syntax_cmds::decode_str(&s).ok_or_else(|| crate::meta::Ex::Error(format!("invalid string literal {s}")))?;
            let i = self.m.st().ex.strs.intern(s.into());
            return Ok(self.m.st().mk(E::Str(i)));
        }
        if k == kk.char_lit {
            // Lean's `elabCharLit`: `Char.ofNat` of the code point as a raw literal.
            let src = stx.arg(0).atom_val().unwrap_or("").to_string();
            let Some(c) = super::syntax_cmds::decode_char_lit(&src) else { return err("ill-formed syntax") };
            let f = self.m.n("Char.ofNat");
            let f = self.m.st().cnst(f, &[]);
            let n = self.m.st().mk(E::Nat(c as u64));
            return Ok(self.m.st().app(f, n));
        }
        if k == kk.type_ {
            let l = if stx.arg(1).nargs() > 0 { self.elab_level(&stx.arg(1).arg(0))? } else { Level(0) };
            let l = self.m.st().lv.succ(l);
            return Ok(self.m.st().sort(l));
        }
        if k == kk.sort {
            let l = if stx.arg(1).nargs() > 0 { self.elab_level(&stx.arg(1).arg(0))? } else { Level(0) };
            return Ok(self.m.st().sort(l));
        }
        if k == kk.prop {
            return Ok(self.m.st().prop());
        }
        if k == kk.type_star {
            let u = self.fresh_level_param();
            let u = self.m.st().lv.succ(u);
            return Ok(self.m.st().sort(u));
        }
        if k == kk.sort_star {
            let u = self.fresh_level_param();
            return Ok(self.m.st().sort(u));
        }
        // `expandParen`, `expandTuple` and `expandTypeAscription`: `·` functions (`expandCDot?`) and pairs.
        if k == kk.tuple {
            return self.elab_tuple(stx, expected);
        }
        if k == kk.paren || k == kk.type_ascription {
            return self.elab_paren_or_ascription(stx, expected);
        }
        if k == kk.quoted_name {
            let lit = stx.arg(0).arg(0).atom_val().unwrap_or("`").to_string();
            let mut n = Name::ANON;
            for part in decode_name_lit(&lit) {
                n = self.m.st().names.str(n, &part);
            }
            return Ok(self.name_to_expr(n));
        }
        if k == kk.double_quoted_name {
            // `realizeGlobalConstNoOverload`.
            let id = stx.arg(2);
            let n = id.ident_name().unwrap_or(Name::ANON);
            let pres: Vec<Name> = id.pre().iter().filter_map(|p| match p {
                crate::syntax::Pre::Decl(d, fs) if fs.is_empty() => Some(*d),
                _ => None,
            }).collect();
            let mut cs: Vec<Name> = if pres.is_empty() {
                self.resolve_global(n).into_iter().filter(|(_, fs)| fs.is_empty()).map(|(c, _)| c).collect()
            } else {
                pres
            };
            cs.retain(|&c| self.exists(c));
            return match cs[..] {
                [c] => Ok(self.name_to_expr(c)),
                [] => err(format!("unknown constant {}", self.m.st().names.display(n))),
                _ => err(format!("ambiguous identifier {}", self.m.st().names.display(n))),
            };
        }
        if k == kk.borrowed {
            let e = self.elab_term(&stx.arg(1), expected, true, true)?;
            return Ok(self.m.st().mark_borrowed(e));
        }
        if k == kk.term_open {
            let saved = self.scope.clone();
            let r = (|| {
                self.process_open(&stx.arg(1))?;
                self.m.set_scope(&self.scope.active.clone(), &self.scope.local_instances.clone(), &self.scope.erased_instances.clone());
                self.elab_term(&stx.arg(3), expected, true, true)
            })();
            self.scope = saved;
            self.m.set_scope(&self.scope.active.clone(), &self.scope.local_instances.clone(), &self.scope.erased_instances.clone());
            return r;
        }
        if k == kk.term_clear {
            return self.elab_clear(stx, expected);
        }
        if k == kk.anonymous_ctor {
            return self.elab_anonymous_ctor(stx, expected);
        }
        if k == kk.fun_ {
            return self.elab_fun(stx, expected);
        }
        if k == kk.forall {
            return self.elab_forall(stx);
        }
        if k == kk.arrow {
            return self.elab_arrow(stx);
        }
        if k == kk.dep_arrow {
            return self.elab_dep_arrow(stx);
        }
        if k == kk.let_ {
            return self.elab_let(stx, expected, false, false);
        }
        if k == kk.let_delayed {
            return self.elab_let(stx, expected, false, true);
        }
        if k == kk.have_ {
            return self.elab_let(stx, expected, true, false);
        }
        if k == kk.let_i || k == kk.have_i {
            let e = self.elab_let(stx, expected, k == self.k.have_i, false)?;
            // `letI`/`haveI` inline their value.
            if let E::Let(_, _, v, b, _) = self.m.st().get(e) {
                return Ok(self.m.st().instantiate1(b, v));
            }
            return Ok(e);
        }
        if k == kk.show {
            return self.elab_show(stx, expected);
        }
        if k == kk.binop || k == kk.binop_lazy || k == kk.leftact || k == kk.rightact || k == kk.unop {
            let t = self.to_tree(stx)?;
            return self.op_to_expr(t, expected);
        }
        if k == kk.binrel || k == kk.binrel_no_prop {
            return self.elab_binrel(stx, expected, k == self.k.binrel_no_prop);
        }
        if k == kk.expr_stx {
            let i: usize = stx.arg(0).atom_val().unwrap().parse().unwrap();
            return Ok(self.expr_stx[i]);
        }
        if k == kk.elab_to_syntax {
            return self.elab_fixed(stx, expected);
        }
        if k == kk.term_do {
            return self.elab_do(stx, expected);
        }
        if k == kk.nested_action {
            return err("Nested action must be nested inside a `do` expression.");
        }
        if k == kk.bundle_of {
            return self.elab_bundle_of(stx, expected);
        }
        if k == kk.calc {
            return self.elab_calc(stx, expected);
        }
        if k == kk.subst {
            return self.elab_subst(stx, expected);
        }
        if k == kk.struct_inst {
            return self.elab_struct_inst(stx, expected);
        }
        if k == kk.coe_impl {
            return self.elab_coe_fun_hole(expected);
        }
        if k == kk.subset_stx || k == kk.ssubset_stx || k == kk.supset_stx || k == kk.ssupset_stx {
            let (le, le_cls, sub, sub_cls) = if k == kk.subset_stx {
                ("LE.le", "LE", "HasSubset.Subset", "HasSubset")
            } else if k == kk.ssubset_stx {
                ("LT.lt", "LT", "HasSSubset.SSubset", "HasSSubset")
            } else if k == kk.supset_stx {
                ("GE.ge", "LE", "Superset", "HasSubset")
            } else {
                ("GT.gt", "LT", "SSuperset", "HasSSubset")
            };
            return self.elab_subset_like(&stx.arg(0), &stx.arg(2), [le, le_cls, sub, sub_cls], expected);
        }
        if k == kk.set_builder {
            return self.elab_set_builder(stx, expected);
        }
        if k == kk.finset_stx {
            return self.elab_finset(stx, expected);
        }
        if k == kk.category_star {
            // `Category.{v} C` with a fresh `v_i` placed just before the
            // universes of `C` and its type.
            let u = self.m.new_lmvar();
            let su = self.m.st().lv.succ(u);
            let sort = self.m.st().sort(su);
            let x = self.elab_ensuring(&stx.arg(2), Some(sort))?;
            let x = self.m.instantiate_mvars(x);
            let xt = self.m.infer(x)?;
            let xt = self.m.instantiate_mvars(xt);
            let mut us = Vec::new();
            self.collect_lparams_pub(x, &mut us);
            self.collect_lparams_pub(xt, &mut us);
            let at = us.iter().filter_map(|n| self.level_names.iter().position(|m| m == n)).min();
            let v = self.fresh_level_param_named("v", Some(at.unwrap_or(self.level_names.len())));
            let c = self.n("CategoryTheory.Category");
            let cat = self.m.st().cnst(c, &[v, u]);
            let _ = expected;
            return Ok(self.m.st().app(cat, x));
        }
        if k == kk.eventually_eq || k == kk.eventually_le {
            let f = self.n(if k == kk.eventually_eq { "Filter.EventuallyEq" } else { "Filter.EventuallyLE" });
            let f = self.mk_const(f, &[])?;
            let args = vec![Arg::Stx(stx.arg(2)), Arg::Stx(stx.arg(0)), Arg::Stx(stx.arg(4))];
            return self.elab_app_args(f, Vec::new(), args, expected, false, false, true);
        }
        if k == kk.let_mvar {
            let id = stx.arg(2).ident_name().unwrap_or(Name::ANON);
            let v = self.elab(&stx.arg(4), None)?;
            let t = self.m.infer(v)?;
            let mv = self.m.new_mvar(t, MKind::Natural);
            let mid = self.mvar_id(mv);
            self.m.assign(mid, v);
            self.named_mvars.push((id, mv));
            return self.elab_term(&stx.arg(6), expected, true, true);
        }
        if k == kk.wait_if_type_mvar {
            let id = stx.arg(2).ident_name().unwrap_or(Name::ANON);
            if let Some(&(_, mv)) = self.named_mvars.iter().rev().find(|(n, _)| *n == id) {
                let t = self.m.infer(mv)?;
                self.try_postpone_if_mvar(t)?;
            }
            return self.elab_term(&stx.arg(4), expected, true, true);
        }
        if k == kk.coe_notation {
            self.try_postpone_if_none_or_mvar(expected)?;
            let e = self.elab(&stx.arg(1), None)?;
            if expected.is_none() {
                return err("invalid coercion notation, expected type is not known");
            }
            return self.ensure_has_type(expected, e);
        }
        if k == kk.coe_fun_notation {
            let e = self.elab(&stx.arg(1), None)?;
            let e = self.m.instantiate_mvars(e);
            let t = self.m.infer(e)?;
            let t = self.m.whnf(t);
            if matches!(self.m.st().get(t), E::Pi(..)) {
                return Ok(e);
            }
            return match self.coerce_to_function(e)? {
                Some(f) => Ok(f),
                None => err("cannot coerce to function"),
            };
        }
        if k == kk.coe_sort_notation {
            let e = self.elab(&stx.arg(1), None)?;
            return match self.coerce_to_sort(e)? {
                Some(f) => Ok(f),
                None => err("cannot coerce to sort"),
            };
        }
        if k == kk.infer_instance_as {
            return self.elab_infer_instance_as(&stx.arg(stx.nargs() - 1), expected);
        }
        if k == kk.no_implicit_lambda {
            // `mkNoImplicitLambdaAnnotation`.
            let nil = self.m.k().no_implicit_lambda;
            let expected = expected.map(|t| if self.annotation(nil, t).is_some() { t } else { self.mk_annotation(nil, t) });
            return self.elab_term(&stx.arg(1), expected, true, false);
        }
        if k == kk.by_tactic || k == kk.by_tactic_ {
            return self.elab_by(stx, expected);
        }
        if k == kk.letrec {
            return self.elab_letrec(stx, expected);
        }
        if k == kk.match_ {
            return self.elab_match(stx, expected);
        }
        if k == kk.nomatch {
            return self.elab_no_match(stx, expected);
        }
        if k == kk.nofun {
            return self.elab_no_fun(stx, expected);
        }
        if k == kk.fbinop {
            return self.elab_fbinop(stx, expected);
        }
        if k == kk.delta_stx {
            return self.elab_delta(stx, expected);
        }
        if k == kk.with_decl_name {
            return self.elab_with_decl_name(stx, expected);
        }
        if k == kk.decl_name_stx {
            return self.elab_decl_name();
        }
        if k == kk.default_or_of_nonempty {
            return self.elab_default_or_of_nonempty(expected);
        }
        // `elabTermAux`'s `expandMacroImpl?`: a macro the command's expansion did not reach (syntax Lean code
        // elaborates), expanded with the fresh scope its try takes and its expansion elaborated.
        match self.lean_meta_expand_macro(stx) {
            Some(Ok(x)) => return self.elab_term(&x, expected, true, true),
            Some(Err(m)) => return err(m),
            None => {}
        }
        if let Some(r) = self.lean_meta_term(stx, expected) {
            return r;
        }
        err(format!("unsupported syntax {}", self.m.st().names.display(k)))
    }

    /// Lean's `elabDefaultOrNonempty`: `default` of the expected type (`Inhabited`), else `Classical.ofNonempty`
    /// (`Nonempty`).
    fn elab_default_or_of_nonempty(&mut self, expected: Option<Expr>) -> R<Expr> {
        let Some(t) = expected else { return err("invalid 'default_or_ofNonempty%', expected type is not known") };
        let t = self.m.instantiate_mvars(t);
        if matches!(self.m.st_ref().get(t), E::MVar(_)) {
            return Err(Ex::Postpone);
        }
        let u = self.m.get_level(t)?;
        for (class, f) in [("Inhabited", "Inhabited.default"), ("Nonempty", "Classical.ofNonempty")] {
            let c = self.m.n(class);
            let c = self.m.st().cnst(c, &[u]);
            let goal = self.m.st().app(c, t);
            if let Some(inst) = self.m.synth_instance(goal)? {
                let f = self.m.n(f);
                let f = self.m.st().cnst(f, &[u]);
                return Ok(self.m.st().apps(f, &[t, inst]));
            }
        }
        err(format!("failed to synthesize Inhabited {}", self.show(t)))
    }

    /// `(e)` and `(e : T)`, a `·` function of `e` when it has `·`s for the parenthesis' hygiene info.
    fn elab_paren_or_ascription(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let info = self.hygiene_info_of(&stx.arg(0));
        let e = self.expand_cdot(&stx.arg(1), info)?.unwrap_or_else(|| stx.arg(1));
        if stx.kind() == self.k.paren {
            return self.elab_term(&e, expected, true, true);
        }
        let mut args = stx.args().to_vec();
        args[1] = e;
        self.elab_type_ascription(&Syntax::node(stx.kind(), args), expected)
    }

    /// The name of the `hygieneInfo` in `stx` (`hygienicLParen`'s or a `·`'s second argument).
    pub(super) fn hygiene_info_of(&self, stx: &Syntax) -> Option<Name> {
        let h = stx.arg(1);
        (h.kind() == self.k.hygiene_info).then(|| h.arg(0).ident_name()).flatten()
    }

    /// Lean's `isCDotBinderKind`.
    fn is_cdot_binder_kind(&self, k: Name) -> bool {
        k == self.k.paren || k == self.k.type_ascription || k == self.k.tuple
    }

    /// Lean's `isCDotForInfo`: a `·` of the hygiene info `info` (of any, without one).
    fn is_cdot_for_info(&self, s: &Syntax, info: Option<Name>) -> bool {
        s.kind() == self.k.cdot && info.is_none_or(|i| self.hygiene_info_of(s) == Some(i))
    }

    /// Lean's `hasCDot`: a `·` for `info`, the search delimited by `·` binders.
    fn has_cdot(&self, s: &Syntax, info: Option<Name>) -> bool {
        if s.nargs() == 0 && s.atom_val().is_some() || s.ident_name().is_some() {
            return false;
        }
        if self.is_cdot_binder_kind(s.kind()) {
            return false;
        }
        if self.is_cdot_for_info(s, info) {
            return true;
        }
        s.args().iter().any(|a| self.has_cdot(a, info))
    }

    /// Lean's `expandCDot?`: `fun x₁ … xₙ => e'` for the `·`s of `e` that are `info`'s, each a fresh variable under one
    /// fresh macro scope (`x` when there is one).
    pub(super) fn expand_cdot(&mut self, e: &Syntax, info: Option<Name>) -> R<Option<Syntax>> {
        if !self.has_cdot(e, info) {
            return Ok(None);
        }
        let scope = self.fresh_macro_scope();
        let mut binders: Vec<Syntax> = Vec::new();
        let mut body = self.cdot_go(e, info, scope, &mut binders)?;
        if binders.len() == 1 {
            let x1 = binders[0].ident_name();
            let x = Syntax::ident(self.cdot_var("x", scope));
            body = replace_ident(&body, x1, &x);
            binders[0] = x;
        }
        let null = self.k.null;
        let bf = Syntax::node(self.k.basic_fun, vec![Syntax::node(null, binders), Syntax::node(null, vec![]), Syntax::atom("=>"), body]);
        Ok(Some(Syntax::node(self.k.fun_, vec![Syntax::atom("fun"), bf])))
    }

    fn cdot_var(&mut self, s: &str, scope: u64) -> Name {
        let n = self.m.st().names.of(s);
        self.add_scope(n, scope)
    }

    /// `expandCDot?.go`: the `·`s replaced by fresh variables, collected in `binders`.
    fn cdot_go(&mut self, stx: &Syntax, info: Option<Name>, scope: u64, binders: &mut Vec<Syntax>) -> R<Syntax> {
        if stx.ident_name().is_some() || stx.atom_val().is_some() || stx.args().is_empty() && !self.is_cdot_for_info(stx, info) {
            return Ok(stx.clone());
        }
        if self.is_cdot_for_info(stx, info) {
            let id = Syntax::ident(self.cdot_var(&format!("x{}", binders.len() + 1), scope));
            binders.push(id.clone());
            return Ok(id);
        }
        let k = stx.kind();
        if self.is_cdot_binder_kind(k) {
            return Ok(stx.clone());
        }
        let args = if k == self.k.choice {
            let mut alts = Vec::new();
            let mut after: Option<Vec<Syntax>> = None;
            for a in stx.args() {
                let mut bs = binders.clone();
                alts.push(self.cdot_go(a, info, scope, &mut bs)?);
                match &after {
                    Some(prev) if prev.len() != bs.len() => {
                        return err("Ambiguous notation in cdot function has different numbers of '·' arguments in each alternative.");
                    }
                    Some(_) => {}
                    None => after = Some(bs),
                }
            }
            if let Some(bs) = after {
                *binders = bs;
            }
            alts
        } else {
            stx.args().iter().map(|a| self.cdot_go(a, info, scope, binders)).collect::<R<Vec<_>>>()?
        };
        Ok(Syntax::node(k, args))
    }

    /// Lean's `expandTuple`: `()` is `Unit.unit`, `(a, b, c)` is `Prod.mk a (Prod.mk b c)` (`mkPairs`), a `·` function
    /// of it when it has `·`s for its hygiene info.
    fn elab_tuple(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let t = self.expand_tuple(stx)?;
        self.elab_term(&t, expected, true, true)
    }

    /// Lean's `expandTuple` as syntax: `Unit.unit`, or the pairs (`mkPairs`), a `·` function of them when they have
    /// `·`s for the tuple's hygiene info.
    pub(super) fn expand_tuple(&mut self, stx: &Syntax) -> R<Syntax> {
        let opt = stx.arg(1);
        if opt.nargs() == 0 {
            return Ok(self.quoted_global("Unit.unit"));
        }
        let mut elems = vec![opt.arg(0)];
        elems.extend(opt.arg(2).args().iter().filter(|a| a.atom_val().is_none()).cloned());
        let mk = self.quoted_global("Prod.mk");
        let mut acc = elems.pop().expect("a tuple element");
        while let Some(e) = elems.pop() {
            acc = Syntax::node(self.k.app, vec![mk.clone(), Syntax::node(self.k.null, vec![e, acc])]);
        }
        let info = self.hygiene_info_of(&stx.arg(0));
        Ok(self.expand_cdot(&acc, info)?.unwrap_or(acc))
    }

    /// The identifier a quotation makes for the global constant `n`: resolved to it whatever is in scope.
    fn quoted_global(&mut self, n: &str) -> Syntax {
        let n = self.m.n(n);
        Syntax(std::rc::Rc::new(crate::syntax::Node::Ident(n, vec![crate::syntax::Pre::Decl(n, Vec::new())])))
    }

    /// Mathlib's `fbinop% f x y` (`FBinopElab`), for operands whose types share one "functor" `S _`; coercions
    /// between different functors are not supported.
    fn elab_fbinop(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let t = self.fbinop_tree(stx)?;
        self.synthesize(Postpone::Yes)?;
        let mut max = match expected {
            Some(et) => {
                let et = self.m.instantiate_mvars(et);
                self.extract_s(et).map(|(s, _)| s)
            }
            None => None,
        };
        let mut leaves = Vec::new();
        fn collect(t: &Tree, out: &mut Vec<Expr>) {
            match t {
                Tree::Term(e) => out.push(*e),
                Tree::BinOp(_, _, l, r) => {
                    collect(l, out);
                    collect(r, out);
                }
                Tree::UnOp(_, a) => collect(a, out),
            }
        }
        collect(&t, &mut leaves);
        for e in leaves {
            let ty = self.m.infer(e)?;
            let ty = self.m.instantiate_mvars(ty);
            match (self.extract_s(ty), &max) {
                (None, _) => {}
                (Some((s, _)), None) => max = Some(s),
                (Some((s, _)), Some(m)) if s == *m => {}
                _ => return err("fbinop%: coercions between functors are not supported"),
            }
        }
        let r = self.to_expr_core(t)?;
        self.ensure_has_type(expected, r)
    }
    fn fbinop_tree(&mut self, s: &Syntax) -> R<Tree> {
        let k = s.kind();
        if k == self.k.fbinop {
            let f = self.resolve_op(&s.arg(1))?;
            let lhs = self.fbinop_tree(&s.arg(2))?;
            let rhs = self.fbinop_tree(&s.arg(3))?;
            return Ok(Tree::BinOp(OpKind::Regular, f, Box::new(lhs), Box::new(rhs)));
        }
        if k == self.k.paren {
            return self.fbinop_tree(&s.arg(1));
        }
        self.leaf(s)
    }
    /// `FBinopElab.extractS`: `c a₁ … aₙ x` (trailing instance arguments dropped) as the functor `c a₁ … aₙ` and `x`.
    fn extract_s(&mut self, e: Expr) -> Option<((Name, Vec<Expr>), Expr)> {
        let (f, mut args) = self.m.st().app_args(e);
        let c = self.m.st().const_name(f)?;
        if args.is_empty() {
            return None;
        }
        let info = self.m.fun_info(f, args.len());
        while args.len() > 1 && info.get(args.len() - 1).is_some_and(|p| p.is_inst) {
            args.pop();
        }
        let x = args.pop()?;
        if !self.m.is_type(x) {
            return None;
        }
        Some(((c, args.to_vec()), x))
    }

    /// Mathlib's `delta% t`: `t` with its head constant unfolded once (`Meta.delta?`).
    fn elab_delta(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let t = self.elab_term(&stx.arg(1), expected, true, true)?;
        self.synthesize(Postpone::Partial)?;
        self.synthesize(Postpone::Yes)?;
        let t = self.m.instantiate_mvars(t);
        let (f, args) = self.m.st().app_args(t);
        let E::Const(c, us) = self.m.st().get(f) else { return err("cannot delta reduce") };
        let Some(v) = self.m.instantiate_value(c, us) else { return err("cannot delta reduce") };
        Ok(self.m.st().beta(v, &args))
    }

    /// Mathlib's `↧X`: `FooCat.of _ … X` for the expected type `FooCat …`.
    fn elab_bundle_of(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(et) = expected else { return err("`↧`: the expected type must be known") };
        let mut t = self.m.instantiate_mvars(et);
        let mut found = None;
        for _ in 0..32 {
            t = self.m.whnf_core(t);
            if let Some(c) = self.m.st().head_const(t) {
                let of = self.m.st().names.str(c, "of");
                if let Some(ci) = self.m.find(of) {
                    let mut ty = ci.ty;
                    let mut num = 0;
                    while let E::Pi(_, bi, _, b) = self.m.st().get(ty) {
                        if bi.is_explicit() {
                            num += 1;
                        }
                        ty = b;
                    }
                    if num > 0 {
                        found = Some((of, num));
                        break;
                    }
                }
            }
            match self.m.unfold_definition(t) {
                Some(u) => t = u,
                None => break,
            }
        }
        let Some((of, num)) = found else { return err("`↧`: no bundling map found for the expected type") };
        let f = self.mk_const(of, &[])?;
        let mut args: Vec<Arg> = (0..num - 1).map(|_| Arg::Stx(Syntax::node(self.k.hole, vec![Syntax::atom("_")]))).collect();
        args.push(Arg::Stx(stx.arg(1)));
        self.elab_app_args(f, Vec::new(), args, expected, false, false, true)
    }

    /// `calc` chains (Lean's `Elab/Calc.lean`).
    fn elab_calc(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let steps = stx.arg(1);
        let first = steps.arg(0);
        let mut views: Vec<(Syntax, Syntax)> = Vec::new();
        if first.arg(1).nargs() > 0 {
            views.push((first.arg(0), first.arg(1).arg(1)));
        } else {
            let eq = self.n("Eq");
            let t = Syntax::node(self.k.binrel, vec![Syntax::atom("binrel%"), Syntax::ident(eq), first.arg(0), Syntax::node(self.k.hole, vec![Syntax::atom("_")])]);
            let rfl = self.n("rfl");
            views.push((t, Syntax::ident(rfl)));
        }
        for st in steps.arg(1).args() {
            views.push((st.arg(0), st.arg(2)));
        }
        let mut result: Option<(Expr, Expr)> = None;
        let mut prev_rhs: Option<Expr> = None;
        for (term, proof) in views {
            let term = match prev_rhs {
                Some(r) => {
                    let rt = self.m.infer(r)?;
                    let mut done = false;
                    self.annotate_first_hole(&term, rt, &mut done)
                }
                None => term,
            };
            let ty = self.elab_type(&term)?;
            let ty = self.m.instantiate_mvars(ty);
            let (_, targs) = self.m.st().app_args(ty);
            if targs.len() < 2 {
                return err("invalid 'calc' step, relation expected");
            }
            let (lhs, rhs) = (targs[targs.len() - 2], targs[targs.len() - 1]);
            if let Some(p) = prev_rhs
                && !self.m.is_def_eq(lhs, p)?
            {
                return err("invalid 'calc' step, left-hand side is not the previous right-hand side");
            }
            let pr = self.elab_ensuring(&proof, Some(ty))?;
            result = Some(match result {
                None => (pr, ty),
                Some((r, rt)) => {
                    self.synthesize_with_defaults()?;
                    self.mk_calc_trans(r, rt, pr, ty)?
                }
            });
            prev_rhs = Some(rhs);
        }
        self.synthesize_with_defaults()?;
        let (r, _) = result.unwrap();
        self.ensure_has_type(expected, r)
    }

    fn annotate_first_hole(&mut self, t: &Syntax, ty: Expr, done: &mut bool) -> Syntax {
        if *done {
            return t.clone();
        }
        if t.kind() == self.k.hole {
            *done = true;
            let ts = self.expr_syntax(ty);
            return Syntax::node(
                self.k.type_ascription,
                vec![Syntax::atom("("), t.clone(), Syntax::atom(":"), Syntax::node(self.k.null, vec![ts]), Syntax::atom(")")],
            );
        }
        match &*t.0 {
            crate::syntax::Node::Node(k, args) => {
                let k = *k;
                let args: Vec<Syntax> = args.clone();
                let mut out = Vec::with_capacity(args.len());
                for a in &args {
                    out.push(self.annotate_first_hole(a, ty, done));
                }
                Syntax::node(k, out)
            }
            _ => {
                *done = true;
                t.clone()
            }
        }
    }

    fn rel_univ(&mut self, r: Expr) -> R<Level> {
        let rt = self.m.infer(r)?;
        let saved = self.m.lctx();
        let (_, s) = self.m.forall_telescope_reducing(rt);
        let s = self.m.whnf(s);
        self.m.set_lctx(saved);
        match self.m.st().get(s) {
            E::Sort(u) => Ok(u),
            _ => err("unexpected relation type"),
        }
    }

    fn mk_calc_trans(&mut self, result: Expr, rty: Expr, step: Expr, sty: Expr) -> R<(Expr, Expr)> {
        let (rf, rargs) = self.m.st().app_args(rty);
        let sty = self.m.instantiate_mvars(sty);
        let (sf, sargs) = self.m.st().app_args(sty);
        let n = rargs.len();
        let r = self.m.st().apps(rf, &rargs[..n - 2]);
        let (a, b) = (rargs[n - 2], rargs[n - 1]);
        let m = sargs.len();
        let s = self.m.st().apps(sf, &sargs[..m - 2]);
        let c = sargs[m - 1];
        let u = self.rel_univ(r)?;
        let v = self.rel_univ(s)?;
        let (al, be, ga) = (self.m.infer(a)?, self.m.infer(b)?, self.m.infer(c)?);
        let (u1, u2, u3) = (self.m.get_level(al)?, self.m.get_level(be)?, self.m.get_level(ga)?);
        let w = self.m.new_lmvar();
        let sw = self.m.st().sort(w);
        let g2 = self.m.st().pi(Name::ANON, crate::expr::BI::Default, ga, sw);
        let tt = self.m.st().pi(Name::ANON, crate::expr::BI::Default, al, g2);
        let t = self.m.new_mvar(tt, MKind::Natural);
        let tn = self.n("Trans");
        let tc = self.m.st().cnst(tn, &[u, v, w, u1, u2, u3]);
        let self_ty = self.m.st().apps(tc, &[al, be, ga, r, s, t]);
        let Some(inst) = self.m.synth_instance(self_ty).unwrap_or(None) else {
            return err("invalid 'calc' step, failed to synthesize `Trans` instance");
        };
        let trn = self.n("Trans.trans");
        let trc = self.m.st().cnst(trn, &[u, v, w, u1, u2, u3]);
        let res = self.m.st().apps(trc, &[al, be, ga, r, s, t, inst, a, b, c, result, step]);
        let rt = self.m.infer(res)?;
        let rt = self.m.instantiate_mvars(rt);
        let rt = self.m.st().head_beta(rt);
        Ok((res, rt))
    }

    /// `h ▸ e`: rewrite with the equation `h` (Lean's `elabSubst`).
    fn elab_subst(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let expected = match expected {
            Some(t) => {
                let t = self.m.instantiate_mvars(t);
                if self.m.st().ex.has_any_mvar(t) {
                    self.try_postpone()?;
                    if self.m.st().ex.has_any_mvar(t) { None } else { Some(t) }
                } else {
                    Some(t)
                }
            }
            None => None,
        };
        self.synthesize(Postpone::Yes)?;
        let mut heq = self.elab(&stx.arg(0), None)?;
        self.synthesize(Postpone::No)?;
        let ht = self.m.infer(heq)?;
        let ht = self.m.instantiate_mvars(ht);
        let ht = self.m.whnf_r(ht);
        let (f, args) = self.m.st().app_args(ht);
        if self.m.st().const_name(f) != Some(self.m.k().eq) || args.len() != 3 {
            return err("invalid `▸` notation, equality expected");
        }
        let (alpha, mut lhs, mut rhs) = (args[0], args[1], args[2]);
        match expected {
            Some(et) => {
                let mut abst = self.m.kabstract(et, rhs)?;
                if self.m.st().ex.lbr(abst) == 0 {
                    abst = self.m.kabstract(et, lhs)?;
                    if self.m.st().ex.lbr(abst) == 0 {
                        return err("invalid `▸` notation, the expected type does not mention either side of the equality");
                    }
                    heq = self.mk_eq_symm(heq)?;
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                let hexp = self.m.st().instantiate1(abst, lhs);
                let h = self.elab(&stx.arg(2), Some(hexp))?;
                let h = self.ensure_has_type(Some(hexp), h)?;
                let motive = self.mk_subst_motive(alpha, lhs, abst)?;
                if !self.m.is_type_correct(motive) {
                    return err("invalid `▸` notation, failed to compute motive for the substitution");
                }
                self.mk_eq_rec(motive, h, heq, alpha, lhs, rhs)
            }
            None => {
                let h = self.elab(&stx.arg(2), None)?;
                let hty = self.m.infer(h)?;
                let mut abst = self.m.kabstract(hty, lhs)?;
                if self.m.st().ex.lbr(abst) == 0 {
                    abst = self.m.kabstract(hty, rhs)?;
                    if self.m.st().ex.lbr(abst) == 0 {
                        return err("invalid `▸` notation, the equality is not mentioned in the type");
                    }
                    heq = self.mk_eq_symm(heq)?;
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                let motive = self.mk_subst_motive(alpha, lhs, abst)?;
                if !self.m.is_type_correct(motive) {
                    return err("invalid `▸` notation, failed to compute motive for the substitution");
                }
                self.mk_eq_rec(motive, h, heq, alpha, lhs, rhs)
            }
        }
    }

    pub(super) fn mk_eq_symm(&mut self, h: Expr) -> R<Expr> {
        let t = self.m.infer(h)?;
        let t = self.m.whnf_r(t);
        let (_, args) = self.m.st().app_args(t);
        let u = self.m.get_level(args[0])?;
        let c = self.n("Eq.symm");
        let c = self.m.st().cnst(c, &[u]);
        Ok(self.m.st().apps(c, &[args[0], args[1], args[2], h]))
    }

    /// `fun (x : α) (h : lhs = x) => t[x]` for `t` with a loose bound variable.
    fn mk_subst_motive(&mut self, alpha: Expr, lhs: Expr, t: Expr) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let xn = self.macro_scoped("x");
            let x = self.m.push_local(xn, alpha, None, crate::expr::BI::Default, false);
            let u = self.m.get_level(alpha)?;
            let eq = self.m.k().eq;
            let eq = self.m.st().cnst(eq, &[u]);
            let eqt = self.m.st().apps(eq, &[alpha, lhs, x]);
            let hn = self.macro_scoped("h");
            let h = self.m.push_local(hn, eqt, None, crate::expr::BI::Default, false);
            let body = self.m.st().instantiate1(t, x);
            self.m.mk_lambda(&[x, h], body)
        })();
        self.m.set_lctx(saved);
        r
    }

    fn mk_eq_rec(&mut self, motive: Expr, h: Expr, heq: Expr, alpha: Expr, lhs: Expr, rhs: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let u = self.m.get_level(ht)?;
        let v = self.m.get_level(alpha)?;
        let c = self.n("Eq.rec");
        let c = self.m.st().cnst(c, &[u, v]);
        Ok(self.m.st().apps(c, &[alpha, lhs, motive, h, rhs, heq]))
    }

    /// Mathlib's `⊆`-like notations: the order relation when the type uses set
    /// notation for its order, the subset relation otherwise.
    fn elab_subset_like(&mut self, x: &Syntax, y: &Syntax, rels: [&str; 4], expected: Option<Expr>) -> R<Expr> {
        let aux = self.n("Mathlib.Meta.SetNotationForOrder.SubsetElabAux");
        let f = self.mk_const(aux, &[])?;
        let e = self.elab_app_args(f, Vec::new(), vec![Arg::Stx(x.clone()), Arg::Stx(y.clone())], expected, false, false, true)?;
        let e = self.m.instantiate_mvars(e);
        let (h, args) = self.m.st().app_args(e);
        let E::Const(_, us) = self.m.st().get(h) else { return err("unexpected result of ⊆") };
        if args.len() != 3 {
            return err("unexpected result of ⊆");
        }
        let alpha = args[0];
        let is_mvar = |me: &mut Self| {
            let a = me.m.instantiate_mvars(alpha);
            matches!(me.m.st_ref().get(me.m.st_ref().app_fn(a)), E::MVar(_))
        };
        if is_mvar(self) {
            self.try_postpone()?;
            self.synthesize_with_defaults()?;
        }
        let uses = self.n("UsesSetNotationForOrder");
        let uses_c = self.mk_const(uses, &[])?;
        let uses_ty = self.m.st().app(uses_c, alpha);
        let set_notation = matches!(self.m.synth_instance(uses_ty), Ok(Some(_)));
        let (rel, cls) = if set_notation { (rels[0], rels[1]) } else { (rels[2], rels[3]) };
        let (rel, cls) = (self.n(rel), self.n(cls));
        let cls_c = self.m.st().cnst_l(cls, us);
        let ity = self.m.st().app(cls_c, alpha);
        let inst = self.mk_inst_mvar(ity)?;
        let rel_c = self.m.st().cnst_l(rel, us);
        Ok(self.m.st().apps(rel_c, &[alpha, inst, args[1], args[2]]))
    }

    /// `(↑)`: `fun x => ↑x` at the expected function type.
    /// `inferInstanceAs T`: `T` unified with the (metavariable-free) expected type, its
    /// instance-implicit arguments synthesized afresh, and the instance of the result adjusted to the expected type
    /// (`wrapInstance`).
    fn elab_infer_instance_as(&mut self, type_stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(et) = expected else { return err("`inferInstanceAs` failed, expected type is not known") };
        let et = self.m.instantiate_mvars(et);
        if self.m.st().has_mvar(et) {
            self.try_postpone()?;
            return err("`inferInstanceAs` failed, expected type contains metavariables");
        }
        let ty = self.with_synthesize(|el| {
            let ty = el.elab_type(type_stx)?;
            el.m.is_def_eq(ty, et)?;
            Ok(ty)
        })?;
        let ty = self.m.instantiate_mvars(ty);
        // `resynthInstImplicitArgs`.
        let ty = self.with_synthesize(|el| {
            let (f, args) = el.m.st().app_args(ty);
            let mut cur = el.m.infer(f)?;
            let mut vals = Vec::with_capacity(args.len());
            for &a in &args {
                let E::Pi(_, bi, d, b) = el.m.st().get(cur) else { break };
                let v = if bi == crate::expr::BI::Inst { el.mk_inst_mvar(d)? } else { a };
                vals.push(v);
                cur = el.m.st().instantiate1(b, v);
            }
            vals.extend_from_slice(&args[vals.len()..]);
            Ok(el.m.st().apps(f, &vals))
        })?;
        let ty = self.m.instantiate_mvars(ty);
        let inst = match self.m.synth_instance(ty) {
            Ok(Some(i)) => i,
            Ok(None) | Err(Ex::Stuck) => return err(format!("failed to synthesize {}", self.show(ty))),
            Err(e) => return Err(e),
        };
        // `exposedDefEq`: whether the source and target types agree, which Lean decides in the exporting view
        // (`withExporting`); Meta has no such view, so unfolding is not restricted to exposed bodies here.
        let saved = self.m.save();
        let exposed = self.m.is_def_eq(ty, et).unwrap_or(false);
        self.m.restore(saved);
        let inst = self.wrap_instance(inst, et, exposed)?;
        self.ensure_has_type(Some(et), inst)
    }

    /// Mathlib's `(↑)`: `fun x => ↑x` at the expected function type, postponed while the domain or
    /// codomain has metavariables, then eta-reduced.
    fn elab_coe_fun_hole(&mut self, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(et) = expected else { return err("(↑): expected type is not known") };
        let et = self.m.instantiate_mvars(et);
        let E::Pi(x, _, a, b) = self.m.st().get(et) else {
            self.try_postpone()?;
            return err("(↑) must have a function type");
        };
        if self.m.st().ex.lbr(b) > 0 {
            self.try_postpone()?;
            return err("(↑) must have a non-dependent function type");
        }
        if self.m.st().has_mvar(a) {
            self.try_postpone()?;
        }
        let saved = self.m.lctx();
        let r = (|| {
            let h = self.m.push_local(x, a, None, crate::expr::BI::Default, false);
            if self.m.st().has_mvar(b) {
                self.try_postpone()?;
            }
            let c = match self.coerce(h, b) {
                Ok(Some(c)) => c,
                Ok(None) | Err(Ex::Stuck) => return err("(↑): cannot coerce"),
                Err(e) => return Err(e),
            };
            self.m.mk_lambda(&[h], c)
        })();
        self.m.set_lctx(saved);
        let f = r?;
        // `etaExpanded?`: `fun x => g x` with `x` not in `g` is `g`.
        if let E::Lam(_, _, _, body) = self.m.st().get(f)
            && let E::App(g, a) = self.m.st().get(body)
            && self.m.st().get(a) == E::BVar(0)
            && self.m.st().ex.lbr(g) == 0
        {
            return Ok(g);
        }
        Ok(f)
    }

    /// Mathlib's `KnownToBeFinsetNotSet`: `Some(true)` for `Finset _`, `None`
    /// (give up) for `Set _`, `Some(false)` otherwise.
    fn known_finset(&mut self, expected: Option<Expr>) -> Option<bool> {
        let Some(et) = expected else { return Some(false) };
        let et = self.m.instantiate_mvars(et);
        let h = self.m.st().head_const(et);
        let nargs = self.m.st().app_nargs(et);
        let (fs, set) = (self.n("Finset"), self.n("Set"));
        if h == Some(fs) && nargs == 1 {
            Some(true)
        } else if h == Some(set) && nargs == 1 {
            None
        } else {
            Some(false)
        }
    }

    fn mk_fun_syntax(&mut self, id: Syntax, ty: Option<Syntax>, body: Syntax) -> Syntax {
        let binder = match ty {
            Some(t) => Syntax::node(
                self.k.explicit_binder,
                vec![
                    Syntax::atom("("),
                    Syntax::node(self.k.null, vec![id]),
                    Syntax::node(self.k.null, vec![Syntax::atom(":"), t]),
                    Syntax::node(self.k.null, vec![]),
                    Syntax::atom(")"),
                ],
            ),
            None => id,
        };
        Syntax::node(
            self.k.fun_,
            vec![
                Syntax::atom("fun"),
                Syntax::node(self.k.basic_fun, vec![Syntax::node(self.k.null, vec![binder]), Syntax::node(self.k.null, vec![]), Syntax::atom("=>"), body]),
            ],
        )
    }
    fn app_syntax(&mut self, f: &str, args: Vec<Syntax>) -> Syntax {
        let f = self.n(f);
        Syntax::node(self.k.app, vec![Syntax::ident(f), Syntax::node(self.k.null, args)])
    }

    /// Set-builder notation, by Mathlib's elaborators for it in their order:
    /// `Finset` filters when the expected type (or the bounding set) is a
    /// `Finset`, otherwise `Set.ofPred`.
    fn elab_set_builder(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let b = stx.arg(1);
        if b.kind() != self.k.ext_binder {
            return err("unsupported set-builder binder");
        }
        let id = b.arg(0).arg(0);
        let rest = b.arg(1);
        let p = stx.arg(3);
        let mut ty: Option<Syntax> = None;
        let mut mem: Option<Syntax> = None;
        if rest.nargs() > 0 {
            let r = rest.arg(0);
            if r.kind() == self.k.group && r.arg(0).atom_val() == Some(":") {
                ty = Some(r.arg(1));
            } else if r.kind() == self.k.binder_pred_mem {
                mem = Some(r.arg(1));
            } else {
                return err("unsupported set-builder binder");
            }
        }
        let known = self.known_finset(expected);
        // `{x ∈ s | p}` as a `Finset` filter.
        if let Some(s) = &mem {
            let finset = match known {
                Some(true) => true,
                None => false,
                Some(false) => {
                    // Mathlib's elaborator gives up (restoring the state) unless `s` elaborates
                    // to a `Finset`.
                    let saved = self.save_elab();
                    let fs = self.n("Finset");
                    let r = self.elab(s, None).and_then(|sv| {
                        let st = self.m.infer(sv)?;
                        let st = self.m.instantiate_mvars(st);
                        let st = self.m.whnf_r(st);
                        Ok(self.m.st().is_app_of(st, fs, 1))
                    });
                    if r.as_ref().is_ok_and(|&b| b) {
                        true
                    } else {
                        self.restore_elab(&saved);
                        false
                    }
                }
            };
            if finset {
                let f = self.mk_fun_syntax(id.clone(), None, p.clone());
                let e = self.app_syntax("Finset.filter", vec![f, s.clone()]);
                return self.elab_term(&e, expected, true, true);
            }
        }
        // `{x | p}` and `{x : α | p}` as `Finset.univ` filters.
        if mem.is_none() && known == Some(true) {
            let f = self.mk_fun_syntax(id.clone(), ty.clone(), p.clone());
            let univ = self.n("Finset.univ");
            let e = self.app_syntax("Finset.filter", vec![f, Syntax::ident(univ)]);
            return self.elab_term(&e, expected, true, true);
        }
        let body = match &mem {
            Some(s) => {
                // `x ∈ s` is notation for `Membership.mem s x`.
                let lhs = self.app_syntax("Membership.mem", vec![s.clone(), id.clone()]);
                self.app_syntax("And", vec![lhs, p.clone()])
            }
            None => p.clone(),
        };
        let fun = self.mk_fun_syntax(id, ty, body);
        let e = self.app_syntax("Set.ofPred", vec![fun]);
        self.elab_term(&e, expected, true, true)
    }

    /// `finset% s`: `s` as a `Finset`, converting a `Set` with `Set.toFinset`.
    fn elab_finset(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let u = self.m.new_lmvar();
        let su = self.m.st().lv.succ(u);
        let s = self.m.st().sort(su);
        let ty = self.m.new_mvar(s, MKind::Natural);
        let fs = self.n("Finset");
        let fs = self.m.st().cnst(fs, &[u]);
        let fty = self.m.st().app(fs, ty);
        let x = self.elab(&stx.arg(1), Some(fty))?;
        let xt = self.m.infer(x)?;
        let xt = self.m.instantiate_mvars(xt);
        let xt = self.m.whnf_r(xt);
        let set = self.n("Set");
        if self.m.st().is_app_of(xt, set, 1) {
            let tf = self.n("Set.toFinset");
            let f = self.mk_const(tf, &[])?;
            return self.elab_app_args(f, Vec::new(), vec![Arg::Expr(x)], expected, false, false, true);
        }
        let _ = expected;
        Ok(x)
    }

    fn elab_num(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let s = stx.arg(0).atom_val().unwrap_or("0").replace('_', "");
        let v: num_bigint::BigUint = if let Some(h) = s.strip_prefix("0x").or(s.strip_prefix("0X")) {
            num_bigint::BigUint::parse_bytes(h.as_bytes(), 16).unwrap_or_default()
        } else if let Some(b) = s.strip_prefix("0b").or(s.strip_prefix("0B")) {
            num_bigint::BigUint::parse_bytes(b.as_bytes(), 2).unwrap_or_default()
        } else if let Some(o) = s.strip_prefix("0o").or(s.strip_prefix("0O")) {
            num_bigint::BigUint::parse_bytes(o.as_bytes(), 8).unwrap_or_default()
        } else {
            s.parse().unwrap_or_default()
        };
        let lit = self.m.mk_nat_big(v);
        let u = self.m.new_lmvar();
        let su = self.m.st().sort(u);
        let ty = self.m.new_mvar(su, MKind::Synthetic);
        if let Some(et) = expected {
            let _ = self.m.is_def_eq(et, ty);
        }
        let u = self.dec_level_of(ty)?;
        let ofnat = self.m.k().of_nat_class;
        let c = self.m.st().cnst(ofnat, &[u]);
        let ity = self.m.st().apps(c, &[ty, lit]);
        let inst = self.mk_inst_mvar(ity)?;
        let f = self.m.k().of_nat;
        let f = self.m.st().cnst(f, &[u]);
        Ok(self.m.st().apps(f, &[ty, lit, inst]))
    }

    /// `getDecLevel`: the universe `u` with `ty : Sort (u+1)`.
    pub fn dec_level_of(&mut self, ty: Expr) -> R<Level> {
        let l = self.m.get_level(ty)?;
        let l = self.m.normalize_level(l);
        match self.m.dec_level(l) {
            Some(u) => Ok(u),
            None => err("invalid universe level, not greater than 0"),
        }
    }

    fn elab_type_ascription(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let e = stx.arg(1);
        let ty = stx.arg(3);
        if ty.nargs() == 0 {
            // `(e :)`: elaborate without the expected type.
            let v = self.elab(&e, None)?;
            return self.ensure_has_type(expected, v);
        }
        let t = self.elab_type(&ty.arg(0))?;
        let v = self.elab_ensuring(&e, Some(t))?;
        Ok(v)
    }

    fn elab_anonymous_ctor(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let Some(et) = expected else { return err("invalid constructor ⟨...⟩, expected type must be known") };
        let et = self.m.instantiate_mvars(et);
        let et = self.m.whnf(et);
        let (h, _) = self.m.st().app_args(et);
        let E::Const(ind, _) = self.m.st().get(h) else {
            if matches!(self.m.st().get(h), E::MVar(_)) {
                self.try_postpone()?;
            }
            return err(format!("invalid constructor ⟨...⟩, expected type must be an inductive type {}", self.show(et)));
        };
        let Some(crate::env::Kind::Induct { ctors, .. }) = self.m.const_kind(ind).cloned() else {
            return err("invalid constructor ⟨...⟩, expected type must be an inductive type");
        };
        if ctors.len() != 1 {
            return err("invalid constructor ⟨...⟩, the expected type must be an inductive type with only one constructor");
        }
        let ctor = ctors[0];
        let Some(crate::env::Kind::Ctor { nfields, .. }) = self.m.const_kind(ctor).cloned() else { return err("ctor") };
        // Arguments (commas are atoms).
        let args: Vec<Syntax> = stx.arg(1).args().iter().filter(|a| a.atom_val() != Some(",")).cloned().collect();
        // Explicit fields of the constructor.
        let ct = self.m.find(ctor).unwrap().ty;
        let nexplicit = {
            let mut t = ct;
            let mut n = 0;
            let mut i = 0;
            let np = match self.m.const_kind(ctor) {
                Some(crate::env::Kind::Ctor { nparams, .. }) => *nparams,
                _ => 0,
            };
            while let E::Pi(_, bi, _, b) = self.m.st().get(t) {
                if i >= np && bi.is_explicit() {
                    n += 1;
                }
                i += 1;
                t = b;
            }
            let _ = nfields;
            n
        };
        let args = if args.len() > nexplicit && nexplicit > 0 {
            // Nest the trailing arguments: `⟨a, b, c⟩` as `⟨a, ⟨b, c⟩⟩`.
            let mut head: Vec<Syntax> = args[..nexplicit - 1].to_vec();
            let rest: Vec<Syntax> = args[nexplicit - 1..].to_vec();
            let mut inner = Vec::new();
            for (i, r) in rest.iter().enumerate() {
                if i > 0 {
                    inner.push(Syntax::atom(","));
                }
                inner.push(r.clone());
            }
            let nested = Syntax::node(
                self.k.anonymous_ctor,
                vec![Syntax::atom("⟨"), Syntax::node(self.k.null, inner), Syntax::atom("⟩")],
            );
            head.push(nested);
            head
        } else {
            args
        };
        let f = self.mk_const(ctor, &[])?;
        let args: Vec<Arg> = args.into_iter().map(Arg::Stx).collect();
        self.elab_app_args(f, Vec::new(), args, expected, false, false, true)
    }

    // The `binop%` family.

    fn resolve_op(&mut self, f: &Syntax) -> R<Expr> {
        let n = f.ident_name().ok_or(Ex::Error("operator name expected".into()))?;
        let cands = self.resolve_name(n, f.pre(), &[])?;
        match cands.into_iter().find(|(_, fs)| fs.is_empty()) {
            Some((e, _)) => Ok(e),
            None => err("unknown operator"),
        }
    }

    fn to_tree(&mut self, s: &Syntax) -> R<Tree> {
        let t = self.to_tree_go(s)?;
        self.synthesize(Postpone::Yes)?;
        Ok(t)
    }
    fn to_tree_go(&mut self, s: &Syntax) -> R<Tree> {
        let k = s.kind();
        let kk = &self.k;
        if k == kk.binop || k == kk.binop_lazy || k == kk.leftact || k == kk.rightact {
            let kind = if k == kk.leftact {
                OpKind::LeftAct
            } else if k == kk.rightact {
                OpKind::RightAct
            } else {
                OpKind::Regular
            };
            let f = self.resolve_op(&s.arg(1))?;
            let lhs = if kind == OpKind::LeftAct { self.leaf(&s.arg(2))? } else { self.to_tree_go(&s.arg(2))? };
            let rhs = if kind == OpKind::RightAct { self.leaf(&s.arg(3))? } else { self.to_tree_go(&s.arg(3))? };
            return Ok(Tree::BinOp(kind, f, Box::new(lhs), Box::new(rhs)));
        }
        if k == kk.unop {
            let f = self.resolve_op(&s.arg(1))?;
            let a = self.to_tree_go(&s.arg(2))?;
            return Ok(Tree::UnOp(f, Box::new(a)));
        }
        if k == kk.paren {
            // A `·` function in parentheses is a leaf.
            let info = self.hygiene_info_of(&s.arg(0));
            if self.has_cdot(&s.arg(1), info) {
                return self.leaf(s);
            }
            return self.to_tree_go(&s.arg(1));
        }
        // `toTree.go`: a macro's expansion is part of the tree.
        match self.lean_meta_expand_macro(s) {
            Some(Ok(x)) => self.to_tree_go(&x),
            Some(Err(m)) => err(m),
            None => self.leaf(s),
        }
    }
    fn leaf(&mut self, s: &Syntax) -> R<Tree> {
        Ok(Tree::Term(self.elab(s, None)?))
    }

    fn is_unknown(&self, mut e: Expr) -> bool {
        loop {
            match self.m.st_ref().get(e) {
                E::MVar(_) => return true,
                E::App(f, _) => e = f,
                E::Let(_, _, _, b, _) => e = b,
                _ => return false,
            }
        }
    }

    fn has_coe(&mut self, from: Expr, to: Expr) -> bool {
        let saved = self.m.lctx();
        let s = self.m.save();
        let xn = self.m.st().names.of("x");
        let x = self.m.push_local_raw(xn, from, None, crate::expr::BI::Default);
        let r = matches!(self.coerce_simple_pub(x, to), Ok(Some(_)));
        self.m.restore(s);
        self.m.set_lctx(saved);
        r
    }
    pub fn coerce_simple_pub(&mut self, e: Expr, to: Expr) -> R<Option<Expr>> {
        // `coerceSimple?`, treating an undecided problem as no coercion.
        match self.coerce(e, to) {
            Err(Ex::Stuck) => Ok(None),
            r => r,
        }
    }

    fn analyze(&mut self, t: &Tree, expected: Option<Expr>) -> R<Analysis> {
        let mut a = Analysis::default();
        if let Some(et) = expected {
            let et = self.m.instantiate_mvars(et);
            let et = self.m.consume_type_annotations(et);
            if !self.is_unknown(et) {
                a.max = Some(et);
            }
        }
        self.analyze_go(t, &mut a)?;
        Ok(a)
    }
    fn analyze_go(&mut self, t: &Tree, a: &mut Analysis) -> R<()> {
        if a.uncomparable {
            return Ok(());
        }
        match t {
            Tree::BinOp(OpKind::LeftAct, _, _, r) => self.analyze_go(r, a),
            Tree::BinOp(OpKind::RightAct, _, l, _) => self.analyze_go(l, a),
            Tree::BinOp(_, _, l, r) => {
                self.analyze_go(l, a)?;
                self.analyze_go(r, a)
            }
            Tree::UnOp(_, x) => self.analyze_go(x, a),
            Tree::Term(e) => {
                let ty = self.m.infer(*e)?;
                let ty = self.m.instantiate_mvars(ty);
                let ty = self.m.consume_type_annotations(ty);
                if self.is_unknown(ty) {
                    a.unknown = true;
                    return Ok(());
                }
                match a.max {
                    None => a.max = Some(ty),
                    Some(max) => {
                        let s = self.m.save();
                        let old = self.m.cfg_mut().stuck_ex;
                        self.m.cfg_mut().stuck_ex = true;
                        let eq = self.m.new_depth(|m| m.is_def_eq(max, ty)).unwrap_or(false);
                        self.m.cfg_mut().stuck_ex = old;
                        self.m.restore(s);
                        if !eq {
                            if self.has_coe(ty, max) {
                            } else if self.has_coe(max, ty) {
                                a.max = Some(ty);
                            } else {
                                a.uncomparable = true;
                            }
                        }
                    }
                }
                Ok(())
            }
        }
    }

    fn mk_binop(&mut self, f: Expr, l: Expr, r: Expr) -> R<Expr> {
        self.elab_app_args_ext(f, vec![Arg::Expr(l), Arg::Expr(r)])
    }
    fn mk_unop(&mut self, f: Expr, a: Expr) -> R<Expr> {
        self.elab_app_args_ext(f, vec![Arg::Expr(a)])
    }
    fn elab_app_args_ext(&mut self, f: Expr, args: Vec<Arg>) -> R<Expr> {
        self.elab_app_args(f, Vec::new(), args, None, false, false, false)
    }

    fn to_expr_core(&mut self, t: Tree) -> R<Expr> {
        match t {
            Tree::Term(e) => Ok(e),
            Tree::BinOp(_, f, l, r) => {
                let l = self.to_expr_core(*l)?;
                let r = self.to_expr_core(*r)?;
                self.mk_binop(f, l, r)
            }
            Tree::UnOp(f, a) => {
                let a = self.to_expr_core(*a)?;
                self.mk_unop(f, a)
            }
        }
    }

    fn has_heterogeneous_default_instances(&mut self, f: Expr, max: Expr, lhs: bool) -> bool {
        let Some(fname) = self.m.st().const_name(f) else { return false };
        let Some(tname) = self.m.st().head_const(max) else { return false };
        let class = self.m.st().names.prefix(fname);
        let Some(defs) = self.m.info().default_instances.get(&class).cloned() else { return false };
        if defs.len() <= 1 {
            return false;
        }
        for (inst, _) in defs {
            let Some(ci) = self.m.env().get(inst) else { continue };
            let mut t = ci.ty;
            while let E::Pi(_, _, _, b) = self.m.st().get(t) {
                t = b;
            }
            let (_, args) = self.m.st().app_args(t);
            if args.len() == 3 {
                if lhs && self.m.st().head_const(args[1]) == Some(tname) {
                    return true;
                }
                if !lhs && self.m.st().head_const(args[0]) == Some(tname) {
                    return true;
                }
            }
        }
        false
    }

    fn has_homogeneous_instance(&mut self, f: Expr, max: Expr) -> bool {
        let Some(fname) = self.m.st().const_name(f) else { return false };
        let class = self.m.st().names.prefix(fname);
        let Some(ci) = self.m.find(class) else { return false };
        let n = ci.lparams.len();
        let s = self.m.save();
        let r = (|| {
            let us: Vec<Level> = (0..n).map(|_| self.m.new_lmvar()).collect();
            let c = self.m.st().cnst(class, &us);
            let ty = self.m.st().apps(c, &[max, max, max]);
            let cty = self.m.infer(ty).ok()?;
            let _ = cty;
            match self.m.synth_instance(ty) {
                Ok(Some(_)) => Some(true),
                _ => Some(false),
            }
        })();
        self.m.restore(s);
        r.unwrap_or(false)
    }

    fn apply_coe(&mut self, t: Tree, max: Expr, is_pred: bool) -> R<Tree> {
        self.apply_coe_go(t, max, None, false, is_pred)
    }
    fn apply_coe_go(&mut self, t: Tree, max: Expr, f: Option<Expr>, lhs: bool, is_pred: bool) -> R<Tree> {
        match t {
            Tree::BinOp(OpKind::LeftAct, g, l, r) => Ok(Tree::BinOp(OpKind::LeftAct, g, l, Box::new(self.apply_coe_go(*r, max, None, false, false)?))),
            Tree::BinOp(OpKind::RightAct, g, l, r) => Ok(Tree::BinOp(OpKind::RightAct, g, Box::new(self.apply_coe_go(*l, max, None, false, false)?), r)),
            Tree::BinOp(kind, g, l, r) => {
                if is_pred || self.has_homogeneous_instance(g, max) {
                    let l = self.apply_coe_go(*l, max, Some(g), true, false)?;
                    let r = self.apply_coe_go(*r, max, Some(g), false, false)?;
                    Ok(Tree::BinOp(kind, g, Box::new(l), Box::new(r)))
                } else {
                    let l = self.op_to_expr(*l, None)?;
                    let r = self.op_to_expr(*r, None)?;
                    Ok(Tree::Term(self.mk_binop(g, l, r)?))
                }
            }
            Tree::UnOp(g, a) => Ok(Tree::UnOp(g, Box::new(self.apply_coe_go(*a, max, None, false, false)?))),
            Tree::Term(e) => {
                let ty = self.m.infer(e)?;
                let ty = self.m.instantiate_mvars(ty);
                let ty = self.m.consume_type_annotations(ty);
                if self.is_unknown(ty)
                    && let Some(g) = f
                    && self.has_heterogeneous_default_instances(g, max, lhs)
                {
                    return Ok(Tree::Term(e));
                }
                if self.m.is_def_eq(max, ty).unwrap_or(false) {
                    return Ok(Tree::Term(e));
                }
                Ok(Tree::Term(self.mk_coe_pub(max, e)?))
            }
        }
    }
    pub fn mk_coe_pub(&mut self, expected: Expr, e: Expr) -> R<Expr> {
        self.ensure_has_type(Some(expected), e)
    }

    fn op_to_expr(&mut self, t: Tree, expected: Option<Expr>) -> R<Expr> {
        let a = self.analyze(&t, expected)?;
        if a.uncomparable || a.max.is_none() {
            let r = self.to_expr_core(t)?;
            return self.ensure_has_type(expected, r);
        }
        let max = a.max.unwrap();
        let t = self.apply_coe(t, max, false)?;
        let r = self.to_expr_core(t)?;
        if !a.unknown {
            let rt = self.m.infer(r)?;
            let _ = self.m.is_def_eq(rt, max);
        }
        self.ensure_has_type(expected, r)
    }

    fn elab_binrel(&mut self, stx: &Syntax, expected: Option<Expr>, no_prop: bool) -> R<Expr> {
        let f = self.resolve_op(&stx.arg(1))?;
        let r = (|| {
            let lhs = self.to_tree(&stx.arg(2))?;
            let rhs = self.to_tree(&stx.arg(3))?;
            let tree = Tree::BinOp(OpKind::Regular, f, Box::new(lhs), Box::new(rhs));
            let a = self.analyze(&tree, None)?;
            let Tree::BinOp(_, _, lhs, rhs) = tree else { unreachable!() };
            if a.uncomparable || a.max.is_none() {
                let l = self.to_expr_core(*lhs)?;
                let r = self.to_expr_core(*rhs)?;
                let l = self.to_bool_if_necessary(l, no_prop)?;
                let r = self.to_bool_if_necessary(r, no_prop)?;
                let lt = self.m.infer(l)?;
                let r = self.ensure_has_type(Some(lt), r)?;
                return self.elab_app_args(f, Vec::new(), vec![Arg::Expr(l), Arg::Expr(r)], expected, false, false, false);
            }
            let mut max = a.max.unwrap();
            if no_prop {
                let p = self.m.st().prop();
                let s = self.m.save();
                let is_prop = self.m.new_depth(|m| m.is_def_eq(max, p)).unwrap_or(false);
                self.m.restore(s);
                if is_prop {
                    let b = self.n("Bool");
                    max = self.m.st().cnst(b, &[]);
                }
            }
            let tree = Tree::BinOp(OpKind::Regular, f, lhs, rhs);
            let t = self.apply_coe(tree, max, true)?;
            self.to_expr_core(t)
        })()?;
        self.synthesize(Postpone::Yes)?;
        Ok(r)
    }

    fn to_bool_if_necessary(&mut self, e: Expr, no_prop: bool) -> R<Expr> {
        if no_prop {
            let t = self.m.infer(e)?;
            let p = self.m.st().prop();
            let s = self.m.save();
            let is_prop = self.m.new_depth(|m| m.is_def_eq(t, p)).unwrap_or(false);
            self.m.restore(s);
            if is_prop {
                let b = self.n("Bool");
                let b = self.m.st().cnst(b, &[]);
                return self.ensure_has_type(Some(b), e);
            }
        }
        Ok(e)
    }

    pub fn _keep(&mut self) -> T {
        T::Default
    }
    pub fn _keep2(&self) -> Name {
        Name::ANON
    }
}

/// The components of a name literal `` `a.«b.c» ``.
fn decode_name_lit(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut escaped = false;
    for c in s.strip_prefix('`').unwrap_or(s).chars() {
        match c {
            '«' => escaped = true,
            '»' => escaped = false,
            '.' if !escaped => out.push(std::mem::take(&mut cur)),
            c => cur.push(c),
        }
    }
    out.push(cur);
    out
}

/// `stx` with every identifier named `from` replaced by `to`.
fn replace_ident(stx: &Syntax, from: Option<Name>, to: &Syntax) -> Syntax {
    if stx.ident_name().is_some() {
        return if stx.ident_name() == from { to.clone() } else { stx.clone() };
    }
    if stx.atom_val().is_some() || stx.args().is_empty() {
        return stx.clone();
    }
    Syntax::node(stx.kind(), stx.args().iter().map(|a| replace_ident(a, from, to)).collect())
}
