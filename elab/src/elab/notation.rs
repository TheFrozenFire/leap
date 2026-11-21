//! Dispatch on syntax kinds, and the builtin notations: literals, sorts,
//! ascriptions, anonymous constructors, coercion arrows and the `binop%`
//! family (Lean's `BuiltinNotation.lean` and `Extra.lean`).
use crate::meta::kabstract::Occurrences;
use crate::core::Core;
use super::app::Arg;
use super::{Elab, Postpone};
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::{Ex, MKind, R, Transparency as T, err};
use crate::name::{Name, Part};
use crate::syntax::Syntax;
use crate::meta::msg_data::MsgData;

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpKind {
    Regular,
    /// `binop_lazy%`: the right operand passed as `fun _ : Unit => b`.
    Lazy,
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
        // Lean's `elabUsingElabFns`: the kind's added elaborators first, the builtin (the native one) after.
        if let Some(r) = self.lean_meta_term_first(stx, expected) {
            return r;
        }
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
                let term = stx.arg(1);
                // Lean's `elabExplicit` strips the parentheses of `@(term)` before disabling implicit lambdas.
                let term = if term.kind() == kk.paren { term.arg(1) } else { term };
                return self.elab_term(&term, expected, true, false);
            }
            return self.elab_atom(stx, expected);
        }
        self.elab_dispatch_nonapp(stx, expected)
    }

    /// Lean's `elabHole`: a metavariable of the expected type (else a fresh type), synthetic opaque where holes are.
    pub(super) fn elab_hole(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let ty = match expected {
            Some(t) => t,
            None => self.m.new_type_mvar(),
        };
        let kind = if self.in_pattern || !self.holes_as_synthetic_opaque { MKind::Natural } else { MKind::SyntheticOpaque };
        let var = self.m.new_mvar(ty, kind);
        self.register_hole_error(var, stx);
        Ok(var)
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
            return self.elab_hole(stx, expected);
        }
        if k == kk.synthetic_hole {
            let name = stx.arg(1).ident_name().unwrap_or(Name::ANON);
            if self.in_pattern {
                let ty = expected.unwrap_or_else(|| self.m.new_type_mvar());
                let var = self.m.new_mvar_named(ty, MKind::Natural, name);
                self.register_hole_error(var, stx);
                return Ok(var);
            }
            let first = self.m.num_mvars();
            let value = self.m.synthetic_hole(name, expected)?;
            if matches!(self.m.st_ref().get(value), E::MVar(m) if m as usize >= first) {
                self.register_hole_error(value, stx);
            }
            return Ok(value);
        }
        if k == kk.inaccessible {
            let e = self.elab_term(&stx.arg(1), expected, true, true)?;
            let ia = self.m.n("_inaccessible");
            return Ok(self.mk_annotation(ia, e));
        }
        if k == kk.num {
            return self.elab_num(stx, expected);
        }
        if k == kk.raw_nat_lit {
            return Ok(self.parse_nat_lit(&stx.arg(1)));
        }
        if k == kk.scientific {
            return self.elab_scientific(stx, expected);
        }
        if k == kk.str {
            let s = stx.arg(0).atom_val().unwrap_or("\"\"").to_string();
            let s = super::syntax_cmds::decode_str(&s).ok_or_else(|| crate::meta::Ex::Error(format!("invalid string literal {s}").into()))?;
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
                self.with_ref(&id, |me| me.resolve_global_logged(me.scope.ns, n))?
                    .into_iter().filter(|(_, fs)| fs.is_empty()).map(|(c, _)| c).collect()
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
        if k == self.k.state_ref_t {
            // `elabStateRefT`: `StateRefT' ω σ m` for a fresh `ω` and a pending `STWorld ω m` instance.
            let sigma = self.elab_type(&stx.arg(1))?;
            let mut m_stx = stx.arg(2);
            if m_stx.kind() == self.k.macro_dollar_arg {
                m_stx = m_stx.arg(1);
            }
            let one = self.m.st().lv.succ(crate::level::LevelStore::ZERO);
            let ty1 = self.m.st().sort(one);
            let arrow = self.m.st().pi(Name::ANON, crate::expr::BI::Default, ty1, ty1);
            let m = self.elab_term(&m_stx, Some(arrow), true, true)?;
            let omega = self.m.new_mvar(ty1, MKind::Natural);
            let st_world = self.mk_app_m("STWorld", &[omega, m])?;
            self.mk_inst_mvar(st_world)?;
            return self.mk_app_m("StateRefT'", &[omega, sigma, m]);
        }
        if k == kk.std_do_triple {
            return self.elab_triple(stx);
        }
        if k == kk.borrowed {
            let e = self.elab_term(&stx.arg(1), expected, true, true)?;
            return Ok(self.m.st().mark_borrowed(e));
        }
        if k == kk.do_forward {
            return err("`do←` may only appear as the last argument of a function application inside an enclosing `do` block, optionally inside a `fun` binder");
        }
        if k == kk.term_open {
            let saved = self.scope.clone();
            let r = (|| {
                self.process_open(&stx.arg(1))?;
                self.scope.sync(&mut self.m);
                self.elab_term(&stx.arg(3), expected, true, true)
            })();
            self.scope = saved;
            self.scope.sync(&mut self.m);
            return r;
        }
        if k == kk.term_clear {
            return self.elab_clear(stx, expected);
        }
        if k == kk.mod_cast {
            return self.elab_mod_cast_term(stx, expected);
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
        if k == kk.native_fixed_term {
            return self.elab_fixed(stx, expected);
        }
        if k == kk.term_do {
            return self.elab_do(stx, expected);
        }
        if k == kk.nested_action {
            if self.m.opts().legacy_do {
                return err("invalid use of `(<- ...)`, must be nested inside a 'do' expression");
            }
            return err(format!("Nested action `{}` must be nested inside a `do` expression.", self.text(stx)));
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
        if k == kk.struct_inst_default {
            return self.elab_struct_inst_default(stx, expected);
        }
        if k == kk.let_mvar {
            let id = stx.arg(2).ident_name().unwrap_or(Name::ANON);
            if self.m.find_user_mvar(id).is_some() {
                return err(format!("invalid `let_mvar%`, metavariable `?{}` has already been used", self.m.st_ref().names.display(id)));
            }
            let v = self.elab(&stx.arg(4), None)?;
            let t = self.m.infer(v)?;
            let mv = self.m.new_mvar_named(t, MKind::SyntheticOpaque, id);
            let mid = self.mvar_id(mv);
            self.m.assign(mid, v);
            let body = self.elab_term(&stx.arg(6), expected, true, true)?;
            return Ok(self.mk_save_info_annotation(body));
        }
        if k == kk.wait_if_type_mvar || k == kk.wait_if_type_contains_mvar || k == kk.wait_if_contains_mvar {
            let id = stx.arg(2).ident_name().unwrap_or(Name::ANON);
            let Some(m) = self.m.find_user_mvar(id) else {
                return err(format!("unknown metavariable `?{}`", self.m.st_ref().names.display(id)));
            };
            let mv = self.m.st().mvar(m);
            let mv = self.m.instantiate_mvars(mv);
            if k == self.k.wait_if_type_mvar {
                let ty = self.m.infer(mv)?;
                self.try_postpone_if_mvar(ty)?;
            } else {
                let watched = if k == self.k.wait_if_type_contains_mvar {
                    let ty = self.m.infer(mv)?;
                    self.m.instantiate_mvars(ty)
                } else {
                    mv
                };
                if self.m.st_ref().has_mvar(watched) {
                    self.try_postpone()?;
                }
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
        if k == kk.no_index {
            let e = self.elab(&stx.arg(1), expected)?;
            let noindex = self.m.n("noindex");
            return Ok(self.mk_annotation(noindex, e));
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
        if k == kk.with_decl_name {
            return self.elab_with_decl_name(stx, expected);
        }
        if k == kk.decl_name_stx {
            return self.elab_decl_name();
        }
        if k == kk.term_panic {
            return self.elab_panic(stx, expected);
        }
        if k == kk.unsafe_term {
            return self.elab_unsafe(stx, expected);
        }
        if k == kk.private_decl {
            return self.elab_private_decl(stx, expected);
        }
        if k == kk.default_or_of_nonempty {
            return self.elab_default_or_of_nonempty(expected);
        }
        if k == kk.term_set_option {
            return self.elab_term_set_option(stx, expected);
        }
        // `elabQuot`: a quotation the command's expansion did not reach (syntax Lean code elaborates), expanded
        // (`stxQuot.expand`) and the expansion elaborated.
        {
            let names = &self.m.st_ref().names;
            if names.last_str(k) == Some("quot") || matches!(names.display(k).as_str(), "Lean.Parser.Term.dynamicQuot" | "Lean.Parser.Tactic.quotSeq") {
                let x = self.command_syntax(&stx.to_stx())?;
                return self.elab_term(&x, expected, true, true);
            }
        }
        // Lean's builtin term elaborators of the kind (`termElabAttribute`'s builtin table), before its macros.
        if let Some(r) = self.elab_builtin_term(stx, expected) {
            return r;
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
    /// Lean's `elabSetOption` (`set_option x v in e`): `e` elaborated with the option set (`withOptions`), the option's
    /// name with its macro scopes erased.
    fn elab_term_set_option(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let name = stx.arg(1).ident_name().map(|n| {
            let n = self.m.st().names.erase_macro_scopes(n);
            self.m.st().names.display(n)
        }).unwrap_or_default();
        let value = self.text(&stx.arg(3)).trim().to_string();
        let saved = *self.m.opts();
        self.m.opts_mut().set(&name, &value);
        self.scope.options.push((name, value));
        let mut depth = self.m.recursion_depth();
        depth.limit = None;
        let outer_depth = self.m.replace_recursion_depth(depth);
        let r = self.elab_term(&stx.arg(5), expected, true, true);
        self.m.replace_recursion_depth(outer_depth);
        self.scope.options.pop();
        *self.m.opts_mut() = saved;
        r
    }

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
    pub(super) fn quoted_global(&mut self, n: &str) -> Syntax {
        let n = self.m.n(n);
        Syntax::of_node(crate::syntax::Node::Ident(n, vec![crate::syntax::Pre::Decl(n, Vec::new())]))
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
        // `tryPostponeIfHasMVars?`: a later constraint can determine both the type of the
        // equality proof and the result of the substitution, e.g. under an untyped lambda.
        self.try_postpone_if_none_or_mvar(expected)?;
        let expected = if let Some(t) = expected {
            let t = self.m.instantiate_mvars(t);
            if self.m.st_ref().ex.has_mvar(t) {
                self.try_postpone()?;
                None
            } else {
                Some(t)
            }
        } else {
            None
        };
        self.synthesize(Postpone::Yes)?;
        let mut heq = self.with_synthesize(|elab| elab.elab(&stx.arg(0), None))?;
        let ht = self.m.infer(heq)?;
        let ht = self.m.instantiate_mvars(ht);
        let ht = if self.m.st_ref().head_const(ht) == Some(self.m.k().eq) { ht } else { self.m.whnf(ht) };
        let (f, args) = self.m.st().app_args(ht);
        if self.m.st().const_name(f) != Some(self.m.k().eq) || args.len() != 3 {
            return err("invalid `▸` notation, equality expected");
        }
        let (alpha, mut lhs, mut rhs) = (args[0], args[1], args[2]);
        match expected {
            Some(et) => {
                let mut abst = self.m.kabstract(et, rhs, &Occurrences::All)?;
                if self.m.st().ex.lbr(abst) == 0 {
                    abst = self.m.kabstract(et, lhs, &Occurrences::All)?;
                    if self.m.st().ex.lbr(abst) == 0 {
                        return err("invalid `▸` notation, the expected type does not mention either side of the equality");
                    }
                    heq = self.mk_eq_symm(heq)?;
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                let hexp = self.m.st().instantiate1(abst, lhs);
                let hs = stx.arg(2);
                let h0 = self.elab(&hs, Some(hexp))?;
                let (h, bad_motive) = match self.ensure_has_type(Some(hexp), h0) {
                    Ok(h) => (h, false),
                    // `rhs` in `h`'s own type: `heq` applied to `h` too.
                    Err(ex @ crate::meta::Ex::Error(_)) => {
                        let hty = self.m.infer(h0)?;
                        let hta = self.m.kabstract(hty, rhs, &Occurrences::All)?;
                        if self.m.st().ex.lbr(hta) == 0 {
                            return Err(ex);
                        }
                        let htn = self.m.st().instantiate1(hta, lhs);
                        if !self.m.is_def_eq(hexp, htn)? {
                            return Err(ex);
                        }
                        let motive = self.mk_subst_motive(alpha, rhs, hta)?;
                        if !self.m.is_type_correct(motive) {
                            (h0, true)
                        } else {
                            let hs_symm = self.mk_eq_symm(heq)?;
                            (self.mk_eq_rec(motive, h0, hs_symm, alpha, rhs, lhs)?, false)
                        }
                    }
                    Err(ex) => return Err(ex),
                };
                let motive = self.mk_subst_motive(alpha, lhs, abst)?;
                if bad_motive || !self.m.is_type_correct(motive) {
                    // Before failing, `subst`: `by subst heq; exact h`.
                    if self.is_subst_candidate(lhs, rhs) || self.is_subst_candidate(rhs, lhs) {
                        let heq_stx = stx.arg(0);
                        return self.with_local_ident_for(&heq_stx, heq, |me, heq_stx| {
                            let h = me.m.instantiate_mvars(h);
                            let by_subst = |me: &mut Self, h_stx: Syntax| {
                                let sub = me.ds_tac_subst(heq_stx.clone());
                                let ex = me.ds_tac_exact(h_stx);
                                me.ds_by(vec![sub, ex])
                            };
                            if me.m.st().ex.has_any_mvar(h) {
                                let b = by_subst(me, hs.clone());
                                me.elab(&b, Some(et))
                            } else {
                                me.with_local_ident_for(&hs, h, |me, h_stx| {
                                    let b = by_subst(me, h_stx);
                                    me.elab(&b, Some(et))
                                })
                            }
                        });
                    }
                    return err("invalid `▸` notation, failed to compute motive for the substitution");
                }
                self.mk_eq_rec(motive, h, heq, alpha, lhs, rhs)
            }
            None => {
                let h = self.elab(&stx.arg(2), None)?;
                let hty = self.m.infer(h)?;
                let mut abst = self.m.kabstract(hty, lhs, &Occurrences::All)?;
                if self.m.st().ex.lbr(abst) == 0 {
                    abst = self.m.kabstract(hty, rhs, &Occurrences::All)?;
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

    /// `isSubstCandidate`: `lhs` a local that `rhs` does not depend on.
    fn is_subst_candidate(&mut self, lhs: Expr, rhs: Expr) -> bool {
        match self.m.st_ref().get(lhs) {
            E::FVar(x) => !self.depends_on(rhs, x),
            _ => false,
        }
    }

    /// `withLocalIdentFor`: `k` of `stx` when `e` is a local, else `(fun h => k h) e`.
    fn with_local_ident_for(&mut self, stx: &Syntax, e: Expr, k: impl FnOnce(&mut Self, Syntax) -> R<Expr>) -> R<Expr> {
        if matches!(self.m.st_ref().get(e), E::FVar(_)) {
            return k(self, stx.clone());
        }
        let ty = self.m.infer(e)?;
        let saved = self.m.lctx();
        let r = (|| {
            let id = self.macro_scoped("h");
            let x = self.m.push_local(id, ty, None, crate::expr::BI::Default, false);
            let body = k(self, Syntax::ident(id))?;
            self.m.mk_lambda(&[x], body)
        })();
        self.m.set_lctx(saved);
        Ok(self.m.st().app(r?, e))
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
            let eqt = self.mk_eq(lhs, x)?;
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

    /// `inferInstanceAs T`: `T` unified with the (metavariable-free) expected type, its
    /// instance-implicit arguments synthesized afresh, and the instance of the result adjusted to the expected type
    /// (`wrapInstance`).
    fn elab_infer_instance_as(&mut self, type_stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        if !self.m.opts().wrap_inferred_instances {
            let head = self.quoted_global("inferInstanceAs");
            let args = Syntax::node(self.k.null, vec![type_stx.clone()]);
            let app = Syntax::node(self.k.app, vec![head, args]);
            return self.elab_term(&app, expected, true, true);
        }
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

    /// Lean's `elabScientificLit`: `OfScientific.ofScientific` with the mantissa, exponent sign
    /// and exponent preserved, including the sign of a zero exponent.
    fn elab_scientific(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let text = stx.arg(0).atom_val().unwrap_or("").to_string();
        let Some((mantissa, negative, exponent)) = scientific_parts(&text) else {
            return err("ill-formed scientific literal");
        };
        let u = self.m.new_lmvar();
        let sort = self.m.st().sort(u);
        let ty = self.m.new_mvar(sort, MKind::Synthetic);
        if let Some(expected) = expected {
            let _ = self.m.is_def_eq(expected, ty);
        }
        let u = self.dec_level_of(ty)?;
        let class = self.mk_const_app("OfScientific", &[u], &[ty]);
        let instance = self.mk_inst_mvar(class)?;
        let mantissa = self.m.mk_nat_big(mantissa);
        let exponent = self.m.mk_nat_big(exponent);
        let boolean = if negative { self.m.k().bool_true } else { self.m.k().bool_false };
        let negative = self.m.st().cnst(boolean, &[]);
        let app = self.mk_const_app("OfScientific.ofScientific", &[u], &[ty, instance, mantissa, negative, exponent]);
        self.register_implicit_error(self.mvar_id(instance), stx, app);
        Ok(app)
    }

    /// Lean's `Syntax.isNatLit?`, including prefixed and separated numerals.
    pub(super) fn syntax_nat_lit(&self, stx: &Syntax) -> Option<num_bigint::BigUint> {
        if stx.kind() != self.k.num || stx.nargs() != 1 { return None; }
        let atom = stx.arg(0);
        let s = atom.atom_val()?;
        let (radix, digits) = match s.as_bytes() {
            [b'0', b'x' | b'X', ..] => (16, &s[2..]),
            [b'0', b'b' | b'B', ..] => (2, &s[2..]),
            [b'0', b'o' | b'O', ..] => (8, &s[2..]),
            [b'0', c, ..] if !c.is_ascii_digit() => return None,
            [c, ..] if c.is_ascii_digit() => (10, s),
            _ => return None,
        };
        let digits = digits.trim_start_matches('_');
        if digits.is_empty() {
            Some(num_bigint::BigUint::default())
        } else if digits.as_bytes()[0] == b'+' {
            None
        } else {
            num_bigint::BigUint::parse_bytes(digits.as_bytes(), radix)
        }
    }

    fn parse_nat_lit(&mut self, stx: &Syntax) -> Expr {
        let value = self.syntax_nat_lit(stx).unwrap_or_default();
        self.m.mk_nat_big(value)
    }

    fn elab_num(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let lit = self.parse_nat_lit(stx);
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
        let app = self.m.st().apps(f, &[ty, lit, inst]);
        self.register_implicit_error(self.mvar_id(inst), stx, app);
        Ok(app)
    }

    /// Lean's `elabTriple`, for `⦃P⦄ x ⦃Q⦄` (`Std.Do.triple`): `Triple x spred(P) Q`, with the predicate shape `ps`
    /// found first through the `outParam` of `WP m ps` for `x : m α`.
    fn elab_triple(&mut self, stx: &Syntax) -> R<Expr> {
        let (p, x, q) = (stx.arg(1), stx.arg(3), stx.arg(5));
        let x = self.elab_term(&x, None, true, true)?;
        let ty = self.m.infer(x)?;
        self.try_postpone_if_mvar(ty)?;
        let ty = self.m.instantiate_mvars(ty);
        let mut ty = ty;
        while let E::MData(_, t) = self.m.st_ref().get(ty) {
            ty = t;
        }
        let E::App(m, alpha) = self.m.st_ref().get(ty) else {
            return err(format!("Type of {} is not a type application: {}", self.show(x), self.show(ty)));
        };
        let la = self.m.get_level(alpha)?;
        let lt = self.m.get_level(ty)?;
        let (Some(u), Some(v)) = (self.level_dec(la), self.level_dec(lt)) else {
            return err(format!("Wrong level 0 {}", self.show(ty)));
        };
        let post_shape = self.mk_const_app("Std.Do.PostShape", &[u], &[]);
        let ps = self.m.new_mvar(post_shape, MKind::Natural);
        let wp = self.mk_const_app("Std.Do.WP", &[u, v], &[m, ps]);
        let Some(inst) = self.m.synth_instance(wp)? else {
            return err(format!("failed to synthesize {}", self.show(wp)));
        };
        let spred = Syntax::node(self.k.std_do_spred, vec![Syntax::atom("spred("), p, Syntax::atom(")")]);
        let assertion = self.mk_const_app("Std.Do.Assertion", &[u], &[ps]);
        let p = self.elab_term(&spred, Some(assertion), true, true)?;
        let post = self.mk_const_app("Std.Do.PostCond", &[u], &[alpha, ps]);
        let q = self.elab_term(&q, Some(post), true, true)?;
        Ok(self.mk_const_app("Std.Do.Triple", &[u, v], &[m, ps, inst, alpha, x, p, q]))
    }

    /// Lean's `Level.dec`: `l - 1`, none for a level that may be zero (a parameter or metavariable among them).
    fn level_dec(&mut self, l: Level) -> Option<Level> {
        match self.m.st_ref().lv.get(l) {
            crate::level::LNode::Zero | crate::level::LNode::Param(_) | crate::level::LNode::MVar(_) => None,
            crate::level::LNode::Succ(a) => Some(a),
            crate::level::LNode::Max(a, b) | crate::level::LNode::IMax(a, b) => {
                let a = self.level_dec(a)?;
                let b = self.level_dec(b)?;
                Some(self.m.st().lv.max(a, b))
            }
        }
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
            // `(e :)` solves its own postponed terms before enforcing the surrounding expected type.
            let v = self.with_synthesize(|elab| elab.elab(&e, None))?;
            return self.ensure_has_type(expected, v);
        }
        // Lean's withSynthesize (postpone := .yes) tries default instances within the
        // ascribed type before the term receives it as its expected type.
        let t = self.with_synthesize_partial(|elab| {
            let t = elab.elab_type(&ty.arg(0))?;
            elab.synthesize_with_defaults()?;
            Ok(t)
        })?;
        let v = self.elab_ensuring(&e, Some(t))?;
        Ok(v)
    }

    /// Lean's `elabAnonymousCtor`: `⟨args,*⟩` as the application of the expected type's only constructor to `args`,
    /// the arguments past its explicit fields nested in the last one; missing fields are logged and `sorry` under
    /// `errToSorry`.
    fn elab_anonymous_ctor(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        const UNKNOWN: &str = "Invalid `⟨...⟩` notation: The expected type of this term could not be determined";
        let note = || MsgData::note("This notation can only be used when the expected type is an inductive type with a single constructor");
        let Some(et) = expected else { return err(UNKNOWN) };
        let et = self.m.whnf(et);
        let h = self.m.st().app_fn(et);
        if matches!(self.m.st().get(h), E::MVar(_)) {
            return err(UNKNOWN);
        }
        let ctors = match self.m.st().get(h) {
            E::Const(ind, _) => match self.m.const_kind(ind) {
                Some(crate::env::Kind::Induct { ctors, .. }) => Some(ctors.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(ctors) = ctors else {
            return self.throw_msg(crate::md!["Invalid `⟨...⟩` notation: The expected type", MsgData::InlineExpr(et), "is not an inductive type", note()]);
        };
        let ctor = match ctors.as_slice() {
            [c] => *c,
            [] => {
                return self.throw_msg(crate::md!["Invalid `⟨...⟩` notation: The expected type", MsgData::InlineExpr(et), "has no constructors"]);
            }
            _ => {
                return self.throw_msg(crate::md!["Invalid `⟨...⟩` notation: The expected type", MsgData::InlineExpr(et), "has more than one constructor", note()]);
            }
        };
        let Some(crate::env::Kind::Ctor { nparams, .. }) = self.m.const_kind(ctor).cloned() else { return err("constructor expected") };
        let ct = self.m.find(ctor).expect("a constructor").ty;
        let saved = self.m.lctx();
        let (xs, _) = self.m.forall_telescope_reducing(ct);
        let num_explicit = xs.iter().skip(nparams as usize).filter(|&&x| self.m.fdecl(self.m.fvar_id(x)).bi.is_explicit()).count();
        self.m.set_lctx(saved);
        let mut args: Vec<Syntax> = stx.arg(1).args().iter().step_by(2).cloned().collect();
        let names = &self.m.st_ref().names;
        let cname = names.display(ctor);
        if args.len() < num_explicit {
            let fields = if num_explicit == 1 { "fields" } else { "field" };
            let provided = match args.len() {
                0 => "none were".to_string(),
                1 => "only 1 was".to_string(),
                n => format!("only {n} were"),
            };
            let msg = format!("Insufficient number of fields for `⟨...⟩` constructor: Constructor `{cname}` has {num_explicit} explicit {fields}, but {provided} provided");
            if !self.err_to_sorry {
                return err(msg);
            }
            let r = self.get_ref().clone();
            self.log_at(&r, super::log::Severity::Error, msg.into())?;
            while args.len() < num_explicit {
                let t = self.m.new_type_mvar();
                let s = self.mk_labeled_sorry(t, true, false)?;
                args.push(self.expr_syntax(s));
            }
        }
        let args = if args.len() == num_explicit {
            args
        } else if num_explicit == 0 {
            let n = args.len();
            return err(format!(
                "Insufficient number of fields for `⟨...⟩` constructor: Constructor `{cname}` does not have explicit fields, but {n} {} provided",
                if n == 1 { "was" } else { "were" }
            ));
        } else {
            let extra = args.split_off(num_explicit - 1);
            let mut inner = Vec::new();
            for (i, a) in extra.into_iter().enumerate() {
                if i > 0 {
                    inner.push(Syntax::atom(","));
                }
                inner.push(a);
            }
            args.push(Syntax::node(self.k.anonymous_ctor, vec![Syntax::atom("⟨"), Syntax::node(self.k.null, inner), Syntax::atom("⟩")]));
            args
        };
        // `mkCIdentFrom stx ctor (canonical := true)`.
        let id = self.ds_cident(ctor);
        let info = match stx.synth_info() {
            crate::syntax::Info::Synth { pos, end, .. } => crate::syntax::Info::Synth { pos, end, canonical: true },
            i => i,
        };
        let id = Syntax(id.0, info);
        let new_stx = Syntax::node(self.k.app, vec![id, Syntax::node(self.k.null, args)]);
        self.with_macro_expansion_info(stx, &new_stx, |me| me.elab_term(&new_stx, expected, true, true))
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
            } else if k == kk.binop_lazy {
                OpKind::Lazy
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
            let et = self.cleanup_annotations(et);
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
                let ty = self.cleanup_annotations(ty);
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

    /// `mkBinOp`: `f l r`, with `lazy` the right operand as `fun _ : Unit => r` (`mkFunUnit`).
    fn mk_binop(&mut self, lazy: bool, f: Expr, l: Expr, r: Expr) -> R<Expr> {
        let r = if lazy {
            let x = self.macro_scoped("x");
            let unit = self.m.n("Unit");
            let unit = self.m.st().cnst(unit, &[]);
            self.m.st().lam(x, crate::expr::BI::Default, unit, r)
        } else {
            r
        };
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
            Tree::BinOp(kind, f, l, r) => {
                let l = self.to_expr_core(*l)?;
                let r = self.to_expr_core(*r)?;
                self.mk_binop(kind == OpKind::Lazy, f, l, r)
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
                    Ok(Tree::Term(self.mk_binop(kind == OpKind::Lazy, g, l, r)?))
                }
            }
            Tree::UnOp(g, a) => Ok(Tree::UnOp(g, Box::new(self.apply_coe_go(*a, max, None, false, false)?))),
            Tree::Term(e) => {
                let ty = self.m.infer(e)?;
                let ty = self.m.instantiate_mvars(ty);
                let ty = self.cleanup_annotations(ty);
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
        self.with_synthesize_partial(|me| {
            let lhs = me.to_tree(&stx.arg(2))?;
            let rhs = me.to_tree(&stx.arg(3))?;
            let tree = Tree::BinOp(OpKind::Regular, f, Box::new(lhs), Box::new(rhs));
            let a = me.analyze(&tree, None)?;
            let Tree::BinOp(_, _, lhs, rhs) = tree else { unreachable!() };
            if a.uncomparable || a.max.is_none() {
                let l = me.to_expr_core(*lhs)?;
                let r = me.to_expr_core(*rhs)?;
                let l = me.to_bool_if_necessary(l, no_prop)?;
                let r = me.to_bool_if_necessary(r, no_prop)?;
                let lt = me.m.infer(l)?;
                let r = me.ensure_has_type(Some(lt), r)?;
                return me.elab_app_args(f, Vec::new(), vec![Arg::Expr(l), Arg::Expr(r)], expected, false, false, false);
            }
            let mut max = a.max.unwrap();
            if no_prop {
                let p = me.m.st().prop();
                let s = me.m.save();
                let is_prop = me.m.new_depth(|m| m.is_def_eq(max, p)).unwrap_or(false);
                me.m.restore(s);
                if is_prop {
                    let b = me.n("Bool");
                    max = me.m.st().cnst(b, &[]);
                }
            }
            let tree = Tree::BinOp(OpKind::Regular, f, lhs, rhs);
            let t = me.apply_coe(tree, max, true)?;
            me.to_expr_core(t)
        })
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

/// `Syntax.decodeScientificLitVal?`, for source literals and macro-constructed scientific syntax.
fn scientific_parts(text: &str) -> Option<(num_bigint::BigUint, bool, num_bigint::BigUint)> {
    use num_bigint::BigUint;
    fn digits(text: &str) -> Option<String> {
        let mut result = String::new();
        for byte in text.bytes() {
            if byte.is_ascii_digit() { result.push(byte as char); }
            else if byte != b'_' { return None; }
        }
        Some(result)
    }
    if !text.as_bytes().first()?.is_ascii_digit() { return None; }
    let (mantissa, explicit) = match text.find(['e', 'E']) {
        Some(i) => (&text[..i], Some(&text[i + 1..])),
        None => (text, None),
    };
    let (whole, fraction) = match mantissa.split_once('.') {
        Some((whole, fraction)) => (whole, Some(fraction)),
        None => (mantissa, None),
    };
    if fraction.is_none() && explicit.is_none() { return None; }
    let whole = digits(whole)?;
    let fraction = digits(fraction.unwrap_or(""))?;
    let decimal_places = BigUint::from(fraction.len());
    let mantissa = BigUint::parse_bytes((whole + &fraction).as_bytes(), 10)?;
    let Some(exp) = explicit else { return Some((mantissa, true, decimal_places)); };
    if exp.is_empty() { return None; }
    let (negative, exp) = if let Some(rest) = exp.strip_prefix('-') { (true, rest) }
        else { (false, exp.strip_prefix('+').unwrap_or(exp)) };
    let exp = digits(exp)?;
    // The decoder accepts a sign or underscores without digits in synthetic syntax.
    let exponent = if exp.is_empty() { BigUint::from(0u8) } else { BigUint::parse_bytes(exp.as_bytes(), 10)? };
    Some(if negative {
        (mantissa, true, exponent + decimal_places)
    } else if exponent >= decimal_places {
        (mantissa, false, exponent - decimal_places)
    } else {
        (mantissa, true, decimal_places - exponent)
    })
}

#[cfg(test)]
mod scientific_tests {
    use super::scientific_parts;

    #[test]
    fn scientific_literals_preserve_decimal_scale_and_arbitrary_exponents() {
        for (text, mantissa, sign, exponent) in [
            ("1.0", "10", true, "1"), ("123.45e7", "12345", false, "5"),
            ("1e-3", "1", true, "3"), ("1.0e1", "10", false, "0"),
            ("1_2.3_4E+1", "1234", true, "1"),
            ("1e999999999999999999999999", "1", false, "999999999999999999999999"),
            ("1.", "1", true, "0"), ("1e-", "1", true, "0"), ("1e_", "1", false, "0"),
        ] {
            let (m, s, e) = scientific_parts(text).unwrap();
            assert_eq!((m.to_string(), s, e.to_string()), (mantissa.into(), sign, exponent.into()), "{text}");
        }
        for text in ["", "123", "_1.0", "1e", "1e_+2", "0x1.0", "1.2.3", "1e2e3"] {
            assert!(scientific_parts(text).is_none(), "{text}");
        }
    }
}
