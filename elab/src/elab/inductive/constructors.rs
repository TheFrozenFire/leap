//! Name resolution and type checking for ordinary constructors (Elab/Inductive).
use super::IndView;
use crate::core::Core;
use crate::elab::Elab;
use crate::expr::{BI, E, Expr};
use crate::meta::{ErrMsg, Ex, LeanThrow, Msg, R, err};
use crate::name::Name;
use crate::record::{Record, Tag};
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn user_ctor_name(&mut self, owner: Name, id: &Syntax, mods: &Syntax) -> Name {
        let n = self.m.st().names.append_scoped(owner, id.ident_name().unwrap_or(Name::ANON));
        if mods.arg(2).has_atom("private") { self.mk_private_name(n) } else { n }
    }

    pub(super) fn check_ctor_modifiers(&mut self, ctor: &Syntax, mods: &Syntax, parent_private: bool, coinductive: bool) -> R<()> {
        let private = mods.arg(2).has_atom("private");
        let protected = mods.arg(3).has_atom("protected");
        if parent_private && private {
            let mut msg = ErrMsg::from("Constructor cannot be marked `private` because it is already in a `private` inductive datatype");
            if matches!(mods.head_info(), Some(crate::parse::stx::Info::Orig { .. }))
                && let Some(range) = mods.arg(2).range_with_trailing()
            {
                // The preview starts after the documentation and stops at the constructor name.
                let mods = Syntax::node(mods.kind(), mods.args()[1..].to_vec());
                let preview = Syntax::node(ctor.kind(), vec![mods, ctor.arg(3)]);
                let edit = crate::meta::HintSuggestion::text("", range)
                    .with_title("Delete `private` modifier").with_preview(preview);
                msg = self.with_message_hint(msg, ctor.clone(), "Remove `private` modifier from constructor".into(), vec![edit]);
            }
            return Err(Ex::Error(msg));
        }
        if parent_private && protected {
            return err("Constructor cannot be `protected` because it is in a `private` inductive datatype");
        }
        Self::check_valid_ctor_modifiers(mods)?;
        let id = ctor.arg(3).ident_name().unwrap_or(Name::ANON);
        if coinductive && self.m.st_ref().names.has_macro_scopes(id) {
            return err("Coinductive predicates are not allowed inside of macro scopes");
        }
        Ok(())
    }

    pub(super) fn check_valid_ctor_modifiers(mods: &Syntax) -> R<()> {
        if mods.arg(4).has_atom("noncomputable") {
            return err("Invalid modifier: Constructors cannot be marked as `noncomputable`");
        }
        if mods.arg(6).has_atom("partial") {
            return err("Invalid modifier: Constructors cannot be marked as `partial`");
        }
        if mods.arg(5).nargs() != 0 {
            return err("Invalid modifier: Constructors cannot be marked as `unsafe`");
        }
        if mods.arg(1).nargs() != 0 {
            return err("Invalid attribute: Attributes cannot be added to constructors");
        }
        Ok(())
    }

    pub(super) fn inductive_ctor_name(&mut self, v: &IndView, ctor: &Syntax, mods: &Syntax) -> R<Name> {
        let mut name = self.user_ctor_name(v.user_name, &ctor.arg(3), mods);
        if v.user_name != v.name {
            let names = &mut self.m.st().names;
            let prefix = names.str(names.prefix(name), "_functor");
            name = names.mk(prefix, names.part(name));
        }
        if self.m.find(name).is_some() {
            return err(format!("'{}' has already been declared", self.m.st_ref().names.display(name)));
        }
        if mods.arg(3).has_atom("protected") {
            self.new_entries.push(Record::Tag(Tag::Protected, name));
        }
        Ok(name)
    }

    pub(super) fn check_ctor_result(&mut self, name: Name, ind: Expr, result: Expr) -> R<()> {
        if self.m.st_ref().app_fn(result) != ind {
            let ty = self.m.infer(ind)?;
            let ty = self.whnf_d(ty);
            let application = if matches!(self.m.st_ref().get(ty), E::Pi(..)) { " an application of" } else { "" };
            let tag = self.m.n("lean.ctorResultingTypeMismatch._namedError");
            let msg = crate::md!["Unexpected resulting type for constructor `", crate::meta::msg_data::MsgData::Name(name), "`: Expected", application, crate::meta::msg_data::MsgData::Indent(ind), "\nbut found", crate::meta::msg_data::MsgData::Indent(result)];
            return self.throw_msg(crate::meta::msg_data::MsgData::Tagged(tag, Box::new(msg)));
        }
        if !self.m.is_type(result) {
            let ty = self.m.infer(result)?;
            let tag = self.m.n("lean.ctorResultingTypeMismatch._namedError");
            let msg = crate::md!["Unexpected resulting type for constructor `", crate::meta::msg_data::MsgData::Name(name), "`: Expected a type, but found", crate::meta::msg_data::MsgData::Indent(result), "\nof type", crate::meta::msg_data::MsgData::Indent(ty)];
            return self.throw_msg(crate::meta::msg_data::MsgData::Tagged(tag, Box::new(msg)));
        }
        Ok(())
    }

    pub(super) fn check_ctor_param_occs(&mut self, ty: Expr, inds: &[Expr], params: &[Expr]) -> R<Expr> {
        if params.is_empty() {
            return Ok(ty);
        }
        self.check_param_occ(ty, ty, inds, params, &mut FxHashMap::default())
    }

    /// Visit complete applications. Open binder bodies with locals so parameter
    /// unification can reduce lets and dependent applications in their context.
    fn check_param_occ(&mut self, e: Expr, parent: Expr, inds: &[Expr], params: &[Expr], cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if !self.m.st_ref().has_fvar(e) {
            return Ok(e);
        }
        if let Some(&result) = cache.get(&e) {
            return Ok(result);
        }
        let head = self.m.st_ref().app_fn(e);
        let result = if inds.contains(&head) {
            let (_, mut args) = self.m.st_ref().app_args(e);
            for (arg, &param) in args.iter_mut().zip(params) {
                if *arg != param && !self.m.is_def_eq(param, *arg)? {
                    let text = format!("Mismatched inductive type parameter in\n  {}\nThe provided argument\n  {}\nis not definitionally equal to the expected parameter\n  {}\n\nNote: The value of parameter `{}` must be fixed throughout the inductive declaration. Consider making this parameter an index if it must vary.",
                        self.show(e), self.show(*arg), self.show(param), self.show(param));
                    let msg = Msg::Throw { lean: LeanThrow::InductiveParamMismatch, args: vec![e, *arg, param] };
                    return Err(Ex::Error(self.structured_message(text, msg)));
                }
                *arg = param;
            }
            if args.len() < params.len() {
                let expected = self.m.st().apps(head, params);
                let text = format!("Missing parameter(s) in occurrence of inductive type: In the expression\n  {}\nfound\n  {}\nbut expected all parameters to be specified:\n  {}\n\nNote: All occurrences of an inductive type in the types of its constructors must specify its fixed parameters. Only indices can be omitted in a partial application of the type constructor.",
                    self.show(parent), self.show(e), self.show(expected));
                let msg = Msg::Throw { lean: LeanThrow::InductiveParamMissing, args: vec![parent, e, expected] };
                return Err(Ex::Error(self.structured_message(text, msg)));
            }
            self.m.st().apps(head, &args)
        } else {
            match self.m.st_ref().get(e) {
                E::App(..) => {
                    let (f, mut args) = self.m.st_ref().app_args(e);
                    let f = self.check_param_occ(f, e, inds, params, cache)?;
                    for arg in &mut args {
                        *arg = self.check_param_occ(*arg, e, inds, params, cache)?;
                    }
                    self.m.st().apps(f, &args)
                }
                E::Pi(n, bi, t, b) | E::Lam(n, bi, t, b) => {
                    let ty = self.check_param_occ(t, e, inds, params, cache)?;
                    let ctx = self.m.lctx();
                    let x = self.m.push_local(n, ty, None, bi, false);
                    let body = self.m.st().instantiate1(b, x);
                    let result = self.check_param_occ(body, e, inds, params, cache);
                    self.m.set_lctx(ctx);
                    let id = self.m.fvar_id(x);
                    let b = self.m.st().abstract_fvars(result?, &[id]);
                    if matches!(self.m.st_ref().get(e), E::Pi(..)) {
                        self.m.st().pi(n, bi, ty, b)
                    } else {
                        self.m.st().lam(n, bi, ty, b)
                    }
                }
                E::Let(n, t, v, b, nd) => {
                    let ty = self.check_param_occ(t, e, inds, params, cache)?;
                    let value = self.check_param_occ(v, e, inds, params, cache)?;
                    let ctx = self.m.lctx();
                    let x = self.m.push_local(n, ty, Some(value), BI::Default, nd);
                    let body = self.m.st().instantiate1(b, x);
                    let result = self.check_param_occ(body, e, inds, params, cache);
                    self.m.set_lctx(ctx);
                    let id = self.m.fvar_id(x);
                    let body = self.m.st().abstract_fvars(result?, &[id]);
                    self.m.st().mk(E::Let(n, ty, value, body, nd))
                }
                E::MData(kv, b) => {
                    let body = self.check_param_occ(b, e, inds, params, cache)?;
                    self.m.st().mdata(kv, body)
                }
                E::Proj(s, i, b) => {
                    let body = self.check_param_occ(b, e, inds, params, cache)?;
                    self.m.st().mk(E::Proj(s, i, body))
                }
                _ => e,
            }
        };
        cache.insert(e, result);
        Ok(result)
    }
}
