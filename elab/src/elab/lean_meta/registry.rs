//! Registrations Lean code makes in a term state's error registries (`Term.registerMVarErrorInfo`,
//! `registerMVarArgName`, `registerLevelMVarErrorInfo`). Their variants receive only the term state, without the
//! metavariable context their metavariables and local contexts belong to, so a registration is kept as Lean's value,
//! in order among the native ones, and read when the registry is: then the caller's metavariable context is the
//! engine's.
use super::{MetaHost, env, state, syntax};
use crate::core::Core;
use crate::elab::Elab;
use crate::meta::msg_data::MsgData;
use lean_rt::interp::{R, Rt, trap};
use lean_rt::obj::*;

/// A Lean `MVarErrorInfo`, `(MVarId × Name)` argument name, or `LevelMVarErrorInfo`, as Lean code registered it.
#[derive(Clone)]
pub(crate) enum LeanRegistration {
    MVarError(env::State),
    ArgName(env::State, env::State),
    Level(env::State),
}

impl LeanRegistration {
    pub(super) fn mvar_error<C: Core>(rt: &mut Rt<MetaHost<C>>, info: O) -> R<Self> {
        Ok(Self::MVarError(env::State(env::retain_value(rt, info)?)))
    }
    pub(super) fn arg_name<C: Core>(rt: &mut Rt<MetaHost<C>>, id: O, name: O) -> R<Self> {
        Ok(Self::ArgName(env::State(env::retain_value(rt, id)?), env::State(env::retain_value(rt, name)?)))
    }
    pub(super) fn level<C: Core>(rt: &mut Rt<MetaHost<C>>, info: O) -> R<Self> {
        Ok(Self::Level(env::State(env::retain_value(rt, info)?)))
    }
}

/// The engine's metavariable of the Lean `MVarId` (an unboxed name) `n`, or of the `LMVarId` `n` when `level`.
pub(super) fn mvar_of<C: Core>(rt: &mut Rt<MetaHost<C>>, n: O, level: bool) -> R<u32> {
    match known_mvar(rt, n, level) {
        Some(m) => Ok(m),
        None => trap(format!("unknown metavariable {}", lean_rt::name::name_string(n))),
    }
}

fn known_mvar<C: Core>(rt: &Rt<MetaHost<C>>, n: O, level: bool) -> Option<u32> {
    let of = if level { &rt.host.hs.lmvar_of } else { &rt.host.hs.mvar_of };
    of.get(&lean_rt::name::NameKey(n)).copied()
}

/// A Lean `MessageData` as the engine's message data.
pub(super) fn lean_message<C: Core>(rt: &mut Rt<MetaHost<C>>, data: O) -> R<MsgData> {
    let data = super::StructuredMessage::retained(rt, data)?;
    Ok(MsgData::Captured(crate::meta::ErrMsg::from(String::new()).with_structure(data)))
}

/// A registration as the engine's registries hold it.
enum Taken {
    MVarError(u32, crate::syntax::Syntax, crate::elab::mvar_errors::Kind),
    ArgName(u32, crate::name::Name),
    Level(crate::meta::Ctx, crate::expr::Expr, crate::syntax::Syntax, Option<std::rc::Rc<MsgData>>),
}

/// The registration as the engine's, or none for a metavariable of a metavariable context Lean code went back from:
/// no expression of the caller's mentions it, so Lean's reader never matches it.
fn take<C: Core>(rt: &mut Rt<MetaHost<C>>, registration: &LeanRegistration) -> R<Option<Taken>> {
    use crate::elab::mvar_errors::Kind;
    Ok(Some(match registration {
        LeanRegistration::MVarError(info) => {
            let info = info.0;
            let (id, reference, kind) = unsafe { (ctor_get(info, 0), ctor_get(info, 1), ctor_get(info, 2)) };
            let Some(id) = known_mvar(rt, id, false) else { return Ok(None) };
            let reference = syntax::of_lean(&mut rt.host, reference)?;
            // `MVarErrorKind`: `implicitArg lctx app`, `hole` (a scalar), `custom msgData`.
            let kind = if is_scalar(kind) {
                Kind::Hole
            } else if unsafe { tag(kind) } == 0 {
                let ctx = state::to_ctx(rt, unsafe { ctor_get(kind, 0) })?;
                Kind::ImplicitArg(ctx, super::boundary::to_expr_here(rt, unsafe { ctor_get(kind, 1) })?)
            } else {
                Kind::Custom(std::rc::Rc::new(lean_message(rt, unsafe { ctor_get(kind, 0) })?))
            };
            Taken::MVarError(id, reference, kind)
        }
        LeanRegistration::ArgName(id, name) => {
            let Some(id) = known_mvar(rt, id.0, false) else { return Ok(None) };
            Taken::ArgName(id, syntax::native_name(&mut rt.host, name.0))
        }
        LeanRegistration::Level(info) => {
            // `LevelMVarErrorInfo`: `lctx`, `expr`, `ref`, `msgData?`.
            let info = info.0;
            let (lctx, e, reference, data) = unsafe { (ctor_get(info, 0), ctor_get(info, 1), ctor_get(info, 2), ctor_get(info, 3)) };
            let ctx = state::to_ctx(rt, lctx)?;
            let e = super::boundary::to_expr_here(rt, e)?;
            let reference = syntax::of_lean(&mut rt.host, reference)?;
            let data = if is_scalar(data) { None } else { Some(std::rc::Rc::new(lean_message(rt, unsafe { ctor_get(data, 0) })?)) };
            Taken::Level(ctx, e, reference, data)
        }
    }))
}

impl<C: Core> Elab<C> {
    /// A registration Lean code makes in this term state, after the native ones made so far.
    pub(super) fn push_lean_registration(&mut self, registration: LeanRegistration) {
        let at = match registration {
            LeanRegistration::MVarError(..) => self.mvar_errors.len(),
            LeanRegistration::ArgName(..) => 0,
            LeanRegistration::Level(..) => self.level_errors.len(),
        };
        self.mvar_errors.push_lean(at, registration);
    }

    /// The registrations Lean code made in this term state, read into its registries where they were made among the
    /// native ones.
    pub(crate) fn take_lean_registrations(&mut self) -> crate::meta::R<()> {
        let pending = self.mvar_errors.take_lean();
        if pending.is_empty() {
            return Ok(());
        }
        let mut meta = super::Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("Lean registrations without the meta layer"))?;
        let rt = &mut meta.rt;
        let taken = pending.iter().filter_map(|(at, registration)| take(rt, registration).map(|t| t.map(|t| (*at, t))).transpose()).collect::<R<Vec<_>>>();
        drop(meta);
        let taken = taken.map_err(|lean_rt::interp::Trap(msg)| crate::meta::Ex::error(msg))?;
        // Each is inserted after the native registrations made before it and the Lean ones inserted before it.
        let (mut errors, mut levels) = (0, 0);
        for (at, t) in taken {
            match t {
                Taken::MVarError(id, reference, kind) => {
                    self.insert_mvar_error(at + errors, id, &reference, kind);
                    errors += 1;
                }
                Taken::ArgName(id, name) => self.register_mvar_arg_name(id, name),
                Taken::Level(ctx, e, reference, data) => {
                    if self.insert_level_message(at + levels, ctx, e, &reference, crate::elab::level_errors::LevelMessage::Lean(data)) {
                        levels += 1;
                    }
                }
            }
        }
        Ok(())
    }
}
