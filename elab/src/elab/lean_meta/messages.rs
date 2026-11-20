//! A callback sees its caller's persistent Lean message log, including edits and captures.
//! Native checkpoints retain that same value and the rendered diagnostics for the module.
use super::*;
use crate::elab::log::{Message, MessageLog, Severity};
use crate::expr::Expr;
use lean_rt::interp::R as RuntimeResult;
use std::rc::Rc;

#[derive(Default, Clone, Copy)]
pub(super) struct Functions {
    empty: u32,
    add: u32,
    has_errors: u32,
    all: u32,
    parts: u32,
    scoped_parts: u32,
    core_get: u32,
    core_set: u32,
    command_get: u32,
    command_set: u32,
}

impl Functions {
    pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>) -> Self {
        Self {
            empty: fun(rt, "Lean.MessageLog.empty"),
            add: fun(rt, "Lean.MessageLog.add"),
            has_errors: fun(rt, "Lean.MessageLog.hasErrors"),
            all: fun(rt, "Leap.allMessages"),
            parts: fun(rt, "Leap.messageParts"),
            scoped_parts: fun(rt, "Leap.scopedMessageParts"),
            core_get: fun(rt, "Leap.coreStateMessages"),
            core_set: fun(rt, "Leap.setCoreMessages"),
            command_get: fun(rt, "Leap.commandStateMessages"),
            command_set: fun(rt, "Leap.setCommandMessages"),
        }
    }
}

pub(in crate::elab) struct LeanMessage(env::State);
#[derive(Clone)]
pub(in crate::elab) struct LeanMessageLog(env::State);

/// The suspended Lean caller owns the state reference for the duration of the native call.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Caller { Core(O), Command(O) }

impl Caller {
    fn cell(self) -> O { match self { Self::Core(cell) | Self::Command(cell) => cell } }

    fn get<C: Core>(self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
        let fns = &rt.host.fns.messages;
        let get = match self { Self::Core(_) => fns.core_get, Self::Command(_) => fns.command_get };
        let state = unsafe { *cell_val(self.cell()) };
        Ok(env::State(rt.call_borrowing(get, &[state as u64])? as O))
    }

    fn set<C: Core>(self, rt: &mut Rt<MetaHost<C>>, log: LeanMessageLog) -> RuntimeResult<()> {
        let fns = &rt.host.fns.messages;
        let set = match self { Self::Core(_) => fns.core_set, Self::Command(_) => fns.command_set };
        let cell = unsafe { cell_val(self.cell()) };
        let state = unsafe { *cell };
        let updated = rt.call_borrowing(set, &[state as u64, log.0.0 as u64])? as O;
        unsafe { *cell = updated; }
        dec(state);
        Ok(())
    }
}

pub(super) struct SavedScope {
    caller: Option<Caller>,
    messages: MessageLog,
}

pub(super) fn enter<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: Caller) -> SavedScope {
    SavedScope { caller: rt.host.message_scope.replace(caller), messages: std::mem::take(&mut rt.host.elab().messages) }
}

pub(super) fn leave<C: Core>(rt: &mut Rt<MetaHost<C>>, saved: SavedScope) -> RuntimeResult<()> {
    let caller = std::mem::replace(&mut rt.host.message_scope, saved.caller).expect("suspended Lean caller");
    let messages = std::mem::replace(&mut rt.host.elab().messages, saved.messages);
    if let Some(log) = messages.lean { caller.set(rt, log)?; }
    Ok(())
}

pub(super) fn current<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
    if let Some(log) = &rt.host.elab().messages.lean { return Ok(log.0.clone()); }
    if let Some(caller) = rt.host.message_scope { return caller.get(rt); }
    Ok(env::State(rt.call(rt.host.fns.messages.empty, &[])? as O))
}

/// Expose native writes before re-entering a suspended Lean callback on its original state cell.
pub(super) fn resume_core<C: Core>(rt: &mut Rt<MetaHost<C>>, cell: O) -> RuntimeResult<env::State> {
    let caller = Caller::Core(cell);
    let initial = current(rt)?;
    if rt.host.message_scope != Some(caller) || rt.host.elab().messages.lean.is_some() {
        caller.set(rt, LeanMessageLog(initial.clone()))?;
    }
    Ok(initial)
}

pub(super) fn finish_core<C: Core>(rt: &mut Rt<MetaHost<C>>, initial: env::State, context: O, cell: O) -> RuntimeResult<()> {
    let log = Caller::Core(cell).get(rt)?;
    if log.0 != initial.0 {
        let opts = env::State(rt.call_borrowing(rt.host.fns.core_options, &[context as u64])? as O);
        let env = env::State::retain(unsafe { ctor_get(*cell_val(cell), 0) });
        install(rt, log.0, Some((env.0, opts.0)))?;
    }
    Ok(())
}

/// Run a diagnostic at its source location and keep the resulting message log and info leaves.
pub(super) fn run_frame<C: Core>(
    rt: &mut Rt<MetaHost<C>>, reference: &crate::syntax::Syntax, lctx: crate::meta::Ctx, roots: &[Expr],
    run: impl FnOnce(&mut Rt<MetaHost<C>>, O) -> RuntimeResult<u64>,
) -> RuntimeResult<env::State> {
    let caller = rt.host.sync.suspend();
    let result = (|| {
        let ref_stx = syntax::to_lean(&mut rt.host, reference);
        let spec = env::State(frame::spec(rt, frame::FrameIn { lctx, roots, ref_stx, command: false })?);
        let out = run(rt, spec.0)? as O;
        let ran = frame::finish(rt, out)?;
        match ran.result {
            Ok(value) => Ok(env::State::retain(value)),
            Err(ex) => Err(Trap(thrown_message(rt, ex))),
        }
    })();
    rt.host.sync.resume(caller);
    result
}

impl<C: Core> Elab<C> {
    /// Start the empty log of a speculative computation, including inside a Lean callback.
    pub(in crate::elab) fn isolate_messages(&mut self) -> R<()> {
        let mut log = MessageLog::default();
        let ptr = META.get();
        if !ptr.is_null() {
            let rt = unsafe { &mut (*(ptr as *mut Meta<C>)).rt };
            if std::ptr::eq(rt.host.elab, self) && rt.host.message_scope.is_some() {
                let empty = rt.call(rt.host.fns.messages.empty, &[]).map_err(|Trap(t)| crate::meta::Ex::error(t))?;
                log.lean = Some(LeanMessageLog(env::State(empty as O)));
            }
        }
        self.messages = log;
        Ok(())
    }

    /// Append the unreported warnings from an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_warning_messages(&mut self, branch: MessageLog) -> R<()> {
        if !branch.iter().any(|m| m.severity == Severity::Warning) {
            return Ok(());
        }
        if let Some(log) = &branch.lean {
            let meta = Meta::<C>::get().expect("a Lean message log belongs to a live runtime");
            let rt = &mut meta.rt;
            let caller = std::mem::replace(&mut rt.host.elab, self);
            let appended = (|| {
                let original = current(rt)?;
                let filter = fun(rt, "Lean.MessageLog.getWarningMessages");
                let warnings = env::State(rt.call_borrowing(filter, &[log.0.0 as u64])? as O);
                let append = fun(rt, "Lean.MessageLog.append");
                let merged = env::State(rt.call_borrowing(append, &[original.0 as u64, warnings.0 as u64])? as O);
                install(rt, merged.0, None)
            })();
            rt.host.elab = caller;
            appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
        } else {
            for m in branch.iter().filter(|m| m.severity == Severity::Warning) {
                self.messages.push_shared(m.clone());
            }
            Ok(())
        }
    }
}

pub(super) fn current_prim<C: Core>(rt: &mut Rt<MetaHost<C>>, _: &[u64]) -> RuntimeResult<u64> {
    Ok(current(rt)?.into_object() as u64)
}

pub(in crate::elab) fn has_errors<C: Core>(el: &Elab<C>) -> R<bool> {
    if el.messages.lean.is_some() { return Ok(el.messages.has_errors()); }
    let ptr = META.get();
    if !ptr.is_null() {
        let rt = unsafe { &mut (*(ptr as *mut Meta<C>)).rt };
        if std::ptr::eq(rt.host.elab, el) && let Some(caller) = rt.host.message_scope {
            let result = caller.get(rt).and_then(|log| rt.call_borrowing(rt.host.fns.messages.has_errors, &[log.0 as u64]));
            return result.map(|b| b != 0).map_err(|Trap(text)| crate::meta::Ex::error(text));
        }
    }
    Ok(el.messages.has_errors())
}

fn render<C: Core>(rt: &mut Rt<MetaHost<C>>, message: O, context: Option<(O, O)>) -> RuntimeResult<Rc<Message>> {
    let world = bx(0) as u64;
    let parts = match context {
        Some((env, opts)) => rt.call_borrowing(rt.host.fns.messages.scoped_parts, &[env as u64, opts as u64, message as u64, world]),
        None => rt.call_borrowing(rt.host.fns.messages.parts, &[message as u64, world]),
    }?;
    let result = env::State(parts as O);
    let (severity, line, column, text) = unsafe {
        let pos = ctor_get(result.0, 1);
        let body = ctor_get(pos, 1);
        let nat = |o: O| lean_rt::prims::num::nat_u64(o) as usize;
        (nat(ctor_get(result.0, 0)), nat(ctor_get(pos, 0)), nat(ctor_get(body, 0)), str_ref(ctor_get(body, 1)).to_owned())
    };
    let severity = match severity {
        0 => Severity::Information, 1 => Severity::Warning, 2 => Severity::Error,
        _ => return Err(Trap("invalid MessageSeverity".into())),
    };
    Ok(Rc::new(Message { severity, line, column, text, lean: Some(LeanMessage(env::State::retain(message))) }))
}

fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, log: O, context: Option<(O, O)>) -> RuntimeResult<()> {
    let objs = env::State(rt.call_borrowing(rt.host.fns.messages.all, &[log as u64])? as O);
    let known: FxHashMap<_, _> = rt.host.elab().messages.iter().filter_map(|m| {
        m.lean.as_ref().map(|l| (l.0.0, m.clone()))
    }).collect();
    let mut updated = MessageLog::default();
    for &m in boundary::objs(objs.0).iter() {
        let item = match known.get(&m) {
            Some(existing) => existing.clone(),
            None => render(rt, m, context)?,
        };
        updated.push_shared(item);
    }
    updated.lean = Some(LeanMessageLog(env::State::retain(log)));
    rt.host.elab().messages = updated;
    Ok(())
}

pub(super) fn commit_prim<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> RuntimeResult<u64> {
    // Governs only the cost of importing a new immutable value. Equal contents at two addresses
    // take the same path as a changed log and produce the same messages.
    if a[0] != a[1] { install(rt, a[1] as O, Some((a[2] as O, a[3] as O)))?; }
    Ok(bx(0) as u64)
}

pub(super) fn append<C: Core>(rt: &mut Rt<MetaHost<C>>, message: O) -> RuntimeResult<()> {
    let old = current(rt)?;
    let new = env::State(rt.call_borrowing(rt.host.fns.messages.add, &[message as u64, old.0 as u64])? as O);
    // On a callback's first write its caller can already have messages of its own.
    if rt.host.message_scope.is_some() && rt.host.elab().messages.lean.is_none() {
        return install(rt, new.0, None);
    }
    let item = render(rt, message, None)?;
    let log = &mut rt.host.elab().messages;
    log.push_shared(item);
    log.lean = Some(LeanMessageLog(new));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, syntax::{Info, Node, Syntax}};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn native_log_uses_lean_file_positions_options_and_forwarding() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            diagnostic_file(&mut el, "Diagnostic.lean", "α\nβγz").unwrap();
            let r = Syntax::with_info(Node::Atom("z".into()), Info::Synth { pos: 7, end: 8, canonical: true });
            let err = el.with_ref(&r, |_| crate::meta::err::<()>("term failed")).unwrap_err();
            el.scope.options.push(("warningAsError".into(), "true".into()));
            el.with_ref(&r, |el| el.log_at(&Syntax::missing(), Severity::Warning, "warning".into())).unwrap();

            let rt = &mut Meta::<Native>::get().unwrap().rt;
            let previous = std::mem::replace(&mut rt.host.elab, &mut el);
            let spec = env::State(frame::spec(rt, frame::FrameIn {
                lctx: crate::meta::Ctx(0), roots: &[], ref_stx: bx(0), command: false,
            }).unwrap());
            let init = fun(rt, "Leap.FrameSpec.coreState");
            let state = rt.call_borrowing(init, &[spec.0 as u64, bx(0) as u64]).unwrap() as O;
            let cell = env::State(unsafe { alloc_cell(REF, state, bx(0)) });
            let caller = Caller::Core(cell.0);
            let before = current(rt).unwrap();
            let saved = enter(rt, caller);
            assert_eq!(current(rt).unwrap().0, before.0);
            assert!(el.has_errors().unwrap());
            let unreported = fun(rt, "Lean.MessageLog.toArray");
            let rows = env::State(rt.call_borrowing(unreported, &[before.0 as u64]).unwrap() as O);
            assert_eq!(unsafe { array_size(rows.0) }, 1);

            let checkpoint = el.save_elab();
            let mark = fun(rt, "Lean.MessageLog.markAllReported");
            let reported = env::State(rt.call_borrowing(mark, &[before.0 as u64]).unwrap() as O);
            install(rt, reported.0, None).unwrap();
            assert!(el.has_errors().unwrap());
            let now = current(rt).unwrap();
            let rows = env::State(rt.call_borrowing(unreported, &[now.0 as u64]).unwrap() as O);
            assert_eq!(unsafe { array_size(rows.0) }, 0);
            let empty = env::State(rt.call(rt.host.fns.messages.empty, &[]).unwrap() as O);
            install(rt, empty.0, None).unwrap();
            assert!(!el.has_errors().unwrap());
            el.restore_elab(&checkpoint);
            assert_eq!(current(rt).unwrap().0, before.0);
            el.log_exception(&err).unwrap();
            let after = current(rt).unwrap();
            leave(rt, saved).unwrap();
            assert_eq!(caller.get(rt).unwrap().0, after.0);
            assert_eq!(current(rt).unwrap().0, before.0);

            install(rt, after.0, None).unwrap();
            rt.host.elab = previous;
            assert_eq!(el.command_logged_errors(), ["warning", "term failed"]);
            assert_eq!(el.take_module_messages(), ["2:2: error: warning", "2:2: error: term failed"]);
        }).unwrap().join().unwrap();
    }
}
