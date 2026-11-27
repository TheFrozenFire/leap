//! Native work Lean code enters (a callback from `CoreM`, a command Lean code elaborates natively, the auxiliary
//! declarations a command's Lean code reaches) takes its records in an environment layer of its own
//! (`crate::record::RecordLayer`). When the work returns, the layer is bound to the constants epoch at which the Lean
//! caller's environment holds its records, as Lean's environment holds the entries Lean code adds. When Lean code
//! goes back to an environment that does not see that epoch (`withoutModifyingEnv`, a restored state, a failed
//! branch), the layer's records leave the module's records, the records log and the extension states built from it,
//! and the engine's entries in force, the native scopes' local entries (`crate::elab::local_entries`), and the
//! syntax it declared (`Elab::drop_syntax_layers`: native macros, the parser state's entries), as the layer's
//! constants leave the environment. The environments that saw them keep reading them (`env::retire_dropped`), as they
//! keep the constants they saw.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use crate::core::Core;
use crate::record::RecordLayer;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{O, cell_val, ctor_get};

type H<C> = MetaHost<C>;

/// A layer native work entered, with the layers it replaced.
pub(super) struct Entered {
    layer: RecordLayer,
    entries: (RecordLayer, bool),
    engine: (RecordLayer, bool),
}

/// Drop the record layers the Lean caller's Core state no longer sees.
pub(super) fn prepare_caller<C: Core>(rt: &mut Rt<H<C>>, state: O) -> R<bool> {
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    if !env::engine_environment(env) {
        return Ok(false);
    }
    drop_unseen(rt, env, Discard::Caller(state)).map_err(Trap)?;
    Ok(true)
}

/// Take the records of native work Lean code entered in a layer of their own.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>) -> Entered {
    let layer = env::new_record_layer(rt);
    let e = rt.elab();
    let entries = e.effects.entries.enter_layer(layer);
    let engine = e.m.enter_record_layer(layer);
    Entered { layer, entries, engine }
}

/// Go back to the layers `enter` replaced: the layer entered, when it took a record.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) -> Option<RecordLayer> {
    let e = rt.elab();
    let entries = e.effects.entries.leave_layer(entered.entries);
    let engine = e.m.leave_record_layer(entered.engine);
    (entries || engine).then_some(entered.layer)
}

/// Go back to the layers `enter` replaced, the records of the layer entered in the environment of the Lean caller
/// with the Core state reference `state_ref` from now on.
pub(super) fn leave_into<C: Core>(rt: &mut Rt<H<C>>, entered: Entered, state_ref: O) {
    if let Some(layer) = leave(rt, entered) {
        env::bind_record_layer(rt, layer, state_ref);
    }
}

pub(super) enum Discard {
    /// A writable frame is selecting the environment it leaves.
    After(usize),
    /// A callback may read a saved environment in its own Core state. It can discard only its own state's records.
    Caller(O),
}

/// Drop the records of the selected layers that environment `env` (borrowed) does not see.
pub(super) fn drop_unseen<C: Core>(rt: &mut Rt<H<C>>, env: O, scope: Discard) -> Result<(), String> {
    let layers = env::unseen_record_layers(rt, env, scope);
    if layers.is_empty() {
        return Ok(());
    }
    let dropped = |layer: RecordLayer| layers.iter().any(|&(l, _)| l == layer);
    let e = rt.elab();
    e.effects.entries.drop_layers(&dropped);
    e.new_entries.drop_layers(&dropped);
    e.m.drop_record_layers(&dropped);
    e.drop_aux_registration_layers(&dropped);
    e.drop_scope_layers(&dropped);
    e.drop_syntax_layers(&dropped)?;
    let module = e.m.st_ref().names.display(e.module).to_string();
    let removed = super::drop_logged(&module, &dropped);
    env::restore_layered_states(rt, &removed);
    env::retire_dropped(rt, removed, &layers, env);
    Ok(())
}
