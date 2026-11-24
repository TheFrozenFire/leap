//! Native work Lean code enters (a callback from `CoreM`, a command Lean code elaborates natively, the auxiliary
//! declarations a command's Lean code reaches) takes its records in an environment layer of its own
//! (`crate::record::RecordLayer`). When the work returns, the layer is bound to the constants epoch at which the Lean
//! caller's environment holds its records, as Lean's environment holds the entries Lean code adds. When Lean code
//! goes back to an environment that does not see that epoch (`withoutModifyingEnv`, a restored state, a failed
//! branch), the layer's records leave the module's records, the records log and the extension states built from it,
//! and the engine's entries in force, the native scopes' local entries (`crate::elab::local_entries`), and the
//! syntax it declared (`Elab::drop_syntax_layers`: native macros, the parser state's entries), as the layer's
//! constants leave the environment.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use crate::core::Core;
use crate::record::RecordLayer;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::O;

type H<C> = MetaHost<C>;

/// A layer native work entered, with the layers it replaced and the record logs' revision then.
pub(super) struct Entered {
    layer: RecordLayer,
    entries: (RecordLayer, bool),
    engine: (RecordLayer, bool),
    revision: usize,
}

/// A layer native work took records in, and the record logs' revision before it.
pub(super) struct Taken {
    pub layer: RecordLayer,
    revision: usize,
}

/// Take the records of native work Lean code entered in a layer of their own.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>) -> Entered {
    let layer = env::new_record_layer(rt);
    let e = rt.elab();
    let entries = e.effects.entries.enter_layer(layer);
    let engine = e.m.enter_record_layer(layer);
    Entered { layer, entries, engine, revision: super::record_revision() }
}

/// Go back to the layers `enter` replaced: the layer entered, when it took a record.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) -> Option<Taken> {
    let e = rt.elab();
    let entries = e.effects.entries.leave_layer(entered.entries);
    let engine = e.m.leave_record_layer(entered.engine);
    (entries || engine).then_some(Taken { layer: entered.layer, revision: entered.revision })
}

/// The records of layer `taken` in the Lean environments at constants epoch `epoch` and in the environment of the
/// state reference `state_ref` (a `Core.State`'s or a `Command.State`'s), whose version holds the states that took
/// them (`env::hold_records`): an environment Lean code keeps from it (a message's) sees them after Lean code goes back
/// to an earlier one and they leave the module's states, as it sees the work's constants.
pub(super) fn bind<C: Core>(rt: &mut Rt<H<C>>, taken: Taken, epoch: usize, state_ref: O) -> lean_rt::interp::R<()> {
    env::bind_record_layer_at(rt, taken.layer, epoch);
    env::hold_records(rt, state_ref, taken.revision)
}

/// Go back to the layers `enter` replaced, the records of the layer entered in the environment of the Lean caller
/// with the Core state reference `state_ref` from now on (`bind`).
pub(super) fn leave_into<C: Core>(rt: &mut Rt<H<C>>, entered: Entered, state_ref: O) -> lean_rt::interp::R<()> {
    match leave(rt, entered) {
        Some(taken) => {
            let epoch = env::record_layer_epoch(rt, state_ref);
            bind(rt, taken, epoch, state_ref)
        }
        None => Ok(()),
    }
}

/// Drop the records of the layers bound after constants epoch `epoch0` that environment `env` (borrowed) does not see.
pub(super) fn drop_unseen<C: Core>(rt: &mut Rt<H<C>>, epoch0: usize, env: O) -> Result<(), String> {
    let layers = env::unseen_record_layers(rt, epoch0, env);
    if layers.is_empty() {
        return Ok(());
    }
    let dropped = |layer: RecordLayer| layers.contains(&layer);
    let e = rt.elab();
    e.effects.entries.drop_layers(&dropped);
    e.m.drop_record_layers(&dropped);
    e.drop_scope_layers(&dropped);
    e.drop_syntax_layers(&dropped)?;
    let module = e.m.st_ref().names.display(e.module).to_string();
    let removed = super::drop_logged(&module, &dropped);
    env::restore_layered_states(rt, &removed).map_err(|Trap(t)| t)
}
