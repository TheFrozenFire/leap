//! The records the engine takes in force by the environment layer that took them (`crate::record::RecordLayer`).
//! When Lean code drops a layer's environment, the layer's records leave the engine's entries as they leave the
//! module's: the entries go back to those before the first record a Lean layer took at the overlay depth, and the
//! records taken since that stay are taken again. Lean code drops a layer only within the native work that
//! entered the innermost open overlay (each entry from Lean code first drops what its environment does not see),
//! so the innermost overlay's journal holds the dropped records.
use super::Meta;
use crate::record::{MODULE_LAYER, Record, RecordLayer};
use std::rc::Rc;

/// The engine's entries before the first record a Lean environment layer took at overlay depth `depth`, and every
/// change to them at that depth since, with its layer.
#[derive(Clone)]
pub struct EntryJournal {
    depth: usize,
    base: Rc<super::localinst::EntriesSnapshot>,
    takes: im::Vector<(RecordLayer, Take)>,
}

/// A change to the engine's entries: a record (`add_held_entry`), a local simp record down to the scope at a depth
/// (`Core::add_local_simp_entry`), a simp set's local erasure of a declaration (`Core::erase_simp`), the end of the
/// local simp entries from a depth on (`Core::leave_local_simp_scope`).
#[derive(Clone)]
pub enum Take {
    Entry(Record),
    LocalSimp(Record, usize),
    EraseSimp { set: crate::name::Name, decl: crate::name::Name, depth: usize },
    LeaveSimpScope(usize),
}

impl Meta {
    /// Take records in `layer` from now on: the layer before and whether it had taken a record, for
    /// `leave_record_layer`.
    pub fn enter_record_layer(&mut self, layer: RecordLayer) -> (RecordLayer, bool) {
        (std::mem::replace(&mut self.record_layer, layer), std::mem::replace(&mut self.layer_used, false))
    }

    /// Go back to the layer `enter_record_layer` left: whether the layer it entered took a record.
    pub fn leave_record_layer(&mut self, outer: (RecordLayer, bool)) -> bool {
        self.record_layer = outer.0;
        std::mem::replace(&mut self.layer_used, outer.1)
    }

    /// The layer the native scope's local entries are taken in (`crate::elab::local_entries`): the current one, which
    /// has taken an entry once a Lean layer.
    pub fn local_entry_layer(&mut self) -> RecordLayer {
        if self.record_layer != MODULE_LAYER {
            self.layer_used = true;
        }
        self.record_layer
    }

    /// Take record `r` of layer `layer` in force.
    pub(crate) fn take_entry(&mut self, layer: RecordLayer, r: &Record) {
        self.take(layer, Take::Entry(r.clone()));
    }

    /// Make change `t` of layer `layer` to the entries, journaled at the overlay depth once a Lean layer has made one
    /// there: whether it changed them.
    pub(crate) fn take(&mut self, layer: RecordLayer, t: Take) -> bool {
        let depth = self.overlay_entries.len();
        let journaled = self.entry_journals.last().is_some_and(|j| j.depth == depth);
        if layer != MODULE_LAYER {
            if layer == self.record_layer {
                self.layer_used = true;
            }
            if !journaled {
                let base = Rc::new(self.save_entries());
                self.entry_journals.push(EntryJournal { depth, base, takes: im::Vector::new() });
            }
        }
        let changed = self.apply_take(&t);
        if journaled || layer != MODULE_LAYER {
            self.entry_journals.last_mut().expect("the overlay depth's journal").takes.push_back((layer, t));
        }
        changed
    }

    fn apply_take(&mut self, t: &Take) -> bool {
        match t {
            Take::Entry(r) => {
                self.apply_entry(r);
                true
            }
            &Take::LocalSimp(ref r, depth) => {
                let modules = self.modules.as_ref().expect("local simp outside a module");
                let module = modules.current.expect("local simp outside a module");
                self.environment_generation += 1;
                self.info.apply_record(&mut self.st.names, r, module, Some(depth));
                true
            }
            &Take::EraseSimp { set, decl, depth } => {
                let Some(origins) = crate::core::Core::simp_set(self, set).and_then(|s| s.erase_origins(decl)) else { return false };
                let module = self.modules.as_ref().and_then(|modules| modules.current).unwrap_or(crate::info::ALWAYS);
                self.environment_generation += 1;
                self.info.erase_simp(set, depth, module, origins);
                true
            }
            &Take::LeaveSimpScope(depth) => {
                self.environment_generation += 1;
                self.info.leave_local_simp_scope(depth);
                true
            }
        }
    }

    /// The overlays deeper than `depth` ended: their journals go with their entries.
    pub(crate) fn close_entry_journals(&mut self, depth: usize) {
        if self.entry_journals.last().is_some_and(|j| j.depth > depth) {
            self.entry_journals.retain(|j| j.depth <= depth);
        }
    }

    /// Take out the records of the layers `dropped` says Lean code dropped with their environments.
    pub fn drop_record_layers(&mut self, dropped: &impl Fn(RecordLayer) -> bool) {
        for added in &mut self.overlay_entries {
            added.retain(|(layer, _)| !dropped(*layer));
        }
        let depth = self.overlay_entries.len();
        debug_assert!(self.entry_journals.iter().filter(|j| j.depth < depth).all(|j| !j.takes.iter().any(|(l, _)| dropped(*l))),
            "a dropped layer's records outside the innermost overlay");
        let Some(journal) = self.entry_journals.last().filter(|j| j.depth == depth && j.takes.iter().any(|(l, _)| dropped(*l))) else {
            return;
        };
        let (base, takes) = (journal.base.clone(), journal.takes.clone());
        // The instance scope in force stays: the base's entries come back under it.
        let scope = self.local.scope.clone();
        self.restore_entries((*base).clone());
        let kept: im::Vector<_> = takes.into_iter().filter(|(layer, _)| !dropped(*layer)).collect();
        for (_, t) in &kept {
            self.apply_take(t);
        }
        self.set_instance_scope(&scope);
        self.unification_hints_changed();
        self.environment_generation += 1;
        self.entry_journals.last_mut().expect("the overlay depth's journal").takes = kept;
    }

    /// The records taken so far are the module's: no Lean environment layer drops them any more.
    pub fn settle_record_layers(&mut self) {
        if !self.entry_journals.is_empty() {
            self.entry_journals = Default::default();
        }
    }
}
