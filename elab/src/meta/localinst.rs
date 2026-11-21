//! Local instances (Lean's `addInstance … .local prio`, from `attribute [local instance]` and `classical`): entries
//! of the instance index while their scope lasts, ranked by priority with the environment's. Each is inserted
//! after the entries the index already has, at the leaf of its keys (Lean's `mkInstanceKey`), so the candidates of
//! a goal come in Lean's order. As in `DiscrTree.insertCore`, a constant already visible as an instance is not
//! inserted again and keeps its own priority. A scope's entries are the last ones of `Info::instances`, removed
//! when the next scope is set.
use super::discr::Key;
use super::{MKind, Meta, Transparency as T};
use crate::expr::E;
use crate::name::Name;
use rustc_hash::FxHashMap;

#[derive(Clone, Default)]
pub struct LocalInsts {
    /// The number of the environment's instances: the entries after them are the scope's.
    pub(super) base: usize,
    /// The keys of each of the scope's entries.
    pub(super) entries: Vec<Vec<Key>>,
    /// The local instances in force: those `set_local_instances` last put in, none once they are taken out.
    pub(super) applied: Vec<(Name, u32)>,
    /// The instance entries of each constant among the environment's.
    by_name: im::HashMap<Name, Vec<u32>, rustc_hash::FxBuildHasher>,
    /// The keys and class of a constant as an instance, `None` when its type is not a class; they depend only on
    /// its type.
    keys: FxHashMap<Name, Option<(Vec<Key>, Name)>>,
}

impl Meta {
    pub(super) fn prepare_local_instances(&mut self, registered: usize) {
        for i in self.local.base..registered {
            let e = &self.info.instances[i];
            self.local.by_name.entry(e.name).or_default().push(i as u32);
        }
        self.local.base = registered;
    }

    /// Replace the scope's local instances by `local`, with their priorities, in order.
    pub(super) fn set_local_instances(&mut self, local: &[(Name, u32)]) {
        self.local.applied = local.to_vec();
        if !self.local.entries.is_empty() { self.entries_changed(); }
        while let Some(keys) = self.local.entries.pop() {
            let i = self.info.instances.len() - 1;
            self.inst_trie.pop(&keys, i as u32);
            self.info.instances.pop();
            self.pop_instance_lparams();
        }
        for &(n, prio) in local {
            if self.instance_visible(n) {
                continue;
            }
            let Some((keys, class)) = self.local_instance_keys(n) else { continue };
            if self.env.get(n).is_none() { continue }
            let saved = self.save();
            let lctx = self.lctx;
            self.enter_depth();
            let order = self.compute_synth_order(n, false, false);
            self.exit_depth();
            self.lctx = lctx;
            self.restore(saved);
            let Ok(super::synth_order::SynthOrder::Ready { order, .. }) = order else { continue };
            let synth_order = std::rc::Rc::new(order);
            let i = self.info.instances.len() as u32;
            self.info.instances.push(crate::info::InstEntry { name: n, class, prio, synth_order, scope: None, module: crate::info::ALWAYS });
            self.push_instance_lparams(n);
            self.inst_trie.insert(&keys, i);
            self.local.entries.push(keys);
            self.note_instance_name(n);
            self.entries_changed();
        }
    }

    /// Whether `n` is an entry of the instance index that the current scope sees.
    fn instance_visible(&self, n: Name) -> bool {
        let env = self.local.by_name.get(&n).is_some_and(|is| {
            is.iter().any(|&i| self.info.instances[i as usize].scope.is_none_or(|ns| self.active_ns.contains(&ns)))
        });
        env || self.info.instances.iter().skip(self.local.base).any(|e| e.name == n)
    }

    /// `mkInstanceKey`: the keys of `n`'s type with its binders as fresh metavariables, at reducible transparency.
    /// The metavariables are made and dropped here, with the epochs moved on, and no query is logged: the state the
    /// declaration sees is unchanged.
    fn local_instance_keys(&mut self, n: Name) -> Option<(Vec<Key>, Name)> {
        if let Some(k) = self.local.keys.get(&n) {
            return k.clone();
        }
        let ty = self.env.get(n)?.ty;
        let (nm, nl, lctx) = (self.mvars.len(), self.lmvars.len(), self.lctx);
        let user_names = self.user_names.clone();
        self.qdepth += 1;
        let r = self.with_transparency(T::Reducible, |m| {
            let mut t = ty;
            loop {
                if !matches!(m.st.get(t), E::Pi(..)) {
                    t = m.whnf(t);
                }
                let E::Pi(_, _, d, b) = m.st.get(t) else { break };
                let x = m.new_mvar_in(d, lctx, MKind::Natural, Name::ANON);
                t = m.st.instantiate1(b, x);
            }
            let class = m.is_class(t)?;
            Some((m.dt_path(t).ok()?, class))
        });
        self.qdepth -= 1;
        self.mvars.truncate(nm);
        self.user_names = user_names;
        self.massign.truncate(nm);
        self.lmvars.truncate(nl);
        self.lassign.truncate(nl);
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.local.keys.insert(n, r.clone());
        r
    }
}


impl LocalInsts {
    pub(super) fn environment(&self) -> Self {
        Self { base: self.base, entries: self.entries.clone(), by_name: self.by_name.clone(), ..Self::default() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Const, Env, Kind, Store}, info::{ClassInfo, Info, InstEntry, ALWAYS}};

    #[test]
    fn candidate_cache_tracks_locals_shadowed_by_active_scoped_instances() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let class = m.st.names.of("Class");
        let instance = m.st.names.of("instance");
        let namespace = m.st.names.of("Scoped");
        let sort = m.st.prop();
        let ty = m.st.cnst(class, &[]);
        for (name, ty) in [(class, sort), (instance, ty)] {
            m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        }
        m.info.classes.insert(class, ClassInfo::default());
        m.info.instances.push(InstEntry { name: instance, class, prio: 1000,
            synth_order: Default::default(), scope: Some(namespace), module: ALWAYS });
        m.inst_trie.insert(&[Key::Const(class, 0)], 0);
        m.prepare_instance_indexes();
        m.set_scope(&[], &[(instance, 1000)], &[]);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
        assert_eq!(m.info.instances.len(), 2);
        let saved = m.save_entries();
        m.restore_entries(saved);
        assert_eq!(m.local.base, 1);
        assert_eq!(m.local.by_name[&instance], [0]);
        m.set_scope(&[namespace], &[(instance, 1000)], &[]);
        assert_eq!(m.info.instances.len(), 1);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
        m.set_scope(&[], &[(instance, 1000)], &[]);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
    }

    /// A class `Class : Prop` with instances `names` (axioms of it), indexed.
    fn class_with_instances(names: &[&str]) -> (Meta, crate::expr::Expr) {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let class = m.st.names.of("Class");
        let sort = m.st.prop();
        let ty = m.st.cnst(class, &[]);
        m.env.push(Const { name: class, lparams: vec![], ty: sort, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, ClassInfo::default());
        for n in names { add_instance(&mut m, n); }
        m.prepare_instance_indexes();
        (m, ty)
    }

    fn add_instance(m: &mut Meta, n: &str) {
        let class = m.st.names.of("Class");
        let name = m.st.names.of(n);
        let ty = m.st.cnst(class, &[]);
        m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        let i = m.info.instances.len() as u32;
        m.info.instances.push(InstEntry { name, class, prio: 1000, synth_order: Default::default(), scope: None, module: ALWAYS });
        m.inst_trie.insert(&[Key::Const(class, 0)], i);
    }

    #[test]
    fn an_instance_added_while_entered_is_gone_after_the_restore() {
        let (mut m, ty) = class_with_instances(&[]);
        assert_eq!(m.get_instances(ty).unwrap().len(), 0);
        let saved = m.save_entries();
        add_instance(&mut m, "entered");
        // As `add_held_entry` does for an instance record.
        m.prepare_instance_indexes();
        m.xcache.clear_answers();
        m.xcands.clear();
        m.synth.clear_scope_caches();
        // Synthesis while entered finds the instance, and caches its candidates.
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
        m.restore_entries(saved);
        // After the restore neither the instance nor a candidate list cached with it is found.
        let hits = m.xcands.hits;
        assert_eq!(m.get_instances(ty).unwrap().len(), 0);
        assert_eq!(m.xcands.hits, hits, "a candidate list cached while entered was reused after the restore");
        assert_eq!(m.info.instances.len(), 0);
    }
}

/// The engine's environment entries `Meta::save_entries` saved: its records' effects on `Info` and the instance
/// index, with the local instances in force then.
pub struct EntriesSnapshot {
    info: crate::info::Info,
    inst_trie: super::discr::Trie,
    entries: Vec<Vec<Key>>,
    applied: Vec<(Name, u32)>,
    base: usize,
    by_name: im::HashMap<Name, Vec<u32>, rustc_hash::FxBuildHasher>,
    lparams: usize,
}

impl Meta {
    /// Save the environment's entries, before records that last only until `restore_entries`.
    pub fn save_entries(&mut self) -> EntriesSnapshot {
        EntriesSnapshot {
            info: self.info.clone(),
            inst_trie: self.inst_trie.clone(),
            entries: self.local.entries.clone(),
            applied: self.local.applied.clone(),
            base: self.local.base,
            by_name: self.local.by_name.clone(),
            lparams: self.instance_lparams_len(),
        }
    }

    /// Go back to the entries `save_entries` saved, its local instances in force again.
    pub fn restore_entries(&mut self, saved: EntriesSnapshot) {
        self.entries_changed();
        self.info.restore(saved.info);
        self.inst_trie = saved.inst_trie;
        self.local.entries = saved.entries;
        self.local.applied = saved.applied;
        self.local.base = saved.base;
        self.local.by_name = saved.by_name;
        self.truncate_instance_lparams(saved.lparams);
        self.prepare_instance_indexes();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.synth.clear_scope_caches();
    }
}
