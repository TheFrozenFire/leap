//! Unification hints in the last resort of definitional equality.
use super::{Ex, Meta, MKind, R, Transparency, defeq::Cfg, discr::{Key, Trie, parse_key}};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::info::{UnificationHintAction, UnificationHintEntry, UnificationHintScope, UnificationHintView};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

/// The caller's active hints at the point where its environment came into force.
pub(crate) struct Overlay {
    entries: Vec<(Name, Vec<Key>)>,
    active: Vec<Name>,
    persistent: usize,
    scope: Vec<UnificationHintScope>,
}

#[derive(Default)]
pub(super) struct Index {
    generation: Option<u64>,
    trie: Trie,
    names: Rc<Vec<Name>>,
    entries: im::Vector<UnificationHintEntry>,
    scope: Vec<UnificationHintScope>,
    overlay: Option<Rc<Overlay>>,
}

impl Index {
    fn new(
        generation: u64, entries: &im::Vector<UnificationHintEntry>, scope: &[UnificationHintScope],
        overlay: Option<Rc<Overlay>>,
    ) -> Self {
        let mut index = Self {
            generation: Some(generation), entries: entries.clone(), scope: scope.to_vec(), overlay: overlay.clone(),
            ..Self::default()
        };
        let mut seen = FxHashSet::default();
        let names = Rc::get_mut(&mut index.names).unwrap();
        let mut insert = |name: Name, keys: &[Key]| {
            if seen.insert((name, keys.to_vec())) {
                index.trie.insert(keys, names.len() as u32);
                names.push(name);
            }
        };
        let mut active = FxHashSet::default();
        let (start, scope) = if let Some(overlay) = &overlay {
            active.extend(overlay.active.iter().copied());
            for (name, keys) in &overlay.entries {
                insert(*name, keys);
            }
            let common = scope.iter().zip(&overlay.scope).take_while(|(a, b)| a == b).count();
            (overlay.persistent, &scope[common..])
        } else {
            (0, scope)
        };
        let mut scoped: FxHashMap<Name, Vec<&UnificationHintEntry>> = FxHashMap::default();
        let mut pending = entries.iter().enumerate().peekable();
        for event in scope.iter().map(Some).chain(std::iter::once(None)) {
            let after = event.map_or(entries.len(), |event| event.after);
            while let Some((i, entry)) = pending.peek().copied() {
                if i >= after { break; }
                pending.next();
                if let Some(ns) = entry.scope {
                    scoped.entry(ns).or_default().push(entry);
                    if !active.contains(&ns) { continue; }
                }
                if i >= start { insert(entry.name, &entry.keys); }
            }
            match event.map(|event| &event.action) {
                Some(UnificationHintAction::Open(ns)) if active.insert(*ns) => {
                    for entry in scoped.get(ns).into_iter().flatten() {
                        insert(entry.name, &entry.keys);
                    }
                }
                Some(UnificationHintAction::Local(name, keys)) => insert(*name, keys),
                _ => {}
            }
        }
        index
    }
}

struct Hint {
    lhs: Expr,
    rhs: Expr,
    constraints: Vec<(Expr, Expr)>,
}

impl Meta {
    pub(crate) fn enter_hint_overlay(&mut self, view: &UnificationHintView) {
        let entries = view.entries.iter().map(|(name, keys)| {
            let keys = keys.iter().map(|s| parse_key(&mut self.st.names, &mut self.info.big_lits, s)).collect();
            (*name, keys)
        }).collect();
        self.restore_hint_overlay(Some(Rc::new(Overlay {
            entries, active: view.active.clone(), persistent: self.info.unification_hints.entries.len(),
            scope: self.unification_hint_scope.clone(),
        })));
    }

    pub(crate) fn restore_hint_overlay(&mut self, overlay: Option<Rc<Overlay>>) {
        let same = match (&self.hint_overlay, &overlay) {
            (None, None) => true,
            (Some(old), Some(new)) => Rc::ptr_eq(old, new),
            _ => false,
        };
        if !same {
            self.hint_overlay = overlay;
            self.environment_generation += 1;
            self.unification_hints_changed();
        }
    }

    pub(crate) fn unification_hints_changed(&mut self) {
        self.caches.whnf.clear();
        self.caches.matcher.clear();
        self.caches.dt_key.clear();
        self.caches.defeq.clear();
        self.caches.binding.clear();
        self.whnf_memo = super::empty_whnf_memo();
        self.dq.transient.clear();
        self.xcache.clear_answers();
        self.synth.cache.clear();
    }

    pub(super) fn try_unification_hints(&mut self, t: Expr, s: Expr) -> R<bool> {
        if matches!(self.st.get(t), E::MVar(_)) {
            return Ok(false);
        }
        if self.hint_index.generation != Some(self.environment_generation) {
            let entries = &self.info.unification_hints.entries;
            let same_overlay = match (&self.hint_index.overlay, &self.hint_overlay) {
                (None, None) => true,
                (Some(old), Some(new)) => Rc::ptr_eq(old, new),
                _ => false,
            };
            if self.hint_index.entries.ptr_eq(entries) && self.hint_index.scope == self.unification_hint_scope && same_overlay {
                self.hint_index.generation = Some(self.environment_generation);
            } else {
                self.hint_index = Index::new(
                    self.environment_generation, entries, &self.unification_hint_scope, self.hint_overlay.clone(),
                );
            }
        }
        if self.hint_index.names.is_empty() {
            return Ok(false);
        }
        let trie = self.hint_index.trie.clone();
        let names = self.hint_index.names.clone();
        let matches = self.with_hint_discr_config(|m| m.dt_get_match(&trie, t))?;
        for i in matches {
            let name = names[i as usize];
            if self.checkpoint_defeq(true, |m| m.try_unification_hint(name, t, s))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn try_unification_hint(&mut self, name: Name, t: Expr, s: Expr) -> R<bool> {
        let Some(c) = self.find(name) else { return Ok(false) };
        let num_levels = c.lparams.len();
        let levels: Vec<_> = (0..num_levels).map(|_| self.new_lmvar()).collect();
        let levels = self.st.lv.list(&levels);
        let Some(body) = self.instantiate_value(name, levels) else { return Ok(false) };
        let (body, insts) = self.hint_telescope(body);
        let Some(hint) = self.decode_unification_hint(body) else { return Ok(false) };
        let old = std::mem::replace(&mut self.cfg.no_unification_hints, true);
        let matched: R<bool> = self.with_transparency(Transparency::Reducible, |m| {
            Ok(m.defeq(hint.lhs, t)? && m.defeq(hint.rhs, s)?)
        });
        self.cfg.no_unification_hints = old;
        if !matched? {
            return Ok(false);
        }
        for (lhs, rhs) in hint.constraints {
            if !self.defeq(lhs, rhs)? {
                return Ok(false);
            }
        }
        for inst in insts {
            let ty = self.infer(inst)?;
            let value = match self.synth_instance(ty) {
                Ok(Some(value)) => value,
                Ok(None) | Err(Ex::Stuck) => return Ok(false),
                Err(e) => return Err(e),
            };
            if !self.is_def_eq(inst, value)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn unification_hint_keys(&mut self, name: Name) -> R<Vec<Key>> {
        self.new_depth(|m| {
            let Some(value) = m.find(name).and_then(crate::env::Const::value) else {
                return super::err("invalid unification hint, it must be a definition");
            };
            let (body, _) = m.hint_telescope(value);
            let Some(hint) = m.decode_unification_hint(body) else {
                return super::err("invalid unification hint constraint");
            };
            m.with_hint_discr_config(|m| m.dt_path(hint.lhs))
        })
    }

    fn with_hint_discr_config<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let cfg = Cfg { proj_none: true, no_iota: true, ..Cfg::default() };
        let old_cfg = std::mem::replace(&mut self.cfg, cfg);
        let at_matcher = std::mem::replace(&mut self.at_matcher, false);
        let result = self.with_eta_struct(true, |m| m.with_zeta_delta(true, FxHashSet::default(), f));
        self.at_matcher = at_matcher;
        self.cfg = old_cfg;
        result
    }

    fn hint_telescope(&mut self, mut body: Expr) -> (Expr, Vec<Expr>) {
        let mut vars = Vec::new();
        let mut insts = Vec::new();
        while let E::Lam(n, bi, dom, rest) = self.st.get(body) {
            let dom = self.st.instantiate_rev(dom, &vars);
            let var = self.new_mvar_named(dom, MKind::Natural, n);
            vars.push(var);
            if bi == BI::Inst {
                insts.push(var);
            }
            body = rest;
        }
        (self.st.instantiate_rev(body, &vars), insts)
    }

    fn decode_unification_hint(&self, mut body: Expr) -> Option<Hint> {
        let eq_args = |e| {
            let (head, args) = self.st.app_args(e);
            match args[..] {
                [_, lhs, rhs] if self.st.const_name(head) == Some(self.k.eq) => Some((lhs, rhs)),
                _ => None,
            }
        };
        let mut constraints = Vec::new();
        while let E::Pi(_, _, dom, rest) = self.st.get(body) {
            if self.st.ex.lbr(rest) != 0 {
                return None;
            }
            constraints.push(eq_args(dom)?);
            body = rest;
        }
        let (lhs, rhs) = eq_args(body)?;
        Some(Hint { lhs, rhs, constraints })
    }
}
