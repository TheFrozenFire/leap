//! Unification hints in the last resort of definitional equality.
use super::{Ex, Meta, MKind, R, Transparency, defeq::Cfg, discr::{Key, Trie}};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::info::{UnificationHintAction, UnificationHintEntry, UnificationHintScope};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

#[derive(Default)]
pub(super) struct Index {
    generation: Option<u64>,
    trie: Trie,
    names: Rc<Vec<Name>>,
}

impl Index {
    fn new(generation: u64, entries: &im::Vector<UnificationHintEntry>, scope: &[UnificationHintScope]) -> Self {
        let mut index = Self { generation: Some(generation), ..Self::default() };
        let mut seen = FxHashSet::default();
        let names = Rc::get_mut(&mut index.names).unwrap();
        let mut insert = |name: Name, keys: &[Key]| {
            if seen.insert((name, keys.to_vec())) {
                index.trie.insert(keys, names.len() as u32);
                names.push(name);
            }
        };
        let mut active = FxHashSet::default();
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
                insert(entry.name, &entry.keys);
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

fn hint_discr_config() -> Cfg {
    Cfg { proj_none: true, no_iota: true, ..Cfg::default() }
}

struct Hint {
    lhs: Expr,
    rhs: Expr,
    constraints: Vec<(Expr, Expr)>,
}

impl Meta {
    pub(super) fn try_unification_hints(&mut self, t: Expr, s: Expr) -> R<bool> {
        if matches!(self.st.get(t), E::MVar(_)) {
            return Ok(false);
        }
        if self.hint_index.generation != Some(self.environment_generation) {
            self.hint_index = Index::new(
                self.environment_generation, &self.info.unification_hints.entries, &self.unification_hint_scope,
            );
        }
        if self.hint_index.names.is_empty() {
            return Ok(false);
        }
        let trie = self.hint_index.trie.clone();
        let names = self.hint_index.names.clone();
        let old = std::mem::replace(&mut self.cfg, hint_discr_config());
        let matches = self.dt_get_match(&trie, t);
        self.cfg = old;
        for i in matches? {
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
            let old = std::mem::replace(&mut m.cfg, hint_discr_config());
            let keys = m.dt_path(hint.lhs);
            m.cfg = old;
            keys
        })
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
