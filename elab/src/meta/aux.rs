//! Auxiliary constants in declaration order, indexed by name. A later declaration of the same name shadows
//! its earlier entry, as when a recursive definition replaces its provisional axiom. A forgotten constant (Lean code
//! dropped it with its environment) keeps its entries, so that lengths taken before stay valid, but no lookup finds
//! them.
use crate::{env::{Const, Kind, Store}, modules::Exported, name::Name};
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, rc::Rc};

#[derive(Clone)]
pub(super) struct Entry {
    pub(super) constant: Const,
    pub(super) exported: Exported,
    axiom: OnceCell<Box<Const>>,
    forgotten: bool,
}

impl Entry {
    pub(super) fn get(&self, exporting: bool) -> Option<&Const> {
        if !exporting {
            return Some(&self.constant);
        }
        match self.exported {
            Exported::AsIs => Some(&self.constant),
            Exported::Axiom => Some(self.axiom.get_or_init(|| {
                Box::new(Const { kind: Kind::Axiom, ..self.constant.clone() })
            })),
            Exported::Absent => None,
        }
    }
}

#[derive(Clone, Default)]
pub struct AuxDecls {
    inherited: Snapshot,
    declarations: Rc<Vec<Entry>>,
    by_name: FxHashMap<Name, usize>,
    frozen: Snapshot,
    revision: u64,
}

/// Closed declaration prefixes shared by realization environments. A branch appends its own declarations
/// without copying the declarations or name index of its inherited prefix.
#[derive(Clone, Default)]
pub(super) struct Snapshot {
    declarations: im::Vector<Entry>,
    by_name: im::HashMap<Name, usize, rustc_hash::FxBuildHasher>,
}

impl AuxDecls {
    pub(super) fn from_snapshot(snapshot: Snapshot) -> Self {
        Self { inherited: snapshot.clone(), frozen: snapshot, ..Self::default() }
    }

    pub fn push(&mut self, constant: Const, exported: Exported) {
        self.push_entry(Entry { constant, exported, axiom: OnceCell::new(), forgotten: false });
    }
    pub(super) fn push_entry(&mut self, entry: Entry) {
        self.by_name.insert(entry.constant.name, self.declarations.len());
        Rc::make_mut(&mut self.declarations).push(entry);
        self.revision += 1;
    }
    /// Restore the branch to its first `len` declarations. Snapshots handed to realizations retain their own prefix.
    pub fn truncate(&mut self, len: usize) {
        if len == self.len() {
            return;
        }
        self.revision += 1;
        let inherited = self.inherited.declarations.len();
        let keep = len.checked_sub(inherited).expect("cannot truncate inherited declarations");
        let removed: Vec<Name> = Rc::make_mut(&mut self.declarations).drain(keep..).map(|c| c.constant.name).collect();
        for n in removed {
            self.by_name.remove(&n);
            if let Some(i) = self.declarations.iter().rposition(|c| c.constant.name == n && !c.forgotten) {
                self.by_name.insert(n, i);
            }
        }
        if len < self.frozen.declarations.len() {
            for c in self.frozen.declarations.split_off(len) {
                let name = c.constant.name;
                let previous = self.by_name.get(&name).map(|&i| inherited + i)
                    .or_else(|| self.inherited.by_name.get(&name).copied());
                match previous {
                    Some(i) => { self.frozen.by_name.insert(name, i); }
                    None => { self.frozen.by_name.remove(&name); }
                }
            }
        }
    }
    /// Forget the declarations named `n` of this branch: lookups find the inherited prefix's, if any.
    pub fn forget(&mut self, n: Name) {
        if self.by_name.remove(&n).is_none() {
            return;
        }
        self.revision += 1;
        for c in Rc::make_mut(&mut self.declarations).iter_mut().filter(|c| c.constant.name == n) {
            c.forgotten = true;
        }
        let inherited = self.inherited.declarations.len();
        if self.frozen.by_name.get(&n).is_some_and(|&i| i >= inherited) {
            match self.inherited.by_name.get(&n) {
                Some(&i) => { self.frozen.by_name.insert(n, i); }
                None => { self.frozen.by_name.remove(&n); }
            }
        }
    }
    pub fn clear(&mut self) {
        if !self.is_empty() {
            self.revision += 1;
        }
        self.inherited = Snapshot::default();
        self.frozen = Snapshot::default();
        if let Some(declarations) = Rc::get_mut(&mut self.declarations) {
            declarations.clear();
        } else {
            self.declarations = Rc::default();
        }
        self.by_name.clear();
    }
    pub(super) fn revision(&self) -> u64 { self.revision }
    pub fn len(&self) -> usize { self.inherited.declarations.len() + self.declarations.len() }
    pub fn is_empty(&self) -> bool { self.inherited.declarations.is_empty() && self.declarations.is_empty() }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Const> {
        self.inherited.declarations.iter().chain(self.declarations.iter()).map(|entry| &entry.constant)
    }
    pub(super) fn since(&self, len: usize) -> &[Entry] {
        &self.declarations[len - self.inherited.declarations.len()..]
    }
    pub(super) fn entry(&self, name: Name) -> Option<&Entry> {
        self.by_name.get(&name).map(|&i| &self.declarations[i])
            .or_else(|| self.inherited.by_name.get(&name).map(|&i| &self.inherited.declarations[i]))
    }

    pub(super) fn diagnostic_view(&self) -> DiagnosticView {
        DiagnosticView { inherited: self.inherited.clone(), declarations: self.declarations.clone() }
    }

    pub(super) fn snapshot(&mut self, store: &mut Store) -> Snapshot {
        let first = self.frozen.declarations.len() - self.inherited.declarations.len();
        for c in &self.declarations[first..] {
            let mut constant = c.constant.clone();
            let mut persist = |e| store.persist(e).expect("a realization environment's closed constant");
            constant.ty = persist(constant.ty);
            match &mut constant.kind {
                Kind::Def { value, .. } | Kind::Thm { value, .. } | Kind::Opaque { value, .. } => *value = persist(*value),
                Kind::Rec { rules, .. } => for r in rules { r.rhs = persist(r.rhs); },
                _ => {}
            }
            if !c.forgotten {
                self.frozen.by_name.insert(constant.name, self.frozen.declarations.len());
            }
            self.frozen.declarations.push_back(Entry { constant, exported: c.exported, axiom: OnceCell::new(), forgotten: c.forgotten });
        }
        self.frozen.clone()
    }
}

pub(super) struct DiagnosticView {
    inherited: Snapshot,
    declarations: Rc<Vec<Entry>>,
}

impl DiagnosticView {
    pub(super) fn iter(&self) -> impl DoubleEndedIterator<Item = &Entry> {
        self.inherited.declarations.iter().chain(self.declarations.iter())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::Kind, expr::Expr};

    fn get(aux: &AuxDecls, name: Name) -> Option<&Const> {
        aux.entry(name)?.get(false)
    }

    #[test]
    fn newest_declaration_shadows_without_changing_insertion_order() {
        let mut aux = AuxDecls::default();
        let first = Const { name: Name(1), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false };
        aux.push(first.clone(), Exported::AsIs);
        aux.push(Const { name: Name(2), ..first.clone() }, Exported::AsIs);
        aux.push(Const { ty: Expr(7), ..first }, Exported::AsIs);
        assert_eq!(get(&aux, Name(1)).unwrap().ty, Expr(7));
        assert_eq!(aux.iter().map(|c| c.name).collect::<Vec<_>>(), [Name(1), Name(2), Name(1)]);
        aux.clear();
        assert!(get(&aux, Name(1)).is_none());
        aux.push(Const { name: Name(1), lparams: Vec::new(), ty: Expr(9), kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        assert_eq!(get(&aux, Name(1)).unwrap().ty, Expr(9));
    }

    #[test]
    fn forgotten_declarations_keep_their_positions_and_leave_lookups() {
        let mut store = Store::empty();
        let mut aux = AuxDecls::default();
        let prop = store.prop();
        let one = store.lv.succ(crate::level::LevelStore::ZERO);
        let ty = store.sort(one);
        let c = |name, ty| Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
        let (a, b) = (store.names.of("a"), store.names.of("b"));
        aux.push(c(a, prop), Exported::AsIs);
        aux.push(c(b, prop), Exported::AsIs);
        let frozen = aux.snapshot(&mut store);
        aux.push(c(a, ty), Exported::AsIs);
        aux.forget(a);
        assert!(get(&aux, a).is_none());
        assert_eq!(aux.len(), 3);
        assert_eq!(frozen.by_name.get(&a), Some(&0));
        assert!(!aux.snapshot(&mut store).by_name.contains_key(&a));
        // A truncation does not bring an earlier entry of the name back.
        aux.truncate(2);
        assert!(get(&aux, a).is_none());
        assert!(get(&aux, b).is_some());
        // A new constant of the name is found again.
        aux.push(c(a, ty), Exported::AsIs);
        assert_eq!(get(&aux, a).unwrap().ty, ty);
        assert_eq!(aux.snapshot(&mut store).by_name.get(&a), Some(&2));
        aux.clear();
        store.ex.rewind();
        store.lv.rewind();
    }

    #[test]
    fn realization_prefixes_share_closed_declarations_and_isolate_shadowing_branches() {
        let mut store = Store::empty();
        let mut aux = AuxDecls::default();
        let value = store.prop();
        let level = store.lv.succ(crate::level::LevelStore::ZERO);
        let ty = store.sort(level);
        for i in 0..193 {
            let name = store.names.of(&format!("aux{i}"));
            aux.push(Const { name, lparams: Vec::new(), ty, kind: Kind::Def { value, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, Exported::AsIs);
        }
        let first = aux.snapshot(&mut store);
        let name = first.declarations[0].constant.name;
        let c = get(&aux, name).unwrap();
        aux.push(Const { ty: value, kind: Kind::Axiom, ..c.clone() }, Exported::AsIs);
        let second = aux.snapshot(&mut store);
        assert!(std::ptr::eq(&first.declarations[0], &second.declarations[0]));
        assert_eq!(first.by_name.get(&name), Some(&0));
        assert_eq!(second.by_name.get(&name), Some(&193));
        let mut branch = AuxDecls::from_snapshot(first.clone());
        assert_eq!(branch.len(), 193);
        assert_eq!(get(&branch, name).unwrap().ty, first.declarations[0].constant.ty);
        branch.push(get(&aux, name).unwrap().clone(), Exported::AsIs);
        assert_eq!(get(&branch, name).unwrap().ty, value);
        assert_eq!(branch.iter().map(|c| c.name).collect::<Vec<_>>(), aux.iter().map(|c| c.name).collect::<Vec<_>>());
        let branch_snapshot = branch.snapshot(&mut store);
        branch.truncate(first.declarations.len());
        let rolled_back = branch.snapshot(&mut store);
        assert_eq!(rolled_back.by_name.get(&name), Some(&0));
        assert_eq!(branch_snapshot.by_name.get(&name), Some(&193));
        aux.truncate(192);
        let replacement = store.names.of("replacement");
        aux.push(Const { name: replacement, ..get(&aux, name).unwrap().clone() }, Exported::AsIs);
        let rebuilt = aux.snapshot(&mut store);
        assert_eq!(rebuilt.by_name.get(&name), Some(&0));
        assert!(!rebuilt.by_name.contains_key(&first.declarations[192].constant.name));
        assert_eq!(rebuilt.declarations[192].constant.name, replacement);
        branch.clear();
        aux.clear();
        store.ex.rewind();
        store.lv.rewind();
        let first = AuxDecls::from_snapshot(first);
        let second = AuxDecls::from_snapshot(second);
        let branch = AuxDecls::from_snapshot(branch_snapshot);
        assert!(matches!(store.get(get(&first, name).unwrap().ty), crate::expr::E::Sort(_)));
        assert_eq!(get(&second, name).unwrap().ty, get(&branch, name).unwrap().ty);
        assert!(matches!(get(&second, name).unwrap().kind, Kind::Axiom));
        assert_eq!(second.iter().rev().next().unwrap().name, name);
        assert_eq!(first.len(), 193);
        assert_eq!(second.len(), 194);
    }
}
