//! Auxiliary constants in declaration order, indexed by name. A later declaration of the same name shadows
//! its earlier entry, as when a recursive definition replaces its provisional axiom.
use crate::{env::{Const, Kind, Store}, name::Name};
use rustc_hash::FxHashMap;

#[derive(Clone, Default)]
pub struct AuxDecls {
    inherited: Snapshot,
    declarations: Vec<Const>,
    by_name: FxHashMap<Name, usize>,
    frozen: Snapshot,
    revision: u64,
}

/// Closed declaration prefixes shared by realization environments. A branch appends its own declarations
/// without copying the declarations or name index of its inherited prefix.
#[derive(Clone, Default)]
pub(super) struct Snapshot {
    declarations: im::Vector<Const>,
    by_name: im::HashMap<Name, usize, rustc_hash::FxBuildHasher>,
}

impl AuxDecls {
    pub(super) fn from_snapshot(snapshot: Snapshot) -> Self {
        Self { inherited: snapshot.clone(), frozen: snapshot, ..Self::default() }
    }

    pub fn push(&mut self, c: Const) {
        self.by_name.insert(c.name, self.declarations.len());
        self.declarations.push(c);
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
        let removed: Vec<Name> = self.declarations.drain(keep..).map(|c| c.name).collect();
        for n in removed {
            self.by_name.remove(&n);
            if let Some(i) = self.declarations.iter().rposition(|c| c.name == n) {
                self.by_name.insert(n, i);
            }
        }
        if len < self.frozen.declarations.len() {
            for c in self.frozen.declarations.split_off(len) {
                let previous = self.by_name.get(&c.name).map(|&i| inherited + i)
                    .or_else(|| self.inherited.by_name.get(&c.name).copied());
                match previous {
                    Some(i) => { self.frozen.by_name.insert(c.name, i); }
                    None => { self.frozen.by_name.remove(&c.name); }
                }
            }
        }
    }
    pub fn clear(&mut self) {
        if !self.is_empty() {
            self.revision += 1;
        }
        self.inherited = Snapshot::default();
        self.frozen = Snapshot::default();
        self.declarations.clear();
        self.by_name.clear();
    }
    pub(super) fn revision(&self) -> u64 { self.revision }
    pub fn len(&self) -> usize { self.inherited.declarations.len() + self.declarations.len() }
    pub fn is_empty(&self) -> bool { self.inherited.declarations.is_empty() && self.declarations.is_empty() }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Const> {
        self.inherited.declarations.iter().chain(self.declarations.iter())
    }
    pub(super) fn since(&self, len: usize) -> &[Const] {
        &self.declarations[len - self.inherited.declarations.len()..]
    }
    pub fn get(&self, name: Name) -> Option<&Const> {
        self.by_name.get(&name).map(|&i| &self.declarations[i])
            .or_else(|| self.inherited.by_name.get(&name).map(|&i| &self.inherited.declarations[i]))
    }

    pub(super) fn snapshot(&mut self, store: &mut Store) -> Snapshot {
        let first = self.frozen.declarations.len() - self.inherited.declarations.len();
        for c in &self.declarations[first..] {
            let mut c = c.clone();
            let mut persist = |e| store.persist(e).expect("a realization environment's closed constant");
            c.ty = persist(c.ty);
            match &mut c.kind {
                Kind::Def { value, .. } | Kind::Thm { value, .. } | Kind::Opaque { value, .. } => *value = persist(*value),
                Kind::Rec { rules, .. } => for r in rules { r.rhs = persist(r.rhs); },
                _ => {}
            }
            self.frozen.by_name.insert(c.name, self.frozen.declarations.len());
            self.frozen.declarations.push_back(c);
        }
        self.frozen.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::Kind, expr::Expr};

    #[test]
    fn newest_declaration_shadows_without_changing_insertion_order() {
        let mut aux = AuxDecls::default();
        let first = Const { name: Name(1), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false };
        aux.push(first.clone());
        aux.push(Const { name: Name(2), ..first.clone() });
        aux.push(Const { ty: Expr(7), ..first });
        assert_eq!(aux.get(Name(1)).unwrap().ty, Expr(7));
        assert_eq!(aux.iter().map(|c| c.name).collect::<Vec<_>>(), [Name(1), Name(2), Name(1)]);
        aux.clear();
        assert!(aux.get(Name(1)).is_none());
        aux.push(Const { name: Name(1), lparams: Vec::new(), ty: Expr(9), kind: Kind::Axiom, unsafe_: false });
        assert_eq!(aux.get(Name(1)).unwrap().ty, Expr(9));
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
            aux.push(Const { name, lparams: Vec::new(), ty, kind: Kind::Def { value, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false });
        }
        let first = aux.snapshot(&mut store);
        let name = first.declarations[0].name;
        let c = aux.get(name).unwrap();
        aux.push(Const { ty: value, kind: Kind::Axiom, ..c.clone() });
        let second = aux.snapshot(&mut store);
        assert!(std::ptr::eq(&first.declarations[0], &second.declarations[0]));
        assert_eq!(first.by_name.get(&name), Some(&0));
        assert_eq!(second.by_name.get(&name), Some(&193));
        let mut branch = AuxDecls::from_snapshot(first.clone());
        assert_eq!(branch.len(), 193);
        assert_eq!(branch.get(name).unwrap().ty, first.declarations[0].ty);
        branch.push(aux.get(name).unwrap().clone());
        assert_eq!(branch.get(name).unwrap().ty, value);
        assert_eq!(branch.iter().map(|c| c.name).collect::<Vec<_>>(), aux.iter().map(|c| c.name).collect::<Vec<_>>());
        let branch_snapshot = branch.snapshot(&mut store);
        branch.truncate(first.declarations.len());
        let rolled_back = branch.snapshot(&mut store);
        assert_eq!(rolled_back.by_name.get(&name), Some(&0));
        assert_eq!(branch_snapshot.by_name.get(&name), Some(&193));
        aux.truncate(192);
        let replacement = store.names.of("replacement");
        aux.push(Const { name: replacement, ..aux.get(name).unwrap().clone() });
        let rebuilt = aux.snapshot(&mut store);
        assert_eq!(rebuilt.by_name.get(&name), Some(&0));
        assert!(!rebuilt.by_name.contains_key(&first.declarations[192].name));
        assert_eq!(rebuilt.declarations[192].name, replacement);
        branch.clear();
        aux.clear();
        store.ex.rewind();
        store.lv.rewind();
        let first = AuxDecls::from_snapshot(first);
        let second = AuxDecls::from_snapshot(second);
        let branch = AuxDecls::from_snapshot(branch_snapshot);
        assert!(matches!(store.get(first.get(name).unwrap().ty), crate::expr::E::Sort(_)));
        assert_eq!(second.get(name).unwrap().ty, branch.get(name).unwrap().ty);
        assert!(matches!(second.get(name).unwrap().kind, Kind::Axiom));
        assert_eq!(second.iter().rev().next().unwrap().name, name);
        assert_eq!(first.len(), 193);
        assert_eq!(second.len(), 194);
    }
}
