//! Auxiliary constants in declaration order, indexed by name. A later declaration of the same name shadows
//! its earlier entry, as when a recursive definition replaces its provisional axiom.
use crate::{env::Const, name::Name};
use rustc_hash::FxHashMap;

#[derive(Clone, Default)]
pub struct AuxDecls {
    declarations: Vec<Const>,
    by_name: FxHashMap<Name, usize>,
}

impl AuxDecls {
    pub fn push(&mut self, c: Const) {
        self.by_name.insert(c.name, self.declarations.len());
        self.declarations.push(c);
    }
    pub fn clear(&mut self) {
        self.declarations.clear();
        self.by_name.clear();
    }
    pub fn len(&self) -> usize { self.declarations.len() }
    pub fn is_empty(&self) -> bool { self.declarations.is_empty() }
    pub fn iter(&self) -> std::slice::Iter<'_, Const> { self.declarations.iter() }
    pub fn get(&self, name: Name) -> Option<&Const> {
        self.by_name.get(&name).map(|&i| &self.declarations[i])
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
}
