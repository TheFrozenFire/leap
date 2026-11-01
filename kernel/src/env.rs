use crate::term::*;
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::sync::Arc;
#[derive(Clone, Debug)]
pub struct Rule {
    pub ctor: Name,
    pub nfields: usize,
    pub rhs: Expr,
}
#[derive(Clone, Copy, Debug)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}
#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    Definition {
        value: Expr,
        hints: Hints,
    },
    Opaque,
    Inductive {
        params: usize,
        indices: usize,
        ctors: Vec<Name>,
        recursive: bool,
        all: Vec<Name>,
    },
    Constructor {
        induct: Name,
        params: usize,
        fields: usize,
    },
    Recursor {
        params: usize,
        indices: usize,
        motives: usize,
        minors: usize,
        rules: Vec<Rule>,
        k: bool,
        induct: Name,
    },
    Quot(String),
}
#[derive(Clone, Debug)]
pub struct Decl {
    pub name: Name,
    pub params: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
    pub partial: bool,
}
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
enum NameKey {
    Root,
    Str(Name, String),
    Num(Name, BigUint),
}
#[derive(Default, Clone)]
pub struct Environment {
    pub decls: FxHashMap<Name, Arc<Decl>>,
    pub names: Vec<String>,
    pub name_map: FxHashMap<String, Name>,
    name_keys: Vec<NameKey>,
    name_intern: FxHashMap<NameKey, Name>,
}
impl Environment {
    pub fn new() -> Self {
        let mut e = Self::default();
        e.names.push(String::new());
        e.name_keys.push(NameKey::Root);
        e.name_intern.insert(NameKey::Root, 0);
        e.name_map.insert(String::new(), 0);
        e
    }
    pub fn name(&mut self, s: &str) -> Name {
        if let Some(&n) = self.name_map.get(s) {
            return n;
        }
        let mut n = 0;
        for part in s.split('.') {
            if !part.is_empty() {
                n = self.str_name(n, part);
            }
        }
        n
    }
    pub fn str_name(&mut self, pre: Name, part: &str) -> Name {
        self.intern_name(NameKey::Str(pre, part.into()))
    }
    pub fn num_name(&mut self, pre: Name, num: BigUint) -> Name {
        self.intern_name(NameKey::Num(pre, num))
    }
    fn intern_name(&mut self, key: NameKey) -> Name {
        if let Some(&n) = self.name_intern.get(&key) {
            return n;
        }
        let (pre, part) = match &key {
            NameKey::Root => return 0,
            NameKey::Str(pre, part) => (
                *pre,
                if part.is_empty()
                    || part.contains('.')
                    || part.starts_with('#')
                    || part.contains(['«', '»'])
                {
                    format!("«{part}»")
                } else {
                    part.clone()
                },
            ),
            NameKey::Num(pre, n) => (*pre, format!("#{n}")),
        };
        let display = if pre == 0 {
            part
        } else {
            format!("{}.{part}", self.names[pre as usize])
        };
        let n = Name::try_from(self.names.len()).expect("name arena exhausted its index type");
        self.names.push(display.clone());
        self.name_map.insert(display, n);
        self.name_keys.push(key.clone());
        self.name_intern.insert(key, n);
        n
    }
    pub fn replace_prefix(&mut self, n: Name, old: Name, new: Name) -> Option<Name> {
        if n == old {
            return Some(new);
        }
        match self.name_keys[n as usize].clone() {
            NameKey::Root => None,
            NameKey::Str(pre, s) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.str_name(pre, &s))
            }
            NameKey::Num(pre, i) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.num_name(pre, i))
            }
        }
    }
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        match self.name_keys[n as usize].clone() {
            NameKey::Str(pre, s) => self.str_name(pre, &format!("{s}{suffix}")),
            _ => self.str_name(n, suffix),
        }
    }
    pub fn has_root(&self, mut n: Name, root: &str) -> bool {
        loop {
            match &self.name_keys[n as usize] {
                NameKey::Str(0, s) => return s == root,
                NameKey::Str(pre, _) | NameKey::Num(pre, _) => n = *pre,
                NameKey::Root => return false,
            }
        }
    }
    pub fn same_name(&self, n: Name, other: &Self, m: Name) -> bool {
        match (&self.name_keys[n as usize], &other.name_keys[m as usize]) {
            (NameKey::Root, NameKey::Root) => true,
            (NameKey::Str(p, a), NameKey::Str(q, b)) => a == b && self.same_name(*p, other, *q),
            (NameKey::Num(p, a), NameKey::Num(q, b)) => a == b && self.same_name(*p, other, *q),
            _ => false,
        }
    }
    pub fn get(&self, n: Name) -> crate::check::Result<Arc<Decl>> {
        self.decls
            .get(&n)
            .cloned()
            .ok_or_else(|| format!("unknown constant {}", self.names[n as usize]).into())
    }
    pub fn insert(&mut self, d: Decl) -> crate::check::Result<()> {
        if self.decls.contains_key(&d.name) {
            return Err(format!("duplicate declaration {}", self.names[d.name as usize]).into());
        }
        self.decls.insert(d.name, Arc::new(d));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn name_components_are_distinct() {
        let mut e = Environment::new();
        let flat = e.str_name(0, "a.b");
        let path = e.name("a.b");
        assert_ne!(flat, path);
        let a = e.name("a");
        let number = e.num_name(a, 0u8.into());
        let text = e.str_name(a, "#0");
        assert_ne!(number, text);
        assert_eq!(path, e.str_name(a, "b"));
    }
}
