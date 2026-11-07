//! Interned hierarchical names.
use rustc_hash::FxHashMap;

/// A name: an index into [`Names`]; 0 is the anonymous name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
pub struct Name(pub u32);

impl Name {
    pub const ANON: Name = Name(0);
    pub fn is_anon(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Str(u32),
    Num(u64),
}

#[derive(Default)]
pub struct Names {
    nodes: Vec<(Name, Part)>,
    /// Number of components of each name.
    depth: Vec<u32>,
    map: FxHashMap<(Name, Part), Name>,
    strs: Vec<Box<str>>,
    str_map: FxHashMap<Box<str>, u32>,
    /// The names `of` made, by their dotted strings.
    of_map: FxHashMap<Box<str>, Name>,
}

impl Names {
    pub fn new() -> Self {
        let mut n = Names::default();
        n.nodes.push((Name::ANON, Part::Num(0)));
        n.depth.push(0);
        n
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn sym(&mut self, s: &str) -> u32 {
        if let Some(&i) = self.str_map.get(s) {
            return i;
        }
        let i = self.strs.len() as u32;
        self.strs.push(s.into());
        self.str_map.insert(s.into(), i);
        i
    }
    pub fn sym_str(&self, i: u32) -> &str {
        &self.strs[i as usize]
    }
    pub fn mk(&mut self, pre: Name, p: Part) -> Name {
        if let Some(&n) = self.map.get(&(pre, p)) {
            return n;
        }
        let n = Name(self.nodes.len() as u32);
        self.nodes.push((pre, p));
        self.depth.push(self.depth[pre.0 as usize] + 1);
        self.map.insert((pre, p), n);
        n
    }
    pub fn find(&self, pre: Name, p: Part) -> Option<Name> {
        self.map.get(&(pre, p)).copied()
    }
    pub fn str(&mut self, pre: Name, s: &str) -> Name {
        let i = self.sym(s);
        self.mk(pre, Part::Str(i))
    }
    pub fn num(&mut self, pre: Name, k: u64) -> Name {
        self.mk(pre, Part::Num(k))
    }
    /// The name with the given dot-separated components (no escaping).
    pub fn of(&mut self, s: &str) -> Name {
        if let Some(&n) = self.of_map.get(s) {
            return n;
        }
        let mut n = Name::ANON;
        for c in s.split('.') {
            n = self.str(n, c);
        }
        self.of_map.insert(s.into(), n);
        n
    }
    pub fn prefix(&self, n: Name) -> Name {
        self.nodes[n.0 as usize].0
    }
    pub fn part(&self, n: Name) -> Part {
        self.nodes[n.0 as usize].1
    }
    /// The last component as a string, if it is one.
    pub fn last_str(&self, n: Name) -> Option<&str> {
        if n.is_anon() {
            return None;
        }
        match self.part(n) {
            Part::Str(s) => Some(self.sym_str(s)),
            Part::Num(_) => None,
        }
    }
    pub fn parts(&self, mut n: Name) -> Vec<Part> {
        let mut v = Vec::new();
        while !n.is_anon() {
            v.push(self.part(n));
            n = self.prefix(n);
        }
        v.reverse();
        v
    }
    pub fn num_parts(&self, n: Name) -> usize {
        self.depth[n.0 as usize] as usize
    }
    pub fn root(&self, mut n: Name) -> Name {
        while !n.is_anon() && !self.prefix(n).is_anon() {
            n = self.prefix(n);
        }
        n
    }
    /// `a ++ b`: the components of `b` after those of `a`.
    pub fn append(&mut self, a: Name, b: Name) -> Name {
        if b.is_anon() {
            return a;
        }
        let pre = self.prefix(b);
        let p = self.part(b);
        let pre = self.append(a, pre);
        self.mk(pre, p)
    }
    pub fn is_prefix_of(&self, p: Name, mut n: Name) -> bool {
        let (lp, mut ln) = (self.num_parts(p), self.num_parts(n));
        while ln > lp {
            n = self.prefix(n);
            ln -= 1;
        }
        n == p
    }
    /// `n` with prefix `p` removed, if `p` is a prefix.
    pub fn strip_prefix(&mut self, p: Name, n: Name) -> Option<Name> {
        if n == p {
            return Some(Name::ANON);
        }
        if n.is_anon() {
            return None;
        }
        let pre = self.prefix(n);
        let part = self.part(n);
        let r = self.strip_prefix(p, pre)?;
        Some(self.mk(r, part))
    }
    /// `n` with its last string component extended by `suffix`.
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        match self.part(n) {
            Part::Str(s) if !n.is_anon() => {
                let s = format!("{}{}", self.sym_str(s), suffix);
                let pre = self.prefix(n);
                self.str(pre, &s)
            }
            _ => self.str(n, suffix),
        }
    }
    pub fn has_macro_scopes(&self, mut n: Name) -> bool {
        // Macro scopes end in a numeral after a `_hyg` marker; check for `_@`.
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s) == "_@"
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    /// The name without macro scopes: the components before `_@`.
    pub fn erase_macro_scopes(&self, n: Name) -> Name {
        let mut m = n;
        let mut cut = None;
        while !m.is_anon() {
            if let Part::Str(s) = self.part(m)
                && self.sym_str(s) == "_@"
            {
                cut = Some(self.prefix(m));
            }
            m = self.prefix(m);
        }
        cut.unwrap_or(n)
    }
    /// Whether some component starts with `_` (Lean's `isInternal`).
    pub fn is_internal(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s).starts_with('_')
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    pub fn is_private(&self, n: Name) -> bool {
        let r = self.root(n);
        self.last_str(r) == Some("_private")
    }
    pub fn display(&self, n: Name) -> String {
        if n.is_anon() {
            return "[anonymous]".into();
        }
        let mut s = String::new();
        for (i, p) in self.parts(n).into_iter().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match p {
                Part::Str(x) => s.push_str(self.sym_str(x)),
                Part::Num(k) => s.push_str(&k.to_string()),
            }
        }
        s
    }
    pub fn strs(&self) -> &[Box<str>] {
        &self.strs
    }
    pub fn nodes(&self) -> &[(Name, Part)] {
        &self.nodes
    }
}
