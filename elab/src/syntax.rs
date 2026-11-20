//! Lean syntax trees, read from the corpus JSON (bench/term-elab.md).
use crate::name::{Name, Names};
pub use crate::parse::stx::Info;
use serde_json::Value;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Pre {
    Namespace(Name),
    Decl(Name, Vec<Rc<str>>),
}

#[derive(Debug)]
pub enum Node {
    Missing,
    Atom(Rc<str>),
    Ident(Name, Vec<Pre>),
    Node(Name, Vec<Syntax>),
}

/// A syntax tree, cheap to clone, with the source information of its root (Lean's `SourceInfo`; none for a tree
/// the elaborator makes).
#[derive(Clone, Debug)]
pub struct Syntax(pub Rc<Node>, pub Info);

impl Syntax {
    /// The parser's tree of this one (the inverse of `Stx::to_syntax`): an identifier's raw span is its source range.
    pub fn to_stx(&self) -> crate::parse::stx::Stx {
        use crate::parse::stx::Stx;
        match &*self.0 {
            Node::Missing => Stx::Missing,
            Node::Atom(v) => Stx::Atom(self.1, v.clone()),
            Node::Ident(n, pre) => {
                let raw = match self.1 {
                    Info::Orig { pos, end, .. } | Info::Synth { pos, end, .. } => (pos, end),
                    Info::None => (0, 0),
                };
                Stx::Ident(self.1, raw, *n, pre.clone())
            }
            Node::Node(k, args) => Stx::Node(self.1, *k, args.iter().map(|a| a.to_stx()).collect()),
        }
    }
    pub fn of_node(node: Node) -> Syntax {
        Syntax(Rc::new(node), Info::None)
    }
    pub fn with_info(node: Node, info: Info) -> Syntax {
        Syntax(Rc::new(node), info)
    }
    fn head_info(&self) -> Option<Info> {
        match (&*self.0, self.1) {
            (Node::Missing, _) => None,
            (Node::Node(_, args), Info::None) => args.iter().find_map(Syntax::head_info),
            (_, info) => Some(info),
        }
    }

    /// Lean's `getPos?`: the position of the leftmost token or positioned node.
    pub fn head_pos(&self) -> Option<u32> {
        self.head_info().and_then(|info| info.pos())
    }

    /// Lean's `getPos? (canonicalOnly := true)`: the position of the leftmost token or positioned node when its
    /// information is original or canonical.
    pub fn head_pos_canonical(&self) -> Option<u32> {
        match self.head_info()? {
            Info::Orig { pos, .. } | Info::Synth { pos, canonical: true, .. } => Some(pos),
            _ => None,
        }
    }

    /// The end of the tree's tail, its root's or else its last child's that has one.
    pub fn tail_end(&self) -> Option<u32> {
        let own = match self.1 {
            Info::None => None,
            Info::Orig { end, .. } | Info::Synth { end, .. } => Some(end),
        };
        own.or_else(|| self.args().iter().rev().find_map(|a| a.tail_end()))
    }

    /// Lean's `SourceInfo.fromRef`: synthetic, the range of `self`; none when it has no position.
    pub fn synth_info(&self) -> Info {
        match (self.head_pos(), self.tail_end()) {
            (Some(pos), Some(end)) => Info::Synth { pos, end, canonical: false },
            _ => Info::None,
        }
    }

    pub fn missing() -> Syntax {
        Syntax::of_node(Node::Missing)
    }
    pub fn node(kind: Name, args: Vec<Syntax>) -> Syntax {
        Syntax::of_node(Node::Node(kind, args))
    }
    pub fn atom(s: &str) -> Syntax {
        Syntax::of_node(Node::Atom(s.into()))
    }
    pub fn ident(n: Name) -> Syntax {
        Syntax::of_node(Node::Ident(n, Vec::new()))
    }
    pub fn kind(&self) -> Name {
        match &*self.0 {
            Node::Node(k, _) => *k,
            _ => Name::ANON,
        }
    }
    /// Lean's `Syntax.getKind`, including the pseudo-kinds of leaves.
    pub fn kind_in(&self, names: &mut Names) -> Name {
        match &*self.0 {
            Node::Node(k, _) => *k,
            Node::Ident(..) => names.of("ident"),
            Node::Atom(value) => names.str(Name::ANON, value),
            Node::Missing => names.of("missing"),
        }
    }
    pub fn args(&self) -> &[Syntax] {
        match &*self.0 {
            Node::Node(_, a) => a,
            _ => &[],
        }
    }
    /// Replace a node's child while preserving its source information.
    pub fn set_arg(&self, i: usize, value: Syntax) -> Syntax {
        let Node::Node(k, args) = &*self.0 else { return self.clone() };
        if i >= args.len() { return self.clone(); }
        let mut args = args.clone();
        args[i] = value;
        Syntax::with_info(Node::Node(*k, args), self.1)
    }
    /// The `i`-th child, or missing.
    pub fn arg(&self, i: usize) -> Syntax {
        self.args().get(i).cloned().unwrap_or_else(Syntax::missing)
    }
    /// Lean's `Syntax.setArg`: retain the enclosing node's source range.
    pub fn set_arg(&self, i: usize, value: Syntax) -> Syntax {
        if i >= self.nargs() {
            return self.clone();
        }
        let mut args = self.args().to_vec();
        args[i] = value;
        Syntax::with_info(Node::Node(self.kind(), args), self.1)
    }
    pub fn nargs(&self) -> usize {
        self.args().len()
    }
    /// Compare the represented syntax modulo source positions, as Lean does for macro alternatives.
    pub fn struct_eq(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.0, &other.0) { return true; }
        match (&*self.0, &*other.0) {
            (Node::Missing, Node::Missing) => true,
            (Node::Ident(a, p), Node::Ident(b, q)) => a == b && p == q,
            (Node::Atom(a), Node::Atom(b)) => a == b,
            (Node::Node(k, xs), Node::Node(l, ys)) => k == l && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.struct_eq(y)),
            _ => false,
        }
    }
    pub fn is_missing(&self) -> bool {
        matches!(&*self.0, Node::Missing)
    }
    pub fn is_ident(&self) -> bool {
        matches!(&*self.0, Node::Ident(..))
    }
    pub fn ident_name(&self) -> Option<Name> {
        match &*self.0 {
            Node::Ident(n, _) => Some(*n),
            _ => None,
        }
    }
    pub fn pre(&self) -> &[Pre] {
        match &*self.0 {
            Node::Ident(_, p) => p,
            _ => &[],
        }
    }
    pub fn atom_val(&self) -> Option<&str> {
        match &*self.0 {
            Node::Atom(a) => Some(a),
            _ => None,
        }
    }
    /// Whether the tree contains an atom `a`.
    pub fn has_atom(&self, a: &str) -> bool {
        match &*self.0 {
            Node::Atom(v) => &**v == a,
            Node::Node(_, xs) => xs.iter().any(|x| x.has_atom(a)),
            _ => false,
        }
    }
    /// The first atom or identifier in the tree, for messages.
    pub fn head_token(&self, names: &Names) -> String {
        match &*self.0 {
            Node::Atom(a) => a.to_string(),
            Node::Ident(n, _) => names.display(*n),
            Node::Node(_, xs) => xs.iter().map(|x| x.head_token(names)).find(|s| !s.is_empty()).unwrap_or_default(),
            Node::Missing => String::new(),
        }
    }
    /// The source text, approximately, for messages.
    pub fn text(&self, names: &Names) -> String {
        let mut out = Vec::new();
        self.tokens(names, &mut out);
        out.join(" ")
    }
    fn tokens(&self, names: &Names, out: &mut Vec<String>) {
        match &*self.0 {
            Node::Atom(a) => out.push(a.to_string()),
            Node::Ident(n, _) => out.push(names.display(names.erase_macro_scopes(*n))),
            Node::Node(_, xs) => xs.iter().for_each(|x| x.tokens(names, out)),
            Node::Missing => {}
        }
    }
}

pub fn name_of_json(names: &mut Names, v: &Value) -> Name {
    crate::info::name(names, v)
}

pub fn of_json(names: &mut Names, v: &Value) -> Syntax {
    let mut s=of_json_core(names,v);
    if let Some(r)=v.get("diagnosticRange").and_then(Value::as_array) {
        let (pos,end)=(r[0].as_u64().unwrap() as u32,r[1].as_u64().unwrap() as u32);
        s.1=Info::Orig {lead:pos,pos,end,trail:end};
    }
    s
}

fn of_json_core(names: &mut Names, v: &Value) -> Syntax {
    if v.is_null() {
        return Syntax::missing();
    }
    let o = v.as_object().expect("syntax object");
    if let Some(a) = o.get("a") {
        return Syntax::atom(a.as_str().expect("atom"));
    }
    if let Some(i) = o.get("i") {
        let n = name_of_json(names, i);
        let pre = o["p"]
            .as_array()
            .expect("preresolved")
            .iter()
            .map(|p| {
                if let Some(ns) = p.get("ns") {
                    Pre::Namespace(name_of_json(names, ns))
                } else {
                    let d = name_of_json(names, &p["decl"]);
                    let fs = p["fields"].as_array().unwrap().iter().map(|f| f.as_str().unwrap().into()).collect();
                    Pre::Decl(d, fs)
                }
            })
            .collect();
        return Syntax::of_node(Node::Ident(n, pre));
    }
    let k = name_of_json(names, &o["k"]);
    let args = o["c"].as_array().expect("children").iter().map(|c| of_json(names, c)).collect();
    Syntax::node(k, args)
}
