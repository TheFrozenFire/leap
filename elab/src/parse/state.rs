//! The parser state a file starts from: the builtin state, and the parser-extension entries of the modules in
//! its import closure with the imports that decide which of them a file sees. `ParseExport.lean`'s output
//! provides them for stock's modules; a driver adds the modules it builds itself ([`Export::add`]).
use super::engine::Behavior;
use crate::name::{Name, Names};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::rc::Rc;

/// A parser-extension entry (Lean's `ParserExtension.OLeanEntry`): the parser of a
/// `Parser`, `TrailingParser`, `ParserDescr` or `TrailingParserDescr` declaration is read from the
/// environment.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Entry {
    Token(Rc<str>),
    /// A syntax node kind (`isValidSyntaxNodeKind`).
    Kind(Name),
    Category { cat: Name, decl: Name, behavior: Behavior },
    Parser { cat: Name, decl: Name, prio: u32 },
}

/// What a module contributes to its importers' parser state.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Module {
    /// The modules it imports, in order.
    pub imports: Vec<String>,
    /// The modules it imports and makes visible to its importers (Lean's `Import.isExported`).
    pub exported: Vec<String>,
    /// Its exported entries in the order it added them, each global or scoped to a namespace.
    pub entries: Vec<(Option<Name>, Entry)>,
}

#[derive(Default)]
pub struct Export {
    /// The builtin state as `ParseExport.lean` writes it: Lean's builtin initializers and stock's tables.
    pub builtin: Value,
    pub modules: FxHashMap<String, Module>,
}

/// A name as `ParseExport.lean` writes it (its components), interned.
pub fn name_in(names: &mut Names, v: &Value) -> Name {
    let mut n = Name::ANON;
    for p in v.as_array().expect("name") {
        n = match p {
            Value::String(s) => names.str(n, s),
            Value::Number(k) => names.num(n, k.as_u64().expect("name component")),
            _ => panic!("name component {p}"),
        };
    }
    n
}

pub fn name_of(v: &Value) -> String {
    let parts: Vec<String> = v.as_array().map_or(Vec::new(), |a| a.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect());
    parts.join(".")
}

pub fn behavior_of(v: &Value) -> Behavior {
    match v.as_str() {
        Some("default") => Behavior::Default,
        Some("symbol") => Behavior::Symbol,
        _ => Behavior::Both,
    }
}

/// An entry as `ParseExport.lean` writes it, with its namespace if scoped.
fn entry_of(names: &mut Names, e: &Value) -> Option<(Option<Name>, Entry)> {
    let entry = if let Some(t) = e.get("token").and_then(Value::as_str) {
        Entry::Token(t.into())
    } else if let Some(k) = e.get("kind") {
        Entry::Kind(name_in(names, k))
    } else if let Some(c) = e.get("category") {
        Entry::Category { cat: name_in(names, c), decl: name_in(names, &e["decl"]), behavior: behavior_of(&e["behavior"]) }
    } else if let Some(d) = e.get("parser") {
        Entry::Parser { cat: name_in(names, &e["cat"]), decl: name_in(names, d), prio: e["prio"].as_u64().expect("priority") as u32 }
    } else {
        return None;
    };
    Some((e.get("scoped").map(|ns| name_in(names, ns)), entry))
}

impl Export {
    pub fn load(path: &str, names: &mut Names) -> Export {
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        Self::from_jsonl(&text, names)
    }
    pub fn from_jsonl(text: &str, names: &mut Names) -> Export {
        let mut out = Export::default();
        for line in text.lines() {
            let v: Value = serde_json::from_str(line).expect("export line");
            if let Some(b) = v.get("builtin") {
                out.builtin = b.clone();
                continue;
            }
            let imports = v["imports"].as_array().unwrap().iter().map(|i| name_of(&i["module"])).collect();
            let exported = v["imports"].as_array().unwrap().iter().filter(|i| i["exported"].as_bool() == Some(true)).map(|i| name_of(&i["module"])).collect();
            let entries = v["entries"].as_array().unwrap().iter().filter_map(|e| entry_of(names, e)).collect();
            out.add(name_of(&v["module"]), Module { imports, exported, entries });
        }
        out
    }
    /// Add a module, or replace the one of that name.
    pub fn add(&mut self, name: String, m: Module) {
        self.modules.insert(name, m);
    }
    /// The modules whose entries a file importing `imports` sees, in the order Lean imports them: the
    /// imports and transitively the imports each of them exports, ordered as Lean's `importModules` visits
    /// the whole import graph (each module after its imports).
    pub fn visible<'s>(&'s self, imports: &'s [String]) -> Vec<&'s str> {
        let mut seen: FxHashSet<&str> = FxHashSet::default();
        let mut stack: Vec<&str> = imports.iter().map(String::as_str).collect();
        while let Some(m) = stack.pop() {
            if !seen.insert(m) {
                continue;
            }
            if let Some(md) = self.modules.get(m) {
                stack.extend(md.exported.iter().map(String::as_str));
            }
        }
        let mut order = Vec::new();
        let mut done: FxHashSet<&str> = FxHashSet::default();
        for m in imports {
            self.post_order(m, &mut done, &mut order);
        }
        order.retain(|m| seen.contains(m));
        order
    }
    fn post_order<'a>(&'a self, m: &'a str, done: &mut FxHashSet<&'a str>, out: &mut Vec<&'a str>) {
        if !done.insert(m) {
            return;
        }
        if let Some(md) = self.modules.get(m) {
            for i in &md.imports {
                self.post_order(i, done, out);
            }
        }
        out.push(m);
    }
}
