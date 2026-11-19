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
    graph: ImportGraph,
}

/// Module names resolved once to indices for the two traversals of parser visibility.
#[derive(Default)]
struct ImportGraph {
    index: FxHashMap<String, usize>,
    nodes: Vec<ImportNode>,
}

struct ImportNode {
    name: String,
    imports: Vec<usize>,
    exported: Vec<usize>,
    /// An immutable dependency whose import fold is the identity.
    empty_dependency: bool,
}

impl ImportGraph {
    fn intern(&mut self, name: &str) -> usize {
        if let Some(&i) = self.index.get(name) { return i; }
        let i = self.nodes.len();
        self.nodes.push(ImportNode { name: name.into(), imports: Vec::new(), exported: Vec::new(), empty_dependency: false });
        self.index.insert(name.into(), i);
        i
    }

    fn set(&mut self, name: &str, module: &Module) {
        let i = self.intern(name);
        let imports = module.imports.iter().map(|m| self.intern(m)).collect();
        let exported = module.exported.iter().map(|m| self.intern(m)).collect();
        self.nodes[i].imports = imports;
        self.nodes[i].exported = exported;
        self.nodes[i].empty_dependency = false;
    }

    fn post_order(&self, i: usize, done: &mut [bool], out: &mut Vec<usize>) {
        if std::mem::replace(&mut done[i], true) { return; }
        for &j in &self.nodes[i].imports { self.post_order(j, done, out); }
        out.push(i);
    }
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
    pub fn from_modules(builtin: Value, modules: FxHashMap<String, Module>) -> Self {
        let mut graph = ImportGraph::default();
        for (name, module) in &modules { graph.set(name, module); }
        Self { builtin, modules, graph }
    }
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
        self.graph.set(&name, &m);
        self.modules.insert(name, m);
    }
    pub fn remove(&mut self, name: &str) -> Option<Module> {
        let module = self.modules.remove(name)?;
        let node = &mut self.graph.nodes[self.graph.index[name]];
        node.imports.clear();
        node.exported.clear();
        node.empty_dependency = false;
        Some(module)
    }
    /// Project modules delimit the dependency prefix even when stock exported no parser entries for
    /// them. Their own builds can introduce categories used when later parser entries are compiled.
    pub fn omit_empty_dependencies(&mut self, dependencies: &[String]) {
        for name in dependencies {
            if self.modules.get(name).is_some_and(|m| m.entries.is_empty()) {
                self.graph.nodes[self.graph.index[name]].empty_dependency = true;
            }
        }
    }
    /// Visible sources of parser entries, in Lean's postorder. Both traversals include empty modules:
    /// their exports decide visibility and their private imports can decide the order of two visible sources.
    pub fn parser_sources<'s>(&'s self, imports: &'s [String]) -> Vec<&'s str> {
        let graph = &self.graph;
        let mut seen = vec![false; graph.nodes.len()];
        let mut stack: Vec<usize> = imports.iter().filter_map(|m| graph.index.get(m).copied()).collect();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) { continue; }
            stack.extend(&graph.nodes[i].exported);
        }
        let mut order = Vec::new();
        let mut done = vec![false; graph.nodes.len()];
        let mut missing = FxHashSet::default();
        let mut out = Vec::new();
        for m in imports {
            if let Some(&i) = graph.index.get(m) {
                graph.post_order(i, &mut done, &mut order);
                out.extend(order.drain(..).filter(|&j| seen[j] && !graph.nodes[j].empty_dependency).map(|j| graph.nodes[j].name.as_str()));
            } else if missing.insert(m.as_str()) {
                out.push(m.as_str());
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visibility_uses_private_imports_for_order_and_tracks_module_replacement() {
        let mut export = Export::default();
        let module = |imports: &[&str], exported: &[&str]| Module {
            imports: imports.iter().map(|s| (*s).into()).collect(),
            exported: exported.iter().map(|s| (*s).into()).collect(),
            entries: vec![(None, Entry::Kind(Name(3)))],
        };
        export.add("A".into(), module(&[], &[]));
        export.add("B".into(), module(&["A"], &[]));
        export.add("C".into(), module(&["B"], &["B"]));
        let imports = vec!["C".into(), "A".into(), "Missing".into(), "Missing".into()];
        assert_eq!(export.parser_sources(&imports), ["A", "B", "C", "Missing"]);
        assert_eq!(export.parser_sources(&["C".into()]), ["B", "C"]);
        let saved = export.remove("C").unwrap();
        assert_eq!(export.parser_sources(&imports), ["C", "A", "Missing"]);
        export.add("C".into(), saved);
        assert_eq!(export.parser_sources(&imports), ["A", "B", "C", "Missing"]);
        export.add("C".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&imports), ["A", "C", "Missing"]);
        export.add("C".into(), module(&["Ghost"], &["Ghost"]));
        assert_eq!(export.parser_sources(&["C".into()]), ["Ghost", "C"]);
        export.add("Ghost".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&["C".into()]), ["A", "Ghost", "C"]);
        let mut empty = module(&["Ghost"], &["Ghost"]);
        empty.entries.clear();
        export.add("Bridge".into(), empty);
        assert_eq!(export.parser_sources(&["Bridge".into(), "B".into()]), ["A", "Ghost", "Bridge", "B"]);
        export.omit_empty_dependencies(&["Bridge".into()]);
        assert_eq!(export.parser_sources(&["Bridge".into()]), ["A", "Ghost"]);
        let restored = Export::from_modules(export.builtin, export.modules);
        assert_eq!(restored.parser_sources(&["C".into()]), ["A", "Ghost", "C"]);
    }
}
