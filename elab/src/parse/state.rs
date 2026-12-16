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
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Entry {
    Token(crate::parse::tokens::TokenStr),
    /// A syntax node kind (`isValidSyntaxNodeKind`).
    Kind(Name),
    Category { cat: Name, decl: Name, behavior: Behavior },
    Parser { cat: Name, decl: Name, prio: u32 },
}

/// A direct import and the flags controlling the visibility of parser entries.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Import<T = String> {
    pub module: T,
    pub exported: bool,
    pub all: bool,
}

/// What a module contributes to its importers' parser state.
#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Module {
    /// The modules it imports, in order.
    pub imports: Vec<Import>,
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
    imports: Vec<Import<usize>>,
    /// Global `Entry::Category` declarations defined by this module (`ns.is_none()`).
    global_cats: Vec<Name>,
    /// An immutable dependency whose import fold is the identity.
    empty_dependency: bool,
}

impl ImportGraph {
    fn intern(&mut self, name: &str) -> usize {
        if let Some(&i) = self.index.get(name) { return i; }
        let i = self.nodes.len();
        self.nodes.push(ImportNode { name: name.into(), imports: Vec::new(), global_cats: Vec::new(), empty_dependency: false });
        self.index.insert(name.into(), i);
        i
    }

    fn set(&mut self, name: &str, module: &Module) {
        let i = self.intern(name);
        let imports = module.imports.iter().map(|edge| Import {
            module: self.intern(&edge.module), exported: edge.exported, all: edge.all,
        }).collect();
        let global_cats: Vec<Name> = module.entries.iter().filter_map(|(ns, e)| match e {
            Entry::Category { cat, .. } if ns.is_none() => Some(*cat),
            _ => None,
        }).collect();
        self.nodes[i].imports = imports;
        self.nodes[i].global_cats = global_cats;
        self.nodes[i].empty_dependency = false;
    }

    fn post_order(&self, i: usize, done: &mut [bool], out: &mut Vec<usize>) {
        if std::mem::replace(&mut done[i], true) { return; }
        for edge in &self.nodes[i].imports { self.post_order(edge.module, done, out); }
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
pub(crate) fn entry_of(names: &mut Names, e: &Value) -> Option<(Option<Name>, Entry)> {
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
            let imports = v["imports"].as_array().unwrap().iter().map(|i| Import {
                module: name_of(&i["module"]), exported: i["exported"] == true, all: i["all"] == true,
            }).collect();
            let entries = v["entries"].as_array().unwrap().iter().filter_map(|e| entry_of(names, e)).collect();
            out.add(name_of(&v["module"]), Module { imports, entries });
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
        node.global_cats.clear();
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
    /// Mark a finished build module with no parser entries so `parser_sources` omits it just like empty dependencies.
    pub fn mark_empty_built(&mut self, name: &str) {
        if self.modules.get(name).is_some_and(|m| m.entries.is_empty())
            && let Some(&idx) = self.graph.index.get(name)
        {
            self.graph.nodes[idx].empty_dependency = true;
        }
    }

    /// The modules every importer of module `m` sees before it: those `m` imports publicly, and theirs, transitively.
    /// Collect every global parser category (`Entry::Category` with `ns.is_none()`) in `m`'s public import closure.
    pub fn public_global_categories(&self, m: &str, out: &mut rustc_hash::FxHashSet<Name>) {
        let graph = &self.graph;
        let Some(&root) = graph.index.get(m) else { return };
        let mut seen = vec![false; graph.nodes.len()];
        let mut stack: Vec<usize> = graph.nodes[root].imports.iter().filter(|e| e.exported).map(|e| e.module).collect();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) { continue; }
            let node = &graph.nodes[i];
            if !node.global_cats.is_empty() {
                out.extend(node.global_cats.iter().copied());
            }
            stack.extend(node.imports.iter().filter(|e| e.exported).map(|e| e.module));
        }
    }

    pub fn public_closure(&self, m: &str) -> Vec<&str> {
        let graph = &self.graph;
        let Some(&root) = graph.index.get(m) else { return Vec::new() };
        let mut seen = vec![false; graph.nodes.len()];
        let mut stack: Vec<usize> = graph.nodes[root].imports.iter().filter(|e| e.exported).map(|e| e.module).collect();
        let mut out = Vec::new();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) { continue; }
            out.push(graph.nodes[i].name.as_str());
            stack.extend(graph.nodes[i].imports.iter().filter(|e| e.exported).map(|e| e.module));
        }
        out
    }
    /// Visible sources of parser entries, in Lean's postorder. Both traversals include empty modules:
    /// their exports decide visibility and their private imports can decide the order of two visible sources.
    ///
    /// Matches Lean's `importModulesCore` (`Lean/Elab/Import.lean`, `Lean/Environment.lean`):
    /// - Under `module` (`is_module == true`, `globalLevel` is `.exported`/`.server`): an ordinary import
    ///   exposes public imports, and `import all` exposes every direct import, with private access
    ///   continuing only across further `import all` edges.
    /// - Outside `module` (`is_module == false`, `globalLevel == .private`): `importAll` stays `true`
    ///   across every transitive edge regardless of `public` / `import all` annotations.
    pub fn parser_sources<'s>(&'s self, imports: &'s [Import], is_module: bool) -> Vec<&'s str> {
        let graph = &self.graph;
        let private_level = !is_module;
        let mut access = vec![0u8; graph.nodes.len()];
        let mut stack: Vec<_> = imports
            .iter()
            .filter_map(|e| Some((*graph.index.get(&e.module)?, private_level || e.all)))
            .collect();
        while let Some((i, all)) = stack.pop() {
            let level = if all { 2 } else { 1 };
            if access[i] >= level { continue; }
            access[i] = level;
            stack.extend(
                graph.nodes[i]
                    .imports
                    .iter()
                    .filter(|e| e.exported || all)
                    .map(|e| (e.module, private_level || (all && e.all))),
            );
        }
        let mut order = Vec::new();
        let mut done = vec![false; graph.nodes.len()];
        let mut missing = FxHashSet::default();
        let mut out = Vec::new();
        for edge in imports {
            let m = &edge.module;
            if let Some(&i) = graph.index.get(m) {
                graph.post_order(i, &mut done, &mut order);
                out.extend(order.drain(..).filter(|&j| access[j] != 0 && !graph.nodes[j].empty_dependency).map(|j| graph.nodes[j].name.as_str()));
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

    fn ordinary(module: &str) -> Import {
        Import { module: module.into(), exported: true, all: false }
    }

    #[test]
    fn import_all_upgrades_a_public_path_and_stops_at_ordinary_imports() {
        let edges = |name: &str, exported, all| Import { module: name.into(), exported, all };
        let mut export = Export::default();
        let module = |imports| Module { imports, entries: Vec::new() };
        export.add("B".into(), module(vec![edges("Private", false, false), edges("Inner", false, true)]));
        export.add("Private".into(), module(vec![edges("Hidden", false, true)]));
        export.add("Inner".into(), module(vec![edges("Visible", false, false)]));
        export.add("A".into(), module(vec![edges("B", true, false), edges("B", false, true)]));
        assert_eq!(export.parser_sources(&[ordinary("A")], true), ["B", "A"]);
        for paths in [[ordinary("A"), edges("A", false, true)], [edges("A", false, true), ordinary("A")]] {
            assert_eq!(export.parser_sources(&paths, true), ["Private", "Visible", "Inner", "B", "A"]);
        }
        // Legacy (non-`module`) root has `globalLevel == .private`: every transitive edge is visible,
        // including non-public `meta import` chains behind a `module` file.
        assert_eq!(
            export.parser_sources(&[ordinary("A")], false),
            ["Hidden", "Private", "Visible", "Inner", "B", "A"]
        );
    }

    #[test]
    fn legacy_root_sees_transitive_private_imports_while_module_root_requires_import_all() {
        let edges = |name: &str, exported, all| Import { module: name.into(), exported, all };
        let mut export = Export::default();
        let module = |imports| Module { imports, entries: vec![(None, Entry::Kind(Name(3)))] };
        // `ProjectionReplay` (`module`) has a non-public `meta import Derive`, which itself has a
        // non-public `import DeepPrivate`.
        export.add("DeepPrivate".into(), module(vec![]));
        export.add("Derive".into(), module(vec![edges("DeepPrivate", false, false)]));
        export.add("ProjectionReplay".into(), module(vec![edges("Derive", false, false)]));
        // Legacy consumer (no `module`): sees both `Derive` and `DeepPrivate` transitively.
        assert_eq!(
            export.parser_sources(&[ordinary("ProjectionReplay")], false),
            ["DeepPrivate", "Derive", "ProjectionReplay"]
        );
        // `module` consumer without `import all`: cannot see non-public `Derive`.
        assert_eq!(
            export.parser_sources(&[ordinary("ProjectionReplay")], true),
            ["ProjectionReplay"]
        );
        // `module` consumer with explicit `import all ProjectionReplay`: sees `Derive` (direct private
        // import of `ProjectionReplay`), but stops before `Derive`'s own non-public `DeepPrivate`.
        assert_eq!(
            export.parser_sources(&[edges("ProjectionReplay", false, true)], true),
            ["Derive", "ProjectionReplay"]
        );
    }

    #[test]
    fn visibility_uses_private_imports_for_order_and_tracks_module_replacement() {
        let mut export = Export::default();
        let module = |imports: &[&str], exported: &[&str]| Module {
            imports: imports.iter().map(|s| Import { module: (*s).into(), exported: exported.contains(s), all: false }).collect(),
            entries: vec![(None, Entry::Kind(Name(3)))],
        };
        export.add("A".into(), module(&[], &[]));
        export.add("B".into(), module(&["A"], &[]));
        export.add("C".into(), module(&["B"], &["B"]));
        let imports = vec![ordinary("C"), ordinary("A"), ordinary("Missing"), ordinary("Missing")];
        assert_eq!(export.parser_sources(&imports, true), ["A", "B", "C", "Missing"]);
        assert_eq!(export.parser_sources(&[ordinary("C")], true), ["B", "C"]);
        assert_eq!(export.parser_sources(&[ordinary("C")], false), ["A", "B", "C"]);
        let saved = export.remove("C").unwrap();
        assert_eq!(export.parser_sources(&imports, true), ["C", "A", "Missing"]);
        export.add("C".into(), saved);
        assert_eq!(export.parser_sources(&imports, true), ["A", "B", "C", "Missing"]);
        export.add("C".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&imports, true), ["A", "C", "Missing"]);
        export.add("C".into(), module(&["Ghost"], &["Ghost"]));
        assert_eq!(export.parser_sources(&[ordinary("C")], true), ["Ghost", "C"]);
        export.add("Ghost".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&[ordinary("C")], true), ["A", "Ghost", "C"]);
        let mut empty = module(&["Ghost"], &["Ghost"]);
        empty.entries.clear();
        export.add("Bridge".into(), empty);
        assert_eq!(export.parser_sources(&[ordinary("Bridge"), ordinary("B")], true), ["A", "Ghost", "Bridge", "B"]);
        export.omit_empty_dependencies(&["Bridge".into()]);
        assert_eq!(export.parser_sources(&[ordinary("Bridge")], true), ["A", "Ghost"]);
        let restored = Export::from_modules(export.builtin, export.modules);
        assert_eq!(restored.parser_sources(&[ordinary("C")], true), ["A", "Ghost", "C"]);
    }
}
