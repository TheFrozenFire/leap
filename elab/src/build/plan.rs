//! A Lake build plan, as `leap-lake-options plan` (elab/lean-meta/LakeOptions.lean) writes it from Lake's own workspace:
//! the targets, and the workspace modules they take in import order, each with its source file, package, header and
//! effective options.
use serde::Deserialize;
use serde_json::value::RawValue;
use std::path::{Path, PathBuf};

#[derive(Deserialize)]
pub struct Plan {
    /// The workspace's root package.
    pub root: Option<String>,
    pub targets: Vec<Target>,
    pub modules: Vec<Module>,
}

/// A target as Lake's command line resolves its name.
#[derive(Deserialize)]
pub struct Target {
    pub target: String,
    pub modules: Vec<String>,
    pub exe: Option<Exe>,
}

/// An executable target: its root module and its file's path (relative to the workspace, as Lake writes it).
#[derive(Deserialize)]
pub struct Exe {
    pub root: String,
    pub file: PathBuf,
}

#[derive(Deserialize)]
pub struct Module {
    pub name: String,
    pub file: PathBuf,
    pub package: Option<String>,
    /// Whether the module is a module of the module system (`module` in its header).
    pub module: bool,
    /// Its header's imports (Lean's `HeaderSyntax.imports`), the toolchain's included.
    pub imports: Vec<Import>,
    pub settings: Box<RawValue>,
    pub precompile: bool,
}

/// Lean's `Import`.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Import {
    pub module: String,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

impl Import {
    /// The import's flags as `imports.txt` writes them: `p` public, `a` import all, `m` meta.
    pub fn flags(&self) -> String {
        [(self.is_exported, 'p'), (self.import_all, 'a'), (self.is_meta, 'm')].into_iter().filter(|(on, _)| *on).map(|(_, c)| c).collect()
    }
}

impl Plan {
    pub fn load(path: &Path) -> Plan {
        let text = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: a Lake build plan: {e}", path.display()))
    }

    /// Each module's Lake settings, as the meta layer reads a module's (`lean_meta::begin_module`): its options, its
    /// package and whether Lake precompiles it.
    pub fn settings(&self) -> std::collections::HashMap<String, Box<RawValue>> {
        self.modules.iter().map(|m| {
            let row = serde_json::json!({"settings": &m.settings, "package": &m.package, "precompile": m.precompile});
            (m.name.clone(), RawValue::from_string(row.to_string()).expect("a module's settings"))
        }).collect()
    }
}
