//! A Lake build plan, as `leap-lake-options plan` (elab/lean-meta/LakeOptions.lean) writes it from Lake's own workspace:
//! the targets, and the workspace modules they take in import order, each with its source file, package, header and
//! effective options.
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Serialize)]
pub struct Plan {
    /// The workspace's root package.
    pub root: Option<String>,
    pub targets: Vec<Target>,
    pub modules: Vec<Module>,
    /// The environment Lake runs the workspace's programs in (`Workspace.augmentedEnvVars`): each variable with its
    /// value, or none to unset it.
    pub env: Vec<(String, Option<String>)>,
    /// The libraries of the planned modules that take more than their modules: targets they need built first (`needs`,
    /// `extraDepTargets`) or objects their modules' native code links (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`).
    pub natives: Vec<Natives>,
    /// Leap's own builds alone (`leap build --no-olean`): no module from stock's `.olean` of it, and of the user's cache
    /// no stand-in and nothing built over one.
    #[serde(default, rename = "leapOnly")]
    pub leap_only: bool,
    /// Reuse cached artifacts and convert existing up-to-date stock `.olean` files only (`leap build --olean-only`):
    /// modules without a cache hit or usable stock `.olean` are not elaborated from source.
    #[serde(default, rename = "oleanOnly")]
    pub olean_only: bool,
    /// Custom Lake `target` declarations requested directly (e.g. `leap build auditModules`).
    #[serde(default, rename = "customTargets")]
    pub custom_targets: Vec<CustomTarget>,
}

/// A custom Lake `target` declaration ([`Plan::custom_targets`]).
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq, Eq)]
pub struct CustomTarget {
    pub package: String,
    pub target: String,
}

/// A library that takes more than its modules ([`Plan::natives`]), with its planned modules.
#[derive(Deserialize, Serialize)]
pub struct Natives {
    pub package: String,
    pub library: String,
    pub modules: Vec<String>,
}

/// A target as Lake's command line resolves its name.
#[derive(Deserialize, Serialize)]
pub struct Target {
    pub target: String,
    pub modules: Vec<String>,
    pub exe: Option<Exe>,
}

/// An executable target: its root module and its file's path (relative to the workspace, as Lake writes it).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Exe {
    pub root: String,
    pub file: PathBuf,
}

#[derive(Deserialize, Serialize)]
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
    /// Lake-level warnings for this module (e.g. importing a `requiresModuleSystem` package without `module`).
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Its `.olean` of stock's build, when Lake's build would take it as it is: the command line adds it to the plan
    /// (`cli`'s stock check) unless the build uses leap's own artifacts alone.
    #[serde(default)]
    pub olean: Option<PathBuf>,
}

/// Lean's `Import`.
#[derive(Deserialize, Serialize, Debug, Clone)]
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
    /// Each module of a library of [`Plan::natives`] whose link inputs make a shared library, with that library's file,
    /// as `natives.json` beside the plan at `path` names them (`leap build`'s natives step).
    pub fn native_files(&self, path: &Path) -> std::collections::HashMap<String, PathBuf> {
        if self.natives.is_empty() { return Default::default(); }
        #[derive(Deserialize)]
        struct Row { modules: Vec<String>, file: Option<PathBuf> }
        let file = path.with_file_name("natives.json");
        let rows: Vec<Row> = serde_json::from_str(&std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display())))
            .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        rows.into_iter().filter_map(|r| Some((r.modules, r.file?)))
            .flat_map(|(modules, file)| modules.into_iter().map(move |m| (m, file.clone()))).collect()
    }

    pub fn load(path: &Path) -> Plan {
        let text = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: a Lake build plan: {e}", path.display()))
    }

    /// The modules of the workspace's other packages, in the plan's order.
    pub fn dependencies(&self) -> Vec<&Module> {
        self.modules.iter().filter(|m| m.package != self.root).collect()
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

/// A module's header as Lake's build reads it (`Lean.parseImports'`, `Lean.Elab.ParseImportsFast`): whether it is a
/// module of the module system, and its imports, Init's first unless it says `prelude`; or the error at a byte position.
pub fn parse_imports(input: &str) -> Result<(bool, Vec<Import>), (usize, String)> {
    let mut s = HeaderState { input, pos: 0, imports: Vec::new(), bad_modifier: false, error: None, is_module: false, is_meta: false,
        is_exported: false, import_all: false };
    s.whitespace();
    s.header();
    match s.error {
        Some(e) => Err((s.pos, e)),
        None => Ok((s.is_module, s.imports)),
    }
}

/// `ParseImports.State`.
struct HeaderState<'a> {
    input: &'a str,
    pos: usize,
    imports: Vec<Import>,
    bad_modifier: bool,
    error: Option<String>,
    is_module: bool,
    // The current import's modifiers, which `module_ident` consumes.
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

impl HeaderState<'_> {
    /// The character at byte position `i` (Lean's `String.Pos.Raw.get`: `default`, `'A'`, at the end).
    fn at(&self, i: usize) -> char {
        self.input[i..].chars().next().unwrap_or('A')
    }

    fn next_pos(&self, i: usize) -> usize {
        i + self.input[i..].chars().next().map_or(1, char::len_utf8)
    }

    fn at_end(&self, i: usize) -> bool {
        i >= self.input.len()
    }

    fn fail(&mut self, msg: &str) {
        self.error = Some(msg.to_owned());
    }

    fn whitespace(&mut self) {
        loop {
            let i = self.pos;
            if self.at_end(i) { return; }
            let c = self.at(i);
            if c == '\t' {
                return self.fail("tabs are not allowed; please configure your editor to expand them");
            } else if crate::parse::chars::is_whitespace(c) {
                self.pos = self.next_pos(i);
            } else if c == '-' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                self.pos = self.next_pos(j);
                while !self.at_end(self.pos) && self.at(self.pos) != '\n' { self.pos = self.next_pos(self.pos); }
            } else if c == '/' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                let k = self.next_pos(j);
                // `/--` and `/-!`, doc comments, are tokens.
                if matches!(self.at(k), '-' | '!') { return; }
                self.pos = k;
                self.finish_comment_block();
                if self.error.is_some() { return; }
            } else {
                return;
            }
        }
    }

    fn finish_comment_block(&mut self) {
        let mut nesting = 1;
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail("unterminated comment"); }
            let c = self.at(i);
            let i = self.next_pos(i);
            if c == '-' || c == '/' {
                if self.at_end(i) { return self.fail("unterminated comment"); }
                let d = self.at(i);
                if c == '-' && d == '/' {
                    self.pos = self.next_pos(i);
                    nesting -= 1;
                    if nesting == 0 { return; }
                    continue;
                }
                if c == '/' && d == '-' {
                    self.pos = self.next_pos(i);
                    nesting += 1;
                    continue;
                }
            }
            self.pos = i;
        }
    }

    /// `keywordCore k`: whether `k` follows, then consumed with the whitespace after it.
    fn keyword(&mut self, k: &str) -> bool {
        if !self.input[self.pos..].starts_with(k) { return false; }
        self.pos += k.len();
        self.whitespace();
        true
    }

    /// `isIdCont`.
    fn id_cont(&self) -> bool {
        if self.at(self.pos) != '.' { return false; }
        let i = self.next_pos(self.pos);
        !self.at_end(i) && (crate::parse::chars::is_id_first(self.at(i)) || self.at(i) == crate::parse::chars::ID_BEGIN_ESCAPE)
    }

    /// `moduleIdent`: a module name, the import of it with the modifiers read, and the whitespace after it.
    fn module_ident(&mut self) {
        use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
        let mut parts: Vec<String> = Vec::new();
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail("unexpected end of input"); }
            let c = self.at(i);
            if c == ID_BEGIN_ESCAPE {
                let start = self.next_pos(i);
                let Some(len) = self.input[start..].find(ID_END_ESCAPE) else {
                    self.pos = self.input.len();
                    return self.fail("unterminated identifier escape");
                };
                // As `Name.toString` writes the component: escaped only when it is no identifier.
                let part = &self.input[start..start + len];
                let plain = part.chars().next().is_some_and(is_id_first) && part.chars().skip(1).all(is_id_rest);
                parts.push(if plain { part.to_owned() } else { format!("«{part}»") });
                self.pos = self.next_pos(start + len);
            } else if is_id_first(c) {
                let mut j = self.next_pos(i);
                while !self.at_end(j) && is_id_rest(self.at(j)) { j = self.next_pos(j); }
                parts.push(self.input[i..j].to_owned());
                self.pos = j;
            } else {
                return self.fail("expected identifier");
            }
            if !self.id_cont() { break; }
            self.pos = self.next_pos(self.pos);
        }
        self.imports.push(Import { module: parts.join("."), import_all: self.import_all, is_exported: self.is_exported, is_meta: self.is_meta });
        self.whitespace();
        (self.is_meta, self.import_all, self.is_exported) = (false, false, !self.is_module);
    }

    /// A modifier keyword `k`, which only a module's imports may have.
    fn modifier(&mut self, k: &str) -> bool {
        let present = self.keyword(k);
        if present && !self.is_module { self.bad_modifier = true; }
        present
    }

    /// `ParseImports.main`.
    fn header(&mut self) {
        self.is_module = self.keyword("module");
        self.is_exported = !self.is_module;
        if self.error.is_some() { return; }
        let prelude = self.keyword("prelude");
        if self.error.is_some() { return; }
        if !prelude {
            for meta in [false, true] {
                self.imports.push(Import { module: "Init".into(), import_all: false, is_exported: true, is_meta: meta });
            }
        }
        // `manyImports (atomic (public? meta? "import") >> all? >> moduleIdent)`.
        loop {
            let start = self.pos;
            let public = self.modifier("public");
            if public { self.is_exported = true; }
            let meta = self.error.is_none() && self.modifier("meta");
            if meta { self.is_meta = true; }
            if self.error.is_none() && !self.keyword("import") {
                if self.error.is_none() { self.fail("`import` expected"); }
            }
            if self.error.is_some() {
                // `atomic`: the modifiers' and keyword's failure leaves the position where it was.
                self.pos = start;
            } else {
                if self.modifier("all") { self.import_all = true; }
                if self.error.is_none() { self.module_ident(); }
            }
            if self.error.is_some() {
                if self.pos == start { self.error = None; self.bad_modifier = false; }
                return;
            }
            if self.bad_modifier {
                self.pos = start;
                self.bad_modifier = false;
                return self.fail("cannot use 'public', 'meta', or 'all' without 'module'");
            }
        }
    }
}

/// Where Lake's build of module `name` of source `file` puts its `.olean`: `.lake/build/lib/lean/M.olean` in its
/// package, the directory holding its source's package root (the source's directory less the module's path), or none for
/// a source that is not at its module's path.
pub fn lake_olean(name: &str, file: &Path) -> Option<PathBuf> {
    let parts: Vec<String> = name.split('.').map(|p| p.trim_start_matches('«').trim_end_matches('»').to_owned()).collect();
    let relative: PathBuf = parts.iter().collect();
    let mut root = file.to_path_buf();
    root.set_extension("");
    for part in parts.iter().rev() {
        if root.file_name()? != part.as_str() { return None; }
        root.pop();
    }
    let olean = relative.with_extension("olean");
    // The package root: the source root, or the nearest directory above it with a Lake configuration.
    let package = root.ancestors().find(|d| d.join("lakefile.lean").is_file() || d.join("lakefile.toml").is_file())?;
    Some(package.join(".lake/build/lib/lean").join(olean))
}

/// Whether the trace beside module `name`'s `.olean` (`olean`), of source `file`, records its source as it is now: the
/// input naming the source has its Lake hash (`verified::lake_hash` of its text, its line endings Lake's). A trace
/// naming no source (one `lake exe cache get` fetched records its outputs and dependency hash alone) is left to Lake's
/// check.
pub fn source_traced(name: &str, file: &Path, olean: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(olean.with_extension("trace")) else { return false };
    let Ok(trace) = serde_json::from_str::<serde_json::Value>(&text) else { return false };
    let relative: PathBuf = name.split('.').map(|p| p.trim_start_matches('«').trim_end_matches('»')).collect::<PathBuf>().with_extension("lean");
    fn recorded<'a>(v: &'a serde_json::Value, relative: &Path) -> Option<&'a str> {
        let serde_json::Value::Array(items) = v else { return None };
        if let [serde_json::Value::String(input), serde_json::Value::String(hash)] = items.as_slice()
            && Path::new(input).ends_with(relative)
        {
            return Some(hash);
        }
        items.iter().find_map(|item| recorded(item, relative))
    }
    let Some(hash) = recorded(&trace["inputs"], &relative) else { return true };
    let Ok(source) = std::fs::read(file) else { return false };
    let source = String::from_utf8_lossy(&source).replace("\r\n", "\n");
    hash == format!("{:016x}", lean_rt::verified::lake_hash(source.as_bytes()))
}

#[cfg(test)]
mod tests {
    use super::parse_imports;

    fn imports(input: &str) -> (bool, Vec<(String, String)>) {
        let (module, is) = parse_imports(input).unwrap_or_else(|e| panic!("{e:?}"));
        (module, is.iter().map(|i| (i.module.clone(), i.flags())).collect())
    }

    #[test]
    fn headers() {
        let init = || vec![("Init".to_owned(), "p".to_owned()), ("Init".to_owned(), "pm".to_owned())];
        let with = |more: &[(&str, &str)]| init().into_iter().chain(more.iter().map(|(m, f)| (m.to_string(), f.to_string()))).collect::<Vec<_>>();
        assert_eq!(imports("import Lean\nimport Lake.DSL\n\ndef x := 1"), (false, with(&[("Lean", "p"), ("Lake.DSL", "p")])));
        assert_eq!(imports("prelude\nimport Init.Core"), (false, vec![("Init.Core".into(), "p".into())]));
        assert_eq!(imports("module\n\npublic import A\nmeta import B.«c d»\nimport all C\npublic meta import «D»"),
            (true, with(&[("A", "p"), ("B.«c d»", "m"), ("C", "a"), ("D", "pm")])));
        assert_eq!(imports("/- a /- nested -/ comment -/ -- line\nimport A /-- doc -/ def f := 1"), (false, with(&[("A", "p")])));
        assert_eq!(imports("/-! A module doc. -/\nimport A"), (false, init()));
        // A tab after `import` fails inside `atomic`, back where the import began: no import, the header ends there.
        assert_eq!(imports("import\tA"), (false, init()));
    }

    #[test]
    fn header_errors() {
        assert_eq!(parse_imports("public import A").unwrap_err().1, "cannot use 'public', 'meta', or 'all' without 'module'");
        assert_eq!(parse_imports("/- open").unwrap_err().1, "unterminated comment");
        assert_eq!(parse_imports("\timport A").unwrap_err().1, "tabs are not allowed; please configure your editor to expand them");
        assert_eq!(parse_imports("import 1").unwrap_err().1, "expected identifier");
    }

    #[test]
    fn lake_olean() {
        let root = std::env::temp_dir().join(format!("leap-lake-olean-{}", std::process::id()));
        std::fs::create_dir_all(root.join("pkg/src/A")).unwrap();
        std::fs::write(root.join("pkg/lakefile.toml"), "").unwrap();
        assert_eq!(super::lake_olean("A.«B»", &root.join("pkg/src/A/B.lean")), Some(root.join("pkg/.lake/build/lib/lean/A/B.olean")));
        assert_eq!(super::lake_olean("A.C", &root.join("pkg/src/A/B.lean")), None);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
