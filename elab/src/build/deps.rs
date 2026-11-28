//! A dependency set: the artifacts of the modules a build takes as its dependencies, in `artifacts/`, with
//! `modules.txt`, one line per module in build order (its name and artifact hash), `head.jsonl`, the toolchain's
//! builtin elaboration entries (Lean's builtin simprocs), which every declaration sees, `builtin-parser.jsonl`
//! ([`BUILTIN_PARSER`]), the toolchain's builtin parser state, and `format`, the artifact
//! toolchain identity (`artifact::toolchain`) of the binary that made it, which a binary reading the set must share. A build reads its
//! dependencies from their artifacts alone: their constants, elaboration data, parser entries, visibility and import
//! graph, and their kernel sections.
use super::module_data::ModuleData;
use crate::artifact::{Artifact, Hash, Header, Section};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

/// The set's file of the toolchain's builtin parser state, as a parser export's first line has it (`ParseExport.lean`):
/// the parser initializers of Lean's own initialization and the tokens, node kinds and categories they register, named
/// as stock's toolchain names them.
pub const BUILTIN_PARSER: &str = "builtin-parser.jsonl";

pub struct DependencySet {
    pub dir: PathBuf,
    /// The set's modules in build order. An artifact is open only while its sections are read, so a set of any size
    /// holds no files open.
    pub modules: Vec<Module>,
}

pub struct Module {
    pub header: Header,
    pub hash: Hash,
    pub path: PathBuf,
    pub directory: crate::artifact::Directory,
}

impl Module {
    pub fn open(&self) -> Artifact {
        Artifact::remap(&self.path, &self.hash, &self.header, &self.directory).unwrap_or_else(|e| panic!("{}: {e}", self.header.module))
    }
}

impl DependencySet {
    pub fn load(dir: &Path) -> DependencySet {
        let format = std::fs::read_to_string(dir.join("format")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("format").display()));
        let ours = crate::artifact::hex(&crate::artifact::toolchain());
        assert_eq!(format.trim(), ours, "{}: a dependency set of another artifact format than this binary's", dir.display());
        let manifest = std::fs::read_to_string(dir.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("modules.txt").display()));
        let store = dir.join("artifacts");
        let modules = manifest.lines().map(|line| {
            let (module, hash) = line.split_once(' ').unwrap_or_else(|| panic!("{}: a line is a module and its artifact hash", dir.display()));
            let hash = crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{module}: an artifact hash: {e}"));
            let artifact = Artifact::open(&store, &hash).unwrap_or_else(|e| panic!("{module}: {e}"));
            assert_eq!(artifact.header.module, module, "{}: modules.txt names {module} for artifact {}", dir.display(), crate::artifact::hex(&hash));
            Module { directory: artifact.directory().clone(), header: artifact.header, hash, path: artifact.path }
        }).collect();
        DependencySet { dir: dir.to_path_buf(), modules }
    }

    /// The set's modules that the stock export `export` lists (its `modules.txt`): a project's pinned export is the
    /// project's import closure, so a build of the project loads its own dependencies of a set that several projects
    /// share. They are closed under imports.
    pub fn within(self, export: &Path) -> DependencySet {
        let listed = std::fs::read_to_string(export.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", export.join("modules.txt").display()));
        let listed: rustc_hash::FxHashSet<&str> = listed.lines().collect();
        let modules: Vec<Module> = self.modules.into_iter().filter(|m| listed.contains(m.header.module.as_str())).collect();
        let kept: rustc_hash::FxHashSet<&str> = modules.iter().map(|m| m.header.module.as_str()).collect();
        for m in &modules {
            if let Some(d) = m.header.direct.iter().find(|d| !kept.contains(d.module.as_str())) {
                panic!("{}: {} imports {}, which {} does not list", self.dir.display(), m.header.module, d.module, export.display());
            }
        }
        DependencySet { dir: self.dir, modules }
    }

    /// The set without `module`, which none of its other modules imports: a probe builds it ([`super::layout::Layout::probe`]).
    pub fn without(self, module: &str) -> DependencySet {
        let modules: Vec<Module> = self.modules.into_iter().filter(|m| m.header.module != module).collect();
        if let Some(m) = modules.iter().find(|m| m.header.direct.iter().any(|d| d.module == module)) {
            panic!("{}: {} imports {module}, which a probe builds", self.dir.display(), m.header.module);
        }
        DependencySet { dir: self.dir, modules }
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.modules.iter().map(|m| m.header.module.as_str())
    }

    /// The set's identity: its modules' artifact hashes in build order.
    pub fn key(&self) -> Hash {
        Self::key_of(self.modules.iter().map(|m| &m.hash))
    }

    /// The identity of a set of the modules whose artifacts are `hashes`, in build order ([`DependencySet::key`]).
    pub fn key_of<'a>(hashes: impl IntoIterator<Item = &'a Hash>) -> Hash {
        let mut h = blake3::Hasher::new();
        for hash in hashes { h.update(hash); }
        *h.finalize().as_bytes()
    }

    /// Each module's imports, as build-order indices with `imports.txt`'s flags: its header's direct imports.
    pub fn imports(&self) -> Vec<Vec<(usize, String)>> {
        let index: rustc_hash::FxHashMap<&str, usize> = self.names().enumerate().map(|(k, n)| (n, k)).collect();
        self.modules.iter().enumerate().map(|(k, a)| a.header.direct.iter().map(|d| {
            let j = *index.get(d.module.as_str()).unwrap_or_else(|| panic!("{} imports {}, which its dependency set lacks", a.header.module, d.module));
            assert!(j < k, "{} imports {}, which comes later in its dependency set", a.header.module, d.module);
            let flags = [(d.public, 'p'), (d.all, 'a'), (d.meta, 'm')].into_iter().filter(|(on, _)| *on).map(|(_, c)| c).collect();
            (j, flags)
        }).collect()).collect()
    }

    /// The dependencies' export and elaboration data under `dir` (`export/`, `meta/`) in build order, as the snapshot
    /// reads them: each module's constants section as `k.bin` and its records section as `k.jsonl`, with
    /// `modules.txt`, `imports.txt`, `visibility.jsonl` (each module's visibility, from its module data) and
    /// `head.jsonl`.
    pub fn view(&self, dir: &Path) -> (PathBuf, PathBuf) {
        let (e, m) = (dir.join("export"), dir.join("meta"));
        for d in [&e, &m] {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).expect("create");
        }
        fn section(a: &Artifact, s: Section) -> &[u8] { a.section(s).unwrap_or_else(|err| panic!("{}: {err}", a.header.module)) }
        let mut visibility = BufWriter::new(std::fs::File::create(e.join("visibility.jsonl")).expect("create dependency visibility"));
        for (k, module) in self.modules.iter().enumerate() {
            let a = &module.open();
            std::fs::write(e.join(format!("{k}.bin")), section(a, Section::Constants)).expect("write constants");
            std::fs::write(m.join(format!("{k}.jsonl")), section(a, Section::Records)).expect("write records");
            let data: serde_json::Value = serde_json::from_slice(section(a, Section::Module)).expect("module data");
            writeln!(visibility, "{}", data["visibility"]).expect("write dependency visibility");
        }
        visibility.flush().expect("write dependency visibility");
        let modules: String = self.names().map(|n| format!("{n}\n")).collect();
        for d in [&e, &m] {
            std::fs::write(d.join("modules.txt"), &modules).expect("write");
        }
        let imports: String = self.imports().iter()
            .map(|is| is.iter().map(|(j, f)| format!("{j}{f}")).collect::<Vec<_>>().join(" ") + "\n").collect();
        std::fs::write(e.join("imports.txt"), imports).expect("write");
        std::fs::write(e.join("export-format"), format!("leap-artifact-{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).expect("write export format");
        let renaming = self.renaming(&mut crate::name::Names::new());
        let head = std::fs::read_to_string(self.dir.join("head.jsonl")).expect("the set's head.jsonl");
        let head: String = head.lines().filter(|l| !l.is_empty())
            .map(|l| renaming.apply(serde_json::from_str(l).expect("a head.jsonl record")).to_string() + "\n").collect();
        std::fs::write(m.join("head.jsonl"), head).expect("write head.jsonl");
        (e, m)
    }

    /// What a build takes of each module's data (its artifact's module section) besides its parser entries, in build
    /// order.
    pub(crate) fn module_data(&self) -> Vec<SetModuleData> {
        self.modules.iter().map(|module| {
            let a = module.open();
            serde_json::from_slice(a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", a.header.module))).expect("module data")
        }).collect()
    }

    /// The renaming of stock's auxiliary declarations to the set's modules' own ([`renames`]).
    pub fn renaming(&self, names: &mut crate::name::Names) -> super::equiv::RecordRenaming {
        let pairs: Vec<_> = renames(&self.module_data(), names).into_iter().flatten().collect();
        super::equiv::RecordRenaming::new(names, &pairs)
    }

    /// The parser entries of the set's modules, as the parser export has a module's.
    pub fn parser_modules(&self, names: &mut crate::name::Names) -> Vec<(String, crate::parse::state::Module)> {
        self.modules.iter().map(|module| {
            let a = module.open();
            let data: ModuleData = serde_json::from_slice(a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", a.header.module))).expect("module data");
            let entries = data.parser.as_array().expect("parser entries").iter()
                .map(|entry| crate::parse::state::entry_of(names, entry).expect("parser entry")).collect();
            (a.header.module.clone(), crate::parse::state::Module { imports: data.imports, entries })
        }).collect()
    }

    /// Write the dependency set `dir`: the set `base` followed by `modules`, each a module and its artifact in `store`,
    /// with `head` as its `head.jsonl` and the base's builtin parser state. An artifact is a hard link to its source on the same filesystem, a copy across
    /// filesystems (a set built in a job's scratch over one in the shared data).
    pub fn write(dir: &Path, base: &DependencySet, store: &Path, modules: &[(String, Hash)], head: &Path) {
        // Written beside its place and renamed into it, so that a set exists only complete.
        let staging = dir.with_file_name(format!("{}.tmp", dir.file_name().expect("a set directory").to_string_lossy()));
        let _ = std::fs::remove_dir_all(&staging);
        let artifacts = staging.join("artifacts");
        std::fs::create_dir_all(&artifacts).expect("create the dependency set");
        let mut manifest = String::new();
        let link = |from: &Path, hash: &Hash| {
            let to = crate::artifact::path(&artifacts, hash);
            if to.exists() { return; }
            match std::fs::hard_link(from, &to) {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::CrossesDevices => {
                    std::fs::copy(from, &to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
                }
                Err(e) => panic!("{}: {e}", to.display()),
            }
        };
        for a in &base.modules {
            link(&a.path, &a.hash);
            manifest.push_str(&format!("{} {}\n", a.header.module, crate::artifact::hex(&a.hash)));
        }
        for (module, hash) in modules {
            link(&crate::artifact::path(store, hash), hash);
            manifest.push_str(&format!("{module} {}\n", crate::artifact::hex(hash)));
        }
        std::fs::copy(head, staging.join("head.jsonl")).expect("copy head.jsonl");
        std::fs::copy(base.dir.join(BUILTIN_PARSER), staging.join(BUILTIN_PARSER)).expect("copy the builtin parser state");
        std::fs::write(staging.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).expect("write the dependency set's format");
        std::fs::write(staging.join("modules.txt"), manifest).expect("write the dependency set's modules.txt");
        DependencySet::load(&staging);
        // The artifacts enter the set's store here; the base's entered its own.
        for (module, hash) in modules {
            Artifact::open(&artifacts, hash).and_then(|a| a.verify()).unwrap_or_else(|e| panic!("{module}: {e}"));
        }
        std::fs::rename(&staging, dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    }
}

/// `deps-set OUT BASE SET`: the dependency set SET of the build in OUT and its own dependency set BASE: BASE's modules,
/// then each module the build made (built or stood in) in build order, with BASE's `head.jsonl`. Every module of the
/// build has an artifact; one without (a blocked module) fails, naming it.
/// Whether `dir`, a complete toolchain set, has the programs it ships beside its artifacts (its bin/, the layout
/// bench/remote/cadical.sh makes and `leapmeta-key.py dir` keys): bin/cadical, which bv_decide runs beside the
/// runtime's `IO.appPath` (bin/lean). `Err`: what to do about a set without them.
pub fn toolchain_programs(dir: &Path) -> Result<(), String> {
    if dir.join("bin/cadical").is_file() { return Ok(()); }
    Err(format!("{}: the toolchain set has no bin/cadical: refresh it (bench/remote/leap-refresh.sh), or add its programs \
        with bench/remote/cadical.sh SET PREVIOUS", dir.display()))
}

pub fn from_build(out: &Path, base: &Path, set: &Path) {
    let base = DependencySet::load(base);
    let rows = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_else(|e| panic!("{}: {e}", out.join("status.jsonl").display()));
    let mut modules = Vec::new();
    let mut missing = Vec::new();
    for line in rows.lines() {
        let row: serde_json::Value = serde_json::from_str(line).expect("a status row");
        let module = row["module"].as_str().expect("a status row's module").to_string();
        match row["artifact"].as_str() {
            Some(hash) => modules.push((module, crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{e}")))),
            None => missing.push(module),
        }
    }
    assert!(missing.is_empty(), "{} has no artifact for {} module(s): {}", out.display(), missing.len(), missing.join(", "));
    DependencySet::write(set, &base, &out.join("artifacts"), &modules, &base.dir.join("head.jsonl"));
}

/// `deps-empty HEAD PARSE SET`: the empty dependency set SET, of a build whose modules import nothing outside it (Lean
/// core's first), with HEAD as its `head.jsonl` and the builtin state of the parser export PARSE.
pub fn empty(head: &Path, parse: &Path, set: &Path) {
    std::fs::create_dir_all(set.join("artifacts")).expect("create the dependency set");
    std::fs::write(set.join("modules.txt"), "").expect("write the dependency set's modules.txt");
    std::fs::copy(head, set.join("head.jsonl")).expect("copy head.jsonl");
    let export = std::fs::read_to_string(parse).unwrap_or_else(|e| panic!("{}: {e}", parse.display()));
    let builtin = export.lines().next().filter(|l| l.starts_with(r#"{"builtin":"#)).unwrap_or_else(|| panic!("{}: no builtin state", parse.display()));
    std::fs::write(set.join(BUILTIN_PARSER), format!("{builtin}\n")).expect("write the builtin parser state");
    std::fs::write(set.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).expect("write the dependency set's format");
}

/// The part of a set module's data ([`ModuleData`]) a build reads at startup: its auxiliary renaming, its recursion
/// metadata and whether it is a module of the module system. The rest of its JSON is skipped, not built.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct SetModuleData {
    pub(crate) renames: Vec<(serde_json::Value, serde_json::Value)>,
    pub(crate) recursion: serde_json::Value,
    visibility: SetVisibility,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SetVisibility {
    module: bool,
}

impl SetModuleData {
    pub(crate) fn is_module(&self) -> bool {
        self.visibility.module
    }
}

/// Each module's renames of stock's auxiliary declarations to its own (`data`, its module data's checked pairs), in build
/// order: stock data that names a set module's declarations (the parser export's builtin state, `head.jsonl`, stock's
/// terms and records of the modules over the set) names stock's.
pub(crate) fn renames(data: &[SetModuleData], names: &mut crate::name::Names) -> Vec<Vec<(crate::name::Name, crate::name::Name)>> {
    data.iter().map(|d| d.renames.iter().map(|(stock, ours)| (crate::info::name(names, stock), crate::info::name(names, ours))).collect()).collect()
}
