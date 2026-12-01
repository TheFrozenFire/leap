//! `leap`, the command line that replaces Lake's (ideas/leap-build.md): this binary run under the name `leap`.
//!
//! - `leap build [TARGET…]`: the targets (the root package's default targets when none is named) and the workspace
//!   modules they import, as Lake resolves them (`LakeOptions`' `plan`, Lake's own code, run from leap's build of it
//!   over the base set: [`resolver`]), built from source over the
//!   toolchain's base dependency set with no stock input (`build --plan`). The modules' messages print as Lake prints
//!   them; the exit status is 1 when a module failed. The workspace's own modules build over the set of its other
//!   packages' modules over the base set ([`Workspace::dependency_set`]), which a build of those makes first while the
//!   user's cache lacks one of them ([`Workspace::build`]). The built modules
//!   and the set built over make the workspace's set, `.lake/leap/set`. An executable target also gets its file, a
//!   program executable (`crate::launch`) that runs its root's `main` from the workspace's set with its arguments.
//!   The plan is cached while what the resolver observed holds (`build::plan_cache`).
//! - `leap exe NAME [ARG…]`: executable NAME built, its file written and run with ARG…: the program's output, then its
//!   exit status.
//! - `leap lean FILE`: the workspace module whose source is FILE built, its messages printed.
//! - `leap cache get`: the workspace's dependency modules from the release server's cache
//!   (`build::dependency_cache`) into the user's cache, which `leap build` and `leap exe` also try before building them
//!   from source; `leap cache key` prints the archive's path on the server; `leap cache pack DIR` writes the archive
//!   of the dependency modules a build put in the user's cache to `DIR`, for the server.
//!
//! `-d DIR` before the command names the workspace's directory, the current directory otherwise. The toolchain is
//! leap's ([`TOOLCHAIN`]), installed by elan, as Lake's is the one it comes with; its base dependency set, Lean core and
//! the meta layer's LeapMeta built by leap, is the set installed at `~/.cache/leap/toolchains/NAME`, NAME the
//! toolchain's directory name under elan's: every build and program runs on it ([`use_toolchain`]), and the runtime
//! refuses a set whose LeapMeta is not the binary's.
use crate::build::plan::Plan;
use crate::build::plan_cache;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The Lean toolchain leap builds with (`artifact`'s Lean version).
const TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";
const LEAN_VERSION: &str = "4.35.0";
const LEAN_VERSION_TAG: &str = "4.35.0-leap";
const LAKE_VERSION: &str = "5.0.0-leap";
const LEAP_VERSION: &str = env!("LEAP_VERSION");
const LEAP_COMMIT: &str = env!("LEAP_COMMIT");

fn leap_version_line() -> String {
    let format = crate::artifact::hex(&crate::artifact::toolchain());
    format!("leap {LEAP_VERSION} ({LEAP_COMMIT}, Lean {LEAN_VERSION}, artifact format {})", &format[..8])
}

fn print_leap_help() {
    println!(
        "\
Usage: leap [-d DIR] <command> [args...]

Commands:
  build [TARGET...]   Build targets (or default targets) and their imports
  exe NAME [ARG...]   Build and run an executable target
  lean FILE           Build the workspace module for FILE
  cache get           Download the dependencies' build from the leap cache
  serve               Run the Lean language server
  clean               Remove .lake/leap and .lake/build

Options:
  -d DIR              Use DIR as the workspace directory
  -V, --version       Print version information
  -h, --help          Print this help message"
    );
}

fn exe_root() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    bin.parent().map(Path::to_path_buf)
}

pub fn main(args: &[String]) -> i32 {
    let (workspace, args) = match args {
        [d, dir, rest @ ..] if d == "-d" => (PathBuf::from(dir), rest),
        rest => (std::env::current_dir().expect("the current directory"), rest),
    };
    match args {
        [flag] if flag == "--version" || flag == "-V" => {
            println!("{}", leap_version_line());
            return 0;
        }
        [flag] if flag == "--help" || flag == "-h" => {
            print_leap_help();
            return 0;
        }
        [] => fail("expected a command (run `leap --help` for usage)"),
        _ => {}
    }
    let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
    match args {
        [cmd, rest @ ..] if cmd == "serve" => {
            let _ = std::env::set_current_dir(&workspace);
            let rest = rest.strip_prefix(&[String::from("--")]).unwrap_or(rest);
            return crate::lsp::serve(rest, true);
        }
        [cmd] if cmd == "clean" => {
            for rel in [".lake/leap", ".lake/build"] {
                let p = workspace.join(rel);
                if p.exists() {
                    std::fs::remove_dir_all(&p).unwrap_or_else(|e| fail(&format!("{}: {e}", p.display())));
                }
            }
            return 0;
        }
        [cmd, ..] if matches!(cmd.as_str(), "build" | "exe" | "lean" | "cache") => {}
        [cmd, ..] => fail(&format!("unknown command `{cmd}` (run `leap --help` for usage)")),
        [] => unreachable!(),
    }
    match args {
        [cmd, rest @ ..] if cmd == "build" => {
            let ws = Workspace::new(workspace);
            // Lake's options for its own output and configuration are not ours.
            let targets: Vec<String> = rest.iter().filter(|a| !a.starts_with('-')).cloned().collect();
            let plan = ws.plan(&targets);
            let modules = plan_modules(&plan);
            let builds = ws.build(&plan, &modules);
            let failed = report(&ws, &plan, &builds, Log::Build);
            if !failed {
                for exe in plan.targets.iter().filter_map(|t| t.exe.as_ref()) {
                    ws.launcher(exe);
                }
            }
            if failed { 1 } else { 0 }
        }
        [cmd, name, rest @ ..] if cmd == "exe" && name == "cache" => {
            // Mathlib's `cache` executable fetches stock's `.olean` files, which leap does not read: its `get` is leap's.
            match rest.first().map(String::as_str) {
                Some("get" | "get!") => {
                    println!("`lake exe cache get` fetches stock Lean's .olean files; getting leap's cache of the dependencies instead");
                    Workspace::new(workspace).cache_get()
                }
                _ => fail("`lake exe cache` manages stock Lean's .olean files, which leap does not read: `leap cache get` gets leap's"),
            }
        }
        [cmd, name, rest @ ..] if cmd == "exe" => {
            let ws = Workspace::new(workspace);
            let plan = ws.plan(std::slice::from_ref(name));
            let Some(exe) = plan.targets[0].exe.as_ref() else { fail(&format!("`{name}` is not an executable")) };
            let builds = ws.build(&plan, &[exe.root.clone()]);
            if report(&ws, &plan, &builds, Log::Other) { return 1; }
            ws.launcher(exe);
            // As `lake exe` runs it: in the workspace's augmented environment.
            for (name, value) in &plan.env {
                // SAFETY: the command line's process has one thread; what it starts inherits the environment.
                unsafe {
                    match value {
                        Some(value) => std::env::set_var(name, value),
                        None => std::env::remove_var(name),
                    }
                }
            }
            crate::launch::run_program(&ws.dir.join(&exe.file), rest)
        }
        [cmd, ..] if cmd == "exe" => fail("expected `exe NAME [ARG…]` (run `leap --help` for usage)"),
        [cmd, sub] if cmd == "cache" && sub == "key" => {
            let ws = Workspace::new(workspace);
            let plan = ws.plan(&[]);
            for (package, key) in ws.package_keys(&plan) {
                println!("{package} {}", crate::build::dependency_cache::archive_path(&key));
            }
            0
        }
        [cmd, sub] if cmd == "cache" && sub == "get" => Workspace::new(workspace).cache_get(),
        [cmd, sub, out] if cmd == "cache" && sub == "pack" => Workspace::new(workspace).pack_dependencies(Path::new(out)),
        [cmd, ..] if cmd == "cache" => fail("expected `cache get`, `cache key` or `cache pack DIR` (run `leap --help` for usage)"),
        [cmd, file] if cmd == "lean" => {
            let ws = Workspace::new(workspace);
            let module = module_of(Path::new(file));
            let plan = ws.plan(std::slice::from_ref(&module));
            let builds = ws.build(&plan, &[module]);
            if report(&ws, &plan, &builds, Log::Other) { 1 } else { 0 }
        }
        [cmd, ..] if cmd == "lean" => fail("expected `lean FILE` (run `leap --help` for usage)"),
        _ => fail("run `leap --help` for usage"),
    }
}

/// Entry point when invoked under the name `lake` (from an `elan` custom toolchain).
pub fn lake_main(args: &[String]) -> i32 {
    let (workspace, rest) = match args {
        [d, dir, rest @ ..] if d == "-d" => (Some(PathBuf::from(dir)), rest),
        rest => (None, rest),
    };
    match rest {
        [flag] if flag == "--version" || flag == "-V" => {
            println!("Lake version {LAKE_VERSION} (Lean version {LEAN_VERSION_TAG})");
            0
        }
        [flag] if flag == "--help" || flag == "-h" => {
            print_leap_help();
            0
        }
        [cmd, ..] if matches!(cmd.as_str(), "serve" | "build" | "exe" | "lean" | "clean") => main(args),
        [cmd, ..] => {
            let _ = workspace;
            // Matches vscode-lean4's `lake.ts` SubCommandNotFound check.
            eprintln!("error: unknown command '{cmd}'");
            1
        }
        [] => {
            eprintln!("error: expected a lake subcommand");
            1
        }
    }
}

/// The installation of [`TOOLCHAIN`] in elan's directory (`ELAN_HOME`, `~/.elan`): the toolchain prefix Lake is
/// given, of which leap runs and reads nothing.
pub(crate) fn toolchain_prefix() -> PathBuf {
    let elan = std::env::var_os("ELAN_HOME").map_or_else(|| PathBuf::from(std::env::var_os("HOME").expect("HOME")).join(".elan"), PathBuf::from);
    let prefix = elan.join("toolchains").join(toolchain_name());
    if !prefix.is_dir() { fail(&format!("toolchain {TOOLCHAIN} is not installed at {}", prefix.display())); }
    prefix
}

/// elan's directory name of [`TOOLCHAIN`] (`leanprover/lean4:v4.35.0` is `leanprover--lean4---v4.35.0`).
fn toolchain_name() -> String {
    TOOLCHAIN.replace(':', "---").replace('/', "--")
}

/// The toolchain's base dependency set, installed for leap: `~/.cache/leap/toolchains/NAME`, NAME [`toolchain_name`],
/// resolved once (the installation may be a link to a published set), so that what this command and the processes it
/// starts read stays that set while the installation is relinked.
pub(crate) fn toolchain_set() -> PathBuf {
    let base = crate::elab::lean_meta::cache_dir().join("toolchains").join(toolchain_name());
    if !base.join("modules.txt").is_file() { fail(&format!("no base dependency set for {TOOLCHAIN} at {}", base.display())); }
    let set = std::fs::canonicalize(&base).unwrap_or_else(|e| fail(&format!("{}: {e}", base.display())));
    crate::build::deps::toolchain_programs(&set).unwrap_or_else(|e| fail(&e));
    set
}

/// Make the toolchain set `set` the one every build and program this process starts runs on (`LEAP_TOOLCHAIN`): its
/// Lean core's and LeapMeta's images and code from its artifacts, and no stock file (`LEAP_LEAN_PATH`).
pub(crate) fn use_toolchain(set: &Path) {
    // SAFETY: the command line's process has one thread; what it starts inherits the environment.
    unsafe {
        std::env::set_var("LEAP_TOOLCHAIN", set);
        std::env::remove_var("LEAP_LEAN_PATH");
    }
}

/// The packages of the dependency modules `modules`, each with its number of them, the most first.
fn packages_by_size<'a>(modules: &[&'a crate::build::plan::Module]) -> Vec<(&'a str, usize)> {
    let mut counts: Vec<(&str, usize)> = Vec::new();
    for m in modules {
        let p = m.package.as_deref().unwrap_or("?");
        match counts.iter_mut().find(|(q, _)| *q == p) {
            Some((_, n)) => *n += 1,
            None => counts.push((p, 1)),
        }
    }
    counts.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    counts
}

/// The dependency modules `modules` by their largest package: `mathlib and its 7 dependencies`.
fn dependencies_label(modules: &[&crate::build::plan::Module]) -> String {
    match packages_by_size(modules).as_slice() {
        [] => String::from("no dependencies"),
        [(p, _)] => p.to_string(),
        [(p, _), rest @ ..] => format!("{p} and its {} dependencies", rest.len()),
    }
}

fn fail(message: &str) -> ! {
    eprintln!("error: {message}");
    std::process::exit(1)
}

/// The module whose source file is `file`, relative to the workspace.
fn module_of(file: &Path) -> String {
    let parts: Vec<String> = file.with_extension("").components().filter_map(|c| match c {
        std::path::Component::Normal(p) => Some(p.to_string_lossy().into_owned()),
        _ => None,
    }).collect();
    parts.join(".")
}

/// The targets' modules, each once, in the plan's order of targets.
fn plan_modules(plan: &Plan) -> Vec<String> {
    let mut seen = rustc_hash::FxHashSet::default();
    plan.targets.iter().flat_map(|t| &t.modules).filter(|m| seen.insert(m.as_str())).cloned().collect()
}

struct Workspace {
    dir: PathBuf,
    /// The toolchain's installation (elan's directory of it).
    prefix: PathBuf,
    /// The toolchain's base dependency set.
    base: PathBuf,
    /// leap's own files in the workspace.
    state: PathBuf,
    /// Whether the last plan ([`Workspace::plan`]) came from the plan cache: what its resolver run observed, the
    /// dependency packages' checkouts among it, is unchanged.
    cached_plan: std::cell::Cell<bool>,
}

impl Workspace {
    fn new(dir: PathBuf) -> Workspace {
        let prefix = toolchain_prefix();
        let base = toolchain_set();
        use_toolchain(&base);
        let state = dir.join(".lake/leap");
        std::fs::create_dir_all(&state).unwrap_or_else(|e| fail(&format!("{}: {e}", state.display())));
        Workspace { dir, prefix, base, state, cached_plan: std::cell::Cell::new(false) }
    }

    /// The build plan of `targets` (`LakeOptions`' `plan`, run in the workspace's directory from the [`resolver`]),
    /// written to `.lake/leap/plan.json`: the cached plan of the same inputs while what its run observed holds
    /// (`build::plan_cache`), `.lake/leap/plans`.
    fn plan(&self, targets: &[String]) -> Plan {
        let path = self.state.join("plan.json");
        let _ = std::fs::remove_file(&path);
        // Lake's resolver is a program of leap's own, run as leap-elab (`IO.appPath`).
        let leap = std::env::current_exe().expect("this executable");
        let resolver = resolver(&self.base, &[]);
        // The resolver's githash ([`resolver_githash`]) is this process's: the plan cache observes it as the run does.
        // SAFETY: the command line's process has one thread; what it starts inherits the environment.
        unsafe { std::env::set_var("LEAN_GITHASH", resolver_githash(&resolver)); }
        let entry = self.state.join("plans").join(plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, targets));
        let cached = plan_cache::lookup(&entry, &path);
        self.cached_plan.set(cached.is_some());
        if let Some(plan) = cached { return plan; }
        let mut args = vec![String::from("plan"), path.display().to_string(), self.prefix.display().to_string(),
            self.kept().display().to_string()];
        args.extend(targets.iter().cloned());
        let (code, observed, output) = run_main(&resolver, "LakeOptions", &args, &leap, &self.dir, &[]);
        std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the resolver's output");
        if code != 0 { std::process::exit(1); }
        let plan = Plan::load(&path);
        if let Some(observed) = observed {
            std::fs::create_dir_all(entry.parent().expect("the plans' directory")).expect("create the plans' directory");
            plan_cache::store(&entry, &path, &plan, &observed);
        }
        plan
    }

    /// The builds of `modules`, each made afresh, in order: while the user's cache lacks a module of the workspace's
    /// other packages, first their download from the release server's cache ([`Workspace::fetch_dependencies`]), also
    /// when the workspace imports none of them yet, and the build of those still missing in `.lake/leap/dependencies`,
    /// so that the workspace's own modules build over the set of them ([`Workspace::dependency_set`]) from the start,
    /// as every later build finds them; then the build of `modules` in `.lake/leap/build`, over that set, or over the
    /// base set while a dependency fails. The last build makes the workspace's set of what it and the earlier builds
    /// built ([`Workspace::with_earlier`]).
    fn build(&self, plan: &Plan, modules: &[String]) -> Vec<PathBuf> {
        self.natives(plan);
        let dependencies = plan.dependencies();
        let first = self.state.join("dependencies");
        let mut builds = Vec::new();
        let mut base = self.dependency_set(plan);
        if dependencies.is_empty() {
            // A workspace that imports none of its dependency packages yet has them ready for when it does.
            self.fetch_dependencies(plan);
        }
        if base.is_none() && !dependencies.is_empty() {
            let what = dependencies_label(&dependencies);
            match self.fetch_dependencies(plan) {
                crate::build::dependency_cache::Got::Missing =>
                    println!("{what} not in the leap cache, building from source ({} modules, one-time)", dependencies.len()),
                _ => {
                    base = self.dependency_set(plan);
                    if base.is_none() { println!("building the modules of {what} the leap cache lacks from source"); }
                }
            }
        }
        if base.is_none() && !dependencies.is_empty() {
            let names: Vec<String> = dependencies.iter().map(|m| m.name.clone()).collect();
            self.run(plan, &self.base, &first, &names, &dependencies);
            builds.push(first);
            base = self.dependency_set(plan);
        } else if first.exists() {
            std::fs::remove_dir_all(&first).expect("remove the earlier build");
        }
        if base.is_some() { self.keep(&dependencies); }
        let base = base.unwrap_or_else(|| self.base.clone());
        let out = self.state.join("build");
        self.run(plan, &base, &out, modules, &plan.modules.iter().collect::<Vec<_>>());
        let base_set = load_set(&base);
        let made = self.with_earlier(&base_set, &out, built_modules(&out));
        crate::build::deps::DependencySet::update(&self.set(), &base_set, &out.join("artifacts"), &made, &base.join("head.jsonl"));
        builds.push(out);
        builds
    }

    /// The build of `modules` over the set `base` in `out`, made afresh (a build's directory holds that build's outputs
    /// alone: what carries over between builds is the user's cache), its log beside it (`OUT.log`): when the user's
    /// cache has each of `wanted` that the set lacks, in the plan's order, the build is theirs (`cached_build`), with no
    /// build process; otherwise the build takes the requested `modules` still missing from the set.
    fn run(&self, plan: &Plan, base: &Path, out: &Path, modules: &[String], wanted: &[&crate::build::plan::Module]) {
        if out.exists() { std::fs::remove_dir_all(out).expect("remove the earlier build"); }
        let base_set = load_set(base);
        let present: rustc_hash::FxHashSet<&str> = base_set.names().collect();
        let unbuilt: Vec<_> = wanted.iter().copied().filter(|m| !present.contains(m.name.as_str())).collect();
        let cache = crate::build::user_cache::UserCache::open();
        if let Some(hits) = cached_artifacts(&cache, &base_set, &unbuilt, &plan.settings()) {
            cached_build(&cache, out, &hits);
        } else {
            let mut build = Command::new(std::env::current_exe().expect("this executable"));
            let targets = modules.iter().filter(|m| !present.contains(m.as_str()));
            build.arg("build").arg("--plan").arg(self.state.join("plan.json")).arg(base).arg(out).args(targets);
            quiet_build(build.current_dir(&self.dir).stdin(Stdio::null()), out, &out.with_extension("log"));
        }
    }

    /// The native inputs of the plan's libraries that take more than their modules ([`Plan::natives`]), built by Lake's
    /// build of the workspace (`LakeOptions`' `natives`, the [`resolver`] run in the workspace with Lake's release
    /// caches off and leap as the `lean` the targets' programs find: [`lean_main`]): each library's extra dependency
    /// targets, and its link objects and libraries linked into one shared library ([`link_natives`]), which
    /// `.lake/leap/natives.json` names for each of the library's modules, for the build to load before their native
    /// code (`precompiled::set_natives`). Libraries of the dependency packages alone, of the same list as the last
    /// build's, whose outputs are all there, under a plan from the plan cache (the packages' checkouts unchanged), are
    /// the last build's: Lake's build of them is not run again.
    fn natives(&self, plan: &Plan) {
        let path = self.state.join("natives.json");
        let _ = std::fs::remove_file(&path);
        if plan.natives.is_empty() { return; }
        let list = self.state.join("natives.txt");
        let lines: String = plan.natives.iter().map(|n| format!("{} {}\n", n.package, n.library)).collect();
        let built = self.state.join("natives-built.json");
        let unchanged = self.cached_plan.get()
            && plan.natives.iter().all(|n| plan.root.as_deref() != Some(n.package.as_str()))
            && std::fs::read_to_string(&list).is_ok_and(|last| last == lines)
            && std::fs::read_to_string(&built).ok().and_then(|text| serde_json::from_str::<Vec<serde_json::Value>>(&text).ok())
                .is_some_and(|rows| rows.iter().all(|row| ["objects", "libraries"].iter().all(|field| {
                    row[field].as_array().is_some_and(|files| files.iter().all(|f| f.as_str().is_some_and(|f| self.dir.join(f).exists())))
                })));
        std::fs::write(&list, &lines).unwrap_or_else(|e| fail(&format!("{}: {e}", list.display())));
        if !unchanged { self.build_natives(&list, &built); }
        self.link_natives_of(plan, &built, &path);
    }

    /// Lake's build of the libraries the file `list` names ([`Workspace::natives`]), what it built written to `built`.
    fn build_natives(&self, list: &Path, built: &Path) {
        // The Lean installation the resolver's Lake runs with (`loadWorkspaceHere`'s install path): `bin/lean`, leap, and
        // `include/lean`, Lean's C headers, which a package's `buildO` compiles against (`getLeanIncludeDir`), as stock's
        // toolchain has them.
        let leap = std::env::current_exe().expect("this executable");
        let sysroot = &self.state;
        let bin = sysroot.join("bin");
        std::fs::create_dir_all(&bin).unwrap_or_else(|e| fail(&format!("{}: {e}", bin.display())));
        let lean = bin.join("lean");
        let _ = std::fs::remove_file(&lean);
        std::os::unix::fs::symlink(&leap, &lean).unwrap_or_else(|e| fail(&format!("{}: {e}", lean.display())));
        let include = sysroot.join("include/lean");
        std::fs::create_dir_all(&include).unwrap_or_else(|e| fail(&format!("{}: {e}", include.display())));
        for (name, text) in LEAN_HEADERS {
            std::fs::write(include.join(name), text).unwrap_or_else(|e| fail(&format!("{}: {e}", include.display())));
        }
        let search = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap_or_default());
        // A run that fails leaves no record of what an earlier one built.
        let _ = std::fs::remove_file(built);
        let args = [String::from("natives"), list.display().to_string(), built.display().to_string(), sysroot.display().to_string()];
        let (code, _, output) = run_main(&resolver(&self.base, &[]), "LakeOptions", &args, &leap, &self.dir,
            &[("LAKE_NO_CACHE", "1".into()), ("PATH", search)]);
        std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the resolver's output");
        if code != 0 { std::process::exit(1); }
    }

    /// `.lake/leap/natives.json` (`path`) from what Lake built of the plan's libraries (`built`, [`Workspace::natives`]).
    fn link_natives_of(&self, plan: &Plan, built: &Path, path: &Path) {
        #[derive(serde::Deserialize)]
        struct Built { package: String, library: String, objects: Vec<PathBuf>, libraries: Vec<PathBuf> }
        let built: Vec<Built> = serde_json::from_str(&std::fs::read_to_string(&built).unwrap_or_else(|e| fail(&format!("{}: {e}", built.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", built.display())));
        let rows: Vec<serde_json::Value> = plan.natives.iter().map(|n| {
            let b = built.iter().find(|b| b.package == n.package && b.library == n.library)
                .unwrap_or_else(|| fail(&format!("the resolver built no natives of {} {}", n.package, n.library)));
            let file = (!b.objects.is_empty() || !b.libraries.is_empty()).then(|| link_natives(&b.objects, &b.libraries));
            serde_json::json!({"modules": n.modules, "file": file})
        }).collect();
        std::fs::write(&path, serde_json::Value::Array(rows).to_string()).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    }

    /// `built`, the modules the build in `out` made, then those of the workspace's earlier set that it did not make and
    /// that are still over `base` with the same artifacts of their imports, each linked into `out`'s artifacts: a
    /// module built before stays importable, as the `.olean` files of Lake's earlier builds do.
    fn with_earlier(&self, base: &crate::build::deps::DependencySet, out: &Path, built: Vec<(String, crate::artifact::Hash)>)
        -> Vec<(String, crate::artifact::Hash)>
    {
        let set = self.set();
        // A set a leap of another artifact format wrote has nothing this one imports.
        let format = std::fs::read_to_string(set.join("format")).unwrap_or_default();
        if !set.join("modules.txt").is_file() || format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) { return built; }
        let earlier = crate::build::deps::DependencySet::load(&set);
        let n = base.modules.len();
        if earlier.modules.len() < n || earlier.modules[..n].iter().zip(&base.modules).any(|(a, b)| a.hash != b.hash) {
            return built;
        }
        let key = base.key();
        let store = out.join("artifacts");
        let mut hashes: rustc_hash::FxHashMap<String, crate::artifact::Hash> = built.iter().cloned().collect();
        let mut modules = built;
        // In the earlier set's build order, an import order: a module's imports are decided before it.
        for m in &earlier.modules[n..] {
            if m.header.base != key || hashes.contains_key(&m.header.module) { continue; }
            let manifest = crate::artifact::Artifact::map(&m.path, &m.hash).and_then(|a| a.manifest())
                .unwrap_or_else(|e| fail(&format!("{}: {e}", set.display())));
            if !manifest.iter().all(|i| i.module == m.header.module || hashes.get(&i.module) == Some(&i.hash)) { continue; }
            let to = crate::artifact::path(&store, &m.hash);
            if !to.exists() {
                std::fs::hard_link(&m.path, &to).or_else(|_| std::fs::copy(&m.path, &to).map(drop))
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", to.display())));
            }
            hashes.insert(m.header.module.clone(), m.hash);
            modules.push((m.header.module.clone(), m.hash));
        }
        modules
    }

    /// `.lake/leap/dependencies.txt`: the modules of other packages the workspace's plans took, a name a line, which
    /// each later plan takes as well (`LakeOptions`' `plan`), so that the set of them, which the workspace's own modules
    /// build over ([`Workspace::dependency_set`]), stays the same when the targets change.
    fn kept(&self) -> PathBuf {
        self.state.join("dependencies.txt")
    }

    /// [`Workspace::kept`] with the plan's dependency modules `dependencies` added; written only when that adds one, as
    /// the plan cache observes the file.
    fn keep(&self, dependencies: &[&crate::build::plan::Module]) {
        let path = self.kept();
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let mut names: std::collections::BTreeSet<&str> = text.lines().collect();
        let before = names.len();
        names.extend(dependencies.iter().map(|m| m.name.as_str()));
        if names.len() == before { return; }
        let lines: String = names.iter().map(|n| format!("{n}\n")).collect();
        let staging = path.with_extension(format!("tmp{}", std::process::id()));
        std::fs::write(&staging, lines).unwrap_or_else(|e| fail(&format!("{}: {e}", staging.display())));
        std::fs::rename(&staging, &path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    }

    /// The set of the plan's modules outside the root package, the workspace's dependencies, over the base set, once
    /// the user's cache has each of them: in `~/.cache/leap/sets/KEY`, KEY its identity (`DependencySet::key`), which
    /// workspaces that share the same dependencies share. None while the cache lacks one of them, or when there are none.
    ///
    /// `.lake/leap/dependency-set.json` remembers the set with what decided it: the plan's dependency modules (names,
    /// files, settings, headers) and the stamps of their sources and of the files their elaboration read
    /// (`plan_cache::Stamp`); while those hold, the set is the remembered one, and the sources are not read again.
    fn dependency_set(&self, plan: &Plan) -> Option<PathBuf> {
        let dependencies = plan.dependencies();
        if dependencies.is_empty() { return None; }
        let settings = plan.settings();
        let memo = self.state.join("dependency-set.json");
        let mut inputs = blake3::Hasher::new();
        inputs.update(env!("LEAP_BUILD_ID").as_bytes()).update(self.base.as_os_str().as_encoded_bytes()).update(b"\0");
        for m in &dependencies {
            for part in [m.name.as_bytes(), m.file.as_os_str().as_encoded_bytes(), settings[&m.name].get().as_bytes()] {
                inputs.update(&(part.len() as u64).to_le_bytes()).update(part);
            }
            for i in &m.imports { inputs.update(i.module.as_bytes()).update(i.flags().as_bytes()).update(b"\0"); }
            inputs.update(&[u8::from(m.module)]);
        }
        let inputs = inputs.finalize().to_hex().to_string();
        #[derive(serde::Serialize, serde::Deserialize)]
        struct Memo { inputs: String, set: PathBuf, taken: i64, files: Vec<(PathBuf, crate::build::plan_cache::Stamp)> }
        let remembered = std::fs::read(&memo).ok().and_then(|bytes| serde_json::from_slice::<Memo>(&bytes).ok())
            .filter(|m| m.inputs == inputs && m.set.join("modules.txt").is_file())
            .filter(|m| crate::build::par::map(&m.files.iter().collect::<Vec<_>>(), |(file, s)| {
                s.settled(m.taken) && crate::build::plan_cache::stamp(file) == Some(*s)
            }).into_iter().all(|held| held));
        if let Some(m) = remembered { return Some(m.set); }
        let taken = crate::build::plan_cache::now();
        let base = load_set(&self.base);
        let cache = crate::build::user_cache::UserCache::open();
        let entries = cached_entries(&cache, &base, &dependencies, &settings)?;
        let files: Vec<PathBuf> = dependencies.iter().map(|m| m.file.clone())
            .chain(entries.iter().flat_map(|(_, _, e)| e.reads.iter().cloned())).collect();
        let stamps: Option<Vec<_>> = crate::build::par::map(&files, |f| crate::build::plan_cache::stamp(f)).into_iter().collect();
        let modules: Vec<(String, crate::artifact::Hash)> = entries.into_iter().map(|(m, _, entry)| (m, entry.artifact)).collect();
        let mut key = blake3::Hasher::new();
        for hash in base.modules.iter().map(|m| &m.hash).chain(modules.iter().map(|(_, h)| h)) { key.update(hash); }
        let dir = crate::elab::lean_meta::cache_dir().join("sets").join(key.finalize().to_hex().as_str());
        if !dir.join("modules.txt").is_file() {
            std::fs::create_dir_all(dir.parent().expect("the sets' directory")).expect("create the sets' directory");
            crate::build::deps::DependencySet::write(&dir, &base, cache.store(), &modules, &self.base.join("head.jsonl"));
        }
        if let Some(stamps) = stamps {
            let m = Memo { inputs, set: dir.clone(), taken, files: files.into_iter().zip(stamps).collect() };
            let staging = memo.with_extension(format!("tmp{}", std::process::id()));
            std::fs::write(&staging, serde_json::to_vec(&m).expect("the memo as JSON")).expect("write the dependency set's memo");
            std::fs::rename(&staging, &memo).expect("write the dependency set's memo");
        }
        Some(dir)
    }

    /// The release server's keys of the workspace's dependency packages that the root's manifest pins by git
    /// revision (`build::dependency_cache::key`): the package with the most of the plan's modules first, those the plan
    /// has none of last, in the manifest's order.
    fn package_keys(&self, plan: &Plan) -> Vec<(String, crate::artifact::Hash)> {
        let read = |path: &Path| std::fs::read_to_string(path).ok();
        let Some(manifest) = read(&self.dir.join("lake-manifest.json")) else { return Vec::new() };
        let root: serde_json::Value = serde_json::from_str(&manifest).unwrap_or_default();
        let packages_dir = self.dir.join(root["packagesDir"].as_str().unwrap_or(".lake/packages"));
        let pins = crate::build::dependency_cache::pinned(&manifest).unwrap_or_default();
        let base = load_set(&self.base).key();
        let mut packages: Vec<&str> = packages_by_size(&plan.dependencies()).into_iter().map(|(p, _)| p).collect();
        for (name, _) in &pins {
            if !packages.contains(&name.as_str()) { packages.push(name); }
        }
        packages.into_iter().filter_map(|package| {
            let (_, rev) = pins.iter().find(|(name, _)| name == package)?;
            let own = read(&packages_dir.join(package).join("lake-manifest.json"))
                .map_or_else(Vec::new, |m| crate::build::dependency_cache::pinned(&m).unwrap_or_default());
            Some((package.to_string(), crate::build::dependency_cache::key(&base, package, rev, &own)))
        }).collect()
    }

    /// The workspace's dependency modules from the release server's cache into the user's cache, its packages'
    /// archives ([`Workspace::package_keys`]) tried in order until one is there, saying what came: `Unpacked` when an
    /// archive came, `Had` when the user's cache had one, `Missing` when the server has none or cannot be reached.
    fn fetch_dependencies(&self, plan: &Plan) -> crate::build::dependency_cache::Got {
        use crate::build::dependency_cache::Got;
        for (package, key) in self.package_keys(plan) {
            match crate::build::dependency_cache::get(&key, &crate::elab::lean_meta::cache_dir()) {
                Ok(Got::Unpacked { bytes, files }) => {
                    println!("downloaded {package} ({} modules, {} MB) from the leap cache", files / 2, bytes / 1_000_000);
                    return Got::Unpacked { bytes, files };
                }
                Ok(Got::Had) => return Got::Had,
                Ok(Got::Missing) => {}
                Err(e) => {
                    println!("warning: the leap cache: {e}");
                    return Got::Missing;
                }
            }
        }
        Got::Missing
    }

    /// `leap cache get`: the workspace's dependency packages from the release server's cache, unless the user's cache
    /// has them: the exit status.
    fn cache_get(&self) -> i32 {
        let plan = self.plan(&[]);
        if !plan.dependencies().is_empty() && self.dependency_set(&plan).is_some() {
            println!("the workspace's dependencies are in the local cache");
            return 0;
        }
        match self.fetch_dependencies(&plan) {
            crate::build::dependency_cache::Got::Unpacked { .. } => 0,
            crate::build::dependency_cache::Got::Had => {
                println!("the workspace's dependencies are in the local cache, downloaded from the leap cache before");
                0
            }
            crate::build::dependency_cache::Got::Missing => {
                println!("the workspace's dependencies are not in the leap cache: `leap build` builds them from source");
                1
            }
        }
    }

    /// The archive of the workspace's dependency modules for the release server's cache, from the user's cache, which
    /// a build of the workspace filled (`build::dependency_cache::pack`), in `out`: the exit status.
    fn pack_dependencies(&self, out: &Path) -> i32 {
        let plan = self.plan(&[]);
        let dependencies = plan.dependencies();
        if dependencies.is_empty() { fail("the workspace has no dependencies to pack"); }
        let cache = crate::build::user_cache::UserCache::open();
        let entries = cached_entries(&cache, &load_set(&self.base), &dependencies, &plan.settings())
            .unwrap_or_else(|| fail("the user's cache lacks a dependency module: build the workspace (`leap build`) first"));
        let root = crate::elab::lean_meta::cache_dir();
        let mut files = Vec::with_capacity(2 * entries.len());
        for (_, key, entry) in &entries {
            files.push(PathBuf::from("index").join(crate::artifact::hex(key)));
            let artifact = crate::artifact::path(cache.store(), &entry.artifact);
            files.push(artifact.strip_prefix(&root).expect("the store in the user's cache").to_path_buf());
        }
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get() as u32);
        let Some((_, key)) = self.package_keys(&plan).into_iter().next() else {
            fail("the workspace's manifest pins no dependency package by git revision")
        };
        let archive = crate::build::dependency_cache::pack(&key, &root, &files, out, threads).unwrap_or_else(|e| fail(&e));
        let bytes = std::fs::metadata(&archive).map_or(0, |m| m.len());
        println!("packed {} ({} modules, {} MB): {}", dependencies_label(&dependencies), dependencies.len(), bytes / 1_000_000, archive.display());
        0
    }

    /// The workspace's set: the base set and the workspace's modules built so far.
    fn set(&self) -> PathBuf {
        self.state.join("set")
    }

    /// The executable `exe`'s file: a program executable (`crate::launch`) that runs the root's `main` from the
    /// workspace's set with its arguments, on the toolchain's base set.
    fn launcher(&self, exe: &crate::build::plan::Exe) {
        let modules = std::fs::read_to_string(self.set().join("modules.txt"))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", self.set().join("modules.txt").display())));
        let toolchain = load_set(&self.base);
        let runtime = std::env::current_exe().expect("this executable").display().to_string();
        crate::launch::write_executable(&self.dir.join(&exe.file), &crate::launch::Payload {
            runtime, toolchain: crate::artifact::hex(&toolchain.key()), root: exe.root.clone(), modules });
    }
}

/// Where a command's build log goes, as Lake's `mkBuildConfig` sends it: `lake build`'s to standard output, ending
/// with its success line; the others' (`lake exe`, `lake lean`) to standard error, without it.
#[derive(Clone, Copy, PartialEq)]
enum Log { Build, Other }

/// Write the progress and messages of `builds` ([`Workspace::build`]) as Lake does (`✔ [i/n] Built M`, with messages
/// the icon of their highest severity, `⚠` for a warning, `ℹ` for an info; `[i/n] Replayed M` for a module the user's
/// cache had that has messages; `✖ [i/n] Building M` and its errors; `SEVERITY: FILE:LINE:COL: TEXT`) to `log`'s stream, each module as the last build that has it reports it,
/// then their outcome: whether a module failed.
fn report(ws: &Workspace, plan: &Plan, builds: &[PathBuf], log: Log) -> bool {
    use std::io::Write;
    let mut w: Box<dyn Write> = match log { Log::Build => Box::new(std::io::stdout().lock()), Log::Other => Box::new(std::io::stderr().lock()) };
    let mut rows: Vec<(&Path, serde_json::Value)> = Vec::new();
    for out in builds.iter().rev() {
        let seen: rustc_hash::FxHashSet<String> = rows.iter().map(|(_, r)| r["module"].as_str().expect("a status row's module").to_owned()).collect();
        let mut own: Vec<(&Path, serde_json::Value)> = std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status").lines()
            .map(|l| (out.as_path(), serde_json::from_str::<serde_json::Value>(l).expect("a status row")))
            .filter(|(_, r)| !seen.contains(r["module"].as_str().expect("a status row's module"))).collect();
        own.append(&mut rows);
        rows = own;
    }
    let files: rustc_hash::FxHashMap<&str, &Path> = plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let mut failed = Vec::new();
    for (i, (out, row)) in rows.iter().enumerate() {
        let m = row["module"].as_str().expect("a status row's module");
        let progress = format!("[{}/{}]", i + 1, rows.len());
        let file = files.get(m.replace(['«', '»'], "").as_str()).map(|f| f.strip_prefix(&ws.dir).unwrap_or(f).display().to_string()).unwrap_or_default();
        let messages = std::fs::read_to_string(out.join(format!("{m}.messages"))).unwrap_or_default();
        let lines = lake_messages(&messages, &file);
        let error = lines.iter().any(|(severity, _)| *severity == "error");
        // Lake's `reportJob`: the icon of the log's highest level.
        let icon = if lines.is_empty() { '✔' } else if lines.iter().any(|(severity, _)| *severity == "warning") { '⚠' } else { 'ℹ' };
        // A module the user's cache had is Lake's replayed job, shown only with its messages (`reportJob`).
        let cached = row["cached"] == true;
        let written = match row["status"].as_str() {
            Some("built") if cached && lines.is_empty() => continue,
            Some("built") if cached && !error => writeln!(w, "{icon} {progress} Replayed {m}"),
            Some("built") if !error => writeln!(w, "{icon} {progress} Built {m}"),
            Some("blocked") => continue,
            _ => { failed.push(m.to_owned()); writeln!(w, "✖ {progress} Building {m}") }
        };
        written.expect("write the build's log");
        for (_, line) in &lines { writeln!(w, "{line}").expect("write the build's log"); }
        if row["status"] == "failed" && lines.iter().all(|(severity, _)| *severity != "error") {
            writeln!(w, "error: {m}: {}", row["reason"].as_str().unwrap_or("failed")).expect("write the build's log");
        }
    }
    if failed.is_empty() {
        if log == Log::Build { writeln!(w, "Build completed successfully.").expect("write the build's log"); }
        return false;
    }
    writeln!(w, "Some required targets logged failures:").expect("write the build's log");
    for m in &failed { writeln!(w, "- {m}").expect("write the build's log"); }
    writeln!(w, "error: build failed").expect("write the build's log");
    true
}

/// A module's messages (`LINE:COL[-LINE:COL]: SEVERITY[(KIND)]: TEXT` and its continuation lines) as Lake prints them for
/// the module's source `file`, each with its severity: `SEVERITY: FILE:LINE:COL: TEXT`, the text trimmed.
fn lake_messages(messages: &str, file: &str) -> Vec<(&'static str, String)> {
    // Each message's severity, position and text.
    let mut parsed: Vec<(&'static str, Option<(&str, &str)>, String)> = Vec::new();
    for line in messages.lines() {
        let header = (|| {
            let (position, rest) = line.split_once(": ")?;
            let start = position.split('-').next()?;
            let (l, c) = start.split_once(':')?;
            if !l.bytes().all(|b| b.is_ascii_digit()) || !c.bytes().all(|b| b.is_ascii_digit()) { return None; }
            let (severity, text) = rest.split_once(':')?;
            let severity = match severity.split('(').next()? { "info" => "info", "warning" => "warning", "error" => "error", _ => return None };
            Some((severity, (l, c), text.strip_prefix(' ').unwrap_or(text)))
        })();
        match (header, parsed.last_mut()) {
            (Some((severity, at, text)), _) => parsed.push((severity, Some(at), text.to_owned())),
            (None, Some((_, _, last))) => { last.push('\n'); last.push_str(line); }
            (None, None) => parsed.push(("info", None, line.to_owned())),
        }
    }
    parsed.into_iter().map(|(severity, at, text)| (severity, match at {
        Some((l, c)) => format!("{severity}: {file}:{l}:{c}: {}", text.trim()),
        None => text,
    })).collect()
}

/// The user cache's entries of `modules` (an import order of modules over the set `base`), each keyed by its source,
/// settings (`settings`) and its imports' artifacts, the set's or the entries' before it: none unless the cache has
/// every one.
fn cached_artifacts(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>)
    -> Option<Vec<(String, crate::build::user_cache::Entry)>>
{
    Some(cached_entries(cache, base, modules, settings)?.into_iter().map(|(m, _, entry)| (m, entry)).collect())
}

/// [`cached_artifacts`], with each module's key in the user's cache.
fn cached_entries(cache: &crate::build::user_cache::UserCache, base: &crate::build::deps::DependencySet,
    modules: &[&crate::build::plan::Module], settings: &std::collections::HashMap<String, Box<serde_json::value::RawValue>>)
    -> Option<Vec<(String, crate::artifact::Hash, crate::build::user_cache::Entry)>>
{
    let key = base.key();
    let mut hashes: rustc_hash::FxHashMap<&str, crate::artifact::Hash> =
        base.modules.iter().map(|m| (m.header.module.as_str(), m.hash)).collect();
    let mut entries = Vec::with_capacity(modules.len());
    for m in modules {
        let source = std::fs::read(&m.file).ok()?;
        let imports: Vec<crate::artifact::Hash> = m.imports.iter().map(|i| hashes.get(i.module.as_str()).copied()).collect::<Option<_>>()?;
        let module_key = crate::build::user_cache::UserCache::key(&key, &m.name, &source, settings[&m.name].get(), &imports);
        let entry = cache.lookup(&module_key)?;
        hashes.insert(&m.name, entry.artifact);
        entries.push((m.name.clone(), module_key, entry));
    }
    Some(entries)
}

/// The build in `out` of modules the user's cache has (`cached_artifacts`): each one's artifact in its store, its
/// messages and its status row, as the build of a plan writes them for a module it takes from the cache.
fn cached_build(cache: &crate::build::user_cache::UserCache, out: &Path, hits: &[(String, crate::build::user_cache::Entry)]) {
    let store = out.join("artifacts");
    std::fs::create_dir_all(&store).unwrap_or_else(|e| fail(&format!("{}: {e}", store.display())));
    let mut status = String::new();
    for (m, entry) in hits {
        cache.fetch(&entry.artifact, &store);
        if !entry.messages.is_empty() {
            let file = out.join(format!("{m}.messages"));
            std::fs::write(&file, &entry.messages).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
        }
        let row = serde_json::json!({"module": m, "status": "built", "artifact": crate::artifact::hex(&entry.artifact),
            "cached": true, "onStandIns": false});
        status.push_str(&format!("{row}\n"));
    }
    let file = out.join("status.jsonl");
    std::fs::write(&file, status).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
}

/// The source of `LakeOptions`, the resolver of Lake workspaces (elab/lean-meta/LakeOptions.lean).
const LAKE_OPTIONS: &str = include_str!("../lean-meta/LakeOptions.lean");

/// The dependency set in `dir`, loaded once by this command: the sets a command reads other than the workspace's own
/// (`.lake/leap/set`, which its build replaces), the toolchain's and those of `~/.cache/leap/sets`, are written once
/// and never rewritten.
fn load_set(dir: &Path) -> std::rc::Rc<crate::build::deps::DependencySet> {
    thread_local! {
        static LOADED: std::cell::RefCell<rustc_hash::FxHashMap<PathBuf, std::rc::Rc<crate::build::deps::DependencySet>>> = Default::default();
    }
    LOADED.with_borrow_mut(|loaded| loaded.entry(dir.to_path_buf())
        .or_insert_with(|| std::rc::Rc::new(crate::build::deps::DependencySet::load(dir))).clone())
}

/// The set of the resolver: the base set `base` and leap's build of `LakeOptions` over it ([`program_set`], the build with
/// the environment variables `env`).
fn resolver(base: &Path, env: &[(&str, String)]) -> PathBuf {
    program_set(base, "resolver", "LakeOptions", LAKE_OPTIONS, env)
}

/// The githash the resolver of the set `resolver` runs with (`LEAN_GITHASH`): `leap-KEY`, KEY the resolver's key. Lake's
/// configuration caches (`.lake/config/N/lakefile.olean`) carry it in their trace: the resolver imports only the caches
/// it wrote, and elaborates a lakefile whose cache another toolchain wrote, stock's included.
fn resolver_githash(resolver: &Path) -> String {
    format!("leap-{}", resolver.parent().and_then(Path::file_name).expect("the resolver's key").to_string_lossy())
}

/// The Lake options (`LakeOptions`' `options`, a JSON object by module) of the modules the file `targets` lists, in the
/// workspace `dir`, as a file build resolves its project's (`build::options`): run from leap's build of the resolver
/// over the toolchain set this process runs on (`LEAP_TOOLCHAIN`), or else the installed one ([`toolchain_set`]), on
/// that set (the builds' `LEAP_TOOLCHAIN`; a file build's process has threads, and starts them in no other
/// environment).
pub(crate) fn lake_options(dir: &Path, modules: &[&str]) -> serde_json::Map<String, serde_json::Value> {
    let toolchain = std::env::var_os("LEAP_TOOLCHAIN").map_or_else(toolchain_set, PathBuf::from);
    let on = ("LEAP_TOOLCHAIN", toolchain.display().to_string());
    let resolver = resolver(&toolchain, std::slice::from_ref(&on));
    let leap = std::env::current_exe().expect("this executable");
    let prefix = toolchain_prefix();
    let entry = crate::elab::lean_meta::cache_dir().join("options")
        .join(plan_cache::key(&resolver, &leap, dir, &prefix, &[]));
    let (mut rows, mut observed) = plan_cache::lookup_rows(&entry).unwrap_or_default();
    let missing: Vec<&str> = modules.iter().copied().filter(|m| !rows.contains_key(*m)).collect();
    if !missing.is_empty() {
        let list = entry.with_extension(format!("modules{}", std::process::id()));
        std::fs::create_dir_all(entry.parent().expect("the options' directory")).expect("create the options' directory");
        std::fs::write(&list, missing.join("\n")).expect("write the modules to resolve");
        let args = [String::from("options"), list.display().to_string(), prefix.display().to_string()];
        let (code, run, output) = run_main(&resolver, "LakeOptions", &args, &leap, dir, &[on, ("LEAN_GITHASH", resolver_githash(&resolver))]);
        let _ = std::fs::remove_file(&list);
        if code != 0 { fail(&format!("Lake option resolution in {} failed: {}", dir.display(), String::from_utf8_lossy(&output))); }
        let resolved: serde_json::Map<String, serde_json::Value> = serde_json::from_slice(&output).expect("resolved Lake module options");
        rows.extend(resolved);
        if let Some(run) = run {
            plan_cache::merge(&mut observed, run);
            plan_cache::store_rows(&entry, &rows, &observed);
        }
    }
    modules.iter().map(|&m| (m.to_owned(), rows[m].clone())).collect()
}

/// `lake-options DIR MODULE...`: the Lake options of the MODULEs in the workspace DIR, as a file build resolves them
/// ([`lake_options`]), printed as a JSON object by module: a run of many file builds in one workspace resolves their
/// modules at once first.
pub fn lake_options_command(args: &[String]) -> i32 {
    let [dir, modules @ ..] = args else { fail("expected `lake-options DIR MODULE...`") };
    let dir = std::fs::canonicalize(dir).unwrap_or_else(|e| fail(&format!("{dir}: {e}")));
    let modules: Vec<&str> = modules.iter().map(String::as_str).collect();
    println!("{}", serde_json::Value::Object(lake_options(&dir, &modules)));
    0
}

/// The source of stock's elaboration-data exporter (bench/term-elab/TermElab.lean), whose `meta` mode writes what each
/// module gives its importers.
const TERM_ELAB: &str = include_str!("../../bench/term-elab/TermElab.lean");

/// `meta-export SET OUT MODULE... [-- MODULE...]`: `TermElab.lean meta OUT MODULE... [-- MODULE...]` run by leap over the
/// dependency set SET, from its artifacts: the elaboration data of the MODULEs' import closure (of the modules after
/// `--` if given) as Lean's `importModules` reads it from the modules SET has, in stock's metadata format. The
/// program's exit status.
pub fn meta_export(args: &[String]) -> i32 {
    let [set, out, rest @ ..] = args else { fail("expected `meta-export SET OUT MODULE... [-- MODULE...]`") };
    let set = std::fs::canonicalize(set).unwrap_or_else(|e| fail(&format!("{set}: {e}")));
    let out = std::path::absolute(out).expect("the export's directory");
    use_toolchain(&toolchain_set());
    let program = program_set(&set, "term-elab", "Leap.TermElab", TERM_ELAB, &[]);
    let mut run = vec![String::from("meta"), out.display().to_string()];
    run.extend(rest.iter().cloned());
    let leap = std::env::current_exe().expect("this executable");
    let (code, _, output) = run_main(&program, "Leap.TermElab", &run, &leap, &std::env::current_dir().expect("the current directory"), &[]);
    std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the exporter's output");
    code
}

/// The set of the base set `base` and leap's build of the program module `module`, of source `source`, over it, with the
/// environment variables `env` and no stock file (`LEAP_LEAN_PATH`): made once per base set and source, in
/// `~/.cache/leap/KIND/KEY`.
fn program_set(base: &Path, kind: &str, module: &str, source: &str, env: &[(&str, String)]) -> PathBuf {
    let base_set = load_set(base);
    let mut key = blake3::Hasher::new();
    key.update(&base_set.key());
    key.update(source.as_bytes());
    let dir = crate::elab::lean_meta::cache_dir().join(kind).join(&key.finalize().to_hex()[..32]);
    if dir.join("set/modules.txt").is_file() { return dir.join("set"); }
    // Built beside its place and renamed into it, so that a program's set exists only complete.
    let work = dir.with_extension(format!("{}.tmp", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).unwrap_or_else(|e| fail(&format!("{}: {e}", work.display())));
    let file = work.join(format!("{module}.lean"));
    std::fs::write(&file, source).expect("write the program's source");
    let (is_module, imports) = crate::build::plan::parse_imports(source)
        .unwrap_or_else(|(_, e)| fail(&format!("{module}'s header: {e}")));
    let imports: Vec<serde_json::Value> = imports.iter().map(|i| serde_json::json!({"module": i.module, "importAll": i.import_all,
        "isExported": i.is_exported, "isMeta": i.is_meta})).collect();
    let plan = serde_json::json!({"targets": [], "env": [], "natives": [], "modules": [{"name": module, "file": file, "package": null, "module": is_module,
        "imports": imports, "settings": [], "precompile": false}]});
    std::fs::write(work.join("plan.json"), plan.to_string()).expect("write the program's plan");
    let out = work.join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    build.arg("build").arg("--plan").arg(work.join("plan.json")).arg(base).arg(&out).arg(module).envs(env.iter().map(|(k, v)| (k, v))).env_remove("LEAP_LEAN_PATH");
    quiet_build(build.stdin(Stdio::null()), &out, &work.join("build.log"));
    let built = built_modules(&out);
    if built.is_empty() {
        let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
        fail(&format!("leap's build of {module} failed (see {}):\n{messages}", work.join("build.log").display()));
    }
    crate::build::deps::DependencySet::write(&work.join("set"), &base_set, &out.join("artifacts"), &built, &base.join("head.jsonl"));
    std::fs::create_dir_all(dir.parent().expect("the programs' directory")).expect("create the programs' directory");
    // A concurrent `leap` that made it first leaves its own.
    if std::fs::rename(&work, &dir).is_err() { let _ = std::fs::remove_dir_all(&work); }
    dir.join("set")
}

/// The build in `out` of the command `build` (`leap-elab build`), its output in `log`; it fails when the build did not
/// end (a module's failure is the build's status row, not its exit status).
fn quiet_build(build: &mut Command, out: &Path, log: &Path) {
    let log_file = std::fs::File::create(log).unwrap_or_else(|e| fail(&format!("{}: {e}", log.display())));
    let status = build.stdout(log_file.try_clone().expect("the build's log")).stderr(log_file).status().expect("run the build");
    if !status.success() || !out.join("status.jsonl").is_file() {
        fail(&format!("the build ended with {status}: see {}", log.display()));
    }
}

/// The modules the build in `out` built, in build order, with their artifacts: those with an artifact, whose imports
/// have one too.
fn built_modules(out: &Path) -> Vec<(String, crate::artifact::Hash)> {
    std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status").lines().filter_map(|l| {
        let row: serde_json::Value = serde_json::from_str(l).expect("a status row");
        let hash = crate::artifact::of_hex(row["artifact"].as_str()?).expect("an artifact hash");
        Some((row["module"].as_str().expect("a status row's module").to_owned(), hash))
    }).collect()
}

/// Module `module`'s `main` run from the dependency set `set` with the arguments `args` in the directory `cwd`, as its
/// executable `app` runs (`IO.appPath`): the build of a module that imports `module` alone over `set` runs it
/// (`--run-main`), `module` from its artifact, with the environment variables `env` and no stock file
/// (`LEAP_LEAN_PATH`). Its exit status, what it observed outside its process when its `main` returned, and its output;
/// standard input is the program's.
pub fn run_main(set: &Path, module: &str, args: &[String], app: &Path, cwd: &Path, env: &[(&str, String)])
    -> (i32, Option<lean_rt::prims::io::Observed>, Vec<u8>)
{
    let dir = std::env::temp_dir().join(format!("leap-run-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create the run's directory");
    // The program's module, named apart from every workspace's (`Leap` names leap's own).
    let file = dir.join("RunMain.lean");
    std::fs::write(&file, format!("import {module}\n")).expect("write the run's module");
    // Lean's header of `import MODULE` (`HeaderSyntax.imports`): Init, Init for `meta`, then MODULE.
    let import = |m: &str, meta: bool| serde_json::json!({"module": m, "importAll": false, "isExported": true, "isMeta": meta});
    let plan = serde_json::json!({"targets": [], "env": [], "natives": [], "modules": [{"name": "Leap.RunMain", "file": file, "package": null, "module": false,
        "imports": [import("Init", false), import("Init", true), import(module, false)], "settings": [], "precompile": false}]});
    std::fs::write(dir.join("plan.json"), plan.to_string()).expect("write the run's plan");
    let out = dir.join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    build.arg("build").arg("--plan").arg(dir.join("plan.json")).arg(set).arg(&out).arg("Leap.RunMain").arg("--app-path").arg(app)
        .arg("--run-main").args(args).envs(env.iter().map(|(k, v)| (k, v))).env_remove("LEAP_LEAN_PATH");
    quiet_build(build.current_dir(cwd).stdin(Stdio::inherit()), &out, &dir.join("build.log"));
    let row: serde_json::Value = serde_json::from_str(std::fs::read_to_string(out.join("status.jsonl")).expect("the run's status").trim())
        .expect("the run's status row");
    if row["status"] != "built" {
        fail(&format!("{module}: {}; see {}", row["reason"].as_str().unwrap_or("the program's module did not load"), dir.join("build.log").display()));
    }
    let (code, output) = program_exit(&out, "Leap.RunMain");
    let observed = std::fs::read(out.join("Leap.RunMain.observed")).ok()
        .map(|o| serde_json::from_slice(&o).expect("the program's observations"));
    std::fs::remove_dir_all(&dir).expect("remove the run's directory");
    (code, observed, output)
}

/// The shared library of a library's link inputs, `objects` (its `moreLinkObjs` and its package's `extern_lib`s) and
/// `libraries` (its `moreLinkLibs`), linked by the system's C compiler as Lake links a library's shared library: kept
/// in the user cache by their contents.
/// Lean v4.35.0's C headers (`include/lean`), which leap's runtime objects and C API follow.
const LEAN_HEADERS: [(&str, &str); 6] = [
    ("lean.h", include_str!("../lean-sysroot/include/lean/lean.h")),
    ("config.h", include_str!("../lean-sysroot/include/lean/config.h")),
    ("mimalloc.h", include_str!("../lean-sysroot/include/lean/mimalloc.h")),
    ("version.h", include_str!("../lean-sysroot/include/lean/version.h")),
    ("lean_gmp.h", include_str!("../lean-sysroot/include/lean/lean_gmp.h")),
    ("lean_libuv.h", include_str!("../lean-sysroot/include/lean/lean_libuv.h")),
];

fn link_natives(objects: &[PathBuf], libraries: &[PathBuf]) -> PathBuf {
    let mut key = blake3::Hasher::new();
    for file in objects.iter().chain(libraries) {
        key.update(&std::fs::read(file).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display()))));
        key.update(&[0]);
    }
    let lib = crate::elab::lean_meta::cache_dir().join("native/libraries").join(format!("{}.so", &key.finalize().to_hex()[..32]));
    if lib.is_file() { return lib; }
    std::fs::create_dir_all(lib.parent().expect("the libraries' directory")).unwrap_or_else(|e| fail(&format!("{}: {e}", lib.display())));
    // Linked beside its place and renamed into it, so that a library exists only complete. The inputs are one group: an
    // archive's members are taken for any input's undefined symbols, whatever their order (lean-cvc5 lists libcadical.a
    // before the libcvc5.a that needs it), as Lean's lld takes them.
    let tmp = lib.with_extension(format!("so.tmp{}", std::process::id()));
    let status = Command::new("cc").arg("-shared").arg("-o").arg(&tmp)
        .arg("-Wl,--start-group").args(objects).args(libraries).arg("-Wl,--end-group")
        .args(cxx_runtime(objects)).status().unwrap_or_else(|e| fail(&format!("cc: {e}")));
    if !status.success() { fail(&format!("linking the natives of {}: cc {status}", objects.iter().chain(libraries).map(|f| f.display().to_string()).collect::<Vec<_>>().join(" "))); }
    std::fs::rename(&tmp, &lib).unwrap_or_else(|e| fail(&format!("{}: {e}", lib.display())));
    lib
}

/// The C++ runtime that the C++ among `objects` needs, as the link's arguments, from their undefined symbols: libc++'s
/// (`-lc++ -lc++abi`, which cvc5's `ffi.o` built with `-stdlib=libc++` takes) for names in its `std::__1`, libstdc++'s
/// for other C++ runtime names, none for C. Stock's shared library has its libc++ from Lean's own; ours links the
/// system's, which comes in as the library's dependency.
fn cxx_runtime(objects: &[PathBuf]) -> Vec<&'static str> {
    let out = Command::new("nm").args(["-u", "--format=just-symbols"]).args(objects).stderr(Stdio::null()).output()
        .unwrap_or_else(|e| fail(&format!("nm: {e}")));
    let symbols = String::from_utf8_lossy(&out.stdout);
    if symbols.lines().any(|s| s.contains("St3__1")) {
        vec!["-lc++", "-lc++abi"]
    } else if symbols.lines().any(|s| s.starts_with("_ZNSt") || s.starts_with("_ZNKSt") || s.starts_with("__cxa_") || s.starts_with("__gxx_personality")) {
        vec!["-lstdc++"]
    } else {
        Vec::new()
    }
}

/// Entry point when invoked under the name `lean`:
/// - `lean --version` / `-v`: version string matching `vscode-lean4`'s `leanVersionRegex`
/// - `lean --print-prefix` / `--print-libdir`: toolchain directory queries
/// - `lean --server [ARGS...]`: LSP coordinator
/// - `lean --worker [ARGS...]`: LSP file worker
/// - `lean --run FILE [ARG…]`: builds and runs FILE over the base set (for Lake target helpers)
pub fn lean_main(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--version" || a == "-v") {
        println!("Lean (version {LEAN_VERSION_TAG}, x86_64-unknown-linux-gnu, commit {LEAP_COMMIT}, leap)");
        return 0;
    }
    if args.iter().any(|a| a == "--print-prefix") {
        let prefix = exe_root().unwrap_or_else(|| std::env::current_dir().expect("cwd"));
        println!("{}", prefix.display());
        return 0;
    }
    if args.iter().any(|a| a == "--print-libdir") {
        let prefix = exe_root().unwrap_or_else(|| std::env::current_dir().expect("cwd"));
        println!("{}", prefix.join("lib/lean").display());
        return 0;
    }
    if let Some(pos) = args.iter().position(|a| a == "--server") {
        let mut rest = Vec::with_capacity(args.len() - 1);
        rest.extend_from_slice(&args[..pos]);
        rest.extend_from_slice(&args[pos + 1..]);
        return crate::lsp::serve(&rest, false);
    }
    if let Some(pos) = args.iter().position(|a| a == "--worker") {
        let mut rest = Vec::with_capacity(args.len() - 1);
        rest.extend_from_slice(&args[..pos]);
        rest.extend_from_slice(&args[pos + 1..]);
        return crate::lsp::worker(&rest);
    }
    let [run, file, rest @ ..] = args else { fail("expected `--server`, `--version`, `--print-prefix`, `--print-libdir` or `--run FILE [ARG…]`") };
    if run != "--run" { fail("expected `--server`, `--version`, `--print-prefix`, `--print-libdir` or `--run FILE [ARG…]`"); }
    let source = std::fs::read_to_string(file).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let module = Path::new(file).file_stem().and_then(|s| s.to_str()).unwrap_or_else(|| fail(&format!("{file}: not a Lean file"))).to_string();
    let base = toolchain_set();
    use_toolchain(&base);
    let set = program_set(&base, "lean-run", &module, &source, &[]);
    let leap = std::env::current_exe().expect("this executable");
    let (code, _, output) = run_main(&set, &module, rest, &leap, &std::env::current_dir().expect("the current directory"), &[]);
    std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the program's output");
    code
}

/// The program's exit status and its output (`--run-main`'s OUT/ROOT.run-exit and OUT/ROOT.run).
fn program_exit(out: &Path, root: &str) -> (i32, Vec<u8>) {
    let output = std::fs::read(out.join(format!("{root}.run"))).unwrap_or_default();
    let code = std::fs::read_to_string(out.join(format!("{root}.run-exit"))).unwrap_or_default();
    let code = code.trim().parse().unwrap_or_else(|_| {
        // The runtime trapped (`trap: MESSAGE`), or the program did not run.
        eprintln!("error: {root}: {}", if code.is_empty() { "the program did not run" } else { code.trim() });
        1
    });
    (code, output)
}

/// Resolved workspace and dependency-set inputs for one open LSP document.
pub(crate) struct LspWorkspaceSetup {
    pub set_dir: PathBuf,
    pub file_path: PathBuf,
    pub module_name: String,
    pub module_settings: Option<String>,
    pub natives: Vec<(String, String)>,
    pub precompiled: Vec<String>,
    pub startup_error: Option<String>,
}

fn try_toolchain_prefix() -> Result<PathBuf, String> {
    let elan = std::env::var_os("ELAN_HOME")
        .map_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"), PathBuf::from);
    let prefix = elan.join("toolchains").join(toolchain_name());
    if !prefix.is_dir() {
        return Err(format!("toolchain {TOOLCHAIN} is not installed at {}", prefix.display()));
    }
    Ok(prefix)
}

fn try_toolchain_set() -> Result<PathBuf, String> {
    if let Some(env_set) = std::env::var_os("LEAP_TOOLCHAIN").map(PathBuf::from)
        && env_set.join("modules.txt").is_file()
    {
        let set = std::fs::canonicalize(&env_set).map_err(|e| format!("{}: {e}", env_set.display()))?;
        crate::build::deps::toolchain_programs(&set)?;
        return Ok(set);
    }
    let base = crate::elab::lean_meta::cache_dir().join("toolchains").join(toolchain_name());
    if !base.join("modules.txt").is_file() {
        return Err(format!("no base dependency set for {TOOLCHAIN} at {}", base.display()));
    }
    let set = std::fs::canonicalize(&base).map_err(|e| format!("{}: {e}", base.display()))?;
    crate::build::deps::toolchain_programs(&set)?;
    Ok(set)
}

fn find_lake_workspace(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_dir() { start.to_path_buf() } else { start.parent()?.to_path_buf() };
    loop {
        if cur.join("lakefile.lean").is_file() || cur.join("lakefile.toml").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn valid_set_modules(dir: &Path) -> Option<rustc_hash::FxHashSet<String>> {
    let format = std::fs::read_to_string(dir.join("format")).ok()?;
    if format.trim() != crate::artifact::hex(&crate::artifact::toolchain()) {
        return None;
    }
    let manifest = std::fs::read_to_string(dir.join("modules.txt")).ok()?;
    Some(
        manifest
            .lines()
            .filter_map(|l| l.split_once(' ').map(|(m, _)| m.to_owned()))
            .collect(),
    )
}

fn standalone_module_name(file_path: &Path) -> String {
    file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_'))
        .map_or_else(|| "_untitled".to_owned(), str::to_owned)
}

fn try_workspace_plan(ws: &Workspace, targets: &[String]) -> Result<Plan, String> {
    let path = ws.state.join("plan.json");
    let _ = std::fs::remove_file(&path);
    let leap = std::env::current_exe().map_err(|e| e.to_string())?;
    let on = ("LEAP_TOOLCHAIN", ws.base.display().to_string());
    let resolver = resolver(&ws.base, std::slice::from_ref(&on));
    let githash = resolver_githash(&resolver);
    let entry = ws
        .state
        .join("plans")
        .join(plan_cache::key(&resolver, &leap, &ws.dir, &ws.prefix, targets));
    if let Some(plan) = plan_cache::lookup(&entry, &path) {
        return Ok(plan);
    }
    let mut args = vec![
        String::from("plan"),
        path.display().to_string(),
        ws.prefix.display().to_string(),
        ws.kept().display().to_string(),
    ];
    args.extend(targets.iter().cloned());
    let (code, observed, output) = run_main(
        &resolver,
        "LakeOptions",
        &args,
        &leap,
        &ws.dir,
        &[on, ("LEAN_GITHASH", githash)],
    );
    if !output.is_empty() {
        let _ = std::io::Write::write_all(&mut std::io::stderr(), &output);
    }
    if code != 0 {
        return Err(format!(
            "Lake workspace resolution failed in {}: {}",
            ws.dir.display(),
            String::from_utf8_lossy(&output).trim()
        ));
    }
    let plan = Plan::load(&path);
    if let Some(observed) = observed {
        let _ = std::fs::create_dir_all(entry.parent().expect("plans dir"));
        plan_cache::store(&entry, &path, &plan, &observed);
    }
    Ok(plan)
}

/// Resolve dependency set, module name, Lake module settings, and natives for an open LSP document.
/// Never exits the process; returns any fatal setup error inside `LspWorkspaceSetup::startup_error`.
pub(crate) fn resolve_lsp_document(
    uri: &str,
    text: &str,
    workspace_dir: &Path,
    lake_mode: bool,
    build_mode: crate::lsp::protocol::DependencyBuildMode,
) -> LspWorkspaceSetup {
    let file_path = crate::lsp::protocol::uri_to_path(uri)
        .unwrap_or_else(|| workspace_dir.join("_untitled.lean"));
    let base_toolchain = match try_toolchain_set() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                set_dir: PathBuf::new(),
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    let ws_root = find_lake_workspace(&file_path)
        .or_else(|| if lake_mode { find_lake_workspace(workspace_dir) } else { None });
    let Some(ws_dir) = ws_root else {
        return LspWorkspaceSetup {
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            startup_error: None,
        };
    };

    let ws_dir = std::path::absolute(&ws_dir).unwrap_or(ws_dir);
    let prefix = match try_toolchain_prefix() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                set_dir: base_toolchain,
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                startup_error: Some(err),
            };
        }
    };
    let state = ws_dir.join(".lake/leap");
    if let Err(e) = std::fs::create_dir_all(&state) {
        return LspWorkspaceSetup {
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            startup_error: Some(format!("{}: {e}", state.display())),
        };
    }
    let ws = Workspace {
        dir: ws_dir.clone(), prefix, base: base_toolchain.clone(), state, cached_plan: std::cell::Cell::new(false),
    };

    let rel_mod = file_path
        .strip_prefix(&ws.dir)
        .ok()
        .map(module_of)
        .filter(|m| !m.is_empty());
    let plan = match try_workspace_plan(&ws, &[]) {
        Ok(p) => {
            let file_canon = file_path.canonicalize().unwrap_or_else(|_| file_path.clone());
            let found = p.modules.iter().any(|m| {
                m.file.canonicalize().unwrap_or_else(|_| m.file.clone()) == file_canon
            });
            if !found
                && let Some(m) = &rel_mod
                && let Ok(targeted) = try_workspace_plan(&ws, std::slice::from_ref(m))
            {
                targeted
            } else {
                p
            }
        }
        Err(err) => {
            return LspWorkspaceSetup {
                set_dir: base_toolchain,
                module_name: rel_mod.unwrap_or_else(|| standalone_module_name(&file_path)),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    let file_canon = file_path.canonicalize().unwrap_or_else(|_| file_path.clone());
    let settings_map = plan.settings();
    let plan_mod = plan.modules.iter().find(|m| {
        m.file.canonicalize().unwrap_or_else(|_| m.file.clone()) == file_canon
    });
    let module_name = plan_mod
        .map(|m| m.name.clone())
        .or(rel_mod)
        .unwrap_or_else(|| standalone_module_name(&file_path));
    let module_settings = settings_map
        .get(&module_name)
        .map(|raw| raw.get().to_owned());
    let precompiled: Vec<String> = plan
        .modules
        .iter()
        .filter(|m| m.precompile)
        .map(|m| m.name.clone())
        .collect();

    // Parse buffer imports to determine which workspace imports must be present in the set.
    let base_modules = valid_set_modules(&base_toolchain).unwrap_or_default();
    let plan_names: rustc_hash::FxHashSet<&str> =
        plan.modules.iter().map(|m| m.name.as_str()).collect();
    let needed_ws_imports: Vec<String> = match crate::build::plan::parse_imports(text) {
        Ok((_, imports)) => imports
            .into_iter()
            .map(|i| i.module)
            .filter(|m| !base_modules.contains(m) && plan_names.contains(m.as_str()))
            .collect(),
        Err(_) => Vec::new(),
    };

    let ws_set = ws.set();
    let set_dir = if needed_ws_imports.is_empty() {
        base_toolchain
    } else {
        let ws_has_all = valid_set_modules(&ws_set)
            .is_some_and(|mods| needed_ws_imports.iter().all(|m| mods.contains(m)));
        let should_build = match build_mode {
            crate::lsp::protocol::DependencyBuildMode::Never => false,
            crate::lsp::protocol::DependencyBuildMode::Once => !ws_has_all,
            crate::lsp::protocol::DependencyBuildMode::Always => true,
        };
        if should_build {
            // Build ONLY the imported modules (never the open file itself) via a child `leap` build
            // or `Workspace::build` so any build failure cannot abort the watchdog process.
            let mut cmd = Command::new(std::env::current_exe().expect("current exe"));
            cmd.arg("-d")
                .arg(&ws.dir)
                .arg("build")
                .args(&needed_ws_imports)
                .env("LEAP_TOOLCHAIN", &ws.base)
                .env_remove("LEAP_LEAN_PATH")
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            // Use argv[0] = "leap" so `cli::main` handles `-d DIR build MODULES...`.
            #[cfg(unix)]
            {
                use std::os::unix::process::CommandExt;
                cmd.arg0("leap");
            }
            if let Ok(out) = cmd.output()
                && !out.status.success()
            {
                let _ = std::io::Write::write_all(&mut std::io::stderr(), &out.stdout);
                let _ = std::io::Write::write_all(&mut std::io::stderr(), &out.stderr);
            }
        }
        if valid_set_modules(&ws_set).is_some() {
            ws_set
        } else if let Some(dep_set) = ws.dependency_set(&plan) {
            dep_set
        } else {
            base_toolchain
        }
    };

    let plan_path = ws.state.join("plan.json");
    let natives: Vec<(String, String)> = if ws.state.join("natives.json").is_file() {
        plan.native_files(&plan_path)
            .into_iter()
            .map(|(m, p)| (m, p.display().to_string()))
            .collect()
    } else {
        Vec::new()
    };

    LspWorkspaceSetup {
        set_dir,
        file_path,
        module_name,
        module_settings,
        natives,
        precompiled,
        startup_error: None,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn lake_messages() {
        let messages = "8:10-8:18: error(lean.unknownIdentifier): Unknown constant `Foo.test`\n9:0: info: f 10\n  (g 10) : Nat\n\
            5:0: warning: \n'M' has been deprecated: please replace this import by\n\n\n";
        assert_eq!(super::lake_messages(messages, "A/B.lean"), [
            ("error", "error: A/B.lean:8:10: Unknown constant `Foo.test`".to_owned()),
            ("info", "info: A/B.lean:9:0: f 10\n  (g 10) : Nat".to_owned()),
            ("warning", "warning: A/B.lean:5:0: 'M' has been deprecated: please replace this import by".to_owned()),
        ]);
    }

    #[test]
    fn module_of() {
        assert_eq!(super::module_of(std::path::Path::new("./Frontend/Main.lean")), "Frontend.Main");
    }

    #[test]
    fn leap_version_line_format() {
        let line = super::leap_version_line();
        let format_short = &crate::artifact::hex(&crate::artifact::toolchain())[..8];
        let expected = format!(
            "leap {} ({}, Lean {}, artifact format {})",
            super::LEAP_VERSION,
            super::LEAP_COMMIT,
            super::LEAN_VERSION,
            format_short,
        );
        assert_eq!(line, expected);
        assert!(line.starts_with("leap "));
        assert!(line.contains(", Lean 4.35.0, artifact format "));
    }
}
