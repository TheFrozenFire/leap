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
  build [OPTIONS] [TARGET...]   Build targets (or default targets) and their imports
  exe NAME [ARG...]             Build and run an executable target
  lean FILE                     Build a workspace or standalone Lean file
  cache get                     Download the dependencies' build from the leap cache
  serve                         Run the Lean language server
  clean                         Remove .lake/leap and .lake/build

Options:
  -d, --dir DIR                 Use DIR as the workspace directory
  -V, --version                 Print version information
  -h, --help                    Print this help message"
    );
}

fn print_build_help() {
    println!(
        "\
Usage: leap [-d DIR] build [OPTIONS] [TARGET...]

Build targets (or default targets when none are given) and their imports.

Options:
  --wfail             Fail the build if warnings are logged
  --iofail            Fail the build if info or warnings are logged
  -j, --jobs N        Build with N parallel lanes
  -h, --help          Print this help message"
    );
}

fn print_exe_help() {
    println!(
        "\
Usage: leap [-d DIR] exe NAME [ARG...]

Build executable target NAME and run it with ARG..."
    );
}

fn print_lean_help() {
    println!(
        "\
Usage: leap [-d DIR] lean FILE

Elaborate and check a workspace module or standalone .lean file."
    );
}

/// Minimum diagnostic severity that fails a build (`--wfail`, `--iofail`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum FailLevel {
    Error,
    Warning,
    Info,
}

#[derive(Debug, PartialEq, Eq)]
struct BuildOptions {
    targets: Vec<String>,
    fail_level: FailLevel,
    jobs: Option<usize>,
}

#[derive(Debug, PartialEq, Eq)]
enum BuildArgs {
    Help,
    Run(BuildOptions),
}

fn parse_jobs_value(value: &str) -> Result<usize, String> {
    let n: usize = value
        .parse()
        .map_err(|_| format!("invalid value `{value}` for `--jobs`: expected a positive integer"))?;
    if n == 0 {
        return Err("invalid value `0` for `--jobs`: must be at least 1".to_owned());
    }
    Ok(n)
}

fn parse_build_args(args: &[String]) -> Result<BuildArgs, String> {
    let mut targets = Vec::new();
    let mut fail_level = FailLevel::Error;
    let mut jobs = None;
    let mut positional_only = false;
    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if positional_only {
            targets.push(arg.clone());
            i += 1;
            continue;
        }
        match arg.as_str() {
            "-h" | "--help" => return Ok(BuildArgs::Help),
            "--" => {
                positional_only = true;
                i += 1;
            }
            "--wfail" => {
                fail_level = fail_level.max(FailLevel::Warning);
                i += 1;
            }
            "--iofail" => {
                fail_level = FailLevel::Info;
                i += 1;
            }
            "-j" | "--jobs" => {
                let Some(val) = args.get(i + 1) else {
                    return Err(format!("expected a positive integer after `{arg}`"));
                };
                jobs = Some(parse_jobs_value(val)?);
                i += 2;
            }
            s if s.starts_with("--jobs=") => {
                jobs = Some(parse_jobs_value(&s["--jobs=".len()..])?);
                i += 1;
            }
            s if s.starts_with("-j") && s.len() > 2 => {
                jobs = Some(parse_jobs_value(&s[2..])?);
                i += 1;
            }
            s if s.starts_with('-') => {
                return Err(format!("unknown flag `{s}` for `leap build` (run `leap build --help` for usage)"));
            }
            _ => {
                targets.push(arg.clone());
                i += 1;
            }
        }
    }
    Ok(BuildArgs::Run(BuildOptions { targets, fail_level, jobs }))
}

#[derive(Debug, PartialEq, Eq)]
enum LeanArgs {
    Help,
    File(String),
}

fn parse_lean_args(args: &[String]) -> Result<LeanArgs, String> {
    let mut file: Option<String> = None;
    let mut positional_only = false;
    for arg in args {
        if !positional_only {
            match arg.as_str() {
                "-h" | "--help" => return Ok(LeanArgs::Help),
                "--" => {
                    positional_only = true;
                    continue;
                }
                s if s.starts_with('-') => {
                    return Err(format!("unknown flag `{s}` for `leap lean` (run `leap lean --help` for usage)"));
                }
                _ => {}
            }
        }
        if file.is_some() {
            return Err("expected a single FILE for `leap lean` (run `leap lean --help` for usage)".to_owned());
        }
        file = Some(arg.clone());
    }
    match file {
        Some(f) => Ok(LeanArgs::File(f)),
        None => Err("expected `lean FILE` (run `leap lean --help` for usage)".to_owned()),
    }
}

fn has_lakefile(dir: &Path) -> bool {
    dir.join("lakefile.lean").is_file() || dir.join("lakefile.toml").is_file()
}

fn is_supported_toolchain(tc: &str) -> bool {
    matches!(
        tc.trim(),
        "leanprover/lean4:v4.35.0" | "leanprover/lean4:4.35.0" | "v4.35.0" | "4.35.0" | "leap"
    )
}

fn check_lean_toolchain(dir: &Path) {
    let path = dir.join("lean-toolchain");
    match std::fs::read_to_string(&path) {
        Ok(text) => {
            if !is_supported_toolchain(&text) {
                fail(&format!(
                    "unsupported lean-toolchain `{}` in {}; leap supports {TOOLCHAIN}",
                    text.trim(),
                    dir.display()
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            fail(&format!("no `lean-toolchain` file in {}; leap supports {TOOLCHAIN}", dir.display()));
        }
        Err(e) => fail(&format!("{}: {e}", path.display())),
    }
}

fn validate_workspace_dir(dir: &Path) {
    if !dir.exists() {
        fail(&format!("{}: directory does not exist", dir.display()));
    }
    if !dir.is_dir() {
        fail(&format!("{}: not a directory", dir.display()));
    }
}

/// Active temporary directories created by this process (e.g. `/tmp/leap-run-*`, `/tmp/leap-lean-*`),
/// cleaned up on normal exit, error exit, and `SIGINT`/`SIGTERM`.
static TEMP_DIRS: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());
static TEMP_SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let name = if seq == 0 {
            format!("{prefix}-{}", std::process::id())
        } else {
            format!("{prefix}-{}-{seq}", std::process::id())
        };
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
        TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner()).push(dir.clone());
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let mut dirs = TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(pos) = dirs.iter().rposition(|p| p == &self.0) {
            dirs.remove(pos);
        }
        drop(dirs);
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn cleanup_temp_dirs() {
    let dirs = {
        let mut guard = TEMP_DIRS.lock().unwrap_or_else(|e| e.into_inner());
        std::mem::take(&mut *guard)
    };
    for dir in dirs {
        let _ = std::fs::remove_dir_all(&dir);
    }
}

fn exit_clean(code: i32) -> ! {
    cleanup_temp_dirs();
    std::process::exit(code)
}

fn format_duration_ms(ms: u64) -> String {
    if ms < 1000 {
        format!("{ms}ms")
    } else if ms < 60_000 {
        format!("{:.1}s", ms as f64 / 1000.0)
    } else {
        let mins = ms / 60_000;
        let secs = (ms % 60_000) as f64 / 1000.0;
        format!("{mins}m{secs:.1}s")
    }
}

fn exe_root() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    bin.parent().map(Path::to_path_buf)
}

/// Format a concise summary of distinct non-root package names (up to 4) for phase banners.
fn format_dep_packages(deps: &[&crate::build::plan::Module]) -> String {
    let mut pkgs: Vec<&str> = Vec::new();
    for m in deps {
        if let Some(pkg) = m.package.as_deref()
            && !pkgs.contains(&pkg)
        {
            pkgs.push(pkg);
        }
    }
    if pkgs.is_empty() {
        return String::new();
    }
    if pkgs.len() <= 4 {
        format!(": {}", pkgs.join(", "))
    } else {
        format!(": {}, +{} more", pkgs[..4].join(", "), pkgs.len() - 4)
    }
}

/// Extract the most informative trailing lines (preferring any panic/fatal line) from a child build log.
fn extract_log_tail(text: &str, max_lines: usize) -> String {
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    if lines.is_empty() {
        return String::new();
    }
    let window_start = lines.len().saturating_sub(60);
    if let Some(rel) = lines[window_start..]
        .iter()
        .rposition(|l| l.contains("panicked at") || l.contains("fatal runtime error"))
    {
        let start = window_start + rel;
        let end = (start + max_lines).min(lines.len());
        return lines[start..end].join("\n");
    }
    let start = lines.len().saturating_sub(max_lines);
    lines[start..].join("\n")
}

fn fail_with_log(summary: &str, log: &Path) -> ! {
    let tail = std::fs::read_to_string(log)
        .ok()
        .map(|s| extract_log_tail(&s, 20))
        .unwrap_or_default();
    if tail.is_empty() {
        fail(&format!("{summary} (see {})", log.display()));
    } else {
        fail(&format!("{summary} (log: {}):\n{tail}", log.display()));
    }
}

pub fn main(args: &[String]) -> i32 {
    let (workspace, workspace_explicit, args) = match args {
        [d] if d == "-d" || d == "--dir" => fail_usage(&format!("expected a directory after `{d}`")),
        [d, dir, rest @ ..] if d == "-d" || d == "--dir" => (PathBuf::from(dir), true, rest),
        [d, rest @ ..] if d.starts_with("--dir=") => (PathBuf::from(&d["--dir=".len()..]), true, rest),
        [d, rest @ ..] if d.starts_with("-d") && d.len() > 2 => (PathBuf::from(&d[2..]), true, rest),
        rest => (std::env::current_dir().expect("the current directory"), false, rest),
    };
    match args {
        [flag] if flag == "--version" || flag == "-V" => {
            println!("{}", leap_version_line());
            return 0;
        }
        [flag] if flag == "--help" || flag == "-h" || flag == "help" => {
            print_leap_help();
            return 0;
        }
        [h, sub] if h == "help" => {
            match sub.as_str() {
                "build" => print_build_help(),
                "exe" => print_exe_help(),
                "lean" => print_lean_help(),
                _ => print_leap_help(),
            }
            return 0;
        }
        [] => fail_usage("expected a command (run `leap --help` for usage)"),
        [cmd, rest @ ..] if cmd == "build" => {
            let opts = match parse_build_args(rest) {
                Ok(BuildArgs::Help) => {
                    print_build_help();
                    return 0;
                }
                Ok(BuildArgs::Run(opts)) => opts,
                Err(e) => fail_usage(&e),
            };
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            if !has_lakefile(&workspace) {
                fail(&format!("no `lakefile.lean` or `lakefile.toml` in {}", workspace.display()));
            }
            check_lean_toolchain(&workspace);
            let ws = Workspace::new(workspace);
            let plan = ws.plan(&opts.targets, Log::Build);
            let modules = plan_modules(&plan);
            let failed = ws.build(&plan, &modules, Log::Build, opts.fail_level, opts.jobs, true);
            if !failed {
                for exe in plan.targets.iter().filter_map(|t| t.exe.as_ref()) {
                    ws.launcher(exe);
                }
            }
            return if failed { 1 } else { 0 };
        }
        [cmd, name, rest @ ..] if cmd == "exe" && name == "cache" => {
            // Mathlib's `cache` executable fetches stock's `.olean` files, which leap does not read: its `get` is leap's.
            match rest.first().map(String::as_str) {
                Some("get" | "get!") => {
                    println!("`lake exe cache get` fetches stock Lean's .olean files; getting leap's cache of the dependencies instead");
                    cache_workspace(&workspace).cache_get()
                }
                _ => fail("`lake exe cache` manages stock Lean's .olean files, which leap does not read: `leap cache get` gets leap's"),
            }
        }
        [cmd, flag, ..] if cmd == "exe" && (flag == "--help" || flag == "-h") => {
            print_exe_help();
            return 0;
        }
        [cmd, name, rest @ ..] if cmd == "exe" => {
            if name.starts_with('-') {
                fail_usage(&format!("unknown flag `{name}` for `leap exe` (run `leap exe --help` for usage)"));
            }
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            if !has_lakefile(&workspace) {
                fail(&format!("no `lakefile.lean` or `lakefile.toml` in {}", workspace.display()));
            }
            check_lean_toolchain(&workspace);
            let ws = Workspace::new(workspace);
            let plan = ws.plan(std::slice::from_ref(name), Log::Other);
            let Some(exe) = plan.targets[0].exe.as_ref() else { fail(&format!("`{name}` is not an executable")) };
            if ws.build(&plan, &[exe.root.clone()], Log::Other, FailLevel::Error, None, true) { return 1; }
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
            return crate::launch::run_program(&ws.exe_path(exe), rest);
        }
        [cmd, ..] if cmd == "exe" => fail_usage("expected `exe NAME [ARG…]` (run `leap exe --help` for usage)"),
        [cmd, sub] if cmd == "cache" && sub == "key" => {
            let ws = cache_workspace(&workspace);
            let plan = ws.plan(&[], Log::Other);
            for (package, key) in ws.package_keys(&plan) {
                println!("{package} {}", crate::build::dependency_cache::archive_path(&key));
            }
            return 0;
        }
        [cmd, sub] if cmd == "cache" && sub == "get" => return cache_workspace(&workspace).cache_get(),
        [cmd, sub, out] if cmd == "cache" && sub == "pack" => return cache_workspace(&workspace).pack_dependencies(Path::new(out)),
        [cmd, ..] if cmd == "cache" => fail_usage("expected `cache get`, `cache key` or `cache pack DIR` (run `leap --help` for usage)"),
        [cmd, rest @ ..] if cmd == "lean" => {
            let file = match parse_lean_args(rest) {
                Ok(LeanArgs::Help) => {
                    print_lean_help();
                    return 0;
                }
                Ok(LeanArgs::File(f)) => f,
                Err(e) => fail_usage(&e),
            };
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            return run_leap_lean(&workspace, workspace_explicit, &file);
        }
        [cmd, flag, ..] if cmd == "serve" && (flag == "--help" || flag == "-h") => {
            println!("Usage: leap [-d DIR] serve [-- ARGS...]\n\nRun the Lean language server.");
            return 0;
        }
        [cmd, rest @ ..] if cmd == "serve" => {
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            let _ = std::env::set_current_dir(&workspace);
            let rest = rest.strip_prefix(&[String::from("--")]).unwrap_or(rest);
            return crate::lsp::serve(rest, true);
        }
        [cmd, flag, ..] if cmd == "clean" && (flag == "--help" || flag == "-h") => {
            println!("Usage: leap [-d DIR] clean\n\nRemove .lake/leap and .lake/build.");
            return 0;
        }
        [cmd] if cmd == "clean" => {
            let workspace = std::path::absolute(&workspace).expect("the workspace's directory");
            validate_workspace_dir(&workspace);
            for rel in [".lake/leap", ".lake/build"] {
                let p = workspace.join(rel);
                if p.exists() {
                    std::fs::remove_dir_all(&p).unwrap_or_else(|e| fail(&format!("{}: {e}", p.display())));
                }
            }
            return 0;
        }
        [cmd, ..] if cmd == "clean" => fail_usage("`leap clean` takes no arguments"),
        [cmd, ..] if cmd.starts_with('-') => fail_usage(&format!("unknown option `{cmd}` (run `leap --help` for usage)")),
        [cmd, ..] => fail_usage(&format!("unknown command `{cmd}` (run `leap --help` for usage)")),
    }
}

/// Entry point when invoked under the name `lake` (from an `elan` custom toolchain).
pub fn lake_main(args: &[String]) -> i32 {
    let (workspace, rest) = match args {
        [d, dir, rest @ ..] if d == "-d" || d == "--dir" => (Some(PathBuf::from(dir)), rest),
        rest => (None, rest),
    };
    match rest {
        [flag] if flag == "--version" || flag == "-V" => {
            println!("Lake version {LAKE_VERSION} (Lean version {LEAN_VERSION_TAG})");
            0
        }
        [flag] if flag == "--help" || flag == "-h" || flag == "help" => {
            print_leap_help();
            0
        }
        [cmd, ..] if matches!(cmd.as_str(), "serve" | "build" | "exe" | "lean" | "clean" | "help") => main(args),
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

/// The installation of [`TOOLCHAIN`] in elan's directory (`ELAN_HOME`, `~/.elan`), or the release's bundled
/// `elan/toolchains/<name>` directory beside the binary: the toolchain prefix Lake is given, of which leap runs and
/// reads nothing.
pub(crate) fn toolchain_prefix() -> PathBuf {
    try_toolchain_prefix().unwrap_or_else(|e| fail(&e))
}

/// elan's directory name of [`TOOLCHAIN`] (`leanprover/lean4:v4.35.0` is `leanprover--lean4---v4.35.0`).
fn toolchain_name() -> String {
    TOOLCHAIN.replace(':', "---").replace('/', "--")
}

/// The toolchain's base dependency set, installed for leap (`LEAP_TOOLCHAIN`, the release's bundled `toolchain/`
/// beside the binary, or `~/.cache/leap/toolchains/NAME`, NAME [`toolchain_name`]), resolved once (the installation
/// may be a link to a published set), so that what this command and the processes it starts read stays that set while
/// the installation is relinked.
pub(crate) fn toolchain_set() -> PathBuf {
    try_toolchain_set().unwrap_or_else(|e| fail(&e))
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

/// The workspace in `workspace` for a `leap cache` command, checked as `leap build` checks it.
fn cache_workspace(workspace: &Path) -> Workspace {
    let workspace = std::path::absolute(workspace).expect("the workspace's directory");
    validate_workspace_dir(&workspace);
    if !has_lakefile(&workspace) {
        fail(&format!("no `lakefile.lean` or `lakefile.toml` in {}", workspace.display()));
    }
    check_lean_toolchain(&workspace);
    Workspace::new(workspace)
}

fn fail(message: &str) -> ! {
    eprintln!("error: {message}");
    exit_clean(1)
}

fn fail_usage(message: &str) -> ! {
    eprintln!("error: {message}");
    exit_clean(2)
}

fn format_resolver_output(output: &[u8]) -> String {
    let text = String::from_utf8_lossy(output);
    let mut lines = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("uncaught exception: ") {
            lines.push(format!("error: {rest}"));
        } else {
            lines.push(line.to_owned());
        }
    }
    let mut out = lines.join("\n");
    if !out.is_empty() && text.ends_with('\n') {
        out.push('\n');
    }
    out
}

fn resolve_lean_file(file: &str, workspace: &Path, workspace_explicit: bool) -> PathBuf {
    let p = Path::new(file);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    if workspace_explicit {
        let in_ws = workspace.join(p);
        if in_ws.is_file() {
            return in_ws;
        }
    }
    let in_cwd = std::env::current_dir().expect("the current directory").join(p);
    if in_cwd.is_file() {
        return in_cwd;
    }
    workspace.join(p)
}

fn is_valid_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

fn cli_standalone_module_name(file: &Path, existing: &[crate::build::plan::Module]) -> String {
    let taken = |name: &str| existing.iter().any(|m| m.name == name);
    if let Some(stem) = file.file_stem().and_then(|s| s.to_str())
        && is_valid_simple_ident(stem)
        && !taken(stem)
    {
        return stem.to_owned();
    }
    let mut candidate = String::from("Leap.Standalone");
    let mut i = 1usize;
    while taken(&candidate) {
        candidate = format!("Leap.Standalone{i}");
        i += 1;
    }
    candidate
}

fn byte_pos_to_line_col(source: &str, pos: usize) -> (usize, usize) {
    let prefix = &source[..pos.min(source.len())];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let col = prefix.rsplit('\n').next().map_or(0, |s| s.chars().count());
    (line, col)
}

fn build_standalone_file(
    base: &Path,
    file_abs: &Path,
    display_root: &Path,
    is_module: bool,
    imports: &[crate::build::plan::Import],
) -> i32 {
    let temp = TempDir::new("leap-lean");
    let module_name = cli_standalone_module_name(file_abs, &[]);
    let plan = Plan {
        root: None,
        targets: Vec::new(),
        modules: vec![crate::build::plan::Module {
            name: module_name.clone(),
            file: file_abs.to_path_buf(),
            package: None,
            module: is_module,
            imports: imports.to_vec(),
            settings: serde_json::value::RawValue::from_string("[]".to_owned()).expect("empty settings"),
            precompile: false,
        }],
        env: Vec::new(),
        natives: Vec::new(),
    };
    let plan_path = temp.path().join("plan.json");
    let json = serde_json::to_string(&plan).expect("serialize standalone plan");
    std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
    let out = temp.path().join("build");
    let mut build = Command::new(std::env::current_exe().expect("this executable"));
    build
        .arg("build")
        .arg("--plan")
        .arg(&plan_path)
        .arg(base)
        .arg(&out)
        .arg(&module_name)
        .env("LEAP_BUILD_LANES", "1");
    let failed = run_build_streaming(
        build.current_dir(display_root).stdin(Stdio::null()),
        &out,
        &temp.path().join("build.log"),
        display_root,
        &plan,
        1,
        Log::Other,
        FailLevel::Error,
        false,
    );
    if failed.is_empty() { 0 } else { 1 }
}

fn run_leap_lean(workspace: &Path, workspace_explicit: bool, file: &str) -> i32 {
    let resolved = resolve_lean_file(file, workspace, workspace_explicit);
    if !resolved.is_file() {
        fail(&format!("{file}: No such file or directory"));
    }
    let file_abs = std::fs::canonicalize(&resolved).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let ws_abs = std::fs::canonicalize(workspace).unwrap_or_else(|e| fail(&format!("{}: {e}", workspace.display())));

    if has_lakefile(workspace) {
        check_lean_toolchain(workspace);
        let ws = Workspace::new(workspace.to_path_buf());
        if let Ok(rel) = file_abs.strip_prefix(&ws_abs) {
            let candidate = module_of(rel);
            if !candidate.is_empty() {
                match ws.try_plan(std::slice::from_ref(&candidate), Log::Other) {
                    Ok(plan) => {
                        return if ws.build(&plan, &[candidate], Log::Other, FailLevel::Error, None, true) { 1 } else { 0 };
                    }
                    Err(PlanError::UnknownTarget) => {
                        // Standalone scratch file (or file outside declared library roots): build against workspace imports below.
                    }
                    Err(PlanError::Failed(output)) => {
                        let formatted = format_resolver_output(&output);
                        let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                        return 1;
                    }
                }
            }
        }
        let source = std::fs::read_to_string(&file_abs).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
        let (is_module, imports) = match crate::build::plan::parse_imports(&source) {
            Ok(parsed) => parsed,
            Err((pos, msg)) => {
                let (line, col) = byte_pos_to_line_col(&source, pos);
                let shown = file_abs.strip_prefix(&ws_abs).unwrap_or(&file_abs);
                eprintln!("error: {}:{line}:{col}: {msg}", shown.display());
                return 1;
            }
        };
        let base_set = load_set(&ws.base);
        let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
        let ws_imports: Vec<String> = imports
            .iter()
            .map(|i| i.module.clone())
            .filter(|m| !base_names.contains(m.as_str()))
            .collect();
        if ws_imports.is_empty() {
            return build_standalone_file(&ws.base, &file_abs, &ws.dir, is_module, &imports);
        }
        let mut plan = ws.plan(&ws_imports, Log::Other);
        let synth_name = cli_standalone_module_name(&file_abs, &plan.modules);
        plan.modules.push(crate::build::plan::Module {
            name: synth_name.clone(),
            file: file_abs,
            package: plan.root.clone(),
            module: is_module,
            imports,
            settings: serde_json::value::RawValue::from_string("[]".to_owned()).expect("empty settings"),
            precompile: false,
        });
        let plan_path = ws.state.join("plan.json");
        let json = serde_json::to_string(&plan).expect("serialize standalone workspace plan");
        std::fs::write(&plan_path, json).unwrap_or_else(|e| fail(&format!("{}: {e}", plan_path.display())));
        return if ws.build(&plan, &[synth_name], Log::Other, FailLevel::Error, None, false) { 1 } else { 0 };
    }

    // Outside a Lake workspace: check standalone file directly over the base toolchain set.
    let source = std::fs::read_to_string(&file_abs).unwrap_or_else(|e| fail(&format!("{file}: {e}")));
    let (is_module, imports) = match crate::build::plan::parse_imports(&source) {
        Ok(parsed) => parsed,
        Err((pos, msg)) => {
            let (line, col) = byte_pos_to_line_col(&source, pos);
            let shown = file_abs.strip_prefix(&ws_abs).unwrap_or(&file_abs);
            eprintln!("error: {}:{line}:{col}: {msg}", shown.display());
            return 1;
        }
    };
    let base = toolchain_set();
    use_toolchain(&base);
    let base_set = load_set(&base);
    let base_names: rustc_hash::FxHashSet<&str> = base_set.names().collect();
    if let Some(missing) = imports.iter().find(|i| !base_names.contains(i.module.as_str())) {
        fail(&format!(
            "cannot find imported module `{}` (no lakefile in {})",
            missing.module,
            workspace.display()
        ));
    }
    build_standalone_file(&base, &file_abs, &ws_abs, is_module, &imports)
}

enum PlanError {
    UnknownTarget,
    Failed(Vec<u8>),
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

    /// Resolve `targets` into a build plan, distinguishing `unknown target` from other resolver failures.
    fn try_plan(&self, targets: &[String], log: Log) -> Result<Plan, PlanError> {
        let path = self.state.join("plan.json");
        let _ = std::fs::remove_file(&path);
        // Lake's resolver is a program of leap's own, run as leap-elab (`IO.appPath`).
        let leap = std::env::current_exe().expect("this executable");
        if !program_set_cached(&self.base, "resolver", LAKE_OPTIONS) {
            log_line(log, "Preparing workspace resolver (one-time)...");
        }
        let resolver = resolver(&self.base, &[]);
        // The resolver's githash ([`resolver_githash`]) is this process's: the plan cache observes it as the run does.
        // SAFETY: the command line's process has one thread; what it starts inherits the environment.
        unsafe { std::env::set_var("LEAN_GITHASH", resolver_githash(&resolver)); }
        let entry = self.state.join("plans").join(plan_cache::key(&resolver, &leap, &self.dir, &self.prefix, targets));
        let cached = plan_cache::lookup(&entry, &path);
        self.cached_plan.set(cached.is_some());
        if let Some(plan) = cached {
            log_line(log, "Using cached workspace plan.");
            return Ok(plan);
        }
        log_line(log, "Resolving workspace...");
        let mut args = vec![String::from("plan"), path.display().to_string(), self.prefix.display().to_string(),
            self.kept().display().to_string()];
        args.extend(targets.iter().cloned());
        let (code, observed, output) = run_main(&resolver, "LakeOptions", &args, &leap, &self.dir, &[]);
        if code != 0 {
            let text = String::from_utf8_lossy(&output);
            if text.contains("unknown target `") {
                return Err(PlanError::UnknownTarget);
            }
            return Err(PlanError::Failed(output));
        }
        if !output.is_empty() {
            match log {
                Log::Build => std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the resolver's output"),
                Log::Other => std::io::Write::write_all(&mut std::io::stderr(), &output).expect("print the resolver's output"),
            }
        }
        let plan = Plan::load(&path);
        if let Some(observed) = observed {
            std::fs::create_dir_all(entry.parent().expect("the plans' directory")).expect("create the plans' directory");
            plan_cache::store(&entry, &path, &plan, &observed);
        }
        Ok(plan)
    }

    /// The build plan of `targets` (`LakeOptions`' `plan`, run in the workspace's directory from the [`resolver`]),
    /// written to `.lake/leap/plan.json`: the cached plan of the same inputs while what its run observed holds
    /// (`build::plan_cache`), `.lake/leap/plans`.
    fn plan(&self, targets: &[String], log: Log) -> Plan {
        match self.try_plan(targets, log) {
            Ok(plan) => plan,
            Err(PlanError::UnknownTarget) => {
                let target_list = targets.join(", ");
                fail(&format!("unknown target `{target_list}` in {}", self.dir.display()));
            }
            Err(PlanError::Failed(output)) => {
                let formatted = format_resolver_output(&output);
                if !formatted.is_empty() {
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                }
                exit_clean(1);
            }
        }
    }

    /// The builds of `modules`, each made afresh, in order: while the user's cache lacks a module of the workspace's
    /// other packages, first the build of those in `.lake/leap/dependencies`, so that the workspace's own modules build
    /// over the set of them ([`Workspace::dependency_set`]) from the start, as every later build finds them; then the
    /// build of `modules` in `.lake/leap/build`, over that set, or over the base set while a dependency fails. When
    /// `update_set` is true, updates the workspace's set with what this and earlier builds built.
    /// Streams Lake-style progress as modules finish and returns whether any module failed.
    fn build(
        &self,
        plan: &Plan,
        modules: &[String],
        log: Log,
        fail_level: FailLevel,
        jobs: Option<usize>,
        update_set: bool,
    ) -> bool {
        self.natives(plan, log);
        let dependencies: Vec<&crate::build::plan::Module> = plan.modules.iter().filter(|m| m.package != plan.root).collect();
        let first = self.state.join("dependencies");
        let mut failed: Vec<String> = Vec::new();
        let mut base = self.dependency_set(plan);
        if dependencies.is_empty() {
            // A workspace that imports none of its dependency packages yet has them ready for when it does.
            self.fetch_dependencies(plan, log);
        } else if base.is_none() {
            let what = dependencies_label(&dependencies);
            match self.fetch_dependencies(plan, log) {
                crate::build::dependency_cache::Got::Missing => log_line(log, &format!("{what} not in the leap cache")),
                _ => base = self.dependency_set(plan),
            }
        }
        if base.is_none() && !dependencies.is_empty() {
            let pkgs = format_dep_packages(&dependencies);
            let n = dependencies.len();
            let noun = if n == 1 { "module" } else { "modules" };
            log_line(
                log,
                &format!("Building dependency set ({n} {noun}{pkgs}; one-time build, cached across projects)..."),
            );
            let names: Vec<String> = dependencies.iter().map(|m| m.name.clone()).collect();
            let dep_failed = self.run(plan, &self.base, &first, &names, &dependencies, log, fail_level, jobs, true);
            failed.extend(dep_failed);
            base = self.dependency_set(plan);
        } else {
            if !dependencies.is_empty() {
                let n = dependencies.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_line(log, &format!("Dependencies cached ({n} {noun})."));
            }
            if first.exists() {
                std::fs::remove_dir_all(&first).expect("remove the earlier build");
            }
        }
        if base.is_some() { self.keep(&dependencies); }
        let base = base.unwrap_or_else(|| self.base.clone());
        let out = self.state.join("build");
        let all_wanted: Vec<&crate::build::plan::Module> = plan.modules.iter().collect();
        let own_failed = self.run(plan, &base, &out, modules, &all_wanted, log, fail_level, jobs, false);
        for m in own_failed {
            if !failed.contains(&m) {
                failed.push(m);
            }
        }
        if update_set {
            let base_set = load_set(&base);
            let made = self.with_earlier(&base_set, &out, built_modules(&out));
            crate::build::deps::DependencySet::update(&self.set(), &base_set, &out.join("artifacts"), &made, &base.join("head.jsonl"));
        }
        finish_report(&failed, log)
    }

    /// The build of `modules` over the set `base` in `out`, made afresh (a build's directory holds that build's outputs
    /// alone: what carries over between builds is the user's cache), its log beside it (`OUT.log`): when the user's
    /// cache has each of `wanted` that the set lacks, in the plan's order, the build is theirs (`cached_build`), with no
    /// build process; otherwise the build takes the requested `modules` still missing from the set and streams progress
    /// live as modules finish. Returns the list of failed module names.
    #[allow(clippy::too_many_arguments)]
    fn run(
        &self,
        plan: &Plan,
        base: &Path,
        out: &Path,
        modules: &[String],
        wanted: &[&crate::build::plan::Module],
        log: Log,
        fail_level: FailLevel,
        jobs: Option<usize>,
        is_deps: bool,
    ) -> Vec<String> {
        if out.exists() { std::fs::remove_dir_all(out).expect("remove the earlier build"); }
        let base_set = load_set(base);
        let present: rustc_hash::FxHashSet<&str> = base_set.names().collect();
        let unbuilt: Vec<_> = wanted.iter().copied().filter(|m| !present.contains(m.name.as_str())).collect();
        let cache = crate::build::user_cache::UserCache::open();
        if let Some(hits) = cached_artifacts(&cache, &base_set, &unbuilt, &plan.settings()) {
            cached_build(&cache, out, &hits);
            if !is_deps && !unbuilt.is_empty() {
                let n = unbuilt.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_line(log, &format!("Workspace modules up to date ({n} {noun} cached)."));
            }
            report_build_rows(&self.dir, plan, out, log, fail_level, is_deps)
        } else {
            if !is_deps {
                let n = unbuilt.len();
                let noun = if n == 1 { "module" } else { "modules" };
                log_line(log, &format!("Building workspace ({n} {noun})..."));
            }
            let mut build = Command::new(std::env::current_exe().expect("this executable"));
            let targets = modules.iter().filter(|m| !present.contains(m.as_str()));
            build.arg("build").arg("--plan").arg(self.state.join("plan.json")).arg(base).arg(out).args(targets);
            if let Some(j) = jobs {
                build.env("LEAP_BUILD_LANES", j.to_string());
            }
            run_build_streaming(
                build.current_dir(&self.dir).stdin(Stdio::null()),
                out,
                &out.with_extension("log"),
                &self.dir,
                plan,
                unbuilt.len(),
                log,
                fail_level,
                is_deps,
            )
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
    fn natives(&self, plan: &Plan, log: Log) {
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
        if !unchanged {
            log_line(log, "Building native libraries...");
            self.build_natives(&list, &built, log);
        }
        self.link_natives_of(plan, &built, &path);
    }

    /// Lake's build of the libraries the file `list` names ([`Workspace::natives`]), what it built written to `built`.
    fn build_natives(&self, list: &Path, built: &Path, log: Log) {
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
        if !output.is_empty() {
            match log {
                Log::Build => std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the resolver's output"),
                Log::Other => std::io::Write::write_all(&mut std::io::stderr(), &output).expect("print the resolver's output"),
            }
        }
        if code != 0 { std::process::exit(1); }
    }

    /// `.lake/leap/natives.json` (`path`) from what Lake built of the plan's libraries (`built`, [`Workspace::natives`]).
    fn link_natives_of(&self, plan: &Plan, built: &Path, path: &Path) {
        #[derive(serde::Deserialize)]
        struct Built { package: String, library: String, objects: Vec<PathBuf>, libraries: Vec<PathBuf> }
        let built: Vec<Built> = serde_json::from_str(&std::fs::read_to_string(built).unwrap_or_else(|e| fail(&format!("{}: {e}", built.display()))))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", built.display())));
        let rows: Vec<serde_json::Value> = plan.natives.iter().map(|n| {
            let b = built.iter().find(|b| b.package == n.package && b.library == n.library)
                .unwrap_or_else(|| fail(&format!("the resolver built no natives of {} {}", n.package, n.library)));
            let file = (!b.objects.is_empty() || !b.libraries.is_empty()).then(|| link_natives(&b.objects, &b.libraries));
            serde_json::json!({"modules": n.modules, "file": file})
        }).collect();
        std::fs::write(path, serde_json::Value::Array(rows).to_string()).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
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
    fn fetch_dependencies(&self, plan: &Plan, log: Log) -> crate::build::dependency_cache::Got {
        use crate::build::dependency_cache::Got;
        for (package, key) in self.package_keys(plan) {
            match crate::build::dependency_cache::get(&key, &crate::elab::lean_meta::cache_dir()) {
                Ok(Got::Unpacked { bytes, files }) => {
                    log_line(log, &format!("downloaded {package} ({} modules, {} MB) from the leap cache", files / 2, bytes / 1_000_000));
                    return Got::Unpacked { bytes, files };
                }
                Ok(Got::Had) => return Got::Had,
                Ok(Got::Missing) => {}
                Err(e) => {
                    log_line(log, &format!("warning: the leap cache: {e}"));
                    return Got::Missing;
                }
            }
        }
        Got::Missing
    }

    /// `leap cache get`: the workspace's dependency packages from the release server's cache, unless the user's cache
    /// has them: the exit status.
    fn cache_get(&self) -> i32 {
        let plan = self.plan(&[], Log::Build);
        if !plan.dependencies().is_empty() && self.dependency_set(&plan).is_some() {
            println!("the workspace's dependencies are in the local cache");
            return 0;
        }
        match self.fetch_dependencies(&plan, Log::Build) {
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
        let plan = self.plan(&[], Log::Build);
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

    /// Where leap writes the launcher executable for `exe`: under `.lake/leap/` (never overwriting stock Lake's
    /// `.lake/build/bin/<exe>`).
    fn exe_path(&self, exe: &crate::build::plan::Exe) -> PathBuf {
        leap_exe_path(&self.dir, &self.state, &exe.file, &exe.root)
    }

    /// The executable `exe`'s file: a program executable (`crate::launch`) that runs the root's `main` from the
    /// workspace's set with its arguments, on the toolchain's base set.
    fn launcher(&self, exe: &crate::build::plan::Exe) {
        let modules = std::fs::read_to_string(self.set().join("modules.txt"))
            .unwrap_or_else(|e| fail(&format!("{}: {e}", self.set().join("modules.txt").display())));
        let toolchain = load_set(&self.base);
        let runtime = std::env::current_exe().expect("this executable").display().to_string();
        crate::launch::write_executable(&self.exe_path(exe), &crate::launch::Payload {
            runtime, toolchain: crate::artifact::hex(&toolchain.key()), root: exe.root.clone(), modules });
    }
}

fn leap_exe_path(ws_dir: &Path, state: &Path, exe_file: &Path, root: &str) -> PathBuf {
    let rel = exe_file.strip_prefix(ws_dir).unwrap_or(exe_file);
    if let Ok(under_build) = rel.strip_prefix(".lake/build") {
        return state.join(under_build);
    }
    let name = exe_file
        .file_name()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(root));
    state.join("bin").join(name)
}

/// Where a command's build log goes, as Lake's `mkBuildConfig` sends it: `lake build`'s to standard output, ending
/// with its success line; the others' (`lake exe`, `lake lean`) to standard error, without it.
#[derive(Clone, Copy, PartialEq)]
enum Log { Build, Other }

fn log_line(log: Log, line: &str) {
    use std::io::Write;
    match log {
        Log::Build => {
            let mut out = std::io::stdout().lock();
            let _ = writeln!(out, "{line}");
            let _ = out.flush();
        }
        Log::Other => {
            let mut err = std::io::stderr().lock();
            let _ = writeln!(err, "{line}");
            let _ = err.flush();
        }
    }
}

/// Process group of the currently running managed child (`build --plan` / `run_main`), so `SIGINT` and `SIGTERM`
/// terminate the entire child process tree (supervisor, lanes, kernel workers) immediately.
static ACTIVE_CHILD_PGID: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);
static RECEIVED_SIGNAL: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);
static SIGNALS_INSTALLED: std::sync::Once = std::sync::Once::new();

#[cfg(unix)]
extern "C" fn handle_termination_signal(sig: libc::c_int) {
    let prev = RECEIVED_SIGNAL.swap(sig, std::sync::atomic::Ordering::AcqRel);
    let pgid = ACTIVE_CHILD_PGID.load(std::sync::atomic::Ordering::Acquire);
    if pgid > 0 {
        // SAFETY: `kill` is async-signal-safe; `-pgid` signals the entire child process group.
        unsafe { libc::kill(-pgid, libc::SIGKILL); }
    }
    // On a second signal, or when no managed child wait loop is active to run cleanups, exit immediately.
    if prev != 0 || pgid <= 0 {
        // SAFETY: `_exit` is async-signal-safe; standard 128+sig exit status.
        unsafe { libc::_exit(128 + sig); }
    }
}

fn check_received_signal() {
    let sig = RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire);
    if sig != 0 {
        exit_clean(128 + sig);
    }
}

fn install_child_signal_handlers() {
    #[cfg(unix)]
    SIGNALS_INSTALLED.call_once(|| unsafe {
        let mut sa: libc::sigaction = std::mem::zeroed();
        sa.sa_sigaction = handle_termination_signal as *const () as usize;
        libc::sigemptyset(&mut sa.sa_mask);
        sa.sa_flags = 0;
        libc::sigaction(libc::SIGINT, &sa, std::ptr::null_mut());
        libc::sigaction(libc::SIGTERM, &sa, std::ptr::null_mut());
    });
}

/// Configure `cmd` to run in its own process group and die immediately (`SIGKILL`) if `leap` dies (even on `SIGKILL`).
fn prepare_managed_child(cmd: &mut Command) {
    install_child_signal_handlers();
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let parent = unsafe { libc::getpid() };
        unsafe {
            cmd.pre_exec(move || {
                if libc::setpgid(0, 0) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                #[cfg(target_os = "linux")]
                {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        libc::_exit(1);
                    }
                }
                Ok(())
            });
        }
    }
}

struct ActiveChildGuard {
    pgid: i32,
    disarmed: bool,
}

impl ActiveChildGuard {
    fn arm(child_pid: u32) -> Self {
        let pgid = child_pid as i32;
        ACTIVE_CHILD_PGID.store(pgid, std::sync::atomic::Ordering::Release);
        let sig = RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire);
        if sig != 0 {
            #[cfg(unix)]
            unsafe {
                libc::kill(-pgid, libc::SIGKILL);
            }
            ACTIVE_CHILD_PGID.store(0, std::sync::atomic::Ordering::Release);
            exit_clean(128 + sig);
        }
        Self { pgid, disarmed: false }
    }

    fn disarm(&mut self) {
        self.disarmed = true;
        ACTIVE_CHILD_PGID.store(0, std::sync::atomic::Ordering::Release);
    }
}

impl Drop for ActiveChildGuard {
    fn drop(&mut self) {
        if !self.disarmed {
            ACTIVE_CHILD_PGID.store(0, std::sync::atomic::Ordering::Release);
            #[cfg(unix)]
            if self.pgid > 0 {
                unsafe { libc::kill(-self.pgid, libc::SIGKILL); }
            }
        }
    }
}

/// Format and write one module's status row (and its messages, if any) in Lake's format.
/// Returns `Some(module)` if the module failed (including under `--wfail` / `--iofail`).
#[allow(clippy::too_many_arguments)]
fn emit_status_row(
    display_root: &Path,
    files: &rustc_hash::FxHashMap<&str, &Path>,
    out: &Path,
    row: &serde_json::Value,
    index: usize,
    total: usize,
    log: Log,
    fail_level: FailLevel,
    is_deps: bool,
) -> Option<String> {
    use std::io::Write;
    let m = row["module"].as_str().expect("a status row's module");
    let denom = total.max(index);
    let progress = format!("[{index}/{denom}]");
    let file = files
        .get(m.replace(['«', '»'], "").as_str())
        .map(|f| f.strip_prefix(display_root).unwrap_or(f).display().to_string())
        .unwrap_or_default();
    let messages = std::fs::read_to_string(out.join(format!("{m}.messages"))).unwrap_or_default();
    let lines = lake_messages(&messages, &file);
    let has_error = lines.iter().any(|(severity, _)| *severity == "error");
    let has_warning = lines.iter().any(|(severity, _)| *severity == "warning");
    let log_failed = match fail_level {
        FailLevel::Error => has_error,
        FailLevel::Warning => has_error || has_warning,
        FailLevel::Info => !lines.is_empty(),
    };
    let icon = if lines.is_empty() {
        '✔'
    } else if has_warning {
        '⚠'
    } else {
        'ℹ'
    };
    let cached = row["cached"] == true;
    let elapsed = if !cached {
        row["elapsedMs"]
            .as_u64()
            .map(|ms| format!(" ({})", format_duration_ms(ms)))
            .unwrap_or_default()
    } else {
        String::new()
    };
    let mut w: Box<dyn Write> = match log {
        Log::Build => Box::new(std::io::stdout().lock()),
        Log::Other => Box::new(std::io::stderr().lock()),
    };
    let mut failed = None;
    let written = match row["status"].as_str() {
        Some("built") if cached && lines.is_empty() => {
            if is_deps {
                writeln!(w, "{icon} {progress} Cached {m}")
            } else {
                return None;
            }
        }
        Some("built") if cached && !has_error => {
            if log_failed {
                failed = Some(m.to_owned());
            }
            writeln!(w, "{icon} {progress} Replayed {m}")
        }
        Some("built") if !has_error => {
            if log_failed {
                failed = Some(m.to_owned());
            }
            writeln!(w, "{icon} {progress} Built {m}{elapsed}")
        }
        Some("blocked") => return None,
        _ => {
            failed = Some(m.to_owned());
            writeln!(w, "✖ {progress} Building {m}{elapsed}")
        }
    };
    written.expect("write the build's log");
    for (_, line) in &lines {
        writeln!(w, "{line}").expect("write the build's log");
    }
    if row["status"] == "failed" && !has_error {
        writeln!(w, "error: {m}: {}", row["reason"].as_str().unwrap_or("failed"))
            .expect("write the build's log");
    }
    let _ = w.flush();
    failed
}

/// Emit all rows already present in `out/status.jsonl` (used for the `cached_build` fast path).
fn report_build_rows(
    display_root: &Path,
    plan: &Plan,
    out: &Path,
    log: Log,
    fail_level: FailLevel,
    is_deps: bool,
) -> Vec<String> {
    let files: rustc_hash::FxHashMap<&str, &Path> = plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let text = std::fs::read_to_string(out.join("status.jsonl")).expect("the build's status");
    let rows: Vec<serde_json::Value> = text.lines().filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<serde_json::Value>(l).expect("a status row"))
        .collect();
    let total = rows.len();
    let mut failed = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        if let Some(m) = emit_status_row(display_root, &files, out, row, i + 1, total, log, fail_level, is_deps) {
            failed.push(m);
        }
    }
    failed
}

/// Run a child `leap-elab build` process in a managed process group while streaming completed module
/// rows live from `out/progress.jsonl` (multi-lane builds) or `out/status.jsonl` (single-lane builds).
#[allow(clippy::too_many_arguments)]
fn run_build_streaming(
    build: &mut Command,
    out: &Path,
    log_path: &Path,
    display_root: &Path,
    plan: &Plan,
    total: usize,
    log: Log,
    fail_level: FailLevel,
    is_deps: bool,
) -> Vec<String> {
    use std::io::{Read, Seek, SeekFrom};
    check_received_signal();
    prepare_managed_child(build);
    let log_file = std::fs::File::create(log_path).unwrap_or_else(|e| fail(&format!("{}: {e}", log_path.display())));
    let mut child = build
        .stdout(log_file.try_clone().expect("the build's log"))
        .stderr(log_file)
        .spawn()
        .expect("run the build");
    let mut guard = ActiveChildGuard::arm(child.id());

    let files: rustc_hash::FxHashMap<&str, &Path> =
        plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
    let progress_path = out.join("progress.jsonl");
    let status_path = out.join("status.jsonl");
    let mut progress_offset: u64 = 0;
    let mut status_offset: u64 = 0;
    let mut seen: usize = 0;
    let mut seen_modules: rustc_hash::FxHashSet<String> = Default::default();
    let mut failed: Vec<String> = Vec::new();
    let started = std::time::Instant::now();
    let mut startup_noted = false;

    let drain_file = |path: &Path, offset: &mut u64, seen: &mut usize, seen_modules: &mut rustc_hash::FxHashSet<String>, failed: &mut Vec<String>| {
        let Ok(mut f) = std::fs::File::open(path) else { return };
        if f.seek(SeekFrom::Start(*offset)).is_err() { return; }
        let mut buf = String::new();
        if f.read_to_string(&mut buf).is_err() || buf.is_empty() { return; }
        let Some(last_nl) = buf.rfind('\n') else { return };
        let complete = &buf[..=last_nl];
        *offset += complete.len() as u64;
        for line in complete.lines() {
            if line.trim().is_empty() { continue; }
            if let Ok(row) = serde_json::from_str::<serde_json::Value>(line) {
                let Some(module) = row["module"].as_str() else { continue };
                if !seen_modules.insert(module.to_owned()) { continue; }
                *seen += 1;
                if let Some(m) = emit_status_row(display_root, &files, out, &row, *seen, total, log, fail_level, is_deps) {
                    failed.push(m);
                }
            }
        }
    };

    let status = loop {
        if progress_path.is_file() {
            drain_file(&progress_path, &mut progress_offset, &mut seen, &mut seen_modules, &mut failed);
        } else {
            drain_file(&status_path, &mut status_offset, &mut seen, &mut seen_modules, &mut failed);
        }
        if RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire) != 0 {
            #[cfg(unix)]
            if guard.pgid > 0 {
                unsafe { libc::kill(-guard.pgid, libc::SIGKILL); }
            }
            let _ = child.wait();
            guard.disarm();
            check_received_signal();
        }
        if seen == 0 && !startup_noted && started.elapsed() >= std::time::Duration::from_secs(2) {
            startup_noted = true;
            log_line(log, "Loading toolchain and dependency snapshot...");
        }
        match child.try_wait().expect("poll the build") {
            Some(status) => break status,
            None => std::thread::sleep(std::time::Duration::from_millis(50)),
        }
    };
    guard.disarm();
    check_received_signal();
    if progress_path.is_file() {
        drain_file(&progress_path, &mut progress_offset, &mut seen, &mut seen_modules, &mut failed);
    }
    drain_file(&status_path, &mut status_offset, &mut seen, &mut seen_modules, &mut failed);

    if !status.success() || !status_path.is_file() {
        fail_with_log(&format!("the build ended with {status}"), log_path);
    }
    failed
}

fn finish_report(failed: &[String], log: Log) -> bool {
    use std::io::Write;
    let mut w: Box<dyn Write> = match log {
        Log::Build => Box::new(std::io::stdout().lock()),
        Log::Other => Box::new(std::io::stderr().lock()),
    };
    if failed.is_empty() {
        if log == Log::Build {
            writeln!(w, "Build completed successfully.").expect("write the build's log");
        }
        let _ = w.flush();
        return false;
    }
    writeln!(w, "Some required targets logged failures:").expect("write the build's log");
    for m in failed {
        writeln!(w, "- {m}").expect("write the build's log");
    }
    writeln!(w, "error: build failed").expect("write the build's log");
    let _ = w.flush();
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

/// The source of `LeapServer`, the LSP request adapter (elab/lean-meta/LeapServer.lean).
const LEAP_SERVER: &str = include_str!("../lean-meta/LeapServer.lean");

/// The cached dependency set of `LeapServer` built once over `base` (`~/.cache/leap/lsp-server/KEY`).
pub(crate) fn lsp_server_set(base: &Path) -> PathBuf {
    let on = ("LEAP_TOOLCHAIN", base.display().to_string());
    program_set(base, "lsp-server", "LeapServer", LEAP_SERVER, &[on])
}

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

fn program_set_dir(base: &Path, kind: &str, source: &str) -> (std::rc::Rc<crate::build::deps::DependencySet>, PathBuf) {
    let base_set = load_set(base);
    let mut key = blake3::Hasher::new();
    key.update(&base_set.key());
    key.update(source.as_bytes());
    let dir = crate::elab::lean_meta::cache_dir().join(kind).join(&key.finalize().to_hex()[..32]);
    (base_set, dir)
}

fn program_set_cached(base: &Path, kind: &str, source: &str) -> bool {
    let (_, dir) = program_set_dir(base, kind, source);
    dir.join("set/modules.txt").is_file()
}

/// The set of the base set `base` and leap's build of the program module `module`, of source `source`, over it, with the
/// environment variables `env` and no stock file (`LEAP_LEAN_PATH`): made once per base set and source, in
/// `~/.cache/leap/KIND/KEY`.
fn program_set(base: &Path, kind: &str, module: &str, source: &str, env: &[(&str, String)]) -> PathBuf {
    let (base_set, dir) = program_set_dir(base, kind, source);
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
        if !messages.trim().is_empty() {
            fail(&format!("leap's build of {module} failed (log: {}):\n{}", work.join("build.log").display(), messages.trim()));
        }
        fail_with_log(&format!("leap's build of {module} failed"), &work.join("build.log"));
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
    check_received_signal();
    prepare_managed_child(build);
    let log_file = std::fs::File::create(log).unwrap_or_else(|e| fail(&format!("{}: {e}", log.display())));
    let mut child = build
        .stdout(log_file.try_clone().expect("the build's log"))
        .stderr(log_file)
        .spawn()
        .expect("run the build");
    let mut guard = ActiveChildGuard::arm(child.id());
    let status = loop {
        if RECEIVED_SIGNAL.load(std::sync::atomic::Ordering::Acquire) != 0 {
            #[cfg(unix)]
            if guard.pgid > 0 {
                unsafe { libc::kill(-guard.pgid, libc::SIGKILL); }
            }
            let _ = child.wait();
            guard.disarm();
            check_received_signal();
        }
        match child.try_wait().expect("wait for the build") {
            Some(status) => break status,
            None => std::thread::sleep(std::time::Duration::from_millis(25)),
        }
    };
    guard.disarm();
    check_received_signal();
    if !status.success() || !out.join("status.jsonl").is_file() {
        fail_with_log(&format!("the build ended with {status}"), log);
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
    let temp = TempDir::new("leap-run");
    let dir = temp.path();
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
        fail_with_log(
            &format!("{module}: {}", row["reason"].as_str().unwrap_or("the program's module did not load")),
            &dir.join("build.log"),
        );
    }
    let (code, output) = program_exit(&out, "Leap.RunMain", &dir.join("build.log"));
    let observed = std::fs::read(out.join("Leap.RunMain.observed")).ok()
        .map(|o| serde_json::from_slice(&o).expect("the program's observations"));
    drop(temp);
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
fn program_exit(out: &Path, root: &str, log: &Path) -> (i32, Vec<u8>) {
    let output = std::fs::read(out.join(format!("{root}.run"))).unwrap_or_default();
    let code = std::fs::read_to_string(out.join(format!("{root}.run-exit"))).unwrap_or_default();
    let code = code.trim().parse().unwrap_or_else(|_| {
        // The runtime trapped (`trap: MESSAGE`), or the program did not run.
        let tail = std::fs::read_to_string(log)
            .ok()
            .map(|s| extract_log_tail(&s, 20))
            .unwrap_or_default();
        let reason = if code.is_empty() { "the program did not run" } else { code.trim() };
        if tail.is_empty() {
            eprintln!("error: {root}: {reason}");
        } else {
            eprintln!("error: {root}: {reason}\n{tail}");
        }
        1
    });
    if code >= 128 && output.is_empty() {
        if let Ok(text) = std::fs::read_to_string(log) {
            let tail = extract_log_tail(&text, 20);
            if !tail.is_empty() {
                eprintln!("error: {root}: terminated by signal {} (exit {code})\n{tail}", code - 128);
            }
        }
    }
    (code, output)
}

/// Resolved workspace and dependency-set inputs for one open LSP document.
pub(crate) struct LspWorkspaceSetup {
    pub toolchain_dir: PathBuf,
    pub set_dir: PathBuf,
    pub file_path: PathBuf,
    pub module_name: String,
    pub module_settings: Option<String>,
    pub natives: Vec<(String, String)>,
    pub precompiled: Vec<String>,
    pub src_search_path: String,
    /// Canonical `file://` URIs of workspace `.lean` files transitively imported by this document.
    pub import_closure: Vec<String>,
    /// Workspace modules from the Lake `Plan` (for module hierarchy of unopened workspace files).
    pub workspace_modules: Vec<crate::lsp::refs::WorkspaceModuleInfo>,
    pub startup_error: Option<String>,
}

fn default_lean_src_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let mut push_lean_src = |root: &Path| {
        let lean_src = root.join("src/lean");
        let lake_src = lean_src.join("lake");
        if lake_src.is_dir() && !dirs.contains(&lake_src) {
            dirs.push(lake_src);
        }
        if lean_src.is_dir() && !dirs.contains(&lean_src) {
            dirs.push(lean_src);
        }
    };
    if let Some(root) = exe_root() {
        push_lean_src(&root);
    }
    if let Ok(prefix) = try_toolchain_prefix() {
        push_lean_src(&prefix);
    }
    if let Ok(existing) = std::env::var("LEAN_SRC_PATH") {
        for p in std::env::split_paths(&existing) {
            if !p.as_os_str().is_empty() && !dirs.contains(&p) {
                dirs.push(p);
            }
        }
    }
    dirs
}

fn plan_src_search_path(plan: Option<&Plan>) -> String {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut seen: rustc_hash::FxHashSet<PathBuf> = Default::default();
    if let Some(plan) = plan {
        for m in &plan.modules {
            let depth = m.name.split('.').count();
            let mut root = m.file.as_path();
            let mut ok = true;
            for _ in 0..depth {
                match root.parent() {
                    Some(p) => root = p,
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && !root.as_os_str().is_empty() {
                let pb = root.to_path_buf();
                if seen.insert(pb.clone()) {
                    dirs.push(pb);
                }
            }
        }
    }
    for d in default_lean_src_dirs() {
        if seen.insert(d.clone()) {
            dirs.push(d);
        }
    }
    std::env::join_paths(dirs)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn try_toolchain_prefix() -> Result<PathBuf, String> {
    let name = toolchain_name();
    let elan = std::env::var_os("ELAN_HOME")
        .map_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"), PathBuf::from);
    let prefix = elan.join("toolchains").join(&name);
    if prefix.is_dir() {
        return Ok(prefix);
    }
    if let Some(root) = exe_root() {
        let bundled = root.join("elan/toolchains").join(&name);
        if bundled.is_dir() {
            return Ok(bundled);
        }
    }
    Err(format!("toolchain {TOOLCHAIN} is not installed at {}", prefix.display()))
}

fn try_toolchain_set() -> Result<PathBuf, String> {
    if let Some(env_set) = std::env::var_os("LEAP_TOOLCHAIN").map(PathBuf::from)
        && env_set.join("modules.txt").is_file()
    {
        let set = std::fs::canonicalize(&env_set).map_err(|e| format!("{}: {e}", env_set.display()))?;
        crate::build::deps::toolchain_programs(&set)?;
        return Ok(set);
    }
    if let Some(root) = exe_root() {
        let bundled = root.join("toolchain");
        if bundled.join("modules.txt").is_file() {
            let set = std::fs::canonicalize(&bundled).map_err(|e| format!("{}: {e}", bundled.display()))?;
            crate::build::deps::toolchain_programs(&set)?;
            return Ok(set);
        }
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
    match file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_'))
    {
        Some(s) if matches!(s, "Init" | "Std" | "Lean" | "Lake") => format!("_standalone_{s}"),
        Some(s) => s.to_owned(),
        None => "_untitled".to_owned(),
    }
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
                toolchain_dir: PathBuf::new(),
                set_dir: PathBuf::new(),
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };

    let ws_root = find_lake_workspace(&file_path)
        .or_else(|| if lake_mode { find_lake_workspace(workspace_dir) } else { None });
    let Some(ws_dir) = ws_root else {
        return LspWorkspaceSetup {
            toolchain_dir: base_toolchain.clone(),
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            src_search_path: plan_src_search_path(None),
            import_closure: Vec::new(),
            workspace_modules: Vec::new(),
            startup_error: None,
        };
    };

    let ws_dir = std::path::absolute(&ws_dir).unwrap_or(ws_dir);
    let prefix = match try_toolchain_prefix() {
        Ok(p) => p,
        Err(err) => {
            return LspWorkspaceSetup {
                toolchain_dir: base_toolchain.clone(),
                set_dir: base_toolchain,
                module_name: standalone_module_name(&file_path),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
                startup_error: Some(err),
            };
        }
    };
    let state = ws_dir.join(".lake/leap");
    if let Err(e) = std::fs::create_dir_all(&state) {
        return LspWorkspaceSetup {
            toolchain_dir: base_toolchain.clone(),
            set_dir: base_toolchain,
            module_name: standalone_module_name(&file_path),
            file_path,
            module_settings: None,
            natives: Vec::new(),
            precompiled: Vec::new(),
            src_search_path: plan_src_search_path(None),
            import_closure: Vec::new(),
            workspace_modules: Vec::new(),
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
                toolchain_dir: base_toolchain.clone(),
                set_dir: base_toolchain,
                module_name: rel_mod.unwrap_or_else(|| standalone_module_name(&file_path)),
                file_path,
                module_settings: None,
                natives: Vec::new(),
                precompiled: Vec::new(),
                src_search_path: plan_src_search_path(None),
                import_closure: Vec::new(),
                workspace_modules: Vec::new(),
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
    let plan_by_name: rustc_hash::FxHashMap<&str, &crate::build::plan::Module> =
        plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let needed_ws_imports: Vec<String> = match crate::build::plan::parse_imports(text) {
        Ok((_, imports)) => imports
            .into_iter()
            .map(|i| i.module)
            .filter(|m| !base_modules.contains(m) && plan_by_name.contains_key(m.as_str()))
            .collect(),
        Err(_) => Vec::new(),
    };

    // Compute transitive workspace import closure as canonical `file://` URIs for stale-dependency tracking.
    let mut import_closure = Vec::new();
    let mut visited: rustc_hash::FxHashSet<String> = Default::default();
    let mut queue: std::collections::VecDeque<String> = needed_ws_imports.iter().cloned().collect();
    while let Some(mod_name) = queue.pop_front() {
        if !visited.insert(mod_name.clone()) {
            continue;
        }
        if let Some(pm) = plan_by_name.get(mod_name.as_str()) {
            let dep_canon = pm.file.canonicalize().unwrap_or_else(|_| pm.file.clone());
            import_closure.push(crate::lsp::protocol::path_to_uri(&dep_canon));
            for imp in &pm.imports {
                if !base_modules.contains(&imp.module) && plan_by_name.contains_key(imp.module.as_str()) {
                    queue.push_back(imp.module.clone());
                }
            }
        }
    }

    let ws_set = ws.set();
    let mut dep_build_error: Option<String> = None;
    let set_dir = if needed_ws_imports.is_empty() {
        base_toolchain
    } else {
        let should_build = !matches!(build_mode, crate::lsp::protocol::DependencyBuildMode::Never);
        if should_build {
            // Build ONLY the imported modules (never the open file itself) via a child `leap` build
            // so any build failure cannot abort the watchdog process.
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
            match cmd.output() {
                Ok(out) if !out.status.success() => {
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), &out.stdout);
                    let _ = std::io::Write::write_all(&mut std::io::stderr(), &out.stderr);
                    let stdout_s = String::from_utf8_lossy(&out.stdout);
                    let stderr_s = String::from_utf8_lossy(&out.stderr);
                    let detail = if !stderr_s.trim().is_empty() {
                        stderr_s.trim().to_owned()
                    } else if !stdout_s.trim().is_empty() {
                        stdout_s.trim().to_owned()
                    } else {
                        format!("dependency build exited with {}", out.status)
                    };
                    dep_build_error = Some(format!("Failed to build dependencies:\n{detail}"));
                }
                Err(e) => {
                    dep_build_error = Some(format!("Failed to invoke dependency build: {e}"));
                }
                Ok(_) => {}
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

    let src_search_path = plan_src_search_path(Some(&plan));
    let workspace_modules: Vec<crate::lsp::refs::WorkspaceModuleInfo> = plan
        .modules
        .iter()
        .map(|m| {
            let canon = m.file.canonicalize().unwrap_or_else(|_| m.file.clone());
            crate::lsp::refs::WorkspaceModuleInfo {
                name: m.name.clone(),
                uri: crate::lsp::protocol::path_to_uri(&canon),
                direct_imports: crate::lsp::refs::explicit_imports_from_plan(&m.imports),
            }
        })
        .collect();
    LspWorkspaceSetup {
        toolchain_dir: ws.base,
        set_dir,
        file_path,
        module_name,
        module_settings,
        natives,
        precompiled,
        src_search_path,
        import_closure,
        workspace_modules,
        startup_error: dep_build_error,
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

    #[test]
    fn extract_log_tail_prefers_panic_line() {
        let mut lines: Vec<String> = (0..10).map(|i| format!("startup line {i}")).collect();
        lines.push("thread 'main' panicked at src/foo.rs:42:10:".into());
        lines.push("boom: assertion failed".into());
        for i in 0..30 {
            lines.push(format!("  {i}: frame_{i}"));
        }
        let log = lines.join("\n");
        let tail = super::extract_log_tail(&log, 10);
        assert!(tail.starts_with("thread 'main' panicked at src/foo.rs:42:10:\nboom: assertion failed"));
        assert_eq!(tail.lines().count(), 10);

        let plain = "line 1\n\nline 2\nline 3\nline 4\n";
        assert_eq!(super::extract_log_tail(plain, 2), "line 3\nline 4");
    }


    #[test]
    fn parse_build_args_flags_and_errors() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        assert_eq!(super::parse_build_args(&s(&["--help"])), Ok(super::BuildArgs::Help));
        assert_eq!(super::parse_build_args(&s(&["Foo", "-h"])), Ok(super::BuildArgs::Help));
        assert_eq!(
            super::parse_build_args(&s(&["--wfail", "-j", "4", "Foo", "Bar"])),
            Ok(super::BuildArgs::Run(super::BuildOptions {
                targets: s(&["Foo", "Bar"]),
                fail_level: super::FailLevel::Warning,
                jobs: Some(4),
            }))
        );
        assert_eq!(
            super::parse_build_args(&s(&["--wfail", "--iofail", "--jobs=2"])),
            Ok(super::BuildArgs::Run(super::BuildOptions {
                targets: vec![],
                fail_level: super::FailLevel::Info,
                jobs: Some(2),
            }))
        );
        assert_eq!(
            super::parse_build_args(&s(&["-j8", "Foo"])),
            Ok(super::BuildArgs::Run(super::BuildOptions {
                targets: s(&["Foo"]),
                fail_level: super::FailLevel::Error,
                jobs: Some(8),
            }))
        );
        assert!(super::parse_build_args(&s(&["--verbose"])).is_err());
        assert!(super::parse_build_args(&s(&["-q"])).is_err());
        assert!(super::parse_build_args(&s(&["-j", "0"])).is_err());
        assert!(super::parse_build_args(&s(&["-j"])).is_err());
        assert!(super::parse_build_args(&s(&["--jobs=abc"])).is_err());
    }

    #[test]
    fn parse_lean_args_cases() {
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        assert_eq!(super::parse_lean_args(&s(&["--help"])), Ok(super::LeanArgs::Help));
        assert_eq!(super::parse_lean_args(&s(&["Foo.lean"])), Ok(super::LeanArgs::File("Foo.lean".into())));
        assert!(super::parse_lean_args(&s(&[])).is_err());
        assert!(super::parse_lean_args(&s(&["--bogus", "Foo.lean"])).is_err());
        assert!(super::parse_lean_args(&s(&["A.lean", "B.lean"])).is_err());
    }

    #[test]
    fn supported_toolchain_check() {
        assert!(super::is_supported_toolchain("leanprover/lean4:v4.35.0\n"));
        assert!(super::is_supported_toolchain("leanprover/lean4:4.35.0"));
        assert!(super::is_supported_toolchain("v4.35.0"));
        assert!(super::is_supported_toolchain("leap"));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.14.0"));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.34.0"));
        assert!(!super::is_supported_toolchain("leanprover/lean4:v4.35.0-rc1"));
        assert!(!super::is_supported_toolchain(""));
    }

    #[test]
    fn leap_exe_path_stays_under_leap_dir() {
        let ws = std::path::Path::new("/work/hello");
        let state = ws.join(".lake/leap");
        assert_eq!(
            super::leap_exe_path(ws, &state, std::path::Path::new(".lake/build/bin/hello"), "Main"),
            state.join("bin/hello")
        );
        assert_eq!(
            super::leap_exe_path(ws, &state, std::path::Path::new("/work/hello/.lake/build/bin/hello"), "Main"),
            state.join("bin/hello")
        );
        assert_eq!(
            super::leap_exe_path(ws, &state, std::path::Path::new("custom/out/tool"), "Main"),
            state.join("bin/tool")
        );
    }

    #[test]
    fn format_duration_and_resolver_output() {
        assert_eq!(super::format_duration_ms(42), "42ms");
        assert_eq!(super::format_duration_ms(1250), "1.2s");
        assert_eq!(super::format_duration_ms(65_400), "1m5.4s");
        assert_eq!(
            super::format_resolver_output(b"uncaught exception: unknown target `foo`\n"),
            "error: unknown target `foo`\n"
        );
    }
}
