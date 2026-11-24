//! Restart a file build after a module crashes. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::ExitStatus;
use std::time::Duration;

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";
/// The native record of the build that writes OUT: the file in which its runs name the dependencies whose libraries
/// the build compiles at its end (`lean_meta::compile_recorded`). A striped build's stripes share their checkpoint
/// directory's (`checkpoint::Stripe`); a build of one process has its OUT's.
pub(crate) fn native_record(out: &Path) -> PathBuf {
    match super::checkpoint::Stripe::checkpoint_dir() {
        Some(dir) => striped_record(&dir),
        None => out.join(".native-tier"),
    }
}

/// The native record of the striped build whose stripes share the checkpoint directory `checkpoints`.
pub(crate) fn striped_record(checkpoints: &Path) -> PathBuf {
    checkpoints.join(".native-tier")
}
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    Restore,
    StandIn,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
struct Position {
    module: String,
    phase: Phase,
}

#[derive(Serialize, Deserialize)]
pub(super) enum Cause {
    Panic(String),
    Signal(i32),
    Timeout,
    OutOfMemory,
}

impl Cause {
    pub fn stage(&self) -> &'static str {
        match self { Self::Panic(_) => "panic", Self::Signal(_) => "crash", Self::Timeout => "timeout", Self::OutOfMemory => "oom" }
    }

    pub fn reason(&self) -> String {
        match self {
            Self::Panic(message) => message.clone(),
            Self::Signal(sig) => format!("build worker terminated by {}", ExitStatus::from_raw(*sig)),
            Self::OutOfMemory => "build worker ran out of memory".into(),
            Self::Timeout => format!("module exceeded {} CPU seconds", MODULE_CPU_LIMIT.as_secs()),
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    pub build: Option<Cause>,
    pub restore: Option<Cause>,
    pub stand_in: Option<Cause>,
}

fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    let out = Path::new(args.get(5).expect("build PROJECT EXPORT META PARSE KERNEL OUT [MODULE…]"));
    fs::create_dir_all(out).expect("create OUT");
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    // The build's runs record the dependencies to compile; their libraries compile once all runs are done.
    let lanes = lanes::count(args);
    let (code, record) = if lanes > 1 {
        lanes::run(args, out, lanes)
    } else {
        let record = native_record(out);
        remove_if_present(&record).expect("discard an earlier native record");
        (supervise_worker(args, out), record)
    };
    let units = crate::elab::lean_meta::compile_recorded(&record);
    remove_if_present(&record).expect("remove the native record");
    trace_libraries(out, &units);
    code
}

/// Build in a worker process the supervisor restarts after a crash.
fn supervise_worker(args: &[String], out: &Path) -> i32 {
    let work = out.join(format!(".recovery-{}", std::process::id()));
    fs::create_dir(&work).expect("create build recovery directory");
    let work = WorkDir(work.canonicalize().expect("build recovery directory"));
    run(args, out, &work.0).unwrap_or_else(|err| {
        eprintln!("build recovery: {err}");
        1
    })
}

/// Add to OUT's `trace.jsonl` the dependencies' libraries compiled at the build's end (`units`: their modules and
/// instructions), each a unit after all of the build's.
fn trace_libraries(out: &Path, units: &[(String, u64)]) {
    if units.is_empty() { return; }
    let path = out.join("trace.jsonl");
    let text = fs::read_to_string(&path).expect("trace.jsonl");
    let all: Vec<serde_json::Value> = text.lines().filter_map(|l| {
        let unit: serde_json::Value = serde_json::from_str(l).expect("trace unit");
        (unit["stage"] != "restore" && unit.get("perCore").is_none()).then(|| unit["unit"].clone())
    }).collect();
    let mut add = format!("{}\n", serde_json::json!({"unit": "build", "module": null, "stage": "end", "instructions": 0, "after": all, "resource": null}));
    for (module, instructions) in units {
        add += &format!("{}\n", serde_json::json!({"unit": format!("{module}/library"), "module": null, "stage": "native", "instructions": instructions, "after": ["build"], "resource": null}));
    }
    let mut f = fs::OpenOptions::new().append(true).open(&path).expect("trace.jsonl");
    std::io::Write::write_all(&mut f, add.as_bytes()).expect("write trace.jsonl");
}

struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        if let Err(err) = fs::remove_dir_all(&self.0) {
            eprintln!("remove build recovery directory {}: {err}", self.0.display());
        }
    }
}

/// The CPU time the worker may spend between two module boundaries (entering or leaving a module's build, restore or
/// stand-in), over its whole process tree: its threads and the kernel process it owns. About twice the heaviest module
/// of the dependency lane (Mathlib's `Tactic.Inclusion.Extension.Interval`, 3 T instructions). Waiting for another
/// lane's checkpoint takes no CPU time; a worker that computes without reaching a boundary is stopped wherever it is.
const MODULE_CPU_LIMIT: Duration = Duration::from_secs(1800);

/// Wait for the worker; whether it was stopped for exceeding [`MODULE_CPU_LIMIT`].
fn wait_for_worker(worker: &mut Command, active: &Path) -> std::io::Result<(ExitStatus, bool)> {
    let mut child = worker.spawn()?;
    let mut previous = None;
    let mut since = tree_cpu(child.id());
    loop {
        if let Some(status) = child.try_wait()? { return Ok((status, false)); }
        let position = fs::read(active).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
        let cpu = tree_cpu(child.id());
        if position != previous || cpu < since {
            // A process of the tree that exits takes its time out of the sum.
            previous = position;
            since = cpu;
        } else if cpu - since >= MODULE_CPU_LIMIT {
            child.kill()?;
            return Ok((child.wait()?, true));
        }
        std::thread::sleep(Duration::from_secs(1));
    }
}

/// The CPU time (user and system) of process `pid` and its descendants.
fn tree_cpu(pid: u32) -> Duration {
    let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) } as u64;
    let mut total = 0u64;
    let mut todo = vec![pid];
    while let Some(p) = todo.pop() {
        // `utime` and `stime`: fields 14 and 15 of `stat`, the 12th and 13th after the parenthesized command name.
        if let Some(stat) = fs::read_to_string(format!("/proc/{p}/stat")).ok()
            && let Some((_, rest)) = stat.rsplit_once(')')
        {
            let fields: Vec<&str> = rest.split_whitespace().collect();
            total += fields.get(11).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0)
                + fields.get(12).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0);
        }
        for task in fs::read_dir(format!("/proc/{p}/task")).into_iter().flatten().flatten() {
            if let Ok(children) = fs::read_to_string(task.path().join("children")) {
                todo.extend(children.split_whitespace().filter_map(|c| c.parse::<u32>().ok()));
            }
        }
    }
    Duration::from_millis(total * 1000 / ticks)
}

fn oom_kills() -> Option<u64> {
    fs::read_to_string("/proc/vmstat").ok()?.lines()
        .find_map(|line| line.strip_prefix("oom_kill ")?.parse().ok())
}

fn run(args: &[String], out: &Path, work: &Path) -> std::io::Result<i32> {
    let mut failures = Failures::new();
    let active_file = work.join("active.json");
    let panic_file = work.join("panic.txt");
    let mut worker = Command::new(std::env::current_exe()?);
    worker.arg("build-worker").args(args).env(RECOVERY, work);
    let parent = std::process::id() as libc::pid_t;
    // The worker owns a live kernel process, so it must stop when its supervisor dies.
    unsafe { worker.pre_exec(move || {
        if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
            return Err(std::io::Error::last_os_error());
        }
        if libc::getppid() != parent { libc::_exit(1); }
        Ok(())
    }); }
    let striped = std::env::var_os("LEAP_BUILD_STRIPE").is_some();
    loop {
        remove_if_present(&active_file)?;
        remove_if_present(&panic_file)?;
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let oom_before = if striped { oom_kills() } else { None };
        let (result, timed_out) = wait_for_worker(&mut worker, &active_file)?;
        let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
        // The runtime's diagnostic SIGSEGV handler exits with 128 + SIGSEGV.
        // A cancellation or an external kill still terminates the entire build.
        let cause = if timed_out { Cause::Timeout } else { match (result.signal(), result.code()) {
            (Some(libc::SIGKILL), _) if oom_before.zip(oom_kills()).is_some_and(|(a, b)| b > a) => Cause::OutOfMemory,
            (Some(libc::SIGABRT), _) | (None, Some(101)) if panic_file.exists() => Cause::Panic(fs::read_to_string(&panic_file)?),
            (Some(sig @ (libc::SIGSEGV | libc::SIGBUS | libc::SIGABRT | libc::SIGFPE | libc::SIGILL)), _) => Cause::Signal(sig),
            (None, Some(n)) if n == 128 + libc::SIGSEGV => Cause::Signal(libc::SIGSEGV),
            _ => {
                if !result.success() { eprintln!("file build worker terminated: {result}"); }
                return Ok(code);
            }
        }};
        let bytes = match fs::read(&active_file) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                if timed_out {
                    eprintln!("file build worker exceeded {} CPU seconds outside a module", MODULE_CPU_LIMIT.as_secs());
                } else {
                    eprintln!("file build worker crashed outside an active module: {}", cause.reason());
                }
                return Ok(code);
            }
            Err(err) => return Err(err),
        };
        let Position { module, phase } = serde_json::from_slice(&bytes)?;
        let failure = failures.entry(module.clone()).or_default();
        let (slot, stage) = match phase {
            Phase::Build => (&mut failure.build, "build"),
            Phase::Restore => (&mut failure.restore, "checkpoint restore"),
            Phase::StandIn => (&mut failure.stand_in, "stand-in"),
        };
        if slot.is_some() {
            eprintln!("module {module}: repeated fault during {stage}: {}", cause.reason());
            return Ok(code);
        }
        eprintln!("module {module}: {} during {stage}, replaying file build: {}", cause.stage(), cause.reason());
        *slot = Some(cause);
        remove_outputs(out, &module)?;
    }
}

pub(super) fn remove_outputs(out: &Path, module: &str) -> std::io::Result<()> {
    for suffix in ["bin", "jsonl", "diff.json"] {
        remove_if_present(&out.join(format!("{module}.{suffix}")))?;
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Recovery {
    dir: Option<PathBuf>,
    failures: Failures,
}

impl Recovery {
    pub fn start() -> Self {
        let Some(dir) = std::env::var_os(RECOVERY).map(PathBuf::from) else { return Self::default() };
        let failures = serde_json::from_slice(&fs::read(dir.join("skips.json")).expect("read build recovery plan"))
            .expect("parse build recovery plan");
        let panic_file = dir.join("panic.txt");
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let _ = fs::write(&panic_file, info.to_string());
            report(info);
        }));
        Self { dir: Some(dir), failures }
    }

    pub fn failure(&self, module: &str) -> Option<&Failure> {
        self.failures.get(module)
    }

    pub fn replaying(&self) -> bool { !self.failures.is_empty() }

    pub fn enter(&self, module: &str, phase: Phase) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("panic.txt")).expect("clear previous panic");
            let tmp = dir.join("next.json");
            fs::write(&tmp, serde_json::to_vec(&Position { module: module.into(), phase }).unwrap()).expect("record build position");
            fs::rename(tmp, dir.join("active.json")).expect("publish build position");
        }
    }

    pub fn leave(&self) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("active.json")).expect("clear build position");
        }
    }
}

/// A build split over lanes: each a supervisor of its own, building the modules it claims and restoring the others
/// from the lanes' shared checkpoints (`checkpoint::Lane`). OUT gets the modules' outputs and their status rows in
/// build order.
mod lanes {
    use std::{fs, path::Path, process::Command};

    const MAX_LANES: usize = 8;
    /// The memory a lane needs: the largest of the three projects' full builds at 8 lanes, CompStark's, takes 21.3 GiB
    /// of the machine's memory at its peak, 2.7 GiB a lane.
    const LANE_MEMORY: u64 = 2765 << 20;

    /// How many lanes build: `LEAP_BUILD_LANES` when set, otherwise as many as the cores, the available memory and the
    /// modules to build allow, up to [`MAX_LANES`].
    pub(super) fn count(args: &[String]) -> usize {
        if let Ok(lanes) = std::env::var("LEAP_BUILD_LANES") {
            return lanes.parse().expect("LEAP_BUILD_LANES: a number of lanes");
        }
        let layout = super::super::layout::Layout::new(Path::new(&args[1]), Path::new(&args[0]));
        let modules = layout.closure(&super::super::targets(&args[6..]).only).into_iter().filter(|&taken| taken).count();
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemAvailable") * 1024;
        MAX_LANES.min(cores).min((available / LANE_MEMORY) as usize).min(modules).max(1)
    }

    /// Returns the build's exit code and its native record, in the lanes' checkpoint directory.
    pub(super) fn run(args: &[String], out: &Path, lanes: usize) -> (i32, std::path::PathBuf) {
        let memory = super::super::memory::Tracker::start(out, false);
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        let checkpoints = root.join("checkpoints");
        fs::create_dir_all(&checkpoints).expect("create lane checkpoints");
        fs::create_dir_all(out.join("artifacts")).expect("create the build's artifact store");
        std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).expect("link the lanes' artifact store");
        let exe = std::env::current_exe().expect("this executable");
        let mut children = Vec::new();
        for i in 0..lanes {
            let mut lane_args = args.to_vec();
            lane_args[5] = root.join(i.to_string()).to_string_lossy().into_owned();
            let child = Command::new(&exe).arg("build").args(&lane_args)
                .env("LEAP_BUILD_STRIPE", format!("{i}/{lanes}")).env("LEAP_BUILD_CHECKPOINTS", &checkpoints)
                .spawn().expect("start a build lane");
            children.push(child);
        }
        let mut code = 0;
        for mut c in children {
            let status = c.wait().expect("wait for a build lane");
            if !status.success() { code = status.code().unwrap_or(1); }
        }
        // Status rows in build order, from the checkpoints every lane published.
        let mut rows: Vec<(usize, String)> = fs::read_dir(&checkpoints).expect("lane checkpoints").filter_map(|e| {
            let e = e.ok()?;
            let k: usize = e.file_name().to_str()?.parse().ok()?;
            Some((k, fs::read_to_string(e.path().join("status.json")).ok()?))
        }).collect();
        rows.sort_by_key(|r| r.0);
        fs::write(out.join("status.jsonl"), rows.into_iter().map(|r| r.1).collect::<String>()).expect("write status.jsonl");
        // Each module's outputs, from the lane that built it.
        for i in 0..lanes {
            let Ok(dir) = fs::read_dir(root.join(i.to_string())) else { continue };
            for e in dir.flatten() {
                let name = e.file_name();
                if !e.path().is_file() || !name.to_string_lossy().contains('.') || name == "status.jsonl" || name == "trace.jsonl" { continue; }
                let target = out.join(&name);
                if !target.exists() { let _ = fs::hard_link(e.path(), &target); }
            }
        }
        merge_traces(&root, out, lanes);
        drop(memory);
        (code, super::striped_record(&checkpoints))
    }

    /// The lanes' `trace.jsonl` as one: the largest lane startup, charged per core; each module's units from the lane
    /// that built it; and each restored module's cost, the median over the lanes that restored it.
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startup: Option<Value> = None;
        let mut units = Vec::new();
        let mut restores: std::collections::BTreeMap<String, Vec<u64>> = Default::default();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => if startup.as_ref().is_none_or(|s| s["instructions"].as_u64() < unit["instructions"].as_u64()) { startup = Some(unit) },
                    Some("restore") => restores.entry(unit["module"].as_str().expect("restored module").to_owned()).or_default()
                        .push(unit["instructions"].as_u64().expect("restore instructions")),
                    _ => units.push(unit),
                }
            }
        }
        let mut text = String::new();
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        for (module, mut costs) in restores {
            costs.sort_unstable();
            let unit = serde_json::json!({"unit": format!("{module}/restore"), "module": module, "stage": "restore", "instructions": costs[costs.len() / 2]});
            text += &format!("{unit}\n");
        }
        fs::write(out.join("trace.jsonl"), text).expect("write trace.jsonl");
    }
}
