//! Restart a file build after a module crashes. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::ExitStatus;
use std::time::{Duration, Instant};

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";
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
            Self::Timeout => format!("module exceeded {} seconds", MODULE_TIMEOUT.as_secs()),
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
    let out = Path::new(args.get(4).expect("build PROJECT EXPORT META PARSE OUT [MODULE…]"));
    fs::create_dir_all(out).expect("create OUT");
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    let lanes = lanes::count(args);
    if lanes > 1 { lanes::run(args, out, lanes) } else { supervise_worker(args, out) }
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

struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        if let Err(err) = fs::remove_dir_all(&self.0) {
            eprintln!("remove build recovery directory {}: {err}", self.0.display());
        }
    }
}

const MODULE_TIMEOUT: Duration = Duration::from_secs(600);

fn wait_for_worker(worker: &mut Command, active: &Path) -> std::io::Result<(ExitStatus, bool)> {
    if std::env::var_os("LEAP_BUILD_STRIPE").is_none() {
        return Ok((worker.status()?, false));
    }
    let mut child = worker.spawn()?;
    let mut previous = None;
    let mut start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? { return Ok((status, false)); }
        let position = fs::read(active).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
        if position != previous {
            previous = position;
            start = Instant::now();
        } else if previous.is_some() && start.elapsed() >= MODULE_TIMEOUT {
            child.kill()?;
            return Ok((child.wait()?, true));
        }
        std::thread::sleep(Duration::from_secs(1));
    }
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
        if let Some(code) = replay_after(result, timed_out, oom_before, &panic_file, &active_file, &mut failures, out)? {
            return Ok(code);
        }
    }
}

/// After a build process ended: its exit code when the build ends with it, or none when the module it faulted in is
/// recorded and the build replays without it.
fn replay_after(result: ExitStatus, timed_out: bool, oom_before: Option<u64>, panic_file: &Path, active_file: &Path,
    failures: &mut Failures, out: &Path) -> std::io::Result<Option<i32>> {
    let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
    // The runtime's diagnostic SIGSEGV handler exits with 128 + SIGSEGV.
    // A cancellation or an external kill still terminates the entire build.
    let cause = if timed_out { Cause::Timeout } else { match (result.signal(), result.code()) {
        (Some(libc::SIGKILL), _) if oom_before.zip(oom_kills()).is_some_and(|(a, b)| b > a) => Cause::OutOfMemory,
        (Some(libc::SIGABRT), _) | (None, Some(101)) if panic_file.exists() => Cause::Panic(fs::read_to_string(panic_file)?),
        (Some(sig @ (libc::SIGSEGV | libc::SIGBUS | libc::SIGABRT | libc::SIGFPE | libc::SIGILL)), _) => Cause::Signal(sig),
        (None, Some(n)) if n == 128 + libc::SIGSEGV => Cause::Signal(libc::SIGSEGV),
        _ => {
            if !result.success() { eprintln!("file build worker terminated: {result}"); }
            return Ok(Some(code));
        }
    }};
    let bytes = match fs::read(active_file) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("file build worker crashed outside an active module: {}", cause.reason());
            return Ok(Some(code));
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
        return Ok(Some(code));
    }
    eprintln!("module {module}: {} during {stage}, replaying file build: {}", cause.stage(), cause.reason());
    *slot = Some(cause);
    remove_outputs(out, &module)?;
    Ok(None)
}

/// A build's lanes: their number, the directory of their outputs, and the checkpoints they share.
pub(super) struct Lanes {
    pub count: usize,
    pub root: PathBuf,
    pub checkpoints: PathBuf,
}

pub(super) enum Fork {
    /// The lanes' parent, once every lane ended: the build's exit code.
    Parent(i32),
    /// A lane process, with its index.
    Lane(usize),
}

static IN_LANE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether this process is a lane forked by [`fork_lanes`].
pub(super) fn in_lane() -> bool { IN_LANE.load(std::sync::atomic::Ordering::Relaxed) }

/// Fork the lanes from this process, which holds the loaded dependencies they share, and supervise them: a lane that
/// faults in a module is forked afresh to replay without it. The parent stays single-threaded and samples the memory
/// of the whole build into OUT. `startup` is the shared load's instructions and cycles, the build's first unit.
pub(super) fn fork_lanes(lanes: &Lanes, out: &Path, startup: (u64, u64)) -> Fork {
    // fork() copies only the calling thread, so no other may run: the process's main thread waits for this one (the
    // stack thread, `crate::stack::run`) to end and holds no lock meanwhile, and the event loop of Lean's tasks,
    // whose file descriptors the lanes would share, does not exist yet.
    let me = unsafe { libc::gettid() };
    let main = std::process::id() as libc::pid_t;
    let threads: Vec<libc::pid_t> = fs::read_dir("/proc/self/task").expect("this process's threads").flatten()
        .filter_map(|t| t.file_name().to_str()?.parse().ok()).collect();
    assert!(threads.iter().all(|&t| t == me || t == main), "threads besides the main one before forking lanes: {threads:?}");
    assert!(!lean_rt::prims::uv::used(), "the event loop exists before forking lanes");
    let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup.0,
        "cycles": startup.1, "after": [], "resource": null});
    fs::write(lanes.root.join("startup.jsonl"), format!("{unit}\n")).expect("write the lanes' startup unit");
    let mut recorder = super::memory::Recorder::new(out, false);
    let works: Vec<PathBuf> = (0..lanes.count).map(|i| {
        let work = lanes.root.join(format!(".recovery-{i}"));
        fs::create_dir_all(&work).expect("create a lane's recovery directory");
        work
    }).collect();
    let mut failures: Vec<Failures> = (0..lanes.count).map(|_| Failures::new()).collect();
    let mut running: rustc_hash::FxHashMap<libc::pid_t, usize> = Default::default();
    // Each lane's module in progress, since when, and the kernel's OOM kills when it was forked.
    let mut watch: Vec<(Option<Position>, Instant, Option<u64>)> = (0..lanes.count).map(|_| (None, Instant::now(), None)).collect();
    let mut codes = vec![None; lanes.count];
    // In the lane: its index; in the parent: none, with the lane running.
    let fork = |i: usize, failures: &Failures, running: &mut rustc_hash::FxHashMap<libc::pid_t, usize>,
                watch: &mut (Option<Position>, Instant, Option<u64>)| -> Option<usize> {
        let work = &works[i];
        for f in ["active.json", "panic.txt"] { remove_if_present(&work.join(f)).expect("clear a lane's position"); }
        fs::write(work.join("skips.json"), serde_json::to_vec(failures).expect("serialize skips")).expect("write a lane's skips");
        *watch = (None, Instant::now(), oom_kills());
        match unsafe { libc::fork() } {
            -1 => panic!("fork a lane: {}", std::io::Error::last_os_error()),
            0 => {
                // A lane must not outlive the build.
                if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } != 0 || unsafe { libc::getppid() } != main {
                    unsafe { libc::_exit(1) };
                }
                IN_LANE.store(true, std::sync::atomic::Ordering::Relaxed);
                // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to
                // one log interleave within lines.
                let log = fs::File::options().create(true).append(true).open(lanes.root.join(format!("{i}.log"))).expect("open a lane's log");
                if unsafe { libc::dup2(std::os::fd::AsRawFd::as_raw_fd(&log), libc::STDERR_FILENO) } < 0 {
                    panic!("redirect a lane's log: {}", std::io::Error::last_os_error());
                }
                // SAFETY: the lane is single-threaded.
                unsafe {
                    std::env::set_var("LEAP_BUILD_STRIPE", format!("{i}/{}", lanes.count));
                    std::env::set_var("LEAP_BUILD_CHECKPOINTS", &lanes.checkpoints);
                    std::env::set_var(RECOVERY, work);
                }
                Some(i)
            }
            pid => { running.insert(pid, i); None }
        }
    };
    for i in 0..lanes.count {
        if let Some(i) = fork(i, &failures[i], &mut running, &mut watch[i]) { return Fork::Lane(i); }
    }
    loop {
        recorder.sample(main as u32);
        let mut status = 0;
        let pid = unsafe { libc::waitpid(-1, &mut status, libc::WNOHANG) };
        if pid < 0 { panic!("wait for the lanes: {}", std::io::Error::last_os_error()); }
        if pid == 0 {
            // A lane whose module makes no progress is stopped and replays without it.
            for (&pid, &i) in &running {
                let active = fs::read(works[i].join("active.json")).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
                let (position, since, _) = &mut watch[i];
                if active != *position { *position = active; *since = Instant::now(); }
                else if position.is_some() && since.elapsed() >= MODULE_TIMEOUT { unsafe { libc::kill(pid, libc::SIGKILL) }; }
            }
            std::thread::sleep(super::memory::SAMPLE_INTERVAL);
            continue;
        }
        let i = running.remove(&pid).expect("a lane process");
        let (position, since, oom_before) = &watch[i];
        let timed_out = position.is_some() && since.elapsed() >= MODULE_TIMEOUT;
        let result = <ExitStatus as ExitStatusExt>::from_raw(status);
        let replay = replay_after(result, timed_out, *oom_before, &works[i].join("panic.txt"), &works[i].join("active.json"),
            &mut failures[i], &lanes.root.join(i.to_string())).expect("supervise a lane");
        match replay {
            Some(code) => codes[i] = Some(code),
            None => if let Some(i) = fork(i, &failures[i], &mut running, &mut watch[i]) { return Fork::Lane(i); },
        }
        if codes.iter().all(Option::is_some) {
            recorder.save(None);
            return Fork::Parent(codes.into_iter().flatten().find(|&c| c != 0).unwrap_or(0));
        }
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
        let modules = layout.closure(&super::super::targets(&args[5..]).only).into_iter().filter(|&taken| taken).count();
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemAvailable") * 1024;
        MAX_LANES.min(cores).min((available / LANE_MEMORY) as usize).min(modules).max(1)
    }

    /// Returns the build's exit code.
    pub(super) fn run(args: &[String], out: &Path, lanes: usize) -> i32 {
        let memory = super::super::memory::Tracker::start(out, false);
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        let checkpoints = root.join("checkpoints");
        fs::create_dir_all(&checkpoints).expect("create lane checkpoints");
        fs::create_dir_all(out.join("artifacts")).expect("create the build's artifact store");
        std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).expect("link the lanes' artifact store");
        let exe = std::env::current_exe().expect("this executable");
        // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to one log
        // interleave within lines.
        let logs: Vec<std::path::PathBuf> = (0..lanes).map(|i| root.join(format!("{i}.log"))).collect();
        let mut children = Vec::new();
        for (i, log) in logs.iter().enumerate() {
            let mut lane_args = args.to_vec();
            lane_args[4] = root.join(i.to_string()).to_string_lossy().into_owned();
            let child = Command::new(&exe).arg("build").args(&lane_args)
                .env("LEAP_BUILD_STRIPE", format!("{i}/{lanes}")).env("LEAP_BUILD_CHECKPOINTS", &checkpoints)
                .stderr(fs::File::create(log).expect("create a lane's log"))
                .spawn().expect("start a build lane");
            children.push(child);
        }
        let mut code = 0;
        for mut c in children {
            let status = c.wait().expect("wait for a build lane");
            if !status.success() { code = status.code().unwrap_or(1); }
        }
        let mut stderr = std::io::stderr().lock();
        for log in &logs {
            std::io::copy(&mut fs::File::open(log).expect("a lane's log"), &mut stderr).expect("copy a lane's log");
        }
        drop(stderr);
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
        code
    }

    /// The lanes' `trace.jsonl` as one: the largest lane startup, charged per core; each module's units from the lane
    /// that built it; and each restored module's cost, the lane restore of median instructions, with its cycles.
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startup: Option<Value> = None;
        let mut units = Vec::new();
        let mut restores: std::collections::BTreeMap<String, Vec<(u64, u64)>> = Default::default();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => if startup.as_ref().is_none_or(|s| s["instructions"].as_u64() < unit["instructions"].as_u64()) { startup = Some(unit) },
                    Some("restore") => restores.entry(unit["module"].as_str().expect("restored module").to_owned()).or_default()
                        .push((unit["instructions"].as_u64().expect("restore instructions"), unit["cycles"].as_u64().expect("restore cycles"))),
                    _ => units.push(unit),
                }
            }
        }
        let mut text = String::new();
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        for (module, mut costs) in restores {
            costs.sort_unstable();
            let (instructions, cycles) = costs[costs.len() / 2];
            let unit = serde_json::json!({"unit": format!("{module}/restore"), "module": module, "stage": "restore", "instructions": instructions, "cycles": cycles});
            text += &format!("{unit}\n");
        }
        fs::write(out.join("trace.jsonl"), text).expect("write trace.jsonl");
    }
}
