//! Restart a file build after a module crashes. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::ExitStatus;
use std::time::Duration;
use crate::kernel::worker::{LOST_IDLE, LOST_IN_REQUEST};

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";

/// The environment variables that make a build process a lane of another build (its stripe, the shared checkpoint
/// store, its recovery directory and its kernel worker), which a lane sets for itself and its Lean code reads, and a
/// dependency run sets for its build (the checkpoint store).
pub(crate) const LANE_VARIABLES: [&str; 5] = ["LEAP_BUILD_STRIPE", "LEAP_BUILD_CHECKPOINTS", RECOVERY, "LEAP_BUILD_KERNEL", "LEAP_BUILD_MODULE"];
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    Restore,
    StandIn,
    /// Converting stock's `.olean` of the module (`driver::from_olean`): a fault there builds the module from source.
    Olean,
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
            Self::Signal(sig) => format!("build worker terminated by {}", leap_sys::process::wait_status(*sig)),
            Self::OutOfMemory => "build worker ran out of memory".into(),
            Self::Timeout => format!("module exceeded {} CPU seconds", MODULE_CPU_LIMIT.as_secs()),
        }
    }
}

/// A module whose build lost its kernel process this often fails: its own Lean code ends that process.
const KERNEL_LOSSES: u32 = 3;

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    /// Whether the kernel process ended while a request of the module's build ran ([`LOST_IN_REQUEST`]): it builds
    /// again with a kernel process of its own.
    pub kernel_lost: bool,
    /// How often its build lost its kernel process ([`KERNEL_LOSSES`]).
    pub kernel_losses: u32,
    pub build: Option<Cause>,
    pub restore: Option<Cause>,
    pub stand_in: Option<Cause>,
    pub olean: Option<Cause>,
}

fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    let out = Path::new(&super::Inputs::parse(args).1[0]);
    fs::create_dir_all(out).expect("create OUT");
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    // A build of more than one module runs in lanes, however many there are, so that each module's process starts from
    // the dependencies alone, as a `lean` process does: no module sees another's initializers or global state. A
    // dependency run's checkpoint store (`LEAP_BUILD_CHECKPOINTS`) is the lanes' too.
    let (inputs, rest) = super::Inputs::parse(args);
    let targets = super::targets(&rest[1..]);
    let (set, layout) = inputs.layout();
    let (lanes, modules) = lanes::plan(&layout, &targets);
    if modules > 1 || std::env::var_os("LEAP_BUILD_CHECKPOINTS").is_some() {
        lanes::run(inputs, targets, set, layout, out, lanes)
    } else {
        drop((set, layout));
        supervise_worker(args, out)
    }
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
    let mut last_check = std::time::Instant::now();
    loop {
        if let Some(status) = child.try_wait()? { return Ok((status, false)); }
        if last_check.elapsed() >= Duration::from_secs(1) {
            last_check = std::time::Instant::now();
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
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// The CPU time (user and system) of process `pid` and its descendants.
fn tree_cpu(pid: u32) -> Duration {
    let ticks = leap_sys::process::clock_ticks_per_sec();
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

fn run_worker_loop(worker: &mut Command, out: &Path, work: &Path, striped: bool) -> std::io::Result<i32> {
    let mut failures = Failures::new();
    let mut outside_kernel_losses = 0u32;
    let active_file = work.join("active.json");
    let panic_file = work.join("panic.txt");
    loop {
        remove_if_present(&active_file)?;
        remove_if_present(&panic_file)?;
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let oom_before = if striped { oom_kills() } else { None };
        let (result, timed_out) = wait_for_worker(worker, &active_file)?;
        if let Some(code) = replay_after(
            result, timed_out, oom_before, &panic_file, &active_file, &mut failures, &mut outside_kernel_losses, out,
        )? {
            return Ok(code);
        }
    }
}

fn run(args: &[String], out: &Path, work: &Path) -> std::io::Result<i32> {
    let active_file = work.join("active.json");
    let mut worker = Command::new(std::env::current_exe()?);
    worker.arg("build-worker").args(args).env(RECOVERY, work);
    // The worker owns a live kernel process, so it must stop when its supervisor dies.
    leap_sys::process::die_with_parent_cmd(&mut worker);
    let striped = std::env::var_os("LEAP_BUILD_STRIPE").is_some();
    let code = run_worker_loop(&mut worker, out, work, striped)?;
    if code != 0 && let Some(stripe) = super::checkpoint::Stripe::from_env() {
        let (_, layout) = super::Inputs::parse(args).0.layout();
        let fallback_module = std::env::var("LEAP_BUILD_MODULE").ok().and_then(|s| s.parse().ok());
        abandon_lane(&stripe, &layout.names, &active_file, fallback_module, code);
    }
    Ok(code)
}

/// The status row of `module`, which no lane built, for `reason`.
fn unbuilt_row(module: &str, reason: String) -> serde_json::Value {
    serde_json::json!({"module": module, "status": "failed", "stage": "lane", "command": null, "line": null, "kind": null,
        "reason": reason, "onStandIns": false})
}

/// A lane's supervisor, once the lane ended for good with `code`: it abandons its work ([`Stripe::abandon`]), the module
/// it was in (`active_file`'s position, or `fallback_module` if `active_file` was absent) failing, so that no lane waits
/// for it.
fn abandon_lane(
    stripe: &super::checkpoint::Stripe,
    names: &[String],
    active_file: &Path,
    fallback_module: Option<usize>,
    code: i32,
) {
    let i = stripe.index();
    let position = fs::read(active_file).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
    let failed = position.and_then(|Position { module, .. }| {
        let k = names.iter().position(|n| *n == module)?;
        Some((k, unbuilt_row(&module, format!("lane {i} ended for good in this module, with exit code {code}"))))
    }).or_else(|| {
        let k = fallback_module?;
        let module = names.get(k)?;
        Some((k, unbuilt_row(module, format!("lane {i} ended for good in this module, with exit code {code}"))))
    });
    eprintln!("lane {i} ended for good with exit code {code}: the other lanes take its modules");
    stripe.abandon(failed);
}

/// After a build process ended: its exit code when the build ends with it, or none when the module it faulted in is
/// recorded and the build replays without it. `outside_kernel_losses` bounds replays when the kernel is lost while
/// `active_file` is absent so persistent startup/reconstruction loss exits finitely instead of looping indefinitely.
fn replay_after(result: ExitStatus, timed_out: bool, oom_before: Option<u64>, panic_file: &Path, active_file: &Path,
    failures: &mut Failures, outside_kernel_losses: &mut u32, out: &Path) -> std::io::Result<Option<i32>> {
    let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
    // A cancellation or an external kill still terminates the entire build.
    let cause = if timed_out { Cause::Timeout } else { match (result.signal(), result.code()) {
        (Some(libc::SIGKILL), _) if oom_before.zip(oom_kills()).is_some_and(|(a, b)| b > a) => Cause::OutOfMemory,
        (Some(libc::SIGABRT), _) | (None, Some(101)) if panic_file.exists() => Cause::Panic(fs::read_to_string(panic_file)?),
        (Some(sig @ (libc::SIGSEGV | libc::SIGBUS | libc::SIGABRT | libc::SIGFPE | libc::SIGILL)), _) => Cause::Signal(sig),
        _ => {
            if !result.success() && code != NEXT_MODULE { eprintln!("file build worker terminated: {result}"); }
            return Ok(Some(code));
        }
    }};
    // The kernel process the lane used ended: the lane runs again, and the module builds again, unless it was the
    // module's request that ended a kernel process of its own.
    let lost = match &cause {
        Cause::Panic(message) if message.contains(LOST_IN_REQUEST) => Some(true),
        Cause::Panic(message) if message.contains(LOST_IDLE) => Some(false),
        _ => None,
    };
    let bytes = match fs::read(active_file) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound && lost.is_some() => {
            if *outside_kernel_losses < KERNEL_LOSSES {
                *outside_kernel_losses += 1;
                eprintln!(
                    "file build worker lost its kernel outside an active module ({}/{KERNEL_LOSSES}), replaying: {}",
                    *outside_kernel_losses,
                    cause.reason(),
                );
                return Ok(None);
            }
            eprintln!(
                "file build worker lost its kernel outside an active module after {KERNEL_LOSSES} retries, stopping: {}",
                cause.reason(),
            );
            return Ok(Some(code));
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            if timed_out {
                eprintln!("file build worker exceeded {} CPU seconds outside a module", MODULE_CPU_LIMIT.as_secs());
            } else {
                eprintln!("file build worker crashed outside an active module: {}", cause.reason());
            }
            return Ok(Some(code));
        }
        Err(err) => return Err(err),
    };
    let Position { module, phase } = serde_json::from_slice(&bytes)?;
    let failure = failures.entry(module.clone()).or_default();
    if let Some(in_request) = lost
        && !(in_request && failure.kernel_lost)
        && failure.kernel_losses < KERNEL_LOSSES
    {
        failure.kernel_losses += 1;
        eprintln!("module {module}: {}, building it again{}", cause.reason(), if in_request { " with a kernel process of its own" } else { "" });
        failure.kernel_lost |= in_request;
        remove_outputs(out, &module)?;
        return Ok(None);
    }
    let (slot, stage) = match phase {
        Phase::Build => (&mut failure.build, "build"),
        Phase::Restore => (&mut failure.restore, "checkpoint restore"),
        Phase::StandIn => (&mut failure.stand_in, "stand-in"),
        Phase::Olean => (&mut failure.olean, "stock .olean conversion"),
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

/// A build's lanes: their number, the directory of their outputs, the checkpoints they share, and the build's module
/// names by build index.
pub(super) struct Lanes {
    pub count: usize,
    pub root: PathBuf,
    pub checkpoints: PathBuf,
    pub names: Vec<String>,
}

/// What the lanes' parent watches of a lane (see [`fork_lanes`]).
#[derive(Default)]
struct Watch {
    /// The lane's module position.
    position: Option<Position>,
    /// Its process tree's CPU time at its last module boundary.
    since: Duration,
    /// Whether it was stopped for exceeding [`MODULE_CPU_LIMIT`].
    stopped: bool,
    /// The kernel's OOM kills when it was forked.
    oom_before: Option<u64>,
    /// The kernel session the zygote's kernel opened for it, whose time counts with the lane's.
    kernel: Option<crate::kernel::worker::EndpointId>,
}

impl Watch {
    /// End the lane's kernel session: its running check is cancelled, and one whose lane ended before connecting to
    /// it would wait for that connection forever and keep its kernel process from retiring.
    fn kill_kernel(&self) {
        if let Some(kernel) = &self.kernel { kernel.cancel(); }
    }

    /// The CPU time of the lane's kernel session.
    fn kernel_cpu(&self) -> Duration {
        self.kernel.map_or(Duration::ZERO, |kernel| Duration::from_nanos(kernel.cpu_times().iter().sum()))
    }
}

/// A lane process's exit status after the module it built: the zygote forks the lane again for its next one.
pub(super) const NEXT_MODULE: i32 = 75;

/// End a lane's process with `code`, its output flushed: without the thread-local destructors and exit handlers that
/// `std::process::exit` runs, which would free the state the process shares with its zygote and so copy its pages.
pub(super) fn end_lane(code: i32) -> ! {
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    // Done with its module: the lanes' parent takes what it learned while this one's memory is unmapped.
    if code == NEXT_MODULE && let Some(mut done) = LANE_DONE.lock().unwrap_or_else(|e| e.into_inner()).take() {
        let _ = done.write_all(b"1");
    }
    leap_sys::process::exit_now(code)
}

pub(super) enum Fork {
    /// The lanes' parent, once every lane ended: the build's exit code.
    Parent(i32),
    /// A lane process, with its index.
    Lane(usize),
}

/// Lower the calling thread's scheduling priority below the zygote's and its kernel zygote's, once forked as a lane or a
/// lane's kernel worker, while single-threaded (the threads it starts inherit it): the zygote installs, releases and
/// forks serially for every lane, and a lane that shares its CPU otherwise holds up every lane waiting to be forked.
pub(crate) fn yield_to_zygote() {
    let err = leap_sys::uv::setpriority(0, 10);
    if err != 0 {
        panic!("lower a lane's priority: {}", std::io::Error::from_raw_os_error(-err));
    }
}

/// A process [`fork_child`] made, as each side sees it.
pub(crate) enum Forked {
    Child,
    /// The child's pid, and a pidfd that turns readable when it exits.
    Parent(libc::pid_t, std::os::fd::OwnedFd),
}

/// Ask Linux to terminate this forked child with `SIGKILL` when `parent` dies, and exit immediately if `parent` already died.
pub(crate) fn die_with_parent(parent: libc::pid_t) {
    if !leap_sys::process::set_pdeathsig_kill(parent) {
        leap_sys::process::exit_now(1);
    }
}

/// Fork this process (`what` names the child in a failure), the child dying with it: fork() copies only the calling
/// thread, so no other may run: the process's main thread waits for this one (the stack thread, `crate::stack::run`)
/// to end and holds no lock meanwhile, and the event loop of Lean's tasks, whose file descriptors the children would
/// share, does not exist.
pub(crate) fn fork_child(what: &str) -> Forked {
    assert!(!lean_rt::prims::uv::used(), "the event loop exists when forking {what}");
    match leap_sys::process::fork_child_pidfd(what) {
        Err(err) => panic!("fork {what}: {err}"),
        Ok(None) => Forked::Child,
        Ok(Some((pid, pidfd))) => Forked::Parent(pid, pidfd),
    }
}

/// Whether the child whose pidfd is `pidfd` ([`fork_child`]) ended, which reaps it.
pub(crate) fn exited(pidfd: &std::os::fd::OwnedFd) -> bool {
    leap_sys::process::pidfd_exited(pidfd)
}

static IN_LANE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// In a lane's process: the write end of the pipe on which it tells its parent it is done ([`end_lane`]).
static LANE_DONE: std::sync::Mutex<Option<std::io::PipeWriter>> = std::sync::Mutex::new(None);

/// A lane's process, as its parent holds it: the lane's index, a pidfd readable once it exits, and the read end of the
/// pipe readable once it is done with its module (a byte) or ends otherwise (none), until read.
struct LaneProcess {
    lane: usize,
    module: usize,
    pidfd: std::os::fd::OwnedFd,
    done: Option<std::io::PipeReader>,
}

/// Whether this process is a lane forked by [`fork_lanes`].
pub(crate) fn in_lane() -> bool { IN_LANE.load(std::sync::atomic::Ordering::Relaxed) }

/// Fork the lanes from this process, which holds the loaded dependencies they share, and supervise them: a lane's process
/// builds one module, which `zygote` claims for it after installing the modules it imports, and ends; the lane is forked
/// again for its next, and afresh to replay without a module it faulted in. The parent stays single-threaded and
/// samples the memory of the whole build into OUT. `startup` is the shared load's instructions and cycles, the build's
/// first unit.
pub(super) fn fork_lanes(lanes: &Lanes, out: &Path, startup: (u64, u64), track_mem: bool, zygote: &mut super::checkpoint::Zygote) -> Fork {
    let main = std::process::id();
    if crate::instr::enabled() {
        let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup.0,
            "cycles": startup.1, "after": [], "resource": null});
        fs::write(lanes.root.join("startup.jsonl"), format!("{unit}\n")).expect("write the lanes' startup unit");
    }
    let mut recorder = track_mem.then(|| super::memory::Recorder::new(out, false));
    let oom_start = oom_kills();
    let works: Vec<PathBuf> = (0..lanes.count).map(|i| {
        let work = lanes.root.join(format!(".recovery-{i}"));
        fs::create_dir_all(&work).expect("create a lane's recovery directory");
        fs::create_dir_all(lanes.root.join(i.to_string())).expect("create a lane's output directory");
        work
    }).collect();
    let mut failures: Vec<Failures> = (0..lanes.count).map(|_| Failures::new()).collect();
    // The lanes' processes, by pid: each lane's index and a pidfd that turns readable when it exits.
    let mut running: rustc_hash::FxHashMap<libc::pid_t, LaneProcess> = Default::default();
    // The lanes' processes that said they are done with their module and are ending, their kernel sessions ended: each
    // lane forks again once its process is reaped.
    let mut leaving: rustc_hash::FxHashMap<libc::pid_t, LaneProcess> = Default::default();
    let mut watch: Vec<Watch> = (0..lanes.count).map(|_| Watch::default()).collect();
    let mut codes = vec![None; lanes.count];
    // The lanes between two processes, lowest index first.
    let mut idle: std::collections::BTreeSet<usize> = (0..lanes.count).collect();
    let mut lane_dirty = vec![true; lanes.count];
    let mut lane_externs_len = vec![usize::MAX; lanes.count];
    let mut outside_kernel_losses = vec![0u32; lanes.count];
    // In the lane: its index; in the parent: none, with the lane running.
    let fork = |i: usize, module: usize, kernel: Option<(String, crate::kernel::worker::EndpointId)>, failures: &Failures,
                dirty: &mut bool, externs_stale: bool, oom_before: Option<u64>,
                running: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, watch: &mut Watch| -> Option<usize> {
        let work = &works[i];
        if *dirty {
            for f in ["active.json", "panic.txt"] { remove_if_present(&work.join(f)).expect("clear a lane's position"); }
            let skips = work.join("skips.json");
            if !failures.is_empty() || !skips.exists() {
                fs::write(&skips, serde_json::to_vec(failures).expect("serialize skips")).expect("write a lane's skips");
            }
            *dirty = false;
        }
        *watch = Watch { oom_before, kernel: kernel.as_ref().map(|k| k.1), ..Watch::default() };
        let (done_read, done_write) = std::io::pipe().expect("a lane's pipe");
        super::memory::collapse_heap();
        match fork_child("a lane") {
            Forked::Child => {
                IN_LANE.store(true, std::sync::atomic::Ordering::Relaxed);
                if externs_stale {
                    crate::elab::lean_meta::mark_externs_stale();
                }
                drop(done_read);
                *LANE_DONE.lock().unwrap_or_else(|e| e.into_inner()) = Some(done_write);
                yield_to_zygote();
                // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to
                // one log interleave within lines.
                let log = fs::File::options().create(true).append(true).open(lanes.root.join(format!("{i}.log"))).expect("open a lane's log");
                if let Err(e) = leap_sys::process::dup2(std::os::fd::AsRawFd::as_raw_fd(&log), libc::STDERR_FILENO) {
                    panic!("redirect a lane's log: {}", std::io::Error::from_raw_os_error(e));
                }
                leap_sys::process::set_env_var("LEAP_BUILD_STRIPE", format!("{i}/{}", lanes.count));
                leap_sys::process::set_env_var("LEAP_BUILD_CHECKPOINTS", &lanes.checkpoints);
                leap_sys::process::set_env_var(RECOVERY, work);
                if let Some((name, _)) = &kernel { leap_sys::process::set_env_var("LEAP_BUILD_KERNEL", name); }
                leap_sys::process::set_env_var("LEAP_BUILD_MODULE", module.to_string());
                Some(i)
            }
            Forked::Parent(pid, pidfd) => {
                drop(done_write);
                running.insert(pid, LaneProcess { lane: i, module, pidfd, done: Some(done_read) });
                None
            }
        }
    };
    let try_wait_pid = |pid: libc::pid_t| -> Option<libc::c_int> {
        leap_sys::process::try_wait(pid)
            .unwrap_or_else(|e| panic!("wait for lane {pid}: {}", std::io::Error::from_raw_os_error(e)))
    };
    let reap_leaving = |leaving: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>,
                        idle: &mut std::collections::BTreeSet<usize>,
                        outside_kernel_losses: &mut [u32]| -> bool {
        if leaving.is_empty() { return false; }
        let done_pids: Vec<(libc::pid_t, libc::c_int)> = leaving.keys().filter_map(|&pid| Some((pid, try_wait_pid(pid)?))).collect();
        let any = !done_pids.is_empty();
        for (pid, status) in done_pids {
            let process = leaving.remove(&pid).expect("a leaving lane process");
            if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == NEXT_MODULE) {
                eprintln!("lane {}'s process ended after its module with status {status:#x}", process.lane);
            }
            outside_kernel_losses[process.lane] = 0;
            idle.insert(process.lane);
        }
        any
    };
    let mut held_back = false;
    const WATCH_INTERVAL: Duration = Duration::from_secs(5);
    let mut next_sample = std::time::Instant::now();
    let mut next_watch = next_sample + WATCH_INTERVAL;
    let (census, mut installs) = (super::census::file(), 0usize);
    loop {
        // Between processes: take what the ended lanes learned, reap any exiting lanes that finished, and fork a lane
        // for each ready module the memory admits whose imports are installed; then install what the lanes published,
        // pausing immediately whenever an exiting lane is reaped or another finishes.
        zygote.drain();
        zygote.poll_restages();
        zygote.emit_progress();
        zygote.absorb();
        reap_leaving(&mut leaving, &mut idle, &mut outside_kernel_losses);
        let mut install_paused = false;
        let mut oom_batch: Option<Option<u64>> = None;
        for round in 0..2 {
            if round == 1 {
                install_paused = zygote.install(&mut || reap_leaving(&mut leaving, &mut idle, &mut outside_kernel_losses));
                if let Some(path) = &census {
                    if installs % 1000 == 0 { zygote.census(path, installs); }
                    installs += 1;
                }
                // The modules the user's cache has, the zygote publishes itself: only the modules to build fork a lane.
                while zygote.publish_cached() {
                    zygote.emit_progress();
                    install_paused |= zygote.install(&mut || reap_leaving(&mut leaving, &mut idle, &mut outside_kernel_losses));
                }
                reap_leaving(&mut leaving, &mut idle, &mut outside_kernel_losses);
            }
            while let Some(&i) = idle.first() {
                if !super::checkpoint::admits_another(running.len()) {
                    if !held_back { eprintln!("the build holds lanes back: memory is short"); }
                    held_back = true;
                    break;
                }
                held_back = false;
                if !zygote.claim(i) { break; }
                idle.remove(&i);
                let oom = *oom_batch.get_or_insert_with(oom_kills);
                let kernel = match zygote.fork_kernel(i) {
                    Ok(kernel) => kernel,
                    Err(why) => {
                        let code = end_without_kernel(&why, oom_start, lanes, &works, &mut running, &mut leaving, &mut watch);
                        if let Some(recorder) = &recorder { recorder.save(None); }
                        return Fork::Parent(code);
                    }
                };
                let cur_len = crate::elab::lean_meta::externs_reached_len();
                let externs_stale = lane_externs_len[i] != cur_len;
                lane_externs_len[i] = cur_len;
                if let Some(i) = fork(i, zygote.module_of(i), kernel, &failures[i], &mut lane_dirty[i], externs_stale, oom, &mut running, &mut watch[i]) { return Fork::Lane(i); }
                zygote.clear_kernel_lane_extra();
            }
        }
        if install_paused && !idle.is_empty() && !held_back {
            continue;
        }
        // Every lane between processes with none ready, or ended for good: what is left unpublished, no lane can build.
        // The processes that said they are done are reaped first.
        if running.is_empty() && leaving.is_empty() {
            zygote.emit_progress();
            assert!(idle.is_empty() || zygote.done(), "no lane running and no module ready while some are unpublished");
            for i in idle { codes[i].get_or_insert(0); }
            zygote.report_restores();
            if let Some(recorder) = &recorder { recorder.save(None); }
            return Fork::Parent(codes.into_iter().flatten().find(|&c| c != 0).unwrap_or(0));
        }
        let now = std::time::Instant::now();
        if let Some(recorder) = &mut recorder && now >= next_sample {
            next_sample = now + super::memory::SAMPLE_INTERVAL;
            recorder.sample(main);
        }
        if now >= next_watch {
            next_watch = now + WATCH_INTERVAL;
            // A lane that computes past the limit between two module boundaries is stopped and replays without the
            // module it was in.
            for (&pid, process) in &running {
                let i = process.lane;
                let active = fs::read(works[i].join("active.json")).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
                let w = &mut watch[i];
                let cpu = tree_cpu(pid as u32) + w.kernel_cpu();
                if active != w.position || cpu < w.since {
                    // A process of the tree or a checking thread of the session that exits takes its time out of the sum.
                    w.position = active;
                    w.since = cpu;
                } else if !w.stopped && cpu - w.since >= MODULE_CPU_LIMIT {
                    let _ = leap_sys::process::kill(pid, false);
                    w.kill_kernel();
                    w.stopped = true;
                }
            }
        }
        // Wait for a lane to publish or end, or for the next sample/watchdog tick, whichever comes first.
        use std::os::fd::AsRawFd;
        let dones: Vec<libc::pid_t> = running.iter().filter(|(_, p)| p.done.is_some()).map(|(&pid, _)| pid).collect();
        let mut fds: Vec<libc::pollfd> = std::iter::once(zygote.watch())
            .chain(dones.iter().map(|pid| running[pid].done.as_ref().expect("a done pipe").as_raw_fd()))
            .chain(running.values().chain(leaving.values()).map(|p| p.pidfd.as_raw_fd()))
            .chain(zygote.restage_pidfds().into_iter().flatten())
            .map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 }).collect();
        let next_wake = match (recorder.is_some(), held_back) {
            (true, _) => next_sample.min(next_watch),
            (false, true) => (now + super::memory::SAMPLE_INTERVAL).min(next_watch),
            (false, false) => next_watch,
        };
        let timeout = next_wake.saturating_duration_since(std::time::Instant::now()).as_millis() as libc::c_int;
        if let Err(err) = leap_sys::process::poll_fds(&mut fds, timeout) {
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "wait for the lanes: {err}");
        }
        // A lane done with its module: the zygote takes what it learned and ends its kernel session now, and the lane
        // forks again once its process is reaped, so that an exiting process's memory never adds to a new one's. A pipe
        // that ends without its byte is a process that ended otherwise, which its exit status tells.
        for (k, &pid) in dones.iter().enumerate() {
            if fds[1 + k].revents == 0 { continue; }
            let mut byte = [0u8];
            let mut process = running.remove(&pid).expect("a lane process");
            let n = std::io::Read::read(&mut process.done.take().expect("a done pipe"), &mut byte).unwrap_or(0);
            if n == 1 {
                let i = process.lane;
                zygote.lane_ended(i);
                zygote.lane_free(i);
                // Its kernel session's memory goes with it, before another process takes the lane.
                std::mem::take(&mut watch[i]).kill_kernel();
                leaving.insert(pid, process);
            } else {
                running.insert(pid, process);
            }
        }
        // Each lane by its pid: the zygote's other children (kernel workers it replaced) are their owner's to reap.
        let ended: Vec<(libc::pid_t, libc::c_int)> = running.keys().chain(leaving.keys())
            .filter_map(|&pid| Some((pid, try_wait_pid(pid)?))).collect();
        for (pid, status) in ended {
            if let Some(process) = leaving.remove(&pid) {
                if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == NEXT_MODULE) {
                    eprintln!("lane {}'s process ended after its module with status {status:#x}", process.lane);
                }
                outside_kernel_losses[process.lane] = 0;
                idle.insert(process.lane);
                continue;
            }
            let process = running.remove(&pid).expect("a lane process");
            let i = process.lane;
            let k = process.module;
            lane_dirty[i] = true;
            zygote.lane_ended(i);
            watch[i].kill_kernel();
            let result = leap_sys::process::wait_status(status);
            let replay = replay_after(
                result,
                watch[i].stopped,
                watch[i].oom_before,
                &works[i].join("panic.txt"),
                &works[i].join("active.json"),
                &mut failures[i],
                &mut outside_kernel_losses[i],
                &lanes.root.join(i.to_string()),
            ).expect("supervise a lane");
            match replay {
                Some(NEXT_MODULE) => { outside_kernel_losses[i] = 0; zygote.lane_free(i); idle.insert(i); }
                Some(code) => {
                    zygote.lane_free(i);
                    if code != 0 {
                        let _ = remove_outputs(&lanes.root.join(i.to_string()), &lanes.names[k]);
                        let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), i, lanes.count);
                        abandon_lane(&stripe, &lanes.names, &works[i].join("active.json"), Some(k), code);
                    }
                    codes[i] = Some(code);
                }
                // The lane replays the module it claimed, without what it faulted in.
                None => {
                    let oom = oom_kills();
                    let cur_len = crate::elab::lean_meta::externs_reached_len();
                    let externs_stale = lane_externs_len[i] != cur_len;
                    lane_externs_len[i] = cur_len;
                    let kernel = match zygote.fork_kernel(i) {
                        Ok(kernel) => kernel,
                        Err(why) => {
                            let code = end_without_kernel(&why, oom_start, lanes, &works, &mut running, &mut leaving, &mut watch);
                            if let Some(recorder) = &recorder { recorder.save(None); }
                            return Fork::Parent(code);
                        }
                    };
                    if let Some(i) = fork(i, zygote.module_of(i), kernel, &failures[i], &mut lane_dirty[i], externs_stale, oom, &mut running, &mut watch[i]) { return Fork::Lane(i); }
                    zygote.clear_kernel_lane_extra();
                }
            }
        }
    }
}

/// The build's exit code when its kernel process could not open a lane's kernel session.
const KERNEL_SESSION_LOST: i32 = 1;

/// End the build when its kernel process could not open a lane's kernel session (`why`): no lane can check a module.
/// Each running lane's process is killed and reaped, its kernel session cancelled and its work abandoned, the module it
/// was in failing; each lane done with its module is reaped. No lane checks or publishes anything after, and the build
/// exits with [`KERNEL_SESSION_LOST`]. `oom_before`: the system's OOM kills when the lanes started, for the report.
fn end_without_kernel(why: &str, oom_before: Option<u64>, lanes: &Lanes, works: &[PathBuf],
    running: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, leaving: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>,
    watch: &mut [Watch]) -> i32 {
    let oom = oom_before.zip(oom_kills()).map(|(a, b)| b.saturating_sub(a)).filter(|&n| n > 0);
    eprintln!("error: the build's kernel process could not open a kernel session ({why}){}: the build stops",
        oom.map_or(String::new(), |n| format!("; the system killed {n} processes for lack of memory since the lanes started")));
    for (pid, process) in running.drain() {
        std::mem::take(&mut watch[process.lane]).kill_kernel();
        leap_sys::process::kill_and_reap(pid);
        let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), process.lane, lanes.count);
        abandon_lane(&stripe, &lanes.names, &works[process.lane].join("active.json"), Some(process.module), KERNEL_SESSION_LOST);
    }
    for (pid, _) in leaving.drain() {
        leap_sys::process::kill_and_reap(pid);
    }
    KERNEL_SESSION_LOST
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

    pub fn active(&self) -> bool { self.dir.is_some() }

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

/// A build split over lanes, processes forked from the one that loaded the dependencies ([`super::fork_lanes`]), each
/// building the modules it claims and restoring the others from the lanes' shared checkpoints (`checkpoint::Lane`).
/// OUT gets the modules' outputs and their status rows in build order.
mod lanes {
    use std::{fs, path::Path};

    const MAX_LANES: usize = 8;
    /// The memory a lane needs: the largest of the three projects' full builds at 8 lanes, CompStark's, peaks at 9.5 GiB
    /// of Pss with a process per module, 1.2 GiB a lane, and its heaviest module's working set is 2.3 GiB more.
    const LANE_MEMORY: u64 = 1536 << 20;

    /// How many lanes build and how many modules: `LEAP_BUILD_LANES` lanes when set, otherwise as many as the cores, the
    /// available memory and the modules to build allow, up to [`MAX_LANES`].
    pub(super) fn plan(layout: &super::super::layout::Layout, targets: &super::super::Targets<'_>) -> (usize, usize) {
        let modules = layout.closure(&targets.only).into_iter().filter(|&taken| taken).count();
        if let Ok(lanes) = std::env::var("LEAP_BUILD_LANES") {
            return (lanes.parse().expect("LEAP_BUILD_LANES: a number of lanes"), modules);
        }
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemAvailable") * 1024;
        (MAX_LANES.min(cores).min((available / LANE_MEMORY) as usize).min(modules).max(1), modules)
    }

    /// Returns the build's exit code.
    pub(super) fn run(
        inputs: super::super::Inputs,
        targets: super::super::Targets<'_>,
        set: super::super::deps::DependencySet,
        layout: super::super::layout::Layout,
        out: &Path,
        lanes: usize,
    ) -> i32 {
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        fs::create_dir_all(&root).expect("create the lanes' directory");
        let checkpoints = match std::env::var_os("LEAP_BUILD_CHECKPOINTS") {
            // A dependency run's store, which it resumes from: its published modules and their artifacts stay, the
            // claims and retirements of the lanes that left it go.
            Some(dir) => {
                let dir = std::path::PathBuf::from(dir);
                fs::create_dir_all(dir.join("artifacts")).expect("create the checkpoints' artifact store");
                for e in fs::read_dir(&dir).expect("the checkpoint store").flatten() {
                    let name = e.file_name();
                    let name = name.to_string_lossy();
                    if name.starts_with("claim-") || name.starts_with("gone-") {
                        fs::remove_file(e.path()).expect("remove an earlier lane's claim");
                    }
                }
                // What an earlier build's lanes learned names objects at addresses of that build's processes: this
                // build's zygote takes only what its own lanes learn.
                match fs::remove_dir_all(dir.join("learned")) {
                    Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("remove an earlier build's learned files: {e}"),
                    _ => {}
                }
                if !out.join("artifacts").exists() {
                    std::os::unix::fs::symlink(dir.join("artifacts"), out.join("artifacts")).expect("link the build's artifact store");
                }
                dir
            }
            None => {
                let checkpoints = root.join("checkpoints");
                fs::create_dir_all(&checkpoints).expect("create lane checkpoints");
                fs::create_dir_all(out.join("artifacts")).expect("create the build's artifact store");
                std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).expect("link the lanes' artifact store");
                checkpoints
            }
        };
        // The lanes elaborate in this process's file-build allocator, set up before any Lean object.
        lean_rt::obj::prepare_file_build_allocator();
        let selected = layout.closure(&targets.only);
        let lane_set = super::Lanes { count: lanes, root: root.clone(), checkpoints, names: layout.names.clone() };
        let code = super::super::driver::build_lanes(&inputs, out, &targets, &lane_set, (set, layout));
        // A startup-only build forks no lane: there are no rows, outputs or traces to collect.
        if targets.startup_only { return code; }
        let super::Lanes { checkpoints, names, .. } = lane_set;
        // Every lane ended: a module none published (every lane that could build it ended for good) still gets its row.
        super::super::checkpoint::publish_unbuilt(&checkpoints, &names, &selected,
            |module| super::unbuilt_row(module, "every lane ended before building it".into()));
        let mut stderr = std::io::stderr().lock();
        for i in 0..lanes {
            let Ok(mut log) = fs::File::open(root.join(format!("{i}.log"))) else { continue };
            std::io::copy(&mut log, &mut stderr).expect("copy a lane's log");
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
        if crate::instr::enabled() { merge_traces(&root, out, lanes); }
        code
    }

    /// The lanes' `trace.jsonl` as one: the shared load the lanes are forked after, first, as `startup`; a lane process's
    /// own setup, the median of theirs, charged to every module as `lane-startup`; each module's units from the lane that
    /// built it, the last it wrote of each (a lane that faulted after writing a module's units writes them again when it
    /// replays), and the zygote's restore of each module it installed (`zygote.jsonl`); and a unit without cost for each
    /// that another waits on and none wrote (a module whose lane ended for good in it).
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startups: Vec<(u64, u64)> = Vec::new();
        let mut units = Vec::new();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => startups.push((unit["instructions"].as_u64().expect("startup instructions"),
                        unit["cycles"].as_u64().expect("startup cycles"))),
                    _ => units.push(unit),
                }
            }
        }
        for line in fs::read_to_string(root.join("zygote.jsonl")).expect("the zygote's trace").lines() {
            units.push(serde_json::from_str(line).expect("zygote trace unit"));
        }
        let mut text = fs::read_to_string(root.join("startup.jsonl")).expect("the lanes' shared startup unit");
        let last: std::collections::HashMap<String, usize> = units.iter().enumerate()
            .map(|(i, u)| (u["unit"].as_str().expect("a unit's name").to_owned(), i)).collect();
        let mut units: Vec<Value> = units.iter().enumerate().filter(|(i, u)| last[u["unit"].as_str().expect("a unit's name")] == *i)
            .map(|(_, u)| u.clone()).collect();
        let mut written: std::collections::HashSet<String> = units.iter().map(|u| u["unit"].as_str().expect("a unit's name").to_owned()).collect();
        written.insert("startup".into());
        let awaited: Vec<String> = units.iter().flat_map(|u| u["after"].as_array().into_iter().flatten())
            .map(|a| a.as_str().expect("a unit's name").to_owned()).collect();
        for name in awaited {
            if !written.insert(name.clone()) { continue; }
            let (module, stage) = name.rsplit_once('/').expect("a unit MODULE/STAGE");
            units.push(serde_json::json!({"unit": name, "module": module, "stage": stage, "instructions": 0, "cycles": 0,
                "after": [], "resource": null}));
        }
        startups.sort_unstable();
        let startup = startups.get(startups.len() / 2).map(|&(instructions, cycles)| serde_json::json!({"unit": "lane-startup",
            "module": null, "stage": "startup", "instructions": instructions, "cycles": cycles, "after": [], "resource": null,
            "perModule": true}));
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        fs::write(out.join("trace.jsonl"), text).expect("write trace.jsonl");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A kernel process that cannot open a lane's session ends the build: every lane's process is killed and reaped, the
    /// module a running lane was in fails and its stripe is abandoned, and the build's code is nonzero.
    #[test]
    fn a_lost_kernel_session_ends_the_build_with_its_lanes() {
        let root = std::env::temp_dir().join(format!("leap-kernel-loss-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let lanes = Lanes { count: 2, root: root.clone(), checkpoints: root.join("checkpoints"), names: vec!["A".into(), "B".into()] };
        fs::create_dir_all(&lanes.checkpoints).unwrap();
        let works: Vec<PathBuf> = (0..2).map(|i| {
            let work = root.join(format!(".recovery-{i}"));
            fs::create_dir_all(&work).unwrap();
            work
        }).collect();
        fs::write(works[0].join("active.json"), serde_json::to_vec(&Position { module: "B".into(), phase: Phase::Build }).unwrap()).unwrap();
        let child = || std::process::Command::new("sleep").arg("600").spawn().unwrap().id() as libc::pid_t;
        let process = |lane| LaneProcess { lane, module: 1, pidfd: fs::File::open("/dev/null").unwrap().into(), done: None };
        let (building, ending) = (child(), child());
        let mut running = rustc_hash::FxHashMap::default();
        running.insert(building, process(0));
        let mut leaving = rustc_hash::FxHashMap::default();
        leaving.insert(ending, process(1));
        let mut watch: Vec<Watch> = (0..2).map(|_| Watch::default()).collect();
        let code = end_without_kernel("open a kernel session for lane 0: kernel fork read: Connection reset by peer", None,
            &lanes, &works, &mut running, &mut leaving, &mut watch);
        assert_ne!(code, 0);
        assert!(running.is_empty() && leaving.is_empty());
        for pid in [building, ending] {
            assert_eq!(leap_sys::process::try_wait(pid), Err(libc::ECHILD), "lane process {pid} reaped");
        }
        let row: serde_json::Value = serde_json::from_slice(&fs::read(lanes.checkpoints.join("1/status.json")).unwrap()).unwrap();
        assert_eq!(row["module"], "B");
        assert_eq!(row["status"], "failed");
        assert!(lanes.checkpoints.join("gone-0").is_file());
        fs::remove_dir_all(&root).unwrap();
    }

    /// Persistent kernel loss (`LOST_IN_REQUEST` or `LOST_IDLE`) with missing `active.json` retries up to
    /// `KERNEL_LOSSES` times and then exits finitely, while active-module reconstruction and second-active losses
    /// stay module-attributed without looping.
    #[test]
    fn replay_after_bounds_missing_active_kernel_loss_and_preserves_active_retry_and_second_failure() {
        let dir = std::env::temp_dir().join(format!("leap-missing-active-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let out = dir.join("out");
        fs::create_dir_all(&out).unwrap();
        let panic_file = dir.join("panic.txt");
        let active_file = dir.join("active.json");
        let abort_status = leap_sys::process::wait_status(libc::SIGABRT);

        // 1. Persistent LOST_IN_REQUEST with missing active.json (reproducing LoadBootstrapImage EOF outside
        //    recovery.enter) retries exactly KERNEL_LOSSES times and then terminates with nonzero exit code.
        let mut failures = Failures::new();
        let mut outside = 0u32;
        fs::write(&panic_file, format!("M: a kernel process of its own: {LOST_IN_REQUEST} (LoadBootstrapImage EOF)")).unwrap();
        for expected in 1..=KERNEL_LOSSES {
            assert_eq!(
                replay_after(abort_status, false, None, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap(),
                None,
            );
            assert_eq!(outside, expected);
            assert!(failures.is_empty());
        }
        assert_eq!(
            replay_after(abort_status, false, None, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap(),
            Some(128 + libc::SIGABRT),
        );
        assert_eq!(outside, KERNEL_LOSSES);

        // 2. Persistent LOST_IDLE with missing active.json is bounded identically.
        let mut outside_idle = 0u32;
        fs::write(&panic_file, format!("worker lost: {LOST_IDLE}")).unwrap();
        for expected in 1..=KERNEL_LOSSES {
            assert_eq!(
                replay_after(abort_status, false, None, &panic_file, &active_file, &mut failures, &mut outside_idle, &out).unwrap(),
                None,
            );
            assert_eq!(outside_idle, expected);
        }
        assert_eq!(
            replay_after(abort_status, false, None, &panic_file, &active_file, &mut failures, &mut outside_idle, &out).unwrap(),
            Some(128 + libc::SIGABRT),
        );

        // 3. Active module: first LOST_IN_REQUEST triggers dedicated-kernel retry; second LOST_IN_REQUEST
        //    (whether during dedicated kernel reconstruction under recovery.enter or during Build) records
        //    a permanent build failure instead of retrying again.
        fs::write(&active_file, serde_json::to_vec(&Position { module: "M".into(), phase: Phase::Build }).unwrap()).unwrap();
        fs::write(&panic_file, format!("M: {LOST_IN_REQUEST}")).unwrap();
        let mut active_failures = Failures::new();
        let mut active_outside = 0u32;
        assert_eq!(
            replay_after(abort_status, false, None, &panic_file, &active_file, &mut active_failures, &mut active_outside, &out).unwrap(),
            None,
        );
        assert_eq!(active_outside, 0);
        assert!(active_failures["M"].kernel_lost);
        assert_eq!(active_failures["M"].kernel_losses, 1);
        assert!(active_failures["M"].build.is_none());

        // Second LOST_IN_REQUEST records permanent build failure (next replay emits Status::Failed).
        fs::write(&panic_file, format!("M: a kernel process of its own: {LOST_IN_REQUEST}")).unwrap();
        assert_eq!(
            replay_after(abort_status, false, None, &panic_file, &active_file, &mut active_failures, &mut active_outside, &out).unwrap(),
            None,
        );
        assert!(active_failures["M"].build.is_some());
        assert_eq!(active_failures["M"].kernel_losses, 1);

        // A third fault in the same phase terminates rather than looping.
        assert_eq!(
            replay_after(abort_status, false, None, &panic_file, &active_file, &mut active_failures, &mut active_outside, &out).unwrap(),
            Some(128 + libc::SIGABRT),
        );

        let _ = fs::remove_dir_all(&dir);
    }

    /// Exercises the `run()` supervisor loop end-to-end: transient missing-`active.json` kernel loss recovers on
    /// retry, while persistent missing-`active.json` kernel loss exits finitely after `KERNEL_LOSSES` retries.
    #[test]
    fn run_worker_loop_bounds_persistent_missing_active_loss_and_preserves_transient_retry() {
        let dir = std::env::temp_dir().join(format!("leap-run-loop-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let out = dir.join("out");
        let work = dir.join("work");
        fs::create_dir_all(&out).unwrap();
        fs::create_dir_all(&work).unwrap();

        // Transient: fails once with LOST_IN_REQUEST and no active.json, succeeds on attempt 2.
        let count_ok = dir.join("count_ok");
        let mut cmd_ok = Command::new("sh");
        cmd_ok
            .arg("-c")
            .arg(format!(
                "n=$(cat '{c}' 2>/dev/null || echo 0); n=$((n+1)); echo $n > '{c}'; \
                 if [ $n -eq 1 ]; then printf '%s' '{msg}' > \"$LEAP_BUILD_RECOVERY/panic.txt\"; exit 101; fi; exit 0",
                c = count_ok.display(),
                msg = LOST_IN_REQUEST,
            ))
            .env(RECOVERY, &work);
        assert_eq!(run_worker_loop(&mut cmd_ok, &out, &work, false).unwrap(), 0);
        assert_eq!(fs::read_to_string(&count_ok).unwrap().trim(), "2");

        // Persistent: always fails with LOST_IN_REQUEST and no active.json -> exits finitely with 101 after
        // KERNEL_LOSSES + 1 total runs, without writing any built artifact or cache entry.
        let count_fail = dir.join("count_fail");
        let mut cmd_fail = Command::new("sh");
        cmd_fail
            .arg("-c")
            .arg(format!(
                "n=$(cat '{c}' 2>/dev/null || echo 0); n=$((n+1)); echo $n > '{c}'; \
                 printf '%s' 'M: a kernel process of its own: {msg}' > \"$LEAP_BUILD_RECOVERY/panic.txt\"; exit 101",
                c = count_fail.display(),
                msg = LOST_IN_REQUEST,
            ))
            .env(RECOVERY, &work);
        assert_eq!(run_worker_loop(&mut cmd_fail, &out, &work, false).unwrap(), 101);
        assert_eq!(fs::read_to_string(&count_fail).unwrap().trim(), (KERNEL_LOSSES + 1).to_string());
        assert!(fs::read_dir(&out).unwrap().next().is_none());

        // Active-module dedicated-kernel reconstruction failure (attempt 1: Build LOST_IN_REQUEST -> attempt 2:
        // dedicated kernel_from_sources under recovery.enter hits LOST_IN_REQUEST -> attempt 3: skips.json has
        // build=Some(...) so driver skips reconstruction and emits failed row without publishing any artifact).
        let count_recon = dir.join("count_recon");
        let work_recon = dir.join("work_recon");
        fs::create_dir_all(&work_recon).unwrap();
        let mut cmd_recon = Command::new("sh");
        cmd_recon
            .arg("-c")
            .arg(format!(
                "n=$(cat '{c}' 2>/dev/null || echo 0); n=$((n+1)); echo $n > '{c}'; \
                 if grep -q '\"build\":{{' \"$LEAP_BUILD_RECOVERY/skips.json\"; then exit 0; fi; \
                 printf '{{\"module\":\"M\",\"phase\":\"Build\"}}' > \"$LEAP_BUILD_RECOVERY/active.json\"; \
                 printf '%s' 'M: a kernel process of its own: {msg}' > \"$LEAP_BUILD_RECOVERY/panic.txt\"; exit 101",
                c = count_recon.display(),
                msg = LOST_IN_REQUEST,
            ))
            .env(RECOVERY, &work_recon);
        assert_eq!(run_worker_loop(&mut cmd_recon, &out, &work_recon, false).unwrap(), 0);
        assert_eq!(fs::read_to_string(&count_recon).unwrap().trim(), "3");
        let skips: Failures = serde_json::from_slice(&fs::read(work_recon.join("skips.json")).unwrap()).unwrap();
        assert!(skips["M"].kernel_lost && skips["M"].build.is_some());

        let _ = fs::remove_dir_all(&dir);
    }

    /// When a lane ends permanently with `active.json` absent (e.g. after bounded missing-`active.json` kernel loss),
    /// `abandon_lane` uses `fallback_module` to publish a failed status row (no artifact), release the module claim,
    /// and retire the lane (`gone-<i>`).
    #[test]
    fn abandon_lane_without_active_uses_fallback_module_and_releases_claim() {
        let dir = std::env::temp_dir().join(format!("leap-abandon-fallback-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let checkpoints = dir.join("checkpoints");
        fs::create_dir_all(&checkpoints).unwrap();
        let stripe = super::super::checkpoint::Stripe::lane(checkpoints.clone(), 0, 2);
        fs::write(checkpoints.join("claim-1"), b"0").unwrap();
        fs::write(checkpoints.join("claim-2"), b"0").unwrap();
        let names = vec!["A".into(), "B".into(), "C".into()];
        let missing_active = dir.join("active.json");

        // With active.json absent and fallback_module = Some(1): publishes failed status row for B (no artifact),
        // releases unpublished claim-2 for other lanes, and retires lane 0 (`gone-0`).
        abandon_lane(&stripe, &names, &missing_active, Some(1), 101);

        let row: serde_json::Value = serde_json::from_slice(&fs::read(checkpoints.join("1/status.json")).unwrap()).unwrap();
        assert_eq!(row["module"], "B");
        assert_eq!(row["status"], "failed");
        assert_eq!(row["stage"], "lane");
        assert!(row.get("artifact").is_none());
        assert!(!checkpoints.join("claim-2").exists(), "unpublished claim must be released");
        assert!(checkpoints.join("gone-0").is_file(), "lane must be retired");

        // With active.json absent and no fallback module: releases unpublished claim cleanly.
        let cp2 = dir.join("checkpoints2");
        fs::create_dir_all(&cp2).unwrap();
        let stripe2 = super::super::checkpoint::Stripe::lane(cp2.clone(), 1, 2);
        fs::write(cp2.join("claim-0"), b"1").unwrap();
        abandon_lane(&stripe2, &names, &missing_active, None, 101);
        assert!(!cp2.join("0/status.json").exists());
        assert!(!cp2.join("claim-0").exists(), "unpublished claim must be released");
        assert!(cp2.join("gone-1").is_file(), "lane must be retired");

        // When active.json IS present, it takes precedence over fallback_module.
        let cp3 = dir.join("checkpoints3");
        fs::create_dir_all(&cp3).unwrap();
        let stripe3 = super::super::checkpoint::Stripe::lane(cp3.clone(), 0, 2);
        fs::write(cp3.join("claim-0"), b"0").unwrap();
        fs::write(cp3.join("claim-1"), b"0").unwrap();
        let active = dir.join("active-present.json");
        fs::write(&active, serde_json::to_vec(&Position { module: "A".into(), phase: Phase::Build }).unwrap()).unwrap();
        abandon_lane(&stripe3, &names, &active, Some(1), 101);
        let row0: serde_json::Value = serde_json::from_slice(&fs::read(cp3.join("0/status.json")).unwrap()).unwrap();
        assert_eq!(row0["module"], "A");
        assert_eq!(row0["status"], "failed");
        assert!(!cp3.join("1/status.json").exists());
        assert!(!cp3.join("claim-1").exists(), "fallback claim must be released when active.json names another module");

        let _ = fs::remove_dir_all(&dir);
    }
}
