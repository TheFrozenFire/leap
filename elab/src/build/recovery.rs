//! Restart a file build after a module panics. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    StandIn,
}

#[derive(Serialize, Deserialize)]
struct Crash {
    module: String,
    phase: Phase,
    reason: String,
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    pub build: Option<String>,
    pub stand_in: Option<String>,
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    let out = Path::new(args.get(5).expect("build PROJECT EXPORT META PARSE KERNEL OUT [MODULE…]"));
    fs::create_dir_all(out).expect("create OUT");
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

fn run(args: &[String], out: &Path, work: &Path) -> std::io::Result<i32> {
    let mut failures = Failures::new();
    let crash_file = work.join("panic.json");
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
    loop {
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let result = worker.status()?;
        let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
        // The panic hook attributes Rust panics. Signals such as SIGKILL leave a partial board.
        if result.signal() != Some(libc::SIGABRT) && result.code() != Some(101) { return Ok(code); }
        let bytes = match fs::read(&crash_file) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(code),
            Err(err) => return Err(err),
        };
        let Crash { module, phase, reason } = serde_json::from_slice(&bytes)?;
        let failure = failures.entry(module.clone()).or_default();
        let (slot, stage) = match phase {
            Phase::Build => (&mut failure.build, "build"),
            Phase::StandIn => (&mut failure.stand_in, "stand-in"),
        };
        if slot.is_some() { return Ok(code); }
        *slot = Some(reason);
        remove_outputs(out, &module)?;
        fs::remove_file(&crash_file)?;
        eprintln!("module {module}: panic during {stage}, replaying file build");
    }
}

pub(super) fn remove_outputs(out: &Path, module: &str) -> std::io::Result<()> {
    for suffix in ["bin", "jsonl", "entries", "diff.json"] {
        match fs::remove_file(out.join(format!("{module}.{suffix}"))) {
            Ok(()) => {}
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => return Err(err),
        }
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Recovery {
    active: Option<Arc<Mutex<Option<(String, Phase)>>>>,
    failures: Failures,
}

impl Recovery {
    pub fn start() -> Self {
        let Some(dir) = std::env::var_os(RECOVERY).map(PathBuf::from) else { return Self::default() };
        let failures = serde_json::from_slice(&fs::read(dir.join("skips.json")).expect("read build recovery plan"))
            .expect("parse build recovery plan");
        let active = Arc::new(Mutex::new(None::<(String, Phase)>));
        let current = active.clone();
        let crash_file = dir.join("panic.json");
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if let Ok(active) = current.try_lock() && let Some((module, phase)) = &*active {
                let crash = Crash { module: module.clone(), phase: *phase, reason: info.to_string() };
                if let Ok(data) = serde_json::to_vec(&crash) { let _ = fs::write(&crash_file, data); }
            }
            report(info);
        }));
        Self { active: Some(active), failures }
    }

    pub fn failure(&self, module: &str) -> Option<&Failure> {
        self.failures.get(module)
    }

    pub fn replaying(&self) -> bool { !self.failures.is_empty() }

    pub fn enter(&self, module: &str, phase: Phase) {
        if let Some(active) = &self.active {
            *active.lock().expect("record active build module") = Some((module.to_owned(), phase));
        }
    }

    pub fn leave(&self) {
        if let Some(active) = &self.active {
            *active.lock().expect("clear active build module") = None;
        }
    }
}
