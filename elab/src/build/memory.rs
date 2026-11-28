//! Simultaneous memory of a build and its descendants, in bytes: each process's resident anonymous memory, read at
//! every sample, and from `smaps_rollup` its share of file-backed and shared memory and its private dirty memory, a walk of
//! its page tables that slows the process it reads and costs more the more memory it maps, so each process's is reread
//! at most every [`FILE_PSS_INTERVAL`], and no sooner than [`FILE_PSS_COST`] times as long as its last walk took. A
//! forked process is charged in full the anonymous pages it still shares with the process it was forked from, so the
//! tree's total counts a shared page once per process that has it. The build's memory counting each page once is its
//! cgroup's (`bench/cgroup-anon-peak.py`, validation's `peakMemory`).
//!
//! A module's memory is its process's private dirty memory (`Private_Dirty`): the anonymous pages it wrote, fresh or
//! copied from the zygote, which neither the pages a lane shares with the zygote and its siblings nor how many of them
//! still share each page changes. (A lane's private clean pages are file pages no sibling has mapped yet, which depend
//! on what the siblings read.) A module's boundaries read it exactly; between walks it is the last walk's private dirty
//! memory and the anonymous memory resident since, which is the process's own.
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub(super) const SAMPLE_INTERVAL: Duration = Duration::from_millis(250);
const FILE_PSS_INTERVAL: Duration = Duration::from_secs(2);
/// A walk of `smaps_rollup` takes at most 1/FILE_PSS_COST of the sampler's time per process: an 8 GiB worker's walk
/// takes long enough that a fixed interval would cost a large share of a core, and in a lanes build each lane's process
/// is walked by two samplers (the zygote's and its own), seventeen processes in all, holding each one's memory-map lock
/// while it walks. File-backed memory changes slowly; the anonymous part is read at every sample.
const FILE_PSS_COST: u32 = 400;

/// What a walk of a process's `smaps_rollup` read, in bytes: its file-backed and shared PSS, its private dirty memory
/// and its resident anonymous memory at that walk.
#[derive(Clone, Copy)]
struct Rollup { file_pss: u64, private: u64, anon: u64 }

/// Each process's last `smaps_rollup` walk, when it was read, and how long until it is read again; and the walks so
/// far, with the time they took.
#[derive(Default)]
struct FilePss { last: FxHashMap<u32, (Rollup, Instant, Duration)>, walks: u64, walk_time: Duration }

/// A module's memory: the private dirty memory of the build's process and of its workers.
#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Memory {
    pub private: Option<u64>,
    pub workers_private: Option<u64>,
}

impl Memory {
    pub fn total(&self) -> Option<u64> { Some(self.private? + self.workers_private?) }
}

/// The tree's PSS: the build's process's and its workers'.
struct TreePss { pss: Option<u64>, workers_pss: Option<u64> }

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Process {
    pid: u32,
    name: String,
    pss: Option<u64>,
    private: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shared_vm_with: Option<u32>,
}

/// Process `pid`'s memory, its `smaps_rollup` walked again when `exact` or when its interval is up.
fn process(pid: u32, parent: Option<u32>, file_pss: &mut FilePss, exact: bool) -> io::Result<Process> {
    let path = PathBuf::from(format!("/proc/{pid}"));
    let stat = fs::read_to_string(path.join("stat"))?;
    let (pid_comm, fields) = stat.rsplit_once(") ").expect("proc stat command");
    let mut name = pid_comm.split_once('(').expect("proc stat pid").1.to_owned();
    let flags: u64 = fields.split_whitespace().nth(6).expect("proc stat flags").parse().expect("numeric flags");
    if name == "leap-elab" {
        let args = fs::read(path.join("cmdline"))?;
        if let Some(role @ (b"build-worker" | b"kernel-worker" | b"native-env")) = args.split(|b| *b == 0).nth(1) {
            name = String::from_utf8_lossy(role).into_owned();
        }
    }
    let mut row = Process { pid, name, pss: None, private: None, shared_vm_with: None };
    // A vfork child uses the parent's actual mm until exec. Its smaps_rollup describes the very
    // same mappings, even for PSS. A normal fork has a distinct mm and apportions shared pages.
    const PF_FORKNOEXEC: u64 = 0x40;
    if let Some(parent) = parent && flags & PF_FORKNOEXEC != 0 {
        const KCMP_VM: libc::c_int = 1;
        let cmp = unsafe { libc::syscall(libc::SYS_kcmp, pid, parent, KCMP_VM, 0usize, 0usize) };
        if cmp < 0 { return Err(io::Error::last_os_error()); }
        if cmp == 0 {
            row.shared_vm_with = Some(parent);
            row.pss = Some(0);
            row.private = Some(0);
            return Ok(row);
        }
    }
    let kib = |text: &str, key: &str| text.lines().find_map(|l| l.strip_prefix(key)?.split_whitespace().next()?.parse::<u64>().ok()).map(|kib| kib * 1024);
    let Some(anon) = kib(&fs::read_to_string(path.join("status"))?, "RssAnon:") else { return Ok(row) };
    let rollup = match file_pss.last.get(&pid) {
        Some(&(rollup, at, interval)) if !exact && at.elapsed() < interval => Some(rollup),
        _ => {
            let start = Instant::now();
            let text = fs::read_to_string(path.join("smaps_rollup"))?;
            let field = |key| kib(&text, key);
            let rollup = (|| Some(Rollup {
                file_pss: field("Pss_File:")? + field("Pss_Shmem:")?,
                private: field("Private_Dirty:")?,
                anon,
            }))();
            let took = start.elapsed();
            file_pss.walks += 1;
            file_pss.walk_time += took;
            let interval = FILE_PSS_INTERVAL.max(took * FILE_PSS_COST);
            if let Some(rollup) = rollup { file_pss.last.insert(pid, (rollup, start, interval)); }
            rollup
        }
    };
    if let Some(r) = rollup {
        row.pss = Some(anon + r.file_pss);
        // Anonymous memory that became resident since the walk is the process's own.
        row.private = Some((r.private + anon).saturating_sub(r.anon));
    }
    Ok(row)
}

fn capture(root: u32, file_pss: &mut FilePss, exact: bool) -> (Memory, TreePss, Vec<Process>) {
    let mut seen = BTreeSet::from([root]);
    let mut todo = vec![(root, None)];
    let mut processes = Vec::new();
    while let Some((pid, parent)) = todo.pop() {
        if let Ok(tasks) = fs::read_dir(format!("/proc/{pid}/task")) {
            for task in tasks.flatten() {
                if let Ok(ids) = fs::read_to_string(task.path().join("children")) {
                    for child in ids.split_whitespace().filter_map(|p| p.parse::<u32>().ok()) {
                        if seen.insert(child) { todo.push((child, Some(pid))); }
                    }
                }
            }
        }
        match process(pid, parent, file_pss, exact) {
            Ok(row) => processes.push(row),
            Err(e) if matches!(e.raw_os_error(), Some(libc::ENOENT | libc::ESRCH)) => (),
            Err(e) => processes.push(Process { pid, name: e.to_string(), pss: None, private: None, shared_vm_with: None }),
        }
    }
    file_pss.last.retain(|pid, _| seen.contains(pid));
    let of_root = |f: fn(&Process) -> Option<u64>| processes.iter().find(|p| p.pid == root).and_then(f);
    let of_workers = |f: fn(&Process) -> Option<u64>| processes.iter().filter(|p| p.pid != root).map(f).sum();
    let memory = Memory { private: of_root(|p| p.private), workers_private: of_workers(|p| p.private) };
    let tree = TreePss { pss: of_root(|p| p.pss), workers_pss: of_workers(|p| p.pss) };
    (memory, tree, processes)
}

#[derive(Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Peaks {
    peak_pss: Option<u64>,
    parent_peak_pss: u64,
    workers_peak_pss: u64,
    peak_module: Option<String>,
    peak_sample: u64,
    peak_pid: u32,
    /// The `smaps_rollup` walks the samplers writing this summary made, and the seconds they took.
    #[serde(default)]
    smaps_walks: u64,
    #[serde(default)]
    smaps_walk_seconds: f64,
}

impl Peaks {
    fn observe(&mut self, parent: u64, workers: u64, module: &Option<String>, pid: u32, sample: u64) -> bool {
        let previous = (self.peak_pss, self.parent_peak_pss, self.workers_peak_pss);
        self.parent_peak_pss = self.parent_peak_pss.max(parent);
        self.workers_peak_pss = self.workers_peak_pss.max(workers);
        if self.peak_pss.is_none_or(|peak| parent + workers > peak) {
            self.peak_pss = Some(parent + workers);
            self.peak_module.clone_from(module);
            self.peak_pid = pid;
            self.peak_sample = sample;
        }
        previous != (self.peak_pss, self.parent_peak_pss, self.workers_peak_pss)
    }
}

pub(super) struct Recorder {
    peaks: Peaks,
    module: Option<String>,
    module_peak: Option<u64>,
    path: PathBuf,
    trace: File,
    start: Instant,
    sequence: u64,
    file_pss: FilePss,
}

impl Recorder {
    pub(super) fn new(out: &Path, replay: bool) -> Self {
        let path = out.join("memory.json");
        let peaks = if replay && path.exists() {
            serde_json::from_slice(&fs::read(&path).expect("previous memory peak")).expect("memory summary")
        } else { Peaks::default() };
        let trace = File::options().create(true).write(true).append(replay).truncate(!replay)
            .open(out.join("memory-samples.jsonl")).expect("create memory sample log");
        let recorder = Self { peaks, module: None, module_peak: None, path, trace, start: Instant::now(), sequence: 0, file_pss: FilePss::default() };
        recorder.save(None);
        recorder
    }

    /// A sample of `pid`'s tree, each process's `smaps_rollup` walked again when `exact`.
    pub(super) fn sample(&mut self, pid: u32, exact: bool) -> Memory {
        let walks = (self.file_pss.walks, self.file_pss.walk_time);
        let (memory, tree, processes) = capture(pid, &mut self.file_pss, exact);
        self.peaks.smaps_walks += self.file_pss.walks - walks.0;
        self.peaks.smaps_walk_seconds += (self.file_pss.walk_time - walks.1).as_secs_f64();
        self.sequence += 1;
        let sample = self.sequence;
        let pss = tree.pss.zip(tree.workers_pss).map(|(p, w)| p + w);
        let row = serde_json::json!({"sample":sample,"elapsedMillis":self.start.elapsed().as_millis(),"module":self.module,
            "rootPid":pid,"pss":pss,"private":memory.total(),"processes":processes});
        let mut line = row.to_string();
        line.push('\n');
        self.trace.write_all(line.as_bytes()).expect("write memory sample");
        if let Some(private) = memory.total() {
            self.module_peak = Some(self.module_peak.unwrap_or(0).max(private));
        }
        if let (Some(parent), Some(workers)) = (tree.pss, tree.workers_pss)
            && self.peaks.observe(parent, workers, &self.module, pid, sample)
        {
            self.save(None);
        }
        memory
    }

    pub(super) fn save(&self, command: Option<(&[String], ExitStatus)>) {
        let mut data = serde_json::to_value(&self.peaks).expect("memory peaks");
        data["sampleIntervalMillis"] = (SAMPLE_INTERVAL.as_millis() as u64).into();
        // Counts from hardware counters the kernel time-shared undercount; a comparison of builds refuses them.
        data["countersTimeShared"] = crate::instr::multiplexed().into();
        if let Some((args, status)) = command {
            data["command"] = serde_json::json!(args);
            data["exitCode"] = serde_json::json!(code(status));
        }
        let tmp = self.path.with_extension("json.tmp");
        fs::write(&tmp, format!("{data}\n")).expect("write build memory");
        fs::rename(tmp, &self.path).expect("replace build memory");
    }
}

struct Sampling { recorder: Recorder, stopping: bool }

/// Sample the build worker; module boundaries take their own samples under the same lock.
pub(super) struct Tracker {
    state: Arc<(Mutex<Sampling>, Condvar)>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Tracker {
    pub fn start(out: &Path, replay: bool) -> Self {
        let mut recorder = Recorder::new(out, replay);
        recorder.sample(std::process::id(), false);
        let state = Arc::new((Mutex::new(Sampling { recorder, stopping: false }), Condvar::new()));
        let worker = state.clone();
        let thread = std::thread::Builder::new().name("build-memory".into()).spawn(move || {
            let (lock, wake) = &*worker;
            let mut s = lock.lock().expect("memory sampler");
            while !s.stopping {
                s = wake.wait_timeout(s, SAMPLE_INTERVAL).expect("memory sampler wait").0;
                s.recorder.sample(std::process::id(), false);
            }
            s.recorder.save(None);
        }).expect("start memory sampler");
        Self { state, thread: Some(thread) }
    }

    /// The module's memory as it begins, read exactly.
    pub fn begin_module(&self, module: &str) -> Memory {
        let mut s = self.state.0.lock().expect("memory sampler");
        s.recorder.module = Some(module.into());
        s.recorder.module_peak = None;
        s.recorder.sample(std::process::id(), true)
    }

    /// The module's memory as it ends, read exactly, and its peak.
    pub fn end_module(&self) -> (Memory, Option<u64>) {
        let mut s = self.state.0.lock().expect("memory sampler");
        let memory = s.recorder.sample(std::process::id(), true);
        (memory, s.recorder.module_peak)
    }
}

impl Drop for Tracker {
    fn drop(&mut self) {
        self.state.0.lock().expect("memory sampler").stopping = true;
        self.state.1.notify_one();
        self.thread.take().expect("sampler thread").join().expect("finish memory sampler");
    }
}

fn code(status: ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    status.code().unwrap_or_else(|| 128 + status.signal().expect("command exit status"))
}

/// Sample the process tree of a stock build with the same accounting as the file board.
pub(crate) fn measure_command(out: &Path, args: &[String]) -> io::Result<i32> {
    fs::create_dir_all(out)?;
    let mut recorder = Recorder::new(out, false);
    let mut child = Command::new(&args[0]).args(&args[1..]).spawn()?;
    loop {
        recorder.sample(child.id(), false);
        if let Some(status) = child.try_wait()? {
            recorder.save(Some((args, status)));
            return Ok(code(status));
        }
        std::thread::sleep(SAMPLE_INTERVAL);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::c_void;

    #[test]
    fn simultaneous_peak_is_attributed_to_the_sample_that_reached_it() {
        let mut peaks = Peaks::default();
        assert!(peaks.observe(100, 20, &Some("first".into()), 101, 7));
        assert!(peaks.observe(50, 60, &Some("second".into()), 101, 8));
        assert!(!peaks.observe(50, 60, &None, 102, 1));
        assert_eq!((peaks.peak_pss, peaks.parent_peak_pss, peaks.workers_peak_pss), (Some(120), 100, 60));
        assert_eq!((peaks.peak_module.as_deref(), peaks.peak_pid, peaks.peak_sample), (Some("first"), 101, 7));
    }

    // The child stays before exec while its parent reads /proc. Only async-signal-safe calls here.
    extern "C" fn wait_for_parent(fd: *mut c_void) -> libc::c_int {
        let mut byte = 0u8;
        unsafe { libc::read(fd as libc::c_int, (&mut byte as *mut u8).cast(), 1); }
        0
    }

    #[test]
    fn a_shared_mm_is_counted_once_and_a_fork_has_its_own_pss() {
        let parent = std::process::id();
        for (flags, shared) in [(libc::CLONE_VM, true), (0, false)] {
            let mut pipe = [0; 2];
            assert_eq!(unsafe { libc::pipe(pipe.as_mut_ptr()) }, 0);
            let mut stack = vec![0u128; 4096];
            let top = unsafe { stack.as_mut_ptr().add(stack.len()) };
            let pid = unsafe { libc::clone(wait_for_parent, top.cast(), flags | libc::SIGCHLD, pipe[0] as *mut c_void) };
            assert!(pid > 0);
            let row = process(pid as u32, Some(parent), &mut FilePss::default(), true);
            unsafe {
                libc::write(pipe[1], b"x".as_ptr().cast(), 1);
                libc::waitpid(pid, std::ptr::null_mut(), 0);
                libc::close(pipe[0]); libc::close(pipe[1]);
            }
            let row = row.unwrap();
            assert_eq!(row.shared_vm_with, shared.then_some(parent));
            assert_eq!(row.pss.unwrap() == 0, shared);
            assert_eq!(row.private.unwrap() == 0, shared);
        }
    }

    #[test]
    fn private_dirty_memory_grows_by_what_the_process_writes() {
        const SIZE: usize = 64 << 20;
        let me = std::process::id();
        let mut file_pss = FilePss::default();
        let before = process(me, None, &mut file_pss, true).unwrap().private.unwrap();
        let mut block = vec![0u8; SIZE];
        for page in block.chunks_mut(4096) { page[0] = 1; }
        // Between walks, the anonymous memory resident since the last one counts as private dirty memory.
        let between = process(me, None, &mut file_pss, false).unwrap().private.unwrap();
        let after = process(me, None, &mut file_pss, true).unwrap().private.unwrap();
        std::hint::black_box(&block);
        assert!(between >= before + SIZE as u64 * 9 / 10, "{before} {between}");
        assert!(after >= before + SIZE as u64 * 9 / 10, "{before} {after}");
    }
}

/// Drop this process's page-table entries of its mapped file pages, but for the private mappings' pages copied on
/// write, before it forks: a forked process inherits the entries of every mapping that holds a copied page, and so has
/// resident each page its parent ever read there, and the parent keeps those it read once, such as its images' at
/// startup. The pages stay in the file and the page cache, and a later read faults them back.
pub(crate) fn release_file_pages() {
    use std::os::unix::fs::FileExt;
    const PAGE: usize = 4096;
    const CHUNK: usize = 1 << 16;
    let maps = std::fs::read_to_string("/proc/self/maps").expect("/proc/self/maps");
    let pagemap = std::fs::File::open("/proc/self/pagemap").expect("/proc/self/pagemap");
    let release = |at: usize, len: usize| {
        let released = unsafe { libc::madvise(at as *mut libc::c_void, len, libc::MADV_DONTNEED) };
        assert_eq!(released, 0, "release mapped file pages: {}", std::io::Error::last_os_error());
    };
    let mut entries = Vec::new();
    for line in maps.lines() {
        let mut words = line.split_whitespace();
        let (Some(range), Some(perms), Some(_), Some(_), Some(inode)) = (words.next(), words.next(), words.next(), words.next(), words.next()) else { continue };
        if inode == "0" { continue; }
        let (a, b) = range.split_once('-').expect("a mapping's range");
        let (a, b) = (usize::from_str_radix(a, 16).expect("a mapping's start"), usize::from_str_radix(b, 16).expect("a mapping's end"));
        // A shared mapping's pages are all the file's: its entries are not inherited, and the process keeps those it
        // read once.
        if perms.ends_with('s') {
            release(a, b - a);
            continue;
        }
        for chunk in (a..b).step_by(CHUNK * PAGE) {
            let pages = ((b - chunk) / PAGE).min(CHUNK);
            entries.resize(pages * 8, 0u8);
            if pagemap.read_exact_at(&mut entries, (chunk / PAGE * 8) as u64).is_err() { break; }
            // Present (bit 63) and a file page (bit 61), not a copied one.
            let file = |k: usize| u64::from_le_bytes(entries[k * 8..k * 8 + 8].try_into().unwrap()) >> 61 & 0b101 == 0b101;
            let mut k = 0;
            while k < pages {
                if !file(k) { k += 1; continue; }
                let start = k;
                while k < pages && file(k) { k += 1; }
                release(chunk + start * PAGE, (k - start) * PAGE);
            }
        }
    }
}
