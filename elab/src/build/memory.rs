//! Resident memory of the build process and its worker processes, in bytes.
use serde::Serialize;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Duration;

const SAMPLE_INTERVAL: Duration = Duration::from_millis(250);

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Memory {
    pub resident: u64,
    pub high_water: u64,
    pub workers_resident: u64,
    pub workers_high_water: u64,
}

impl Memory {
    pub fn total(&self) -> u64 { self.resident + self.workers_resident }
}

fn process(pid: u32) -> Option<(u64, u64)> {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let field = |name: &str| status.lines().find_map(|line| line.strip_prefix(name)?.split_whitespace().next()?.parse::<u64>().ok()).unwrap_or(0) * 1024;
    Some((field("VmRSS:"), field("VmHWM:")))
}

pub(super) fn capture() -> Memory {
    let pid = std::process::id();
    let (resident, high_water) = process(pid).expect("build process memory");
    let mut memory = Memory { resident, high_water, ..Memory::default() };
    let mut children = std::collections::BTreeSet::new();
    let mut todo = vec![pid];
    while let Some(parent) = todo.pop() {
        if let Ok(tasks) = std::fs::read_dir(format!("/proc/{parent}/task")) {
            for task in tasks.flatten() {
                if let Ok(ids) = std::fs::read_to_string(task.path().join("children")) {
                    for child in ids.split_whitespace().filter_map(|p| p.parse::<u32>().ok()) {
                        if children.insert(child) { todo.push(child); }
                    }
                }
            }
        }
    }
    for child in children {
        if let Some((rss, peak)) = process(child) {
            memory.workers_resident += rss;
            memory.workers_high_water += peak;
        }
    }
    memory
}

#[derive(Default)]
struct Samples {
    peak: u64,
    parent_peak: u64,
    workers_peak: u64,
    module_peak: u64,
    module: Option<String>,
    peak_module: Option<String>,
    stopping: bool,
}

impl Samples {
    fn observe(&mut self, memory: &Memory) -> bool {
        let previous = (self.peak, self.parent_peak, self.workers_peak);
        self.parent_peak = self.parent_peak.max(memory.resident);
        self.workers_peak = self.workers_peak.max(memory.workers_resident);
        self.module_peak = self.module_peak.max(memory.total());
        if memory.total() > self.peak {
            self.peak = memory.total();
            self.peak_module = self.module.clone();
        }
        previous != (self.peak, self.parent_peak, self.workers_peak)
    }

    fn save(&self, path: &Path) {
        let data = serde_json::json!({
            "peakResident": self.peak,
            "parentPeakResident": self.parent_peak,
            "workersPeakResident": self.workers_peak,
            "peakModule": self.peak_module,
            "sampleIntervalMillis": SAMPLE_INTERVAL.as_millis(),
        });
        let tmp = path.with_extension("json.tmp");
        std::fs::write(&tmp, format!("{data}\n")).expect("write build memory");
        std::fs::rename(tmp, path).expect("replace build memory");
    }
}

/// Sample simultaneous RSS, rather than adding process high-water marks reached at different times.
/// Persist rising peaks during the run so a killed build also leaves its observed peak.
pub(super) struct Tracker {
    samples: Arc<(Mutex<Samples>, Condvar)>,
    thread: Option<std::thread::JoinHandle<()>>,
    path: PathBuf,
}

impl Tracker {
    pub fn start(out: &Path) -> Self {
        let path = out.join("memory.json");
        let mut initial = Samples::default();
        initial.observe(&capture());
        initial.save(&path);
        let samples = Arc::new((Mutex::new(initial), Condvar::new()));
        let worker = samples.clone();
        let output = path.clone();
        let thread = std::thread::Builder::new().name("build-memory".into()).spawn(move || {
            let (lock, wake) = &*worker;
            let mut state = lock.lock().expect("memory sampler");
            loop {
                if state.observe(&capture()) { state.save(&output); }
                if state.stopping { break; }
                state = wake.wait_timeout(state, SAMPLE_INTERVAL).expect("memory sampler wait").0;
            }
        }).expect("start memory sampler");
        Self { samples, thread: Some(thread), path }
    }

    pub fn begin_module(&self, module: &str) -> Memory {
        let mut state = self.samples.0.lock().expect("memory sampler");
        let memory = capture();
        state.module = Some(module.into());
        state.module_peak = memory.total();
        if state.observe(&memory) { state.save(&self.path); }
        memory
    }

    pub fn end_module(&self) -> (Memory, u64) {
        let mut state = self.samples.0.lock().expect("memory sampler");
        let memory = capture();
        if state.observe(&memory) { state.save(&self.path); }
        (memory, state.module_peak)
    }
}

impl Drop for Tracker {
    fn drop(&mut self) {
        self.samples.0.lock().expect("memory sampler").stopping = true;
        self.samples.1.notify_one();
        self.thread.take().expect("sampler thread").join().expect("finish memory sampler");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simultaneous_peak_and_module_retention_are_separate() {
        let mut samples = Samples::default();
        let first = Memory { resident: 100, workers_resident: 20, ..Memory::default() };
        samples.module = Some("first".into());
        assert!(samples.observe(&first));
        let second = Memory { resident: 50, workers_resident: 60, ..Memory::default() };
        assert!(samples.observe(&second));
        assert_eq!(samples.peak, 120);
        assert_eq!(samples.parent_peak + samples.workers_peak, 160);
        assert_eq!(samples.peak_module.as_deref(), Some("first"));
        samples.module = Some("second".into());
        samples.module_peak = second.total();
        assert!(!samples.observe(&second));
        assert_eq!(samples.module_peak, 110);
        assert_eq!(samples.peak, 120);
    }
}
