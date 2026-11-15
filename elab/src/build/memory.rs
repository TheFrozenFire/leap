//! Resident memory of the build process and its direct worker processes, in bytes.
use serde::Serialize;

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Memory {
    pub resident: u64,
    pub high_water: u64,
    pub workers_resident: u64,
    pub workers_high_water: u64,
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
    if let Ok(tasks) = std::fs::read_dir(format!("/proc/{pid}/task")) {
        for task in tasks.flatten() {
            if let Ok(ids) = std::fs::read_to_string(task.path().join("children")) {
                children.extend(ids.split_whitespace().filter_map(|p| p.parse::<u32>().ok()));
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
