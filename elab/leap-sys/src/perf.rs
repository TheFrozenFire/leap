//! Instruction counters (`perf_event_open`): user-mode instructions of a thread and the processes it spawns.
use std::fs::File;
use std::io::Read;
use std::os::fd::FromRawFd;

/// A user-mode instruction counter of this thread and the processes it spawns after opening it, with this
/// thread's own count at the start, to tell the children's apart.
pub struct Counter {
    file: Option<File>,
    own_start: u64,
}

fn perf_open(inherit: bool) -> Option<File> {
    let mut attr = [0u8; 128];
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    attr[8..16].copy_from_slice(&1u64.to_ne_bytes()); // PERF_COUNT_HW_INSTRUCTIONS
    // exclude_kernel, exclude_hv, and inherit.
    let mut flags = (1u64 << 5) | (1u64 << 6);
    if inherit {
        flags |= 1 << 1;
    }
    attr[40..48].copy_from_slice(&flags.to_ne_bytes());
    // SAFETY: a `perf_event_attr` of its declared size, for this thread on any CPU, with no group; returns a fresh owned fd when >= 0.
    unsafe {
        let fd = libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32;
        (fd >= 0).then(|| File::from_raw_fd(fd))
    }
}
fn perf_read(file: Option<&File>) -> u64 {
    let Some(mut f) = file else { return 0 };
    let mut buf = [0u8; 8];
    if f.read(&mut buf).ok() == Some(8) { u64::from_ne_bytes(buf) } else { 0 }
}
thread_local! {
    static OWN: Option<File> = perf_open(false);
}
fn own_count() -> u64 {
    OWN.with(|f| perf_read(f.as_ref()))
}
impl Counter {
    pub fn start() -> Counter {
        Counter { file: perf_open(true), own_start: own_count() }
    }
    /// The children's instructions so far.
    pub fn children(&self) -> u64 {
        let all = perf_read(self.file.as_ref());
        let own = own_count() - self.own_start;
        all.saturating_sub(own)
    }
    pub fn close(self) -> u64 {
        self.children()
    }
}

