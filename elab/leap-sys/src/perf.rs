//! Instruction counters (`perf_event_open`): user-mode instructions of a thread and the processes it spawns.

/// A user-mode instruction counter of this thread and the processes it spawns after opening it, with this
/// thread's own count at the start, to tell the children's apart.
pub struct Counter {
    fd: i32,
    own_start: u64,
}

fn perf_open(inherit: bool) -> i32 {
    let mut attr = [0u8; 128];
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    attr[8..16].copy_from_slice(&1u64.to_ne_bytes()); // PERF_COUNT_HW_INSTRUCTIONS
    // exclude_kernel, exclude_hv, and inherit.
    let mut flags = (1u64 << 5) | (1u64 << 6);
    if inherit {
        flags |= 1 << 1;
    }
    attr[40..48].copy_from_slice(&flags.to_ne_bytes());
    // SAFETY: a `perf_event_attr` of its declared size, for this thread on any CPU, with no group.
    unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32 }
}
fn perf_read(fd: i32) -> u64 {
    let mut v: u64 = 0;
    if fd >= 0 {
        // SAFETY: a counter's descriptor reads its eight-byte count into `v`.
        unsafe { libc::read(fd, &mut v as *mut u64 as *mut libc::c_void, 8) };
    }
    v
}
thread_local! {
    static OWN: i32 = perf_open(false);
}
fn own_count() -> u64 {
    OWN.with(|fd| perf_read(*fd))
}
impl Counter {
    pub fn start() -> Counter {
        Counter { fd: perf_open(true), own_start: own_count() }
    }
    /// The children's instructions so far.
    pub fn children(&self) -> u64 {
        let all = perf_read(self.fd);
        let own = own_count() - self.own_start;
        all.saturating_sub(own)
    }
    pub fn close(self) -> u64 {
        let n = self.children();
        if self.fd >= 0 {
            // SAFETY: the counter's own descriptor, closed once.
            unsafe { libc::close(self.fd) };
        }
        n
    }
}

