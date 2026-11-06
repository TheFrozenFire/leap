//! User-mode instructions retired by the calling thread (`perf_event_open`),
//! counted as `bench/term-elab/instructions.c` counts stock Lean's.
use std::cell::Cell;

thread_local! {
    static FD: Cell<i32> = const { Cell::new(-2) };
}

fn open() -> i32 {
    // `struct perf_event_attr` (PERF_ATTR_SIZE_VER7): type, size, config,
    // and the flag bits `exclude_kernel` and `exclude_hv`.
    let mut attr = [0u8; 128];
    attr[0..4].copy_from_slice(&0u32.to_ne_bytes()); // PERF_TYPE_HARDWARE
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    attr[8..16].copy_from_slice(&1u64.to_ne_bytes()); // PERF_COUNT_HW_INSTRUCTIONS
    attr[40..48].copy_from_slice(&((1u64 << 5) | (1u64 << 6)).to_ne_bytes());
    // SAFETY: perf_event_open reads `attr`, which outlives the call.
    unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32 }
}

/// Instructions retired in user mode by this thread since the first call (0 if unavailable).
pub fn count() -> u64 {
    let fd = FD.with(|f| {
        if f.get() == -2 {
            f.set(open());
        }
        f.get()
    });
    if fd < 0 {
        return 0;
    }
    let mut v: u64 = 0;
    // SAFETY: reads 8 bytes into `v`.
    let n = unsafe { libc::read(fd, &mut v as *mut u64 as *mut libc::c_void, 8) };
    if n == 8 { v } else { 0 }
}
