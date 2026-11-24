//! User-mode instructions retired by the calling thread (`perf_event_open`),
//! counted as `bench/term-elab/instructions.c` counts stock Lean's.
use std::cell::Cell;

thread_local! {
    static FD: Cell<i32> = const { Cell::new(-2) };
    /// A counter that also takes in the threads this one starts, once they end.
    static FD_THREADS: Cell<i32> = const { Cell::new(-2) };
    /// Instructions of excluded spans so far, and the depth of the running ones.
    static EXCLUDED: Cell<u64> = const { Cell::new(0) };
    static EXCLUDING: Cell<u32> = const { Cell::new(0) };
    static BACKGROUND: Cell<u64> = const { Cell::new(0) };
    /// User cycles, kernel cycles and kernel instructions of this thread and the threads it started, once they end.
    static FD_DIAGNOSTICS: Cell<[i32; 3]> = const { Cell::new([-2; 3]) };
    static BACKGROUND_DIAGNOSTICS: Cell<[u64; 3]> = const { Cell::new([0; 3]) };
    static UNCHARGED: Cell<u64> = const { Cell::new(0) };
}

#[derive(Clone, Copy)]
enum Scope { Thread, Threads, ProcessTree }

fn open(scope: Scope) -> i32 {
    open_event(1, Mode::User, scope) // PERF_COUNT_HW_INSTRUCTIONS
}

#[derive(Clone, Copy)]
enum Mode { User, Kernel }

/// A counter of hardware event `config` (PERF_COUNT_HW_*) in user or kernel mode.
fn open_event(config: u64, mode: Mode, scope: Scope) -> i32 {
    // `struct perf_event_attr` (PERF_ATTR_SIZE_VER7): type, size, config,
    // and the flag bits `exclude_user`, `exclude_kernel`, `exclude_hv`, `inherit` and `inherit_thread`.
    let mut attr = [0u8; 128];
    attr[0..4].copy_from_slice(&0u32.to_ne_bytes()); // PERF_TYPE_HARDWARE
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    attr[8..16].copy_from_slice(&config.to_ne_bytes());
    let inherit = match scope {
        Scope::Thread => 0,
        Scope::Threads => (1u64 << 1) | (1u64 << 35),
        Scope::ProcessTree => 1u64 << 1,
    };
    let exclude = match mode { Mode::User => 1u64 << 5, Mode::Kernel => 1u64 << 4 };
    attr[40..48].copy_from_slice(&(exclude | (1u64 << 6) | inherit).to_ne_bytes());
    // SAFETY: perf_event_open reads `attr`, which outlives the call.
    unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 8) as i32 } // PERF_FLAG_FD_CLOEXEC
}

/// Instructions retired in user mode by this thread since the first call (0 if unavailable), without those of
/// excluded spans.
pub fn count() -> u64 {
    raw() - EXCLUDED.get()
}

/// Run `f` with its instructions excluded from [`count`]: work stock Lean does when it imports an environment
/// (building environment extension states), which the meta layer does on first use. Returns `f`'s result
/// and the instructions excluded.
pub fn excluding<T>(f: impl FnOnce() -> T) -> (T, u64) {
    let outer = EXCLUDING.get() == 0;
    EXCLUDING.set(EXCLUDING.get() + 1);
    let a = raw();
    let r = f();
    let d = raw() - a;
    EXCLUDING.set(EXCLUDING.get() - 1);
    if outer {
        EXCLUDED.set(EXCLUDED.get() + d);
    }
    (r, if outer { d } else { 0 })
}

/// Instructions retired in user mode by this thread and the threads it started and that have ended, since the
/// first call (0 if unavailable).
pub fn count_with_threads() -> u64 {
    read(FD_THREADS.with(|f| {
        if f.get() == -2 {
            f.set(open(Scope::Threads));
        }
        f.get()
    }))
}

/// An inherited instruction counter, including children that exec. Open it before starting any workers.
/// Sampling after joining them includes work performed by all of their descendants.
pub struct ProcessTree(i32);

impl ProcessTree {
    pub fn start() -> Self { Self(open(Scope::ProcessTree)) }

    pub fn count(&self) -> Option<u64> { (self.0 >= 0).then(|| read(self.0)) }
}

impl Drop for ProcessTree {
    fn drop(&mut self) {
        if self.0 >= 0 { unsafe { libc::close(self.0); } }
    }
}

/// User cycles, kernel cycles and kernel instructions of this thread and the threads it started that have ended, since
/// the first call (0 where unavailable): diagnostics beside the instruction counts, which `trace.jsonl` records per
/// unit and the speed number does not use.
pub fn diagnostics() -> [u64; 3] {
    let fds = FD_DIAGNOSTICS.with(|f| {
        if f.get()[0] == -2 {
            f.set([open_event(0, Mode::User, Scope::Threads), open_event(0, Mode::Kernel, Scope::Threads),
                   open_event(1, Mode::Kernel, Scope::Threads)]); // PERF_COUNT_HW_CPU_CYCLES, _INSTRUCTIONS
        }
        f.get()
    });
    fds.map(read)
}

/// [`diagnostics`] reported by the build's checker process.
pub fn background_diagnostics() -> [u64; 3] { BACKGROUND_DIAGNOSTICS.get() }

pub fn set_background_diagnostics(value: [u64; 3]) { BACKGROUND_DIAGNOSTICS.set(value); }

/// Instructions reported by the build's checker process, which the thread counter does not inherit.
pub fn background() -> u64 { BACKGROUND.get() }

pub fn set_background(value: u64) { BACKGROUND.set(value); }

/// The build thread, its checker threads, and its separate kernel process, without [`uncharged`] spans.
pub fn count_with_workers() -> u64 { count_with_threads() + background() - UNCHARGED.get() }

/// Run `f` without charging its instructions to [`count_with_workers`]: work a machine does once per content and
/// keeps (native code compiled for a module), which a build does or skips depending on what is cached.
pub fn uncharged<T>(f: impl FnOnce() -> T) -> T {
    let a = raw();
    let r = f();
    UNCHARGED.set(UNCHARGED.get() + (raw() - a));
    r
}

/// Instructions retired by this thread, including environment-extension preparation.
pub fn raw() -> u64 {
    read(FD.with(|f| {
        if f.get() == -2 {
            f.set(open(Scope::Thread));
        }
        f.get()
    }))
}

fn read(fd: i32) -> u64 {
    if fd < 0 {
        return 0;
    }
    let mut v: u64 = 0;
    // Perf reads need no pthread cancellation point. The libc read wrapper otherwise enables and
    // disables cancellation on every counter read once the process has created a thread.
    // SAFETY: SYS_read writes at most 8 bytes into `v`. The x86-64 instruction clobbers rcx/r11;
    // memory remains observable to the compiler because the kernel writes through the buffer pointer.
    #[cfg(target_arch = "x86_64")]
    let n: i64 = unsafe {
        let n;
        std::arch::asm!("syscall", inlateout("rax") libc::SYS_read => n,
            in("rdi") fd as i64, in("rsi") &mut v as *mut u64, in("rdx") 8usize,
            lateout("rcx") _, lateout("r11") _, options(nostack));
        n
    };
    #[cfg(not(target_arch = "x86_64"))]
    let n = unsafe { libc::syscall(libc::SYS_read, fd, &mut v as *mut u64, 8usize) };
    if n == 8 { v } else { 0 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn process_tree_counts_a_child_after_exec() {
        let tree = ProcessTree::start();
        let Some(start) = tree.count() else { return };
        let parent = raw();
        let status = std::process::Command::new("/bin/sh")
            .args(["-c", "i=0; while [ \"$i\" -lt 10000 ]; do i=$((i + 1)); done"])
            .status().unwrap();
        assert!(status.success());
        assert!(tree.count().unwrap() - start > raw() - parent + 100_000);
    }

    #[test]
    fn counter_reads_match_libc_across_scheduling() {
        let fd = open(Scope::Thread);
        if fd < 0 { return; }
        for i in 0..1000 {
            let mut before = 0u64;
            let mut after = 0u64;
            unsafe { assert_eq!(libc::syscall(libc::SYS_read, fd, &mut before as *mut u64, 8usize), 8); }
            let current = read(fd);
            unsafe { assert_eq!(libc::syscall(libc::SYS_read, fd, &mut after as *mut u64, 8usize), 8); }
            assert!(before <= current && current <= after, "{before} <= {current} <= {after}");
            if i % 10 == 0 { std::thread::yield_now(); }
        }
        unsafe { libc::close(fd); }
        assert_eq!(read(-1), 0);
    }
}
