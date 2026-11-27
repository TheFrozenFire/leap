//! User-mode instructions retired by the calling thread (`perf_event_open`),
//! counted as `bench/term-elab/instructions.c` counts stock Lean's, and the user and kernel cycles it spends: the
//! build's speed number weighs its work in cycles. Every counter reads how long it ran: one the kernel time-shared
//! with others undercounts, and [`multiplexed`] reports it.
use std::cell::Cell;

thread_local! {
    static FD: Cell<i32> = const { Cell::new(-2) };
    /// `FD`'s user page, through which [`raw`] reads the counter without a system call.
    static PAGE: Cell<*const libc::c_void> = const { Cell::new(std::ptr::null()) };
    /// A counter that also takes in the threads this one starts, once they end.
    static FD_THREADS: Cell<i32> = const { Cell::new(-2) };
    /// Instructions of excluded spans so far, and the depth of the running ones.
    static EXCLUDED: Cell<u64> = const { Cell::new(0) };
    static EXCLUDING: Cell<u32> = const { Cell::new(0) };
    static BACKGROUND: Cell<u64> = const { Cell::new(0) };
    static BACKGROUND_CPU: Cell<[u64; 2]> = const { Cell::new([0; 2]) };
    static UNCHARGED: Cell<u64> = const { Cell::new(0) };
    static TOOLS: Cell<u64> = const { Cell::new(0) };
    static CYCLES_THREADS: Cell<i32> = const { Cell::new(-2) };
    static BACKGROUND_CYCLES: Cell<u64> = const { Cell::new(0) };
}

static MULTIPLEXED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether a counter read so far ran for less time than it was enabled: the processor's counters were time-shared, and
/// counts undercount.
pub fn multiplexed() -> bool { MULTIPLEXED.load(std::sync::atomic::Ordering::Relaxed) }

/// In a forked process: the inherited counters count the parent's thread, so this thread counts afresh from here.
pub fn after_fork() {
    let page = PAGE.replace(std::ptr::null());
    if !page.is_null() { unsafe { libc::munmap(page as *mut libc::c_void, page_size()); } }
    for fd in [&FD, &FD_THREADS, &CYCLES_THREADS] {
        if fd.get() >= 0 { unsafe { libc::close(fd.get()); } }
        fd.set(-2);
    }
    for total in [&EXCLUDED, &BACKGROUND, &UNCHARGED, &TOOLS, &BACKGROUND_CYCLES] { total.set(0); }
    EXCLUDING.set(0);
    BACKGROUND_CPU.set([0; 2]);
}

#[derive(Clone, Copy)]
enum Scope { Thread, Threads, ProcessTree }

/// User-mode instructions, or user and kernel cycles.
#[derive(Clone, Copy)]
enum Event { Instructions, Cycles }

fn open(scope: Scope) -> i32 { open_event(scope, Event::Instructions) }

fn open_event(scope: Scope, event: Event) -> i32 {
    // `struct perf_event_attr` (PERF_ATTR_SIZE_VER7): type, size, config, read_format (the time enabled and the time
    // running), and the flag bits `exclude_kernel`, `exclude_hv`, `inherit` and `inherit_thread`.
    let mut attr = [0u8; 128];
    attr[0..4].copy_from_slice(&0u32.to_ne_bytes()); // PERF_TYPE_HARDWARE
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    let (config, exclude) = match event {
        Event::Instructions => (1u64, (1u64 << 5) | (1u64 << 6)), // PERF_COUNT_HW_INSTRUCTIONS, in user mode
        Event::Cycles => (0, 1 << 6),                              // PERF_COUNT_HW_CPU_CYCLES, in user and kernel mode
    };
    attr[8..16].copy_from_slice(&config.to_ne_bytes());
    attr[32..40].copy_from_slice(&3u64.to_ne_bytes()); // PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
    let inherit = match scope {
        Scope::Thread => 0,
        Scope::Threads => (1u64 << 1) | (1u64 << 35),
        Scope::ProcessTree => 1u64 << 1,
    };
    attr[40..48].copy_from_slice(&(exclude | inherit).to_ne_bytes());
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

/// User and kernel cycles of this thread and the threads it started and that have ended, since the first call.
pub fn cycles_with_threads() -> u64 {
    read(CYCLES_THREADS.with(|f| {
        if f.get() == -2 {
            f.set(open_event(Scope::Threads, Event::Cycles));
        }
        f.get()
    }))
}

/// Cycles reported by the build's checker process.
pub fn background_cycles() -> u64 { BACKGROUND_CYCLES.get() }

pub fn set_background_cycles(value: u64) { BACKGROUND_CYCLES.set(value); }

/// The cycles of the build thread, its checker threads and its separate kernel process.
pub fn cycles_with_workers() -> u64 { cycles_with_threads() + background_cycles() }

/// Inherited instruction and cycle counters, including children that exec. Open them before starting any workers.
/// Sampling after joining them includes work performed by all of their descendants. Each takes one of the processor's
/// few counters in every thread it is inherited by, so only short-lived trees (a native compiler's) count this way.
pub struct ProcessTree(i32, i32);

impl ProcessTree {
    pub fn start() -> Self { Self(open(Scope::ProcessTree), open_event(Scope::ProcessTree, Event::Cycles)) }

    pub fn count(&self) -> Option<u64> { (self.0 >= 0).then(|| read(self.0)) }

    pub fn cycles(&self) -> Option<u64> { (self.1 >= 0).then(|| read(self.1)) }
}

impl Drop for ProcessTree {
    fn drop(&mut self) {
        for fd in [self.0, self.1] {
            if fd >= 0 { unsafe { libc::close(fd); } }
        }
    }
}

/// The user and kernel CPU time of this process, all its threads, in nanoseconds (getrusage): diagnostics beside the
/// instruction counts, which `trace.jsonl` records per unit and the speed number does not use. They take no hardware
/// counter: the build's instruction counters already use most of the processor's, and an event more makes the kernel
/// time-share them, which undercounts the instructions.
pub fn cpu_times() -> [u64; 2] {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    // SAFETY: getrusage writes the struct it is given.
    if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } != 0 {
        return [0; 2];
    }
    let nanos = |t: libc::timeval| t.tv_sec as u64 * 1_000_000_000 + t.tv_usec as u64 * 1_000;
    [nanos(usage.ru_utime), nanos(usage.ru_stime)]
}

/// [`cpu_times`] reported by the build's checker process.
pub fn background_cpu_times() -> [u64; 2] { BACKGROUND_CPU.get() }

pub fn set_background_cpu_times(value: [u64; 2]) { BACKGROUND_CPU.set(value); }

/// Instructions reported by the build's checker process, which the thread counter does not inherit: its latest total.
pub fn background() -> u64 { BACKGROUND.get() }

pub fn set_background(value: u64) { BACKGROUND.set(value); }

/// Instructions of the native compiler's tools this thread ran (opt, llc, the linker): processes of their own, which
/// the thread counter does not inherit. A total of its own, so that the checker process's reports, each its latest
/// total, do not replace it.
pub fn tools() -> u64 { TOOLS.get() }

pub fn add_tools(value: u64) { TOOLS.set(TOOLS.get() + value); }

/// The build thread, its checker threads, its separate kernel process and the native compiler's tools, without
/// [`uncharged`] spans.
pub fn count_with_workers() -> u64 { count_with_threads() + background() + tools() - UNCHARGED.get() }

/// Run `f` without charging its instructions to [`count_with_workers`]: work a machine does once per content and
/// keeps (native code compiled for a module), which a build does or skips depending on what is cached. The span is
/// measured with the counter [`count_with_workers`] subtracts it from: another counter, time-shared differently, could
/// measure more than this one grew by.
pub fn uncharged<T>(f: impl FnOnce() -> T) -> T {
    let a = count_with_threads();
    let r = f();
    UNCHARGED.set(UNCHARGED.get() + (count_with_threads() - a));
    r
}

/// Instructions retired by this thread, including environment-extension preparation. Read from the counter's user
/// page with `rdpmc` while the counter is on the processor, with a system call otherwise: the meta layer's meter reads
/// it at every switch between IR and host code.
pub fn raw() -> u64 {
    let fd = FD.with(|f| {
        if f.get() == -2 {
            let fd = open(Scope::Thread);
            f.set(fd);
            if fd >= 0 {
                // SAFETY: a read-only shared mapping of the counter's first page, its `perf_event_mmap_page`.
                let page = unsafe { libc::mmap(std::ptr::null_mut(), page_size(), libc::PROT_READ, libc::MAP_SHARED, fd, 0) };
                if page != libc::MAP_FAILED { PAGE.set(page); }
            }
        }
        f.get()
    });
    let page = PAGE.get();
    if !page.is_null() && let Some(n) = read_page(page) { return n; }
    read(fd)
}

fn page_size() -> usize { unsafe { libc::sysconf(libc::_SC_PAGESIZE) as usize } }

/// The count from a counter's user page (`struct perf_event_mmap_page`), by its sequence lock: none when the kernel
/// offers no `rdpmc` or the counter is not on the processor now.
#[cfg(target_arch = "x86_64")]
fn read_page(page: *const libc::c_void) -> Option<u64> {
    use std::ptr::read_volatile;
    use std::sync::atomic::{compiler_fence, Ordering};
    let p = page as *const u8;
    // SAFETY: the kernel keeps the page mapped and these fields at their ABI offsets: lock (8), index (12), offset (16),
    // time_enabled (24), time_running (32), capabilities (40), pmc_width (48).
    unsafe {
        loop {
            let seq = read_volatile(p.add(8) as *const u32);
            compiler_fence(Ordering::SeqCst);
            let index = read_volatile(p.add(12) as *const u32);
            let capabilities = read_volatile(p.add(40) as *const u64);
            if capabilities & (1 << 2) == 0 || index == 0 { return None; }
            let offset = read_volatile(p.add(16) as *const i64);
            let (enabled, running) = (read_volatile(p.add(24) as *const u64), read_volatile(p.add(32) as *const u64));
            let width = read_volatile(p.add(48) as *const u16) as u32;
            let (lo, hi): (u32, u32);
            std::arch::asm!("rdpmc", in("ecx") index - 1, out("eax") lo, out("edx") hi, options(nostack, nomem));
            let pmc = ((((hi as u64) << 32) | lo as u64) << (64 - width)) as i64 >> (64 - width);
            compiler_fence(Ordering::SeqCst);
            if read_volatile(p.add(8) as *const u32) == seq {
                if running < enabled { MULTIPLEXED.store(true, Ordering::Relaxed); }
                return Some((offset + pmc) as u64);
            }
        }
    }
}

#[cfg(not(target_arch = "x86_64"))]
fn read_page(_: *const libc::c_void) -> Option<u64> { None }

fn read(fd: i32) -> u64 {
    if fd < 0 {
        return 0;
    }
    // The count, the time enabled and the time running.
    let mut v = [0u64; 3];
    // Perf reads need no pthread cancellation point. The libc read wrapper otherwise enables and
    // disables cancellation on every counter read once the process has created a thread.
    // SAFETY: SYS_read writes at most 24 bytes into `v`. The x86-64 instruction clobbers rcx/r11;
    // memory remains observable to the compiler because the kernel writes through the buffer pointer.
    #[cfg(target_arch = "x86_64")]
    let n: i64 = unsafe {
        let n;
        std::arch::asm!("syscall", inlateout("rax") libc::SYS_read => n,
            in("rdi") fd as i64, in("rsi") v.as_mut_ptr(), in("rdx") 24usize,
            lateout("rcx") _, lateout("r11") _, options(nostack));
        n
    };
    #[cfg(not(target_arch = "x86_64"))]
    let n = unsafe { libc::syscall(libc::SYS_read, fd, v.as_mut_ptr(), 24usize) };
    if n != 24 { return 0; }
    if v[2] < v[1] { MULTIPLEXED.store(true, std::sync::atomic::Ordering::Relaxed); }
    v[0]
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

    /// The user page's count lies between system-call reads of the same counter around it, across yields that move
    /// the thread between processors.
    #[test]
    fn user_page_reads_match_system_call_reads() {
        if raw() == 0 { return; }
        let fd = FD.with(|f| f.get());
        assert!(!PAGE.get().is_null(), "the counter's user page");
        for i in 0..1000 {
            let before = read(fd);
            let current = raw();
            let after = read(fd);
            assert!(before <= current && current <= after, "{before} <= {current} <= {after}");
            if i % 50 == 0 { std::thread::yield_now(); }
        }
    }

    #[test]
    fn counter_reads_match_libc_across_scheduling() {
        let fd = open(Scope::Thread);
        if fd < 0 { return; }
        for i in 0..1000 {
            let mut before = [0u64; 3];
            let mut after = [0u64; 3];
            unsafe { assert_eq!(libc::syscall(libc::SYS_read, fd, before.as_mut_ptr(), 24usize), 24); }
            let current = read(fd);
            unsafe { assert_eq!(libc::syscall(libc::SYS_read, fd, after.as_mut_ptr(), 24usize), 24); }
            assert!(before[0] <= current && current <= after[0], "{before:?} <= {current} <= {after:?}");
            if i % 10 == 0 { std::thread::yield_now(); }
        }
        unsafe { libc::close(fd); }
        assert_eq!(read(-1), 0);
    }
}
