//! Segmentation faults. A fault in the guard below the stack its thread runs on is a stack overflow: it is reported as
//! stock Lean's runtime reports one, with the IR functions running on that thread's runtime, and the process aborts as
//! stock's does. Any other SIGSEGV, a fault anywhere else or a signal sent to the process, takes its default action, so
//! the process dies by it. With backtraces on, both also print the native backtrace, and the other fault its frames.
use std::cell::Cell;
use std::ffi::c_void;
use std::sync::atomic::{AtomicBool, Ordering};

/// Whether the handler prints native backtraces, which cost a symbolization.
static BACKTRACES: AtomicBool = AtomicBool::new(false);

/// Bytes of a runtime thread's alternate signal stack, where the handler runs when the thread's own stack is spent; room
/// for the report's backtrace.
const ALT_STACK_BYTES: usize = 1 << 20;

thread_local! {
    /// The guard `[low, high)` below the stack this thread runs on.
    static GUARD: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// The guard below the thread's own stack, for when its own fiber runs again.
    static THREAD_GUARD: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// This thread's runtime and the function naming its running IR functions.
    static FRAMES: Cell<(*const (), Option<fn(*const ()) -> String>)> = const { Cell::new((std::ptr::null(), None)) };
}

/// The IR functions running on this thread's runtime.
pub(crate) fn frames() -> String {
    let (rt, names) = FRAMES.get();
    names.map(|f| f(rt)).unwrap_or_default()
}

/// This thread runs on a fiber's stack whose guard is `guard` from now on, or (`None`) on its own.
pub(crate) fn run_on(guard: Option<(usize, usize)>) {
    GUARD.set(guard.unwrap_or_else(|| THREAD_GUARD.get()));
}

/// Report the faults of this thread as the module says, naming the frames `names(rt)` lists, with native backtraces
/// when `backtraces`. The handler is the process's; the alternate stack, the thread's own stack guard and the runtime
/// are this thread's.
pub(crate) fn install(rt: *const (), names: fn(*const ()) -> String, backtraces: bool) {
    BACKTRACES.store(backtraces, Ordering::Relaxed);
    static HANDLER: std::sync::Once = std::sync::Once::new();
    HANDLER.call_once(|| unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = handler as usize;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        libc::sigemptyset(&mut action.sa_mask);
        assert_eq!(libc::sigaction(libc::SIGSEGV, &action, std::ptr::null_mut()), 0, "installing the SIGSEGV handler");
    });
    if FRAMES.get().1.is_none() {
        unsafe {
            let alt = libc::mmap(std::ptr::null_mut(), ALT_STACK_BYTES, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0);
            assert!(alt != libc::MAP_FAILED, "reserving the alternate signal stack");
            let stack = libc::stack_t { ss_sp: alt, ss_flags: 0, ss_size: ALT_STACK_BYTES };
            assert_eq!(libc::sigaltstack(&stack, std::ptr::null_mut()), 0, "installing the alternate signal stack");
        }
        THREAD_GUARD.set(thread_guard());
        GUARD.set(THREAD_GUARD.get());
    }
    FRAMES.set((rt, Some(names)));
}

/// The guard below the calling thread's own stack: the pages below its lowest address and above it, as far as the
/// thread's guard size reaches (at least a page), since whether the guard is inside the reported stack varies.
fn thread_guard() -> (usize, usize) {
    unsafe {
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        assert_eq!(libc::pthread_getattr_np(libc::pthread_self(), &mut attr), 0, "the thread's stack");
        let (mut low, mut size, mut guard) = (std::ptr::null_mut::<c_void>(), 0usize, 0usize);
        libc::pthread_attr_getstack(&attr, &mut low, &mut size);
        libc::pthread_attr_getguardsize(&attr, &mut guard);
        libc::pthread_attr_destroy(&mut attr);
        let guard = guard.max(libc::sysconf(libc::_SC_PAGESIZE) as usize);
        (low as usize - guard, low as usize + guard)
    }
}

extern "C" fn handler(_: libc::c_int, info: *mut libc::siginfo_t, _: *mut c_void) {
    let (code, addr) = unsafe { ((*info).si_code, (*info).si_addr() as usize) };
    let (low, high) = GUARD.get();
    // A positive code is a fault the kernel raised; a signal another process sent has none.
    let backtraces = BACKTRACES.load(Ordering::Relaxed);
    if code > 0 && low <= addr && addr < high {
        let message = b"\nStack overflow detected. Aborting.\n";
        unsafe { libc::write(libc::STDERR_FILENO, message.as_ptr() as *const c_void, message.len()) };
        eprintln!("in the meta layer, in {}", frames());
        if backtraces { eprintln!("{}", std::backtrace::Backtrace::force_capture()); }
        unsafe { libc::abort() };
    }
    if backtraces && code > 0 {
        eprintln!("segmentation fault in the meta layer, in {}:\n{}", frames(), std::backtrace::Backtrace::force_capture());
    }
    unsafe {
        libc::signal(libc::SIGSEGV, libc::SIG_DFL);
        libc::raise(libc::SIGSEGV);
    }
}
