//! Files and processes: what `bv_decide` needs to run its SAT solver as stock Lean does (a temporary file for
//! the problem, the solver as a child process with piped output, the proof read back).
//!
//! A handle is an external object of kind [`K_HANDLE`] indexing [`Io::handles`]; a child process is Lean's
//! `Child` (its three handles, `Unit` when not piped, and the pid as a `UInt32` scalar). The solver's
//! instructions are counted apart from the interpreter's (a counter that follows children, from spawn to
//! exit), so that they can be reported beside the in-process count, as stock's baseline counts in-process only.
use super::string::{byte_array, mk_byte_array};
use super::sys::{io_error_msg, io_ok};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::typed::Erased;
use std::io::{BufRead, Read, Write};

pub const K_HANDLE: usize = 200;

pub enum Handle {
    /// The process's own standard input, output or error (file descriptor 0, 1 or 2).
    Std(i32),
    File(std::io::BufReader<std::fs::File>),
    Out(std::process::ChildStdout),
    Err(std::process::ChildStderr),
    In(std::process::ChildStdin),
    Closed,
}

#[derive(Default)]
pub struct Io {
    pub handles: Vec<Handle>,
    /// The current standard input, output and error streams (`IO.FS.Stream`s), once Lean code has asked for or
    /// replaced one (`IO.getStdout`, `IO.setStdout`, …).
    streams: [Option<Obj>; 3],
    pub children: Vec<(u32, std::process::Child, Counter)>,
    /// The path `IO.appPath` reports: the `lean` executable of the toolchain, next to its `cadical`.
    pub app_path: String,
    /// Instructions of child processes (the SAT solver) since the last [`Io::take_child_instructions`], and
    /// the number of runs.
    pub child_instructions: u64,
    pub child_runs: u64,
}

impl Io {
    /// Close the handles and end the processes of a declaration.
    pub fn end_declaration(&mut self) {
        for h in &mut self.handles {
            *h = Handle::Closed;
        }
        for (_, mut c, counter) in self.children.drain(..) {
            let _ = c.kill();
            let _ = c.wait();
            counter.close();
        }
    }
    pub fn take_child_instructions(&mut self) -> (u64, u64) {
        let r = (self.child_instructions, self.child_runs);
        self.child_instructions = 0;
        self.child_runs = 0;
        r
    }
}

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
    unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32 }
}
fn perf_read(fd: i32) -> u64 {
    let mut v: u64 = 0;
    if fd >= 0 {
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
    fn start() -> Counter {
        Counter { fd: perf_open(true), own_start: own_count() }
    }
    /// The children's instructions so far.
    fn children(&self) -> u64 {
        let all = perf_read(self.fd);
        let own = own_count() - self.own_start;
        all.saturating_sub(own)
    }
    fn close(self) -> u64 {
        let n = self.children();
        if self.fd >= 0 {
            unsafe { libc::close(self.fd) };
        }
        n
    }
}

/// `EST.Out.ok v`.
fn ok(v: O) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(io_ok(v)) })
}
/// `EST.Out.error` of a user error with message `e`.
fn err(e: impl std::fmt::Display) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(io_error_msg(&e.to_string())) })
}
fn handle_obj<H: Host>(rt: &mut Rt<H>, h: Handle) -> O {
    rt.io.handles.push(h);
    unsafe { alloc_external(K_HANDLE, rt.io.handles.len() - 1) }
}
fn handle<'a, H: Host>(rt: &'a mut Rt<H>, o: O) -> &'a mut Handle {
    let i = unsafe { external_data(o) };
    &mut rt.io.handles[i]
}

crate::prim! {
    pub(crate) fn app_path(rt, _w: Erased) -> Obj {
        let p = rt.io.app_path.clone();
        ok(mk_string(&p))
    }
}
crate::prim! {
    /// `IO.FS.Handle.mk (path : @&) (mode : FS.Mode) (world)`.
    pub(crate) fn handle_mk(rt, path: Ref, mode: u8, _w: Erased) -> Obj {
        let path = path.str().to_string();
        let mut oo = std::fs::OpenOptions::new();
        match mode {
            0 => oo.read(true),
            1 => oo.write(true).create(true).truncate(true),
            2 => oo.write(true).create_new(true),
            3 => oo.read(true).write(true),
            _ => oo.append(true).create(true),
        };
        match oo.open(&path) {
            Ok(f) => {
                let h = handle_obj(rt, Handle::File(std::io::BufReader::new(f)));
                ok(h)
            }
            Err(e) => err(format!("{path}: {e}")),
        }
    }
}
/// Write to the process's own standard output (`fd` 1) or error (2).
pub fn write_process(fd: i32, b: &[u8]) -> std::io::Result<()> {
    if fd == 1 { std::io::stdout().write_all(b) } else { std::io::stderr().write_all(b) }
}

fn write_bytes<H: Host>(rt: &mut Rt<H>, h: Ref, b: &[u8]) -> R<Obj> {
    let r = match handle(rt, h.raw()) {
        Handle::Std(fd @ (1 | 2)) => {
            let fd = *fd;
            H::console(rt, fd, b)
        }
        Handle::File(f) => f.get_mut().write_all(b),
        Handle::In(f) => f.write_all(b),
        _ => return err("handle not open for writing"),
    };
    match r {
        Ok(()) => ok(bx(0)),
        Err(e) => err(e),
    }
}
crate::prim! {
    pub(crate) fn put_str(rt, h: Ref, s: Ref, _w: Erased) -> Obj {
        let b = unsafe { str_bytes(s.raw()) }.to_vec();
        write_bytes(rt, h, &b)
    }
}
crate::prim! {
    pub(crate) fn write(rt, h: Ref, b: Ref, _w: Erased) -> Obj {
        let b = unsafe { byte_array(b.raw()) }.to_vec();
        write_bytes(rt, h, &b)
    }
}
crate::prim! {
    pub(crate) fn flush(rt, h: Ref, _w: Erased) -> Obj {
        let r = match handle(rt, h.raw()) {
            Handle::Std(1) => std::io::stdout().flush(),
            Handle::Std(2) => std::io::stderr().flush(),
            Handle::File(f) => f.get_mut().flush(),
            Handle::In(f) => f.flush(),
            _ => Ok(()),
        };
        match r {
            Ok(()) => ok(bx(0)),
            Err(e) => err(e),
        }
    }
}
crate::prim! {
    /// `IO.FS.Handle.read (h : @&) (n : USize)`: at most `n` bytes, empty at the end.
    pub(crate) fn read(rt, h: Ref, n: usize, _w: Erased) -> Obj {
        let mut buf = vec![0u8; n];
        let r = match handle(rt, h.raw()) {
            Handle::Std(0) => std::io::stdin().read(&mut buf),
            Handle::File(f) => f.read(&mut buf),
            Handle::Out(f) => f.read(&mut buf),
            Handle::Err(f) => f.read(&mut buf),
            _ => Ok(0),
        };
        match r {
            Ok(n) => ok(mk_byte_array(&buf[..n])),
            Err(e) => err(e),
        }
    }
}
crate::prim! {
    pub(crate) fn get_line(rt, h: Ref, _w: Erased) -> Obj {
        let mut s = Vec::new();
        let r = match handle(rt, h.raw()) {
            Handle::Std(0) => std::io::stdin().lock().read_until(b'\n', &mut s),
            Handle::File(f) => f.read_until(b'\n', &mut s),
            Handle::Out(f) => std::io::BufReader::new(f).read_until(b'\n', &mut s),
            _ => Ok(0),
        };
        match r {
            Ok(_) => ok(super::string::mk_string_bytes(&s)),
            Err(e) => err(e),
        }
    }
}
crate::prim! {
    pub(crate) fn is_tty(rt, h: Ref, _w: Erased) -> bool {
        Ok(match handle(rt, h.raw()) {
            Handle::Std(fd) => unsafe { libc::isatty(*fd) == 1 },
            _ => false,
        })
    }
}

/// The current standard stream `fd` (0 input, 1 output, 2 error): at first Lean's `IO.FS.Stream.ofHandle` of the
/// process's own, as the runtime's initial streams are.
fn std_stream<H: Host>(rt: &mut Rt<H>, fd: i32) -> R<Obj> {
    if let Some(s) = &rt.io.streams[fd as usize] {
        return Ok(s.clone());
    }
    let h = handle_obj(rt, Handle::Std(fd));
    let of_handle = rt.find_str("IO.FS.Stream.ofHandle").ok_or_else(|| crate::interp::Trap("IO.FS.Stream.ofHandle is not loaded".into()))?;
    let s = unsafe { Obj::from_raw(rt.call(of_handle, &[h as u64])? as O) };
    rt.io.streams[fd as usize] = Some(s.clone());
    Ok(s)
}

/// `IO.eprintln s`: the runtime's own messages (panics, `dbgTrace`) go to the current standard error stream, as
/// stock's `io_eprintln` sends them, so that `#eval` and `IO.FS.withIsolatedStreams` capture them.
pub fn eprintln<H: Host>(rt: &mut Rt<H>, s: &str) -> R<()> {
    let err = std_stream(rt, 2)?;
    // `IO.FS.Stream.putStr`, the stream's field 4.
    let put = err.borrow().field(4).to_owned();
    let line = mk_string(&format!("{s}\n"));
    drop(unsafe { Obj::from_raw(rt.apply(put.into_raw(), &[line, bx(0)])?) });
    Ok(())
}

/// Make `s` the standard stream `fd`; the one it replaces.
fn set_std_stream<H: Host>(rt: &mut Rt<H>, fd: i32, s: Obj) -> R<Obj> {
    let previous = std_stream(rt, fd)?;
    rt.io.streams[fd as usize] = Some(s);
    Ok(previous)
}

crate::prim! {
    pub(crate) fn get_stdin(rt, _w: Erased) -> Obj {
        std_stream(rt, 0)
    }
}
crate::prim! {
    pub(crate) fn get_stdout(rt, _w: Erased) -> Obj {
        std_stream(rt, 1)
    }
}
crate::prim! {
    pub(crate) fn get_stderr(rt, _w: Erased) -> Obj {
        std_stream(rt, 2)
    }
}
crate::prim! {
    pub(crate) fn set_stdin(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 0, s)
    }
}
crate::prim! {
    pub(crate) fn set_stdout(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 1, s)
    }
}
crate::prim! {
    pub(crate) fn set_stderr(rt, s: Obj, _w: Erased) -> Obj {
        set_std_stream(rt, 2, s)
    }
}
crate::prim! {
    /// `IO.FS.Handle.lock (h : @&) (exclusive)` and `tryLock`: no other process locks the files.
    pub(crate) fn handle_lock(rt, _h: Ref, _exclusive: u8, _w: Erased) -> Obj {
        ok(bx(0))
    }
}
crate::prim! {
    pub(crate) fn handle_unlock(rt, _h: Ref, _w: Erased) -> Obj {
        ok(bx(0))
    }
}
crate::prim! {
    pub(crate) fn create_temp_file(rt, _w: Erased) -> Obj {
        static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let dir = std::env::temp_dir();
        for _ in 0..100 {
            let k = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let p = dir.join(format!("leap-meta-{}-{k}", std::process::id()));
            if let Ok(f) = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&p) {
                let h = handle_obj(rt, Handle::File(std::io::BufReader::new(f)));
                let pair = unsafe {
                    let pr = alloc_ctor(0, 2, 0);
                    ctor_set(pr, 0, h);
                    ctor_set(pr, 1, mk_string(&p.to_string_lossy()));
                    pr
                };
                return ok(pair);
            }
        }
        err("could not create a temporary file")
    }
}
crate::prim! {
    /// `IO.FS.realPath (fname)`: the canonical absolute path (`realpath`).
    pub(crate) fn real_path(rt, fname: Obj, _w: Erased) -> Obj {
        let path = fname.borrow().str().to_string();
        match std::fs::canonicalize(&path) {
            Ok(p) => ok(mk_string(&p.to_string_lossy())),
            Err(e) => err(format!("{path}: {e}")),
        }
    }
}
crate::prim! {
    pub(crate) fn remove_file(rt, path: Ref, _w: Erased) -> Obj {
        match std::fs::remove_file(path.str()) {
            Ok(()) => ok(bx(0)),
            Err(e) => err(e),
        }
    }
}
crate::prim! {
    /// `System.FilePath.metadata`: `IO.FS.Metadata` { accessed, modified; byteSize, numLinks, type }.
    pub(crate) fn metadata(rt, path: Ref, _w: Erased) -> Obj {
        let p = path.str();
        let m = match std::fs::metadata(p) {
            Ok(m) => m,
            Err(e) => return err(format!("{p}: {e}")),
        };
        let time = |t: std::io::Result<std::time::SystemTime>| unsafe {
            let d = t.ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).unwrap_or_default();
            let st = alloc_ctor(0, 1, 4);
            ctor_set(st, 0, super::num::mk_int_i64(d.as_secs() as i64));
            *(ctor_scalar(st, 1, 0) as *mut u32) = d.subsec_nanos();
            st
        };
        unsafe {
            let md = alloc_ctor(0, 2, 17);
            ctor_set(md, 0, time(m.accessed()));
            ctor_set(md, 1, time(m.modified()));
            *(ctor_scalar(md, 2, 0) as *mut u64) = m.len();
            *(ctor_scalar(md, 2, 8) as *mut u64) = 1;
            *ctor_scalar(md, 2, 16) = if m.is_dir() { 0 } else if m.is_file() { 1 } else { 3 };
            ok(md)
        }
    }
}

crate::prim! {
    /// `IO.Process.spawn (args)`: `SpawnArgs` { stdio config; cmd, args, cwd, env; inheritEnv, setsid }.
    pub(crate) fn spawn(rt, spawn_args: Obj, _w: Erased) -> Obj {
        let sa = spawn_args.borrow().raw();
        unsafe {
            let cfg = ctor_get(sa, 0);
            let mode = |i: usize| *ctor_scalar(cfg, 0, i);
            let cmd = str_ref(ctor_get(sa, 1)).to_string();
            let args_arr = ctor_get(sa, 2);
            let args: Vec<String> = (0..array_size(args_arr)).map(|i| str_ref(array_get(args_arr, i)).to_string()).collect();
            let mut c = std::process::Command::new(&cmd);
            c.args(&args);
            let cwd = ctor_get(sa, 3);
            if !is_scalar(cwd) {
                c.current_dir(str_ref(ctor_get(cwd, 0)));
            }
            let stdio = |m: u8| match m {
                0 => std::process::Stdio::piped(),
                1 => std::process::Stdio::inherit(),
                _ => std::process::Stdio::null(),
            };
            c.stdin(stdio(mode(0))).stdout(stdio(mode(1))).stderr(stdio(mode(2)));
            let counter = Counter::start();
            let mut child = match c.spawn() {
                Ok(ch) => ch,
                Err(e) => {
                    counter.close();
                    return err(format!("{cmd}: {e}"));
                }
            };
            let pid = child.id();
            let h_in = match child.stdin.take() {
                Some(s) => handle_obj(rt, Handle::In(s)),
                None => bx(0),
            };
            let h_out = match child.stdout.take() {
                Some(s) => handle_obj(rt, Handle::Out(s)),
                None => bx(0),
            };
            let h_err = match child.stderr.take() {
                Some(s) => handle_obj(rt, Handle::Err(s)),
                None => bx(0),
            };
            rt.io.children.push((pid, child, counter));
            let ch = alloc_ctor(0, 3, 4);
            ctor_set(ch, 0, h_in);
            ctor_set(ch, 1, h_out);
            ctor_set(ch, 2, h_err);
            *(ctor_scalar(ch, 3, 0) as *mut u32) = pid;
            ok(ch)
        }
    }
}
fn child_pid(ch: Ref) -> u32 {
    unsafe { *(ctor_scalar(ch.raw(), 3, 0) as *const u32) }
}
/// The exit code Lean reports: the status, or 128 plus the signal.
fn exit_code(s: std::process::ExitStatus) -> u32 {
    use std::os::unix::process::ExitStatusExt;
    s.code().map(|c| c as u32).unwrap_or_else(|| 128 + s.signal().unwrap_or(0) as u32)
}
fn finish<H: Host>(rt: &mut Rt<H>, i: usize) {
    let (_, _, counter) = rt.io.children.swap_remove(i);
    rt.io.child_instructions += counter.close();
    rt.io.child_runs += 1;
}
crate::prim! {
    /// `Child.wait (cfg : @&) (child : @&)`.
    pub(crate) fn child_wait(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let pid = child_pid(child);
        let Some(i) = rt.io.children.iter().position(|c| c.0 == pid) else { return err("no such child process") };
        let r = rt.io.children[i].1.wait();
        finish(rt, i);
        match r {
            Ok(s) => ok(bx(exit_code(s) as usize)),
            Err(e) => err(e),
        }
    }
}
crate::prim! {
    /// `Child.tryWait (cfg : @&) (child : @&)`: `Option UInt32`.
    pub(crate) fn child_try_wait(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let pid = child_pid(child);
        let Some(i) = rt.io.children.iter().position(|c| c.0 == pid) else { return err("no such child process") };
        match rt.io.children[i].1.try_wait() {
            Ok(Some(s)) => {
                finish(rt, i);
                let some = unsafe {
                    let o = alloc_ctor(1, 1, 0);
                    ctor_set(o, 0, bx(exit_code(s) as usize));
                    o
                };
                ok(some)
            }
            Ok(None) => ok(bx(0)),
            Err(e) => err(e),
        }
    }
}
crate::prim! {
    pub(crate) fn child_kill(rt, _cfg: Ref, child: Ref, _w: Erased) -> Obj {
        let pid = child_pid(child);
        if let Some(i) = rt.io.children.iter().position(|c| c.0 == pid) {
            let _ = rt.io.children[i].1.kill();
        }
        ok(bx(0))
    }
}
crate::prim! {
    /// `Child.pid (cfg : @&) (child)`.
    pub(crate) fn child_pid_prim(rt, _cfg: Ref, child: Obj) -> u32 {
        Ok(child_pid(child.borrow()))
    }
}
crate::prim! {
    pub(crate) fn get_env(rt, name: Ref, _w: Erased) -> Obj {
        match std::env::var(name.str()) {
            Ok(v) => unsafe {
                let s = alloc_ctor(1, 1, 0);
                ctor_set(s, 0, mk_string(&v));
                Ok(Obj::from_raw(s))
            },
            Err(_) => Ok(Obj::scalar(0)),
        }
    }
}

