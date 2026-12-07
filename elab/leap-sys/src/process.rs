//! Child processes as Lean's runtime starts and ends them (`IO.Process.spawn`, `Child.wait`, `Child.kill`), and the
//! process's own exit and terminal queries.
use crate::stdio::errno;
use std::ffi::{CStr, CString};

/// How a child's standard stream is set up.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stdio {
    /// A pipe, whose other end the spawner keeps.
    Piped,
    /// The spawner's own stream.
    Inherit,
    /// `/dev/null`.
    Null,
}

/// A started child: its process id, and for each piped standard stream the spawner's end of the pipe (the write end
/// of its input, the read end of its outputs), close-on-exec.
pub struct Spawned {
    pub pid: i32,
    pub ours: [Option<i32>; 3],
}

/// A pipe whose ends close on `exec`.
fn pipe() -> Result<[i32; 2], i32> {
    let mut fds = [0i32; 2];
    // SAFETY: `pipe2` writes the two descriptors into an array of two.
    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } == -1 { Err(errno()) } else { Ok(fds) }
}

/// Close both ends of the pipes `pipes` made.
fn close_pipes(pipes: &[Option<[i32; 2]>; 3]) {
    for p in pipes.iter().flatten() {
        // SAFETY: descriptors this module made and nothing else holds.
        unsafe {
            libc::close(p[0]);
            libc::close(p[1]);
        }
    }
}

/// Start program `argv[0]` with arguments `argv` and environment `env`, executing the first of `candidates` (its
/// resolutions on the search path) that runs, in directory `cwd`, leading a session of its own with `setsid`, with its
/// standard streams set up as `stdio` says: the child, or `errno`.
pub fn spawn(argv: &[CString], env: &[CString], candidates: &[CString], cwd: Option<&CStr>, setsid: bool, stdio: [Stdio; 3]) -> Result<Spawned, i32> {
    let mut argv_p: Vec<*const libc::c_char> = argv.iter().map(|a| a.as_ptr()).collect();
    argv_p.push(std::ptr::null());
    let mut env_p: Vec<*const libc::c_char> = env.iter().map(|e| e.as_ptr()).collect();
    env_p.push(std::ptr::null());
    let mut pipes: [Option<[i32; 2]>; 3] = [None; 3];
    for (i, m) in stdio.iter().enumerate() {
        if *m == Stdio::Piped {
            match pipe() {
                Ok(p) => pipes[i] = Some(p),
                Err(e) => {
                    close_pipes(&pipes);
                    return Err(e);
                }
            }
        }
    }
    // SAFETY: the child calls only async-signal-safe functions, on C strings and descriptors made before the fork.
    let pid = unsafe { libc::fork() };
    if pid == 0 {
        // SAFETY: in the forked child, with the argument and environment vectors null-terminated above.
        unsafe { child(&argv[0], &argv_p, &env_p, candidates, cwd, setsid, stdio, &pipes) }
    }
    if pid == -1 {
        let e = errno();
        close_pipes(&pipes);
        return Err(e);
    }
    let mut ours = [None; 3];
    for (fd, p) in pipes.iter().enumerate() {
        if let Some(p) = p {
            let (theirs, mine) = if fd == 0 { (p[0], p[1]) } else { (p[1], p[0]) };
            // SAFETY: the child's end of a pipe this function made, which the parent no longer needs.
            unsafe { libc::close(theirs) };
            ours[fd] = Some(mine);
        }
    }
    Ok(Spawned { pid, ours })
}

/// The forked child: set up its standard streams, directory and session, then execute the program; it never returns.
///
/// # Safety
/// Called in the child of a `fork`, with `argv_p` and `env_p` null-terminated vectors of C strings that live.
#[allow(clippy::too_many_arguments)]
unsafe fn child(program: &CStr, argv_p: &[*const libc::c_char], env_p: &[*const libc::c_char], candidates: &[CString],
    cwd: Option<&CStr>, setsid: bool, stdio: [Stdio; 3], pipes: &[Option<[i32; 2]>; 3]) -> ! {
    // SAFETY: async-signal-safe calls on descriptors and C strings made before the fork (the caller's contract).
    unsafe {
        for (fd, m) in stdio.iter().enumerate() {
            let fd = fd as i32;
            let input = fd == 0;
            if let Some(p) = pipes[fd as usize] {
                libc::dup2(if input { p[0] } else { p[1] }, fd);
            } else if *m == Stdio::Null {
                let n = libc::open(c"/dev/null".as_ptr(), if input { libc::O_RDONLY } else { libc::O_WRONLY });
                libc::dup2(n, fd);
            }
        }
        if let Some(d) = cwd
            && libc::chdir(d.as_ptr()) < 0
        {
            child_message(&[b"could not change directory to ", d.to_bytes(), b"\n"]);
            libc::_exit(255);
        }
        if setsid {
            libc::setsid();
        }
        for c in candidates {
            libc::execve(c.as_ptr(), argv_p.as_ptr(), env_p.as_ptr());
        }
        child_message(&[b"could not execute external process '", program.to_bytes(), b"'\n"]);
        libc::_exit(255)
    }
}

/// Write `parts` to the standard error of a forked child, which must not allocate.
fn child_message(parts: &[&[u8]]) {
    for p in parts {
        // SAFETY: a write of a borrowed buffer of its length.
        unsafe { libc::write(2, p.as_ptr() as *const libc::c_void, p.len()) };
    }
}

/// Wait for child `pid` to end: its wait status, or `errno`.
pub fn wait(pid: i32) -> Result<i32, i32> {
    let mut s = 0;
    // SAFETY: `waitpid` writes the status into `s`.
    if unsafe { libc::waitpid(pid, &mut s, 0) } == -1 { Err(errno()) } else { Ok(s) }
}

/// Child `pid`'s wait status when it has ended, `None` while it runs, or `errno`.
pub fn try_wait(pid: i32) -> Result<Option<i32>, i32> {
    let mut s = 0;
    // SAFETY: `waitpid` writes the status into `s`.
    match unsafe { libc::waitpid(pid, &mut s, libc::WNOHANG) } {
        -1 => Err(errno()),
        0 => Ok(None),
        _ => Ok(Some(s)),
    }
}

/// `SIGKILL` to process `pid`, or to the process group it leads with `group`: `errno` when that fails.
pub fn kill(pid: i32, group: bool) -> Result<(), i32> {
    // SAFETY: signals to a process id, no memory involved.
    let r = unsafe { if group { libc::killpg(pid, libc::SIGKILL) } else { libc::kill(pid, libc::SIGKILL) } };
    if r == -1 { Err(errno()) } else { Ok(()) }
}

/// End child `pid` and reap it.
pub fn kill_and_reap(pid: i32) {
    let _ = kill(pid, false);
    let _ = wait(pid);
}

/// Whether descriptor `fd` is a terminal.
pub fn isatty(fd: i32) -> bool {
    // SAFETY: a query on a descriptor, no memory involved.
    unsafe { libc::isatty(fd) == 1 }
}

/// End the process at once with exit code `code`, running no exit handlers.
pub fn exit_now(code: i32) -> ! {
    // SAFETY: `_exit` takes no memory and does not return.
    unsafe { libc::_exit(code) }
}
