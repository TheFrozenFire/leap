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

/// Start program `argv[0]` with arguments `argv` and environment `env`, executing the first of `candidates` (its
/// resolutions on the search path) that runs, in directory `cwd`, leading a session of its own with `setsid`, with its
/// standard streams set up as `stdio` says: the child, or `errno`.
pub fn spawn(argv: &[CString], env: &[CString], candidates: &[CString], cwd: Option<&CStr>, setsid: bool, stdio: [Stdio; 3]) -> Result<Spawned, i32> {
    use std::os::fd::{AsRawFd, IntoRawFd};
    let mut argv_p: Vec<*const libc::c_char> = argv.iter().map(|a| a.as_ptr()).collect();
    argv_p.push(std::ptr::null());
    let mut env_p: Vec<*const libc::c_char> = env.iter().map(|e| e.as_ptr()).collect();
    env_p.push(std::ptr::null());
    let mut pipes: [Option<(std::io::PipeReader, std::io::PipeWriter)>; 3] = [None, None, None];
    let mut raw_pipes: [Option<[i32; 2]>; 3] = [None; 3];
    for (i, m) in stdio.iter().enumerate() {
        if *m == Stdio::Piped {
            let (rx, tx) = std::io::pipe().map_err(|e| e.raw_os_error().unwrap_or(libc::EMFILE))?;
            raw_pipes[i] = Some([rx.as_raw_fd(), tx.as_raw_fd()]);
            pipes[i] = Some((rx, tx));
        }
    }
    // SAFETY: the child calls only async-signal-safe functions, on C strings and descriptors made before the fork.
    let pid = unsafe { libc::fork() };
    if pid == 0 {
        child(&argv[0], &argv_p, &env_p, candidates, cwd, setsid, stdio, &raw_pipes)
    }
    if pid == -1 {
        return Err(errno());
    }
    let mut ours = [None; 3];
    for (fd, p) in pipes.into_iter().enumerate() {
        if let Some((rx, tx)) = p {
            ours[fd] = Some(if fd == 0 { drop(rx); tx.into_raw_fd() } else { drop(tx); rx.into_raw_fd() });
        }
    }
    Ok(Spawned { pid, ours })
}

/// The forked child: set up its standard streams, directory and session, then execute the program; it never returns.
#[allow(clippy::too_many_arguments)]
fn child(program: &CStr, argv_p: &[*const libc::c_char], env_p: &[*const libc::c_char], candidates: &[CString],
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

fn waitpid_flags(pid: i32, flags: i32) -> Result<Option<i32>, i32> {
    let mut s = 0;
    // SAFETY: `waitpid` writes the status into `s`.
    match unsafe { libc::waitpid(pid, &mut s, flags) } {
        -1 => Err(errno()),
        0 => Ok(None),
        _ => Ok(Some(s)),
    }
}

/// Wait for child `pid` to end: its wait status, or `errno`.
pub fn wait(pid: i32) -> Result<i32, i32> {
    waitpid_flags(pid, 0).map(|s| s.unwrap_or(0))
}

/// Child `pid`'s wait status when it has ended, `None` while it runs, or `errno`.
pub fn try_wait(pid: i32) -> Result<Option<i32>, i32> {
    waitpid_flags(pid, libc::WNOHANG)
}

/// Duplicate descriptor `oldfd` onto `newfd`.
pub fn dup2(oldfd: i32, newfd: i32) -> Result<(), i32> {
    // SAFETY: POSIX `dup2` operates only on integer file descriptors.
    if unsafe { libc::dup2(oldfd, newfd) } < 0 { Err(errno()) } else { Ok(()) }
}

/// Ask Linux to terminate this child with `SIGKILL` if `parent` dies; returns `false` if `prctl` failed or `parent` already died.
pub fn set_pdeathsig_kill(parent: libc::pid_t) -> bool {
    #[cfg(target_os = "linux")]
    // SAFETY: `prctl(PR_SET_PDEATHSIG)` and `getppid` are async-signal-safe and touch no memory.
    unsafe {
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) == 0 && libc::getppid() == parent
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = parent;
        true
    }
}

fn configure_child_cmd(cmd: &mut std::process::Command, new_pgrp: bool) {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let parent = std::process::id() as libc::pid_t;
        // SAFETY: the hook runs only async-signal-safe `setpgid`, `prctl`, `getppid`, and `_exit`.
        unsafe {
            cmd.pre_exec(move || {
                if new_pgrp && libc::setpgid(0, 0) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                #[cfg(target_os = "linux")]
                {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        libc::_exit(1);
                    }
                }
                #[cfg(not(target_os = "linux"))]
                let _ = parent;
                Ok(())
            });
        }
    }
    #[cfg(not(unix))]
    let _ = (cmd, new_pgrp);
}

/// Configure `cmd` so Linux sends `SIGKILL` to the spawned child if the calling parent exits.
pub fn die_with_parent_cmd(cmd: &mut std::process::Command) {
    configure_child_cmd(cmd, false);
}

/// Configure `cmd` to lead its own process group and die with `SIGKILL` if the calling parent exits.
pub fn managed_child_cmd(cmd: &mut std::process::Command) {
    configure_child_cmd(cmd, true);
}

/// Poll `fd` for readability up to `timeout_ms` milliseconds (-1 waits forever); returns `Ok(true)` if ready,
/// `Ok(false)` on timeout, or `Err(io::Error)` on failure (including `EINTR`).
pub fn poll_read(fd: i32, timeout_ms: i32) -> std::io::Result<bool> {
    let mut pfd = libc::pollfd { fd, events: libc::POLLIN, revents: 0 };
    // SAFETY: `poll` reads and updates the single `pollfd` on the stack.
    let rc = unsafe { libc::poll(&mut pfd, 1, timeout_ms) };
    if rc < 0 { Err(std::io::Error::last_os_error()) } else { Ok(rc > 0) }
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
