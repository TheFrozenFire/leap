//! The template of file workers over one dependency set (`leap-elab lsp-template`): a process that loads what every
//! file over the set loads before its own modules ([`LspBase`]) once, then forks a worker for each file opened over
//! it, which shares those pages with the template and its other workers copy-on-write, as the build's zygote forks
//! its lanes. A file's `lsp-worker` resolves its workspace, then connects to the template of its base
//! ([`connect`]), starting it when none runs, hands the session over to the worker forked for it and relays its
//! protocol stream.
use crate::build::lsp_env::{BaseSpec, LspBase};
use std::io::{Read, Write};
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixListener, UnixStream};
use std::time::{Duration, Instant};

/// The environment variable the watchdog gives its workers its pid in: a template ends with the watchdog.
pub(crate) const WATCHDOG: &str = "LEAP_LSP_WATCHDOG";

/// How long a template whose workers all ended waits for another before it ends.
const IDLE: Duration = Duration::from_secs(60);

/// What a template is started with: the base it loads, and the environment its workers elaborate in (the one the
/// `lsp-worker` that starts it has, which the template inherits).
#[derive(serde::Serialize, serde::Deserialize)]
struct Template {
    spec: BaseSpec,
    toolchain: Option<String>,
    src_search_path: Option<String>,
    watchdog: u32,
}

impl Template {
    /// The abstract socket the template listens at: one per watchdog and template.
    fn socket(&self) -> String {
        let key = blake3::hash(&serde_json::to_vec(self).expect("serialize a template"));
        format!("leap-lsp-template-{}-{}", self.watchdog, &key.to_hex()[..32])
    }
}

fn address(name: &str) -> SocketAddr {
    SocketAddr::from_abstract_name(name).expect("an abstract socket name")
}

/// A connection to the template of the base `spec` in this process's environment, starting the template when none
/// runs (`on_start` tells, before it loads): the stream of the worker it forks for the file.
pub(crate) fn connect(spec: BaseSpec, on_start: &mut dyn FnMut()) -> Result<UnixStream, String> {
    let watchdog: u32 = std::env::var(WATCHDOG).map_err(|_| format!("{WATCHDOG} is not set"))?.parse()
        .map_err(|e| format!("{WATCHDOG}: {e}"))?;
    let template = Template {
        spec,
        toolchain: std::env::var("LEAP_TOOLCHAIN").ok(),
        src_search_path: std::env::var("LEAN_SRC_PATH").ok(),
        watchdog,
    };
    let name = template.socket();
    if let Ok(stream) = UnixStream::connect_addr(&address(&name)) {
        return Ok(stream);
    }
    on_start();
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut child = std::process::Command::new(exe)
        .arg("lsp-template")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::inherit())
        .spawn()
        .map_err(|e| format!("start the language server's template: {e}"))?;
    child.stdin.take().expect("the template's input").write_all(&serde_json::to_vec(&template).expect("serialize a template"))
        .map_err(|e| format!("start the language server's template: {e}"))?;
    // The template listens before it loads; one that finds its socket taken leaves it to the template there.
    loop {
        if let Ok(stream) = UnixStream::connect_addr(&address(&name)) {
            // Reaped once it ends, by the process that inherits it.
            std::mem::forget(child);
            return Ok(stream);
        }
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            return UnixStream::connect_addr(&address(&name))
                .map_err(|_| format!("the language server's template ended ({status}) before it listened"));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// `lsp-template`: the template its input specifies. It listens at its socket first, so that the workers of its
/// base wait for it while it loads, then loads the base and forks a worker for each connection, until the watchdog
/// ends or no worker has run for [`IDLE`]. A base that does not load fails each connection with its error.
pub fn serve() -> i32 {
    lean_rt::obj::prepare_file_build_allocator();
    let mut input = Vec::new();
    if let Err(e) = std::io::stdin().read_to_end(&mut input) {
        eprintln!("leap-lsp-template: read the template: {e}");
        return 1;
    }
    let template: Template = match serde_json::from_slice(&input) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("leap-lsp-template: invalid template: {e}");
            return 1;
        }
    };
    let Ok(listener) = UnixListener::bind_addr(&address(&template.socket())) else { return 0 };
    let mut base = match LspBase::load(template.spec, &mut |_| {}) {
        Ok(base) => base,
        Err((_, error)) => {
            fail_connections(&listener, &error);
            return 1;
        }
    };
    base.prepare_forks();
    listener.set_nonblocking(true).expect("a nonblocking listener");
    let watchdog = template.watchdog;
    let mut workers: Vec<std::os::fd::OwnedFd> = Vec::new();
    let mut idle_since = Instant::now();
    let mut forks = 0usize;
    let mut read_parser_entries = false;
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                base.absorb_learned();
                forks += 1;
                let kernel = format!("leap-lsp-kernel-{}-{forks}", std::process::id());
                if let Err(e) = base.fork_kernel(&kernel) {
                    fail(stream, &format!("open a kernel session: {e}"));
                    continue;
                }
                match crate::build::recovery::fork_child("a file worker") {
                    crate::build::recovery::Forked::Child => {
                        drop(listener);
                        let code = match base.after_fork(&kernel) {
                            Ok(()) => super::worker::run_forked(base, stream),
                            Err(e) => {
                                fail(stream, &format!("connect to the kernel: {e}"));
                                1
                            }
                        };
                        std::process::exit(code);
                    }
                    crate::build::recovery::Forked::Parent(_, pidfd) => {
                        workers.push(pidfd);
                        if !read_parser_entries {
                            base.read_parser_entries();
                            read_parser_entries = true;
                        }
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
            Err(e) => {
                eprintln!("leap-lsp-template: accept: {e}");
                return 1;
            }
        }
        workers.retain(|w| !crate::build::recovery::exited(w));
        if !workers.is_empty() {
            idle_since = Instant::now();
        }
        if !alive(watchdog) || idle_since.elapsed() > IDLE {
            return 0;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Whether the process `pid` runs: it exists and has not ended (an ended process its parent has not reaped yet is a
/// zombie, state `Z`).
fn alive(pid: u32) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/stat"))
        .is_ok_and(|stat| stat.rsplit_once(')').is_some_and(|(_, rest)| rest.trim_start().chars().next() != Some('Z')))
}

/// Fail the connections waiting at `listener`, and those that come while the watchdog lives, with `error`: the base
/// did not load.
fn fail_connections(listener: &UnixListener, error: &str) {
    listener.set_nonblocking(true).expect("a nonblocking listener");
    let start = Instant::now();
    while start.elapsed() < IDLE {
        match listener.accept() {
            Ok((stream, _)) => fail(stream, error),
            Err(_) => std::thread::sleep(Duration::from_millis(20)),
        }
    }
}

/// Tell a worker's `lsp-worker` its session cannot open: `error`, as the first message of its stream.
fn fail(mut stream: UnixStream, error: &str) {
    let _ = crate::lsp::jsonrpc::write_message(&mut stream, &super::jsonrpc::Message::notification(
        "$/leap/templateFailed",
        serde_json::json!({ "message": error }),
    ));
}
