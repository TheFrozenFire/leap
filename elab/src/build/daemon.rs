#![forbid(unsafe_code)]
//! Persistent warm build daemon (`leap-elab build-daemon`) for incremental `leap build`.
//!
//! Two-tier process hierarchy:
//! - Tier 1 (`BuildDaemon`): loads the base dependency set (toolchain or toolchain + Mathlib) once,
//!   compiles dependency parser entries, builds shared image caches, and listens on a per-spec private
//!   Unix domain socket (`0o700` user-owned directory) until idle for [`IDLE`].
//! - Tier 2 (`PrefixHolder`): forked from Tier 1 for the active workspace, registers the workspace
//!   layout, warms common module settings and scoped extension states, and restores the cached
//!   workspace prefix modules needed by uncached targets.
//! - Tier 3 (`BuildRunner`): forked from `PrefixHolder` for a single build invocation, sharing the
//!   installed prefix and its frozen kernel worker copy-on-write, then running the standard `Zygote`
//!   + parallel lanes pipeline for the uncached modules.
use super::artifacts::Artifacts;
use super::checkpoint::{self, Held};
use super::deps::{DependencySet, SetModuleData};
use super::driver::{
    self, Cx, DAEMON_STALE_PREFIX, DependencyImage, Lent, SET_DATA, SET_PARTIAL_AXIOMS,
    deps_snapshot, install_dependencies_from_path, renamed_stock, start_prepare_dependencies,
    visible_renames, warm_zygote_workspace_settings,
};
use super::layout::Layout;
use super::plan::Plan;
use super::recovery::{self, Forked};
use super::user_cache::UserCache;
use crate::artifact::{Artifact, Hash};
use crate::elab::lean_meta;
use crate::name::Name;
use crate::parse::parsers::{Parsers, Src};
use crate::parse::state::Export as ParserExport;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, HashMap};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// How long an idle build daemon waits with no requests before exiting cleanly.
const IDLE: Duration = Duration::from_secs(180);

/// Maximum uncached modules that share `PrefixHolder`'s kernel worker via `ForkProxy`; larger rebuilds
/// start a dedicated `BuildKernel` in `BuildRunner` so kernel restaging and dep-image caching run normally.
const FORK_PROXY_UNCACHED_LIMIT: usize = 32;

const CMD_PROBE: u8 = b'P';
const CMD_BUILD: u8 = b'B';

/// Identity of a Tier 1 `BuildDaemon`. Any difference produces a distinct private Unix socket.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct DaemonSpec {
    pub(crate) build_id: String,
    pub(crate) exe: PathBuf,
    pub(crate) cache_dir: PathBuf,
    pub(crate) base_dir: PathBuf,
    pub(crate) base_key: Hash,
    pub(crate) toolchain: Option<String>,
    pub(crate) native_mode: Option<String>,
    pub(crate) src_search_path: Option<String>,
    pub(crate) build_cache: Option<String>,
    pub(crate) elab_sync: Option<String>,
    /// Canonical effective resource-limits fingerprint (effective cgroup memory/CPU limits and
    /// allowed CPU mask; pinned to the leaf cgroup path when the leaf itself carries a finite cap),
    /// so callers under distinct resource limits never share a daemon while callers in separate
    /// uncapped scopes with identical limits reuse one warm daemon.
    pub(crate) cgroup: Option<String>,
    pub(crate) natives: BTreeMap<String, PathBuf>,
    pub(crate) native_keys: BTreeMap<String, String>,
    pub(crate) precompiled: Vec<String>,
}

fn parse_cgroup_v2_rel(proc_cgroup: &str) -> Option<&str> {
    proc_cgroup
        .lines()
        .find_map(|line| line.strip_prefix("0::"))
        .map(str::trim)
}

fn parse_u64_limit(text: &str) -> Option<u64> {
    let s = text.trim();
    if s == "max" || s.is_empty() {
        None
    } else {
        s.parse::<u64>().ok()
    }
}

fn parse_cpu_max(text: &str) -> Option<(u64, u64)> {
    let mut parts = text.split_whitespace();
    let quota = parts.next()?;
    let period = parts.next()?;
    if quota == "max" {
        return None;
    }
    Some((quota.parse::<u64>().ok()?, period.parse::<u64>().ok()?))
}

fn read_cpus_allowed(proc_status: &str) -> Option<String> {
    proc_status
        .lines()
        .find_map(|line| line.strip_prefix("Cpus_allowed_list:"))
        .map(|s| s.trim().to_owned())
}

fn effective_resource_limits_from(
    proc_cgroup: Option<&str>,
    cgroup_root: &Path,
    proc_status: Option<&str>,
) -> Option<String> {
    let raw = proc_cgroup?.trim();
    let Some(rel) = parse_cgroup_v2_rel(raw) else {
        return Some(raw.to_owned());
    };
    let rel_trimmed = rel.trim_start_matches('/');
    let leaf_dir = if rel_trimmed.is_empty() {
        cgroup_root.to_path_buf()
    } else {
        cgroup_root.join(rel_trimmed)
    };
    if !leaf_dir.is_dir() {
        return Some(raw.to_owned());
    }

    let mut mem_max: Option<u64> = None;
    let mut mem_high: Option<u64> = None;
    let mut swap_max: Option<u64> = None;
    let mut cpu_caps: Vec<(u64, u64)> = Vec::new();
    let mut leaf_capped = false;

    let mut cur = leaf_dir.as_path();
    let mut is_leaf = true;
    loop {
        if let Ok(s) = std::fs::read_to_string(cur.join("memory.max"))
            && let Some(v) = parse_u64_limit(&s)
        {
            mem_max = Some(mem_max.map_or(v, |m| m.min(v)));
            if is_leaf {
                leaf_capped = true;
            }
        }
        if let Ok(s) = std::fs::read_to_string(cur.join("memory.high"))
            && let Some(v) = parse_u64_limit(&s)
        {
            mem_high = Some(mem_high.map_or(v, |m| m.min(v)));
            if is_leaf {
                leaf_capped = true;
            }
        }
        if let Ok(s) = std::fs::read_to_string(cur.join("memory.swap.max"))
            && let Some(v) = parse_u64_limit(&s)
        {
            swap_max = Some(swap_max.map_or(v, |m| m.min(v)));
        }
        if let Ok(s) = std::fs::read_to_string(cur.join("cpu.max"))
            && let Some((q, p)) = parse_cpu_max(&s)
        {
            cpu_caps.push((q, p));
            if is_leaf {
                leaf_capped = true;
            }
        }
        is_leaf = false;
        if cur == cgroup_root {
            break;
        }
        match cur.parent() {
            Some(parent) if parent.starts_with(cgroup_root) => cur = parent,
            _ => break,
        }
    }

    let cpuset = std::fs::read_to_string(leaf_dir.join("cpuset.cpus.effective"))
        .ok()
        .map(|s| s.trim().to_owned())
        .unwrap_or_default();
    let cpus_allowed = proc_status.and_then(read_cpus_allowed).unwrap_or_default();
    let fmt_opt = |v: Option<u64>| v.map_or_else(|| "max".to_owned(), |n| n.to_string());
    let cpu_str: String = if cpu_caps.is_empty() {
        "max".to_owned()
    } else {
        cpu_caps
            .iter()
            .map(|(q, p)| format!("{q}/{p}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let mut out = format!(
        "mem_max={};mem_high={};swap_max={};cpu_max={};cpuset={};cpus_allowed={}",
        fmt_opt(mem_max),
        fmt_opt(mem_high),
        fmt_opt(swap_max),
        cpu_str,
        cpuset,
        cpus_allowed,
    );
    if leaf_capped {
        out.push_str(";leaf=");
        out.push_str(rel);
    }
    Some(out)
}

/// Compute the invoking process's effective resource-limits fingerprint for [`DaemonSpec::cgroup`].
pub(crate) fn effective_resource_limits() -> Option<String> {
    let proc_cgroup = std::fs::read_to_string("/proc/self/cgroup").ok();
    let proc_status = std::fs::read_to_string("/proc/self/status").ok();
    effective_resource_limits_from(
        proc_cgroup.as_deref(),
        Path::new("/sys/fs/cgroup"),
        proc_status.as_deref(),
    )
}

/// Ensure `dir` exists as a real (non-symlink) directory owned by `uid` with mode `0o700` (no group/other access),
/// preventing other local users from connecting to or squatting on the daemon's Unix domain socket.
fn ensure_private_socket_dir(dir: &Path, uid: u32) -> Result<(), String> {
    match std::fs::symlink_metadata(dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let mut builder = std::fs::DirBuilder::new();
            builder.recursive(true).mode(0o700);
            builder
                .create(dir)
                .map_err(|e| format!("create daemon socket dir {}: {e}", dir.display()))?;
            let _ = std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700));
        }
        Err(e) => return Err(format!("stat daemon socket dir {}: {e}", dir.display())),
        Ok(_) => {}
    }
    let meta = std::fs::symlink_metadata(dir)
        .map_err(|e| format!("stat daemon socket dir {}: {e}", dir.display()))?;
    if !meta.file_type().is_dir() {
        return Err(format!("daemon socket dir {} is not a directory", dir.display()));
    }
    if meta.uid() != uid {
        return Err(format!(
            "daemon socket dir {} is owned by uid {}, expected {}",
            dir.display(),
            meta.uid(),
            uid
        ));
    }
    if meta.mode() & 0o077 != 0 {
        return Err(format!(
            "daemon socket dir {} has unsafe permissions {:o} (expected 0700)",
            dir.display(),
            meta.mode() & 0o7777
        ));
    }
    Ok(())
}

impl DaemonSpec {
    fn socket_hash(&self) -> String {
        let bytes = serde_json::to_vec(self).expect("serialize DaemonSpec");
        let digest = blake3::hash(&bytes);
        digest.to_hex()[..24].to_owned()
    }

    /// Return `(socket_path, lock_path)` inside a `0o700` directory owned by the invoking user,
    /// staying within Linux's 108-byte `sun_path` limit.
    fn socket_paths(&self) -> Result<(PathBuf, PathBuf), String> {
        const MAX_SUN_PATH: usize = 100;
        let uid = leap_sys::process::effective_uid();
        let hash = self.socket_hash();
        let sock_name = format!("{hash}.sock");
        let lock_name = format!("{hash}.lock");

        let primary_dir = self.cache_dir.join("d");
        let primary_sock = primary_dir.join(&sock_name);
        if primary_sock.as_os_str().len() <= MAX_SUN_PATH {
            ensure_private_socket_dir(&primary_dir, uid)?;
            return Ok((primary_sock, primary_dir.join(&lock_name)));
        }

        if let Some(xdg) = std::env::var_os("XDG_RUNTIME_DIR")
            && !xdg.is_empty()
        {
            let xdg_dir = PathBuf::from(xdg).join("leap-d");
            let xdg_sock = xdg_dir.join(&sock_name);
            if xdg_sock.as_os_str().len() <= MAX_SUN_PATH {
                ensure_private_socket_dir(&xdg_dir, uid)?;
                return Ok((xdg_sock, xdg_dir.join(&lock_name)));
            }
        }

        let fallback_dir = PathBuf::from(format!("/tmp/leap-d-{uid}"));
        ensure_private_socket_dir(&fallback_dir, uid)?;
        Ok((fallback_dir.join(&sock_name), fallback_dir.join(&lock_name)))
    }
}

/// One workspace module already validated by the invoking CLI's `cached_prefix` pass
/// (exact `.lean` source hash, direct-import effective hashes, exact `.oleap` header/manifest,
/// and `reads`/`missing_reads`/`stock_files`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct PreverifiedHit {
    pub(crate) module: String,
    pub(crate) artifact: Hash,
    pub(crate) public_hash: Hash,
    pub(crate) kernel_hash: Option<Hash>,
    pub(crate) is_stand_in: bool,
    pub(crate) messages: String,
}

/// One `leap build` invocation submitted to `BuildDaemon`.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct BuildRequest {
    pub(crate) plan_path: PathBuf,
    pub(crate) out_dir: PathBuf,
    pub(crate) log_path: PathBuf,
    pub(crate) cwd: PathBuf,
    pub(crate) targets: Vec<String>,
    pub(crate) jobs: Option<usize>,
    /// Full caller environment as raw OS byte pairs (sent only over the in-memory Unix socket;
    /// never persisted to disk or logged).
    pub(crate) env: Vec<(Vec<u8>, Vec<u8>)>,
    /// Exact-manifest workspace cache hits already validated by the invoking CLI for this build.
    pub(crate) preverified_hits: Vec<PreverifiedHit>,
}

impl std::fmt::Debug for BuildRequest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BuildRequest")
            .field("plan_path", &self.plan_path)
            .field("out_dir", &self.out_dir)
            .field("log_path", &self.log_path)
            .field("cwd", &self.cwd)
            .field("targets", &self.targets)
            .field("jobs", &self.jobs)
            .field("env", &format_args!("<{} vars>", self.env.len()))
            .field("preverified_hits", &self.preverified_hits.len())
            .finish()
    }
}

/// Capture the caller's full OS environment as raw byte pairs, stripping build-lane coordination
/// variables (`recovery::LANE_VARIABLES`) just as a direct `leap-elab build` subprocess does.
pub(crate) fn capture_caller_env() -> Vec<(Vec<u8>, Vec<u8>)> {
    use std::os::unix::ffi::OsStrExt;
    let mut out = Vec::new();
    for (k, v) in std::env::vars_os() {
        if recovery::LANE_VARIABLES.iter().any(|&lane| k == std::ffi::OsStr::new(lane)) {
            continue;
        }
        out.push((k.as_bytes().to_vec(), v.as_bytes().to_vec()));
    }
    out
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
enum BuildResponse {
    Exit(i32),
    Error(String),
}

/// Client handle to an in-flight daemon build. Dropping it disconnects the socket, which signals the
/// daemon to kill the active build runner's process group immediately.
pub(crate) struct Submission {
    stream: UnixStream,
}

impl Submission {
    /// Poll up to `timeout_ms` for the build's final exit code. Wakes immediately when the daemon writes
    /// its reply; returns `Ok(None)` on timeout.
    pub(crate) fn poll_exit(&mut self, timeout_ms: i32) -> Result<Option<Result<i32, String>>, String> {
        let ready = match leap_sys::process::poll_read(self.stream.as_raw_fd(), timeout_ms) {
            Ok(ready) => ready,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => return Ok(None),
            Err(e) => return Err(format!("poll build daemon: {e}")),
        };
        if !ready {
            return Ok(None);
        }
        let _ = self.stream.set_nonblocking(false);
        match read_frame::<BuildResponse>(&mut self.stream) {
            Ok(BuildResponse::Exit(code)) => Ok(Some(Ok(code))),
            Ok(BuildResponse::Error(msg)) => Ok(Some(Err(msg))),
            Err(e) => Err(format!("read build daemon response: {e}")),
        }
    }
}

fn probe(sock_path: &Path) -> bool {
    let Ok(mut stream) = UnixStream::connect(sock_path) else { return false };
    let _ = stream.write_all(&[CMD_PROBE]);
    true
}

fn write_frame<T: serde::Serialize>(w: &mut impl Write, val: &T) -> std::io::Result<()> {
    let bytes = bincode::serialize(val).expect("serialize daemon frame");
    w.write_all(&(bytes.len() as u32).to_le_bytes())?;
    w.write_all(&bytes)?;
    w.flush()
}

fn read_frame<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> std::io::Result<T> {
    let mut len_buf = [0u8; 4];
    r.read_exact(&mut len_buf)?;
    let len = u32::from_le_bytes(len_buf) as usize;
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    bincode::deserialize(&buf).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

/// Ensure the `BuildDaemon` matching `spec` is running, then submit `req` to it.
/// If the daemon exits right at the idle boundary between `probe` and `connect`, retry
/// connecting once (before any `CMD_BUILD` byte is sent, so a started build is never replayed).
pub(crate) fn submit(spec: DaemonSpec, req: &BuildRequest) -> Result<Submission, String> {
    let mut stream = None;
    for attempt in 0..2 {
        let sock_path = ensure_daemon(&spec)?;
        match UnixStream::connect(&sock_path) {
            Ok(s) => {
                stream = Some(s);
                break;
            }
            Err(e)
                if attempt == 0
                    && matches!(
                        e.kind(),
                        std::io::ErrorKind::ConnectionRefused | std::io::ErrorKind::NotFound
                    ) =>
            {
                continue;
            }
            Err(e) => return Err(format!("connect to build daemon: {e}")),
        }
    }
    let mut stream = stream.expect("connected daemon stream");
    stream.write_all(&[CMD_BUILD]).map_err(|e| format!("send build command: {e}"))?;
    write_frame(&mut stream, req).map_err(|e| format!("send build request: {e}"))?;
    Ok(Submission { stream })
}

fn ensure_daemon(spec: &DaemonSpec) -> Result<PathBuf, String> {
    let (sock_path, _) = spec.socket_paths()?;
    if probe(&sock_path) {
        return Ok(sock_path);
    }
    let _ = std::fs::create_dir_all(&spec.cache_dir);
    let mut cmd = std::process::Command::new(&spec.exe);
    for v in recovery::LANE_VARIABLES {
        cmd.env_remove(v);
    }
    cmd.arg("build-daemon")
        .current_dir(&spec.cache_dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    leap_sys::process::detached_cmd(&mut cmd);
    match &spec.toolchain {
        Some(tc) => { cmd.env("LEAP_TOOLCHAIN", tc).env_remove("LEAP_LEAN_PATH"); }
        None => { cmd.env_remove("LEAP_TOOLCHAIN"); }
    }
    match &spec.native_mode {
        Some(native) => { cmd.env("LEAP_NATIVE", native); }
        None => { cmd.env_remove("LEAP_NATIVE"); }
    }
    match &spec.src_search_path {
        Some(src) => { cmd.env("LEAN_SRC_PATH", src); }
        None => { cmd.env_remove("LEAN_SRC_PATH"); }
    }
    match &spec.build_cache {
        Some(bc) => { cmd.env("LEAP_BUILD_CACHE", bc); }
        None => { cmd.env_remove("LEAP_BUILD_CACHE"); }
    }
    match &spec.elab_sync {
        Some(es) => { cmd.env("LEAP_ELAB_SYNC", es); }
        None => { cmd.env_remove("LEAP_ELAB_SYNC"); }
    }
    let mut child = cmd.spawn().map_err(|e| format!("start build daemon: {e}"))?;
    {
        let mut stdin = child.stdin.take().expect("daemon stdin");
        let payload = serde_json::to_vec(spec).expect("serialize DaemonSpec");
        stdin.write_all(&payload).map_err(|e| format!("write build daemon spec: {e}"))?;
    }
    loop {
        if probe(&sock_path) {
            std::mem::forget(child);
            return Ok(sock_path);
        }
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            if probe(&sock_path) {
                return Ok(sock_path);
            }
            return Err(format!("build daemon exited ({status}) before listening"));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

/// Owned temporary working directory removed when Tier 1 exits (leaked in forked children).
struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Preloaded base dependency set held by Tier 1 (`BuildDaemon`) across workspace builds.
struct BuildBase {
    cx: Cx,
    set: DependencySet,
    base_key: Hash,
    cache_source: PathBuf,
    work_dir: WorkDir,
    deps_lease: super::cache::Lease,
    kernel_image: DependencyImage,
    #[allow(dead_code)]
    set_reader_lease: Option<std::fs::File>,
}

fn base_layout(base: &DependencySet) -> Layout {
    let names: Vec<String> = base.names().map(String::from).collect();
    let deps = names.len();
    Layout {
        imports: base.imports(),
        stock: vec![usize::MAX; deps],
        files: vec![PathBuf::new(); deps],
        module: vec![false; deps],
        deps,
        dep_end: deps,
        unbuildable: FxHashMap::default(),
        sourceless: vec![false; deps],
        oleans: vec![None; deps],
        names,
    }
}

impl BuildBase {
    fn load(spec: &DaemonSpec) -> Result<Self, String> {
        crate::instr::disable();
        if !spec.natives.is_empty() {
            lean_meta::precompiled::set_natives(spec.natives.clone());
        }
        if !spec.precompiled.is_empty() {
            lean_meta::precompiled::set_precompiled(spec.precompiled.iter().cloned());
        }
        let set_reader_lease = super::deps::acquire_reader_lease(&spec.base_dir);
        let set = DependencySet::load(&spec.base_dir);
        let base_key = set.key();
        if base_key != spec.base_key {
            return Err(format!(
                "base dependency set {} changed before daemon loaded",
                spec.base_dir.display()
            ));
        }
        let work_dir = spec.cache_dir.join("daemon").join(format!("base-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work_dir);
        let deps_dir = work_dir.join("deps");
        std::fs::create_dir_all(&deps_dir).map_err(|e| format!("create daemon dir: {e}"))?;
        let cache_source = spec.cache_dir.clone();
        let snap = deps_dir.join("snap");
        let deps_lease = deps_snapshot(&set, &snap, &cache_source);

        let partial_axioms = bincode::deserialize(
            &std::fs::read(snap.join(SET_PARTIAL_AXIOMS)).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let layout = base_layout(&set);
        let mut artifacts = Artifacts::new(work_dir.join("artifacts"), &set, &layout, partial_axioms);
        let set_data: Vec<SetModuleData> = crate::json::from_slice_deep(
            &std::fs::read(snap.join(SET_DATA)).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let images: Vec<(String, lean_meta::DependencyImage)> = set
            .modules
            .iter()
            .zip(&set_data)
            .map(|(m, d)| {
                (
                    m.header.module.clone(),
                    lean_meta::DependencyImage {
                        path: m.path.clone(),
                        hash: m.hash,
                        header: m.header.clone(),
                        directory: m.directory.clone(),
                        is_module: d.is_module(),
                    },
                )
            })
            .collect();
        let all_base_names: Vec<String> = set.names().map(str::to_owned).collect();
        let startup: Vec<String> = lean_meta::STOCK_STARTUP_ROOTS.iter().map(|s| (*s).to_owned()).collect();
        lean_meta::set_build_imports(&all_base_names, startup, &[], images);

        let mut m = crate::load_with_artifacts(
            snap.to_str().expect("UTF-8 snap path"),
            &set.dir.join("artifacts"),
        );
        let set_renames: FxHashMap<u32, Vec<(Name, Name)>> = super::deps::renames(&set_data, &mut m.st.names)
            .into_iter()
            .enumerate()
            .filter(|(_, pairs)| !pairs.is_empty())
            .map(|(k, pairs)| (k as u32, pairs))
            .collect();
        let set_renamed = visible_renames(&set_renames, |_| true);
        let set_renamed_stock = renamed_stock(&set_renames);
        let modules = crate::modules::Modules::load_cached(&snap, &mut m.st.names, &m.env);
        let kernel_prep = start_prepare_dependencies(&mut artifacts, &modules, &set, &cache_source);
        m.modules = Some(modules);
        m.info.cache_views(&snap);

        let first_export_name = m.st.names.len();
        let parse_path = set.dir.join(super::deps::BUILTIN_PARSER);
        let export_plan = bincode::serialize(&("plan-v1", base_key)).expect("daemon parser plan");
        let export_key = super::cache::parser_plan(&parse_path, &export_plan);
        let plan_cache = snap.join(format!("parser-plan-{export_key}.bin"));
        let mut pexport = crate::parse::cache::load_export(&plan_cache, &mut m.st.names).unwrap_or_else(|| {
            let mut export = ParserExport::load(
                parse_path.to_str().expect("builtin parser path"),
                &mut m.st.names,
            );
            let pairs: Vec<_> = set_renamed.iter().map(|(&a, &b)| (a, b)).collect();
            export.builtin = super::equiv::RecordRenaming::new(&m.st.names, &pairs)
                .apply(std::mem::take(&mut export.builtin));
            for (name, module) in set.parser_modules(&mut m.st.names) {
                export.add(name, module);
            }
            crate::parse::cache::save_export(&plan_cache, &m.st.names, first_export_name, export)
        });
        pexport.omit_empty_dependencies(&layout.names[..layout.deps]);

        let first_base_parser_name = m.st.names.len();
        let base_parser_key = super::cache::parsers(export_key.as_bytes(), b"plan-base-v1", &[]);
        let base_parser_cache = snap.join(format!("parsers-base-{base_parser_key}.bin"));
        let ps = crate::parse::cache::load(&base_parser_cache, &mut m.st).unwrap_or_else(|| {
            let mut tables = crate::parse::parsers::PlainStore {
                st: &mut m.st,
                env: &m.env,
                ns: &crate::parse::parsers::TopScope,
            };
            let mut src = Src::new(&mut tables, None);
            let mut ps = Parsers::new(&mut src, &pexport);
            ps.dependencies(&pexport);
            crate::parse::cache::save(&base_parser_cache, &m.st, first_base_parser_name, ps)
        });

        let mut e = crate::elab::Elab::new(m);
        for data in &set_data {
            e.restore_recursion(&data.recursion);
        }
        drop(set_data);
        lean_meta::preload::<crate::meta::Meta>();

        let mut cx = Cx {
            e,
            ps: Lent::new(ps),
            parser_boot: None,
            export: pexport,
            unloaded: None,
            reference: None,
            set_renamed,
            set_renamed_stock,
            renamed: FxHashMap::default(),
            stock_ir_heads: FxHashMap::default(),
            stock_oleans: FxHashMap::default(),
            stock_auxiliaries: FxHashMap::default(),
            out: work_dir.clone(),
            artifacts,
        };
        {
            let aliases = lean_meta::parser::registered_aliases(&mut cx.e)
                .map_err(|e| format!("startup parser aliases: {e}"))?;
            cx.ps.import_aliases(aliases);
            let mut src = Src::new(&mut cx.e, None);
            cx.ps.compile_modules(&mut src, &cx.export);
        }
        let kernel_image = kernel_prep.finish();

        Ok(BuildBase {
            cx,
            set,
            base_key,
            cache_source,
            work_dir: WorkDir(work_dir),
            deps_lease,
            kernel_image,
            set_reader_lease,
        })
    }

    fn prepare_forks(&mut self) {
        let cx = &mut self.cx;
        lean_meta::freeze_import_layers();
        lean_meta::build_image_caches(&mut cx.e);
        cx.e.m.info.prepare_for_fork(&cx.e.m.st.names);
        let key = crate::artifact::hex(&self.base_key);
        let persisted = lean_meta::load_persisted_learned(&key);
        if !persisted.is_empty() {
            let _ = lean_meta::absorb_learned(&mut cx.e, &persisted, &[]);
        }
        if let Some(m) = cx.e.m.modules.as_mut() {
            m.clear_closures();
        }
        {
            let info = &mut cx.e.m.info;
            info.red = Default::default();
            info.default_instances = Default::default();
            info.custom_eliminators = Default::default();
            info.ext_theorems = Default::default();
            info.congr_thms = Default::default();
            info.refl_lemmas = Default::default();
            info.monotone_lemmas = Default::default();
            info.unification_hints = Default::default();
            info.match_patterns = Default::default();
            info.coes = Default::default();
            info.aliases = Default::default();
            info.namespaces = Default::default();
            info.eqns = Default::default();
            info.scoped_instances = Default::default();
            info.inst_view = Default::default();
            info.entry_rank = Default::default();
        }
        cx.artifacts.trim_for_template();
        lean_meta::release_image_pages(&mut cx.e);
        cx.e.m.env.release_mapped_pages();
        cx.e.m.st.ex.release_file_pages();
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
    }
}

fn apply_plan_natives_and_precompiled(
    resolved: &super::plan::ResolvedNatives,
    settings: &HashMap<String, Box<serde_json::value::RawValue>>,
) {
    if !resolved.files.is_empty() {
        lean_meta::precompiled::set_natives(resolved.files.clone());
    }
    #[derive(serde::Deserialize)]
    struct Precompile { precompile: bool }
    let precompiled: Vec<String> = settings
        .iter()
        .filter(|(m, row)| {
            !resolved.unverified_modules.contains(m.as_str())
                && serde_json::from_str::<Precompile>(row.get())
                    .expect("a resolved module's precompile flag")
                    .precompile
        })
        .map(|(m, _)| m.clone())
        .collect();
    if !precompiled.is_empty() {
        lean_meta::precompiled::set_precompiled(precompiled);
    }
}

fn workspace_natives_fingerprint(
    resolved: &super::plan::ResolvedNatives,
    set: &DependencySet,
) -> Hash {
    let base_names: FxHashSet<&str> = set.names().collect();
    let mut entries: Vec<(&str, &Path, Option<&str>)> = resolved
        .files
        .iter()
        .filter(|(m, _)| !base_names.contains(m.as_str()))
        .map(|(m, p)| (m.as_str(), p.as_path(), resolved.fingerprints.get(m).map(String::as_str)))
        .collect();
    entries.sort_unstable_by_key(|(m, _, _)| *m);
    let mut unv: Vec<&str> = resolved
        .unverified_modules
        .iter()
        .filter(|m| !base_names.contains(m.as_str()))
        .map(String::as_str)
        .collect();
    unv.sort_unstable();
    let mut h = blake3::Hasher::new();
    for (m, p, fp) in entries {
        h.update(m.as_bytes()).update(b"\0");
        h.update(p.as_os_str().as_encoded_bytes()).update(b"\0");
        if let Some(fp) = fp {
            h.update(fp.as_bytes());
        }
        h.update(b"\0");
    }
    h.update(b"|unv|");
    for m in unv {
        h.update(m.as_bytes()).update(b"\0");
    }
    *h.finalize().as_bytes()
}

/// Content hash of the workspace module graph structure that `PrefixHolder` registers in `Modules` and `Kernel`.
fn layout_fingerprint(layout: &Layout) -> Hash {
    let bytes = bincode::serialize(&(
        &layout.names,
        &layout.imports,
        &layout.module,
        layout.deps,
        layout.dep_end,
    ))
    .expect("serialize layout fingerprint");
    *blake3::hash(&bytes).as_bytes()
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
struct RegisteredModule {
    name: String,
    /// Direct imports in the holder's index space (`(holder_idx, flags)`).
    imports: Vec<(usize, String)>,
    is_module: bool,
    file: PathBuf,
    olean: Option<PathBuf>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
struct CachedModuleSpec {
    index: usize,
    artifact: Hash,
    public_hash: Hash,
    is_stand_in: bool,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
struct HolderInit {
    plan_path: PathBuf,
    cwd: PathBuf,
    initial_cached: Vec<CachedModuleSpec>,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
enum HolderCmd {
    Extend {
        plan_path: PathBuf,
        new_modules: Vec<RegisteredModule>,
        delta_prefix: Vec<CachedModuleSpec>,
    },
    Run {
        req: BuildRequest,
        uncached_count: usize,
        preverified_held: Vec<checkpoint::PreverifiedHeld>,
    },
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
enum HolderReply {
    Ready(Vec<(usize, Hash)>),
    Extended(Option<Vec<(usize, Hash)>>),
    Done(BuildResponse),
}

struct PrefixHolderHandle {
    pid: libc::pid_t,
    pidfd: std::os::fd::OwnedFd,
    exited: std::cell::Cell<bool>,
    sock: UnixStream,
    cancel_tx: std::io::PipeWriter,
    deps: usize,
    extensible: bool,
    layout_key: Hash,
    ws_natives_key: Hash,
    cwd: PathBuf,
    leap_only: bool,
    /// Workspace modules registered in `PrefixHolder` at indices `deps .. deps + ws_modules.len()`.
    ws_modules: Vec<RegisteredModule>,
    /// Module name -> holder index (`0 .. deps + ws_modules.len()`).
    name_to_idx: FxHashMap<String, usize>,
    /// Modules currently installed in `PrefixHolder` (`holder_idx -> artifact_hash`).
    installed: FxHashMap<usize, Hash>,
    /// Modules rejected by `PrefixHolder`'s `restore_batch` (never retried via `Extend`).
    rejected_prefix: FxHashSet<usize>,
}

struct ReusePlan {
    new_modules: Vec<RegisteredModule>,
    delta_prefix: Vec<CachedModuleSpec>,
    needed_holder_indices: Vec<usize>,
    req_to_holder: Vec<usize>,
}

/// Check whether `holder` can serve `layout` (either identically or by extending its workspace graph
/// with newly-seen sibling/target modules), verifying that every overlapping module keeps its exact
/// header/imports and every already-installed overlapping module still matches `analysis.exact_hits`.
#[allow(clippy::too_many_arguments)]
fn plan_holder_reuse(
    holder: &PrefixHolderHandle,
    layout: &Layout,
    layout_key: Hash,
    ws_natives_key: Hash,
    analysis: &CacheAnalysis,
    cwd: &Path,
    leap_only: bool,
) -> Option<ReusePlan> {
    if !holder.is_alive()
        || holder.cwd != cwd
        || holder.leap_only != leap_only
        || holder.ws_natives_key != ws_natives_key
    {
        return None;
    }
    if layout.deps != holder.deps {
        return None;
    }
    if !holder.extensible || layout.dep_end != layout.deps {
        if holder.layout_key != layout_key {
            return None;
        }
    }
    let mut req_to_holder = vec![0usize; layout.names.len()];
    for j in 0..layout.deps {
        req_to_holder[j] = j;
    }
    let mut next_idx = holder.deps + holder.ws_modules.len();
    let mut new_modules = Vec::new();
    for k_req in layout.deps..layout.names.len() {
        let mapped_imports: Vec<(usize, String)> = layout.imports[k_req]
            .iter()
            .map(|(j_req, flags)| (req_to_holder[*j_req], flags.clone()))
            .collect();
        if let Some(&k_holder) = holder.name_to_idx.get(&layout.names[k_req]) {
            if k_holder < holder.deps {
                return None;
            }
            let existing = &holder.ws_modules[k_holder - holder.deps];
            if existing.is_module != layout.module[k_req] || existing.imports != mapped_imports {
                return None;
            }
            if let Some(&installed_hash) = holder.installed.get(&k_holder) {
                let matches = analysis
                    .exact_hits
                    .get(k_req)
                    .copied()
                    .flatten()
                    .is_some_and(|(cur, _, _)| cur == installed_hash);
                if !matches {
                    return None;
                }
            }
            req_to_holder[k_req] = k_holder;
        } else {
            let k_holder = next_idx;
            next_idx += 1;
            new_modules.push(RegisteredModule {
                name: layout.names[k_req].clone(),
                imports: mapped_imports,
                is_module: layout.module[k_req],
                file: layout.files[k_req].clone(),
                olean: layout.oleans[k_req].clone(),
            });
            req_to_holder[k_req] = k_holder;
        }
    }

    let mut delta_prefix = Vec::new();
    let mut needed_holder_indices = Vec::with_capacity(analysis.needed_prefix.len());
    for m in &analysis.needed_prefix {
        let k_holder = req_to_holder[m.index];
        needed_holder_indices.push(k_holder);
        if !holder.installed.contains_key(&k_holder) && !holder.rejected_prefix.contains(&k_holder) {
            delta_prefix.push(CachedModuleSpec {
                index: k_holder,
                artifact: m.artifact,
                public_hash: m.public_hash,
                is_stand_in: m.is_stand_in,
            });
        }
    }
    Some(ReusePlan {
        new_modules,
        delta_prefix,
        needed_holder_indices,
        req_to_holder,
    })
}

impl PrefixHolderHandle {
    fn is_alive(&self) -> bool {
        if self.exited.get() {
            return false;
        }
        if recovery::exited(&self.pidfd) {
            self.exited.set(true);
            return false;
        }
        true
    }

    fn kill_and_reap(self) {
        if !self.exited.get() && !recovery::exited(&self.pidfd) {
            leap_sys::process::kill_and_reap(self.pid);
        }
    }
}

struct CacheAnalysis {
    /// For each module `k >= layout.deps`, `Some((artifact_hash, public_hash, is_stand_in))` when `k` is
    /// an exact `UserCache` hit whose manifest matches its upstream artifacts.
    exact_hits: Vec<Option<(Hash, Hash, bool)>>,
    /// Exact-hit workspace modules strictly imported (transitively) by at least one selected non-exact-hit module.
    needed_prefix: Vec<CachedModuleSpec>,
    /// Selected workspace modules that are not exact cache hits (including early-cutoff candidates).
    uncached_modules: Vec<usize>,
}

/// Analyze `UserCache` hits in topological waves for `layout` to determine which cached workspace prefix
/// modules `PrefixHolder` should hold and whether an existing `PrefixHolder` is still valid.
/// Reuses `preverified` exact-manifest hits validated by the invoking CLI for downward-closed prefixes,
/// avoiding redundant `.lean` reads and `.oleap` manifest re-checks on warm builds.
#[allow(clippy::too_many_arguments)]
fn analyze_workspace_cache(
    set: &DependencySet,
    layout: &Layout,
    selected: &[bool],
    settings: &HashMap<String, Box<serde_json::value::RawValue>>,
    native_keys: &HashMap<String, String>,
    cwd: &Path,
    leap_only: bool,
    preverified: &FxHashMap<&str, &PreverifiedHit>,
) -> CacheAnalysis {
    let n = layout.names.len();
    let mut exact_hits: Vec<Option<(Hash, Hash, bool)>> = vec![None; n];
    if !preverified.is_empty() {
        for k in layout.deps..n {
            if let Some(hit) = preverified.get(layout.names[k].as_str())
                && layout.imports[k].iter().all(|&(j, _)| j < layout.deps || exact_hits[j].is_some())
            {
                exact_hits[k] = Some((hit.artifact, hit.public_hash, hit.is_stand_in));
            }
        }
    }

    // Only look up workspace modules not already covered by `preverified`.
    let remaining: Vec<usize> = (layout.deps..n).filter(|&k| exact_hits[k].is_none()).collect();
    if !remaining.is_empty() {
        let cache = UserCache::open();
        let canon_ws = super::user_cache::canonical_path(cwd);
        cache.preload_stamps(&canon_ws);
        let base = set.toolchain_key();
        let set_hashes: Vec<Hash> = set.modules.iter().map(|m| m.hash).collect();
        let base_artifacts = Artifacts::new(cache.store().to_path_buf(), set, layout, Vec::new());

        let rem_keys: Vec<(Hash, PathBuf, PathBuf)> = super::par::map(&remaining, |&k| {
            let m = &layout.names[k];
            let s = settings.get(m).map_or("", |raw| raw.get());
            let nk = native_keys.get(m).map(String::as_str);
            let mk = driver::module_cache_key(layout, &base, k, s, nk);
            let norm_src = super::user_cache::normalize_source(&layout.files[k]);
            let real_src = super::user_cache::canonical_path(&norm_src);
            (mk, norm_src, real_src)
        });
        let mut module_keys: Vec<Option<(Hash, PathBuf, PathBuf)>> = vec![None; n];
        for (&k, info) in remaining.iter().zip(rem_keys) {
            module_keys[k] = Some(info);
        }

        // Wave-by-wave topological cache lookup for unverified workspace modules.
        let mut in_deg = vec![0usize; n];
        let mut importers = vec![Vec::new(); n];
        for &k in &remaining {
            for &(j, _) in &layout.imports[k] {
                if j >= layout.deps && exact_hits[j].is_none() {
                    in_deg[k] += 1;
                    importers[j].push(k);
                }
            }
        }
        let mut ready: Vec<usize> = remaining.iter().copied().filter(|&k| in_deg[k] == 0).collect();
        while !ready.is_empty() {
            let wave = std::mem::take(&mut ready);
            let hits = super::par::map(&wave, |&k| {
                let (mod_key, norm_src, real_src) = module_keys[k].as_ref()?;
                let effective = |j: usize, all: bool| -> Option<Hash> {
                    let (art, pub_h, _) = exact_hits[j]?;
                    if j >= layout.dep_end && layout.module[j] && !all { Some(pub_h) } else { Some(art) }
                };
                let ckey = driver::cache_key(layout, mod_key, &set_hashes, k, effective)?;
                let entry = cache.lookup_in_precomputed(&ckey, norm_src, real_src, &canon_ws, leap_only)?;
                if native_keys.get(&layout.names[k]).is_some_and(|nk| nk.starts_with("u:"))
                    && layout.oleans[k].is_none()
                    && super::user_cache::stand_in(&cache, &entry)
                {
                    return None;
                }
                // Only install modules into `PrefixHolder` whose artifact header + manifest already match
                // verbatim (early-cutoff repacks are handled in `BuildRunner`'s `Zygote` in <1ms).
                let art = Artifact::open(cache.store(), &entry.artifact).ok()?;
                let expected_header = base_artifacts.header(k, art.header.origin);
                let expected_manifest = base_artifacts
                    .manifest_of(k, |j| exact_hits[j].map(|(h, _, s)| (h, s)))
                    .ok()?;
                if art.header != expected_header || art.manifest().ok()? != expected_manifest {
                    return None;
                }
                let is_stand_in = super::user_cache::stand_in(&cache, &entry);
                Some((entry.artifact, entry.public_hash, is_stand_in))
            });
            for (k, hit) in wave.into_iter().zip(hits) {
                exact_hits[k] = hit;
                if hit.is_some() {
                    for &d in &importers[k] {
                        in_deg[d] -= 1;
                        if in_deg[d] == 0 {
                            ready.push(d);
                        }
                    }
                }
            }
        }
        cache.flush_and_release_stamps();
    }

    let mut uncached_modules = Vec::new();
    let mut needed = vec![false; n];
    for k in (layout.deps..n).rev() {
        let is_uncached = selected[k] && exact_hits[k].is_none();
        if is_uncached {
            uncached_modules.push(k);
        }
        if is_uncached || needed[k] {
            for &(j, _) in &layout.imports[k] {
                if j >= layout.deps {
                    needed[j] = true;
                }
            }
        }
    }
    uncached_modules.reverse();

    let mut needed_prefix = Vec::new();
    for k in layout.deps..n {
        if needed[k]
            && let Some((artifact, public_hash, is_stand_in)) = exact_hits[k]
        {
            needed_prefix.push(CachedModuleSpec {
                index: k,
                artifact,
                public_hash,
                is_stand_in,
            });
        }
    }

    CacheAnalysis { exact_hits, needed_prefix, uncached_modules }
}

/// Entry point for `leap-elab build-daemon`.
pub fn serve() -> i32 {
    lean_rt::obj::prepare_file_build_allocator();
    let mut input = Vec::new();
    if let Err(e) = std::io::stdin().read_to_end(&mut input) {
        eprintln!("leap-build-daemon: read spec: {e}");
        return 1;
    }
    let spec: DaemonSpec = match serde_json::from_slice(&input) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("leap-build-daemon: invalid spec: {e}");
            return 1;
        }
    };
    drop(input);
    let Ok((sock_path, lock_path)) = spec.socket_paths() else {
        return 1;
    };
    let lock_file = match std::fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .mode(0o600)
        .open(&lock_path)
    {
        Ok(f) => f,
        Err(e) => {
            eprintln!("leap-build-daemon: open lock {}: {e}", lock_path.display());
            return 1;
        }
    };
    match lock_file.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => return 0,
        Err(std::fs::TryLockError::Error(e)) => {
            eprintln!("leap-build-daemon: lock {}: {e}", lock_path.display());
            return 1;
        }
    }
    let _ = std::fs::remove_file(&sock_path);
    let Ok(listener) = UnixListener::bind(&sock_path) else {
        return 1;
    };
    let _ = std::fs::set_permissions(&sock_path, std::fs::Permissions::from_mode(0o600));
    let mut base = match BuildBase::load(&spec) {
        Ok(base) => base,
        Err(err) => {
            fail_connections(&listener, &err);
            let _ = std::fs::remove_file(&sock_path);
            return 1;
        }
    };
    base.prepare_forks();
    listener.set_nonblocking(true).expect("nonblocking daemon listener");
    let mut daemon_fds = (Some(listener), Some(lock_file));

    let mut holder: Option<PrefixHolderHandle> = None;
    let mut idle_since = Instant::now();
    loop {
        let accepted = daemon_fds.0.as_ref().expect("daemon listener").accept();
        match accepted {
            Ok((mut stream, _)) => {
                let _ = stream.set_nonblocking(false);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut cmd = [0u8; 1];
                if stream.read_exact(&mut cmd).is_err() || cmd[0] != CMD_BUILD {
                    if cmd[0] == CMD_PROBE {
                        idle_since = Instant::now();
                    }
                    continue;
                }
                let _ = stream.set_read_timeout(None);
                let req: BuildRequest = match read_frame(&mut stream) {
                    Ok(r) => r,
                    Err(_) => continue,
                };
                let resp = handle_request(&mut base, &mut holder, &req, &stream, &mut daemon_fds);
                let _ = write_frame(&mut stream, &resp);
                idle_since = Instant::now();
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if let Some(h) = &holder
                    && !h.is_alive()
                {
                    holder = None;
                }
                if idle_since.elapsed() >= IDLE || !spec.cache_dir.is_dir() {
                    if let Some(h) = holder.take() {
                        h.kill_and_reap();
                    }
                    let _ = std::fs::remove_file(&sock_path);
                    lean_meta::finish_run::<crate::meta::Meta>();
                    return 0;
                }
                let listener_fd = daemon_fds.0.as_ref().expect("daemon listener").as_raw_fd();
                let _ = leap_sys::process::poll_read(listener_fd, 100);
            }
            Err(e) => {
                eprintln!("leap-build-daemon: accept: {e}");
                if let Some(h) = holder.take() {
                    h.kill_and_reap();
                }
                let _ = std::fs::remove_file(&sock_path);
                return 1;
            }
        }
    }
}

fn fail_connections(listener: &UnixListener, err: &str) {
    listener.set_nonblocking(true).expect("nonblocking listener");
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(10) {
        match listener.accept() {
            Ok((mut stream, _)) => {
                let _ = stream.set_nonblocking(false);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                let mut cmd = [0u8; 1];
                if stream.read_exact(&mut cmd).is_ok() && cmd[0] == CMD_BUILD {
                    let _ = read_frame::<BuildRequest>(&mut stream);
                    let _ = write_frame(&mut stream, &BuildResponse::Error(err.to_owned()));
                }
            }
            Err(_) => std::thread::sleep(Duration::from_millis(20)),
        }
    }
}

fn handle_request(
    base: &mut BuildBase,
    holder_slot: &mut Option<PrefixHolderHandle>,
    req: &BuildRequest,
    client_stream: &UnixStream,
    daemon_fds: &mut (Option<UnixListener>, Option<std::fs::File>),
) -> BuildResponse {
    for attempt in 0..2 {
        let plan = Plan::load(&req.plan_path);
        let resolved = plan.resolve_natives_for_run(&req.plan_path);
        let settings = plan.settings();
        let layout = Layout::plan(&base.set, &plan);
        let selected = layout.closure(&req.targets);
        let layout_key = layout_fingerprint(&layout);
        let ws_natives_key = workspace_natives_fingerprint(&resolved, &base.set);
        let preverified_by_name: FxHashMap<&str, &PreverifiedHit> = if attempt == 0 {
            req.preverified_hits
                .iter()
                .map(|hit| (hit.module.as_str(), hit))
                .collect()
        } else {
            FxHashMap::default()
        };
        let analysis = analyze_workspace_cache(
            &base.set,
            &layout,
            &selected,
            &settings,
            &resolved.fingerprints,
            &req.cwd,
            plan.leap_only,
            &preverified_by_name,
        );

        if analysis.needed_prefix.is_empty() {
            // No cached workspace prefix needs a `PrefixHolder`: retire any invalidated holder and
            // fork a one-shot `BuildRunner` directly from `BuildBase` so cold and full-rebuild runs
            // avoid spawning a throwaway holder and its extra kernel process.
            let holder_still_valid = holder_slot.as_ref().is_some_and(|h| {
                plan_holder_reuse(h, &layout, layout_key, ws_natives_key, &analysis, &req.cwd, plan.leap_only).is_some()
            });
            if !holder_still_valid
                && let Some(old) = holder_slot.take()
            {
                old.kill_and_reap();
            }
            let resp = run_direct_runner(
                base,
                req,
                analysis.uncached_modules.len(),
                client_stream,
                daemon_fds,
            );
            if matches!(resp, BuildResponse::Exit(code) if code == DAEMON_STALE_PREFIX) && attempt == 0 {
                if req.out_dir.exists() {
                    let _ = std::fs::remove_dir_all(&req.out_dir);
                }
                continue;
            }
            return resp;
        }

        let reuse_plan = holder_slot.as_ref().and_then(|h| {
            plan_holder_reuse(h, &layout, layout_key, ws_natives_key, &analysis, &req.cwd, plan.leap_only)
        });

        let (needed_holder_indices, req_to_holder): (Vec<usize>, Vec<usize>) = if let Some(rp) = reuse_plan {
            let h = holder_slot.as_mut().expect("active prefix holder");
            if !rp.new_modules.is_empty() || !rp.delta_prefix.is_empty() {
                let cmd = HolderCmd::Extend {
                    plan_path: req.plan_path.clone(),
                    new_modules: rp.new_modules.clone(),
                    delta_prefix: rp.delta_prefix.clone(),
                };
                let reply = write_frame(&mut h.sock, &cmd)
                    .ok()
                    .and_then(|()| read_frame::<HolderReply>(&mut h.sock).ok());
                if let Some(HolderReply::Extended(Some(added))) = reply {
                    for m in rp.new_modules {
                        let idx = h.deps + h.ws_modules.len();
                        h.name_to_idx.insert(m.name.clone(), idx);
                        h.ws_modules.push(m);
                    }
                    let added_set: FxHashSet<usize> = added.iter().map(|&(k, _)| k).collect();
                    for (k, art) in added {
                        h.installed.insert(k, art);
                    }
                    for m in &rp.delta_prefix {
                        if !added_set.contains(&m.index) {
                            h.rejected_prefix.insert(m.index);
                        }
                    }
                    (rp.needed_holder_indices, rp.req_to_holder)
                } else {
                    if let Some(old) = holder_slot.take() {
                        old.kill_and_reap();
                    }
                    match spawn_prefix_holder(base, req, &layout, layout_key, ws_natives_key, plan.leap_only, analysis.needed_prefix.clone(), daemon_fds) {
                        Ok(new_h) => *holder_slot = Some(new_h),
                        Err(e) => return BuildResponse::Error(e),
                    }
                    (
                        analysis.needed_prefix.iter().map(|m| m.index).collect(),
                        (0..layout.names.len()).collect(),
                    )
                }
            } else {
                (rp.needed_holder_indices, rp.req_to_holder)
            }
        } else {
            if let Some(old) = holder_slot.take() {
                old.kill_and_reap();
            }
            match spawn_prefix_holder(base, req, &layout, layout_key, ws_natives_key, plan.leap_only, analysis.needed_prefix.clone(), daemon_fds) {
                Ok(h) => *holder_slot = Some(h),
                Err(e) => return BuildResponse::Error(e),
            }
            (
                analysis.needed_prefix.iter().map(|m| m.index).collect(),
                (0..layout.names.len()).collect(),
            )
        };

        let h = holder_slot.as_mut().expect("active prefix holder");
        let skipped_prefix = needed_holder_indices
            .iter()
            .filter(|k| !h.installed.contains_key(k))
            .count();
        let preverified_held: Vec<checkpoint::PreverifiedHeld> = if preverified_by_name.is_empty() {
            Vec::new()
        } else {
            (layout.deps..layout.names.len())
                .filter_map(|k_req| {
                    if !selected[k_req] {
                        return None;
                    }
                    let k_holder = req_to_holder[k_req];
                    let hit = preverified_by_name.get(layout.names[k_req].as_str())?;
                    if h.installed.get(&k_holder) != Some(&hit.artifact) {
                        return None;
                    }
                    Some(checkpoint::PreverifiedHeld {
                        index: k_holder,
                        artifact: hit.artifact,
                        public_hash: hit.public_hash,
                        kernel_hash: hit.kernel_hash,
                        is_stand_in: hit.is_stand_in,
                        messages: hit.messages.clone(),
                    })
                })
                .collect()
        };
        let mut runner_req = req.clone();
        runner_req.preverified_hits.clear();
        let cmd = HolderCmd::Run {
            req: runner_req,
            uncached_count: analysis.uncached_modules.len() + skipped_prefix,
            preverified_held,
        };
        if let Err(e) = write_frame(&mut h.sock, &cmd) {
            if let Some(old) = holder_slot.take() {
                old.kill_and_reap();
            }
            return BuildResponse::Error(format!("send build to prefix holder: {e}"));
        }

        // Wait for `PrefixHolder` to finish `BuildRunner`, while watching `client_stream` for Ctrl-C disconnect.
        let mut cancel_sent = false;
        loop {
            let mut fds = [
                libc::pollfd { fd: h.sock.as_raw_fd(), events: libc::POLLIN, revents: 0 },
                libc::pollfd { fd: client_stream.as_raw_fd(), events: libc::POLLIN | libc::POLLHUP | libc::POLLERR, revents: 0 },
            ];
            let nfds = if cancel_sent { 1 } else { 2 };
            match leap_sys::process::poll_fds(&mut fds[..nfds], 200) {
                Ok(0) => {
                    if !h.is_alive() {
                        let _ = holder_slot.take();
                        return BuildResponse::Error("prefix holder exited unexpectedly".into());
                    }
                    continue;
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return BuildResponse::Error(format!("poll prefix holder: {e}")),
            }
            if fds[0].revents != 0 {
                match read_frame::<HolderReply>(&mut h.sock) {
                    Ok(HolderReply::Done(BuildResponse::Exit(code))) if code == DAEMON_STALE_PREFIX && attempt == 0 => {
                        if let Some(old) = holder_slot.take() {
                            old.kill_and_reap();
                        }
                        if req.out_dir.exists() {
                            let _ = std::fs::remove_dir_all(&req.out_dir);
                        }
                        break;
                    }
                    Ok(HolderReply::Done(resp)) => {
                        if cancel_sent
                            && let Some(old) = holder_slot.take()
                        {
                            old.kill_and_reap();
                        }
                        return resp;
                    }
                    Ok(_) => return BuildResponse::Error("unexpected prefix holder reply".into()),
                    Err(e) => {
                        if let Some(old) = holder_slot.take() {
                            old.kill_and_reap();
                        }
                        return BuildResponse::Error(format!("prefix holder closed connection: {e}"));
                    }
                }
            }
            if !cancel_sent && fds[1].revents != 0 {
                cancel_sent = true;
                let _ = h.cancel_tx.write_all(b"C");
            }
        }
    }
    BuildResponse::Error("build prefix changed concurrently during retry".into())
}

#[allow(clippy::too_many_arguments)]
fn spawn_prefix_holder(
    base: &mut BuildBase,
    req: &BuildRequest,
    layout: &Layout,
    layout_key: Hash,
    ws_natives_key: Hash,
    leap_only: bool,
    initial_cached: Vec<CachedModuleSpec>,
    daemon_fds: &mut (Option<UnixListener>, Option<std::fs::File>),
) -> Result<PrefixHolderHandle, String> {
    let (mut parent_sock, child_sock) = UnixStream::pair().map_err(|e| format!("holder socketpair: {e}"))?;
    let (cancel_rx, cancel_tx) = std::io::pipe().map_err(|e| format!("holder cancel pipe: {e}"))?;
    super::memory::collapse_heap();
    match recovery::fork_child("a build prefix holder") {
        Forked::Child => {
            drop(daemon_fds.0.take());
            drop(daemon_fds.1.take());
            drop(parent_sock);
            drop(cancel_tx);
            run_prefix_holder_child(base, child_sock, cancel_rx);
        }
        Forked::Parent(pid, pidfd) => {
            drop(child_sock);
            drop(cancel_rx);
            let requested_indices: Vec<usize> = initial_cached.iter().map(|m| m.index).collect();
            let init = HolderInit {
                plan_path: req.plan_path.clone(),
                cwd: req.cwd.clone(),
                initial_cached,
            };
            if let Err(e) = write_frame(&mut parent_sock, &init) {
                if !recovery::exited(&pidfd) {
                    leap_sys::process::kill_and_reap(pid);
                }
                return Err(format!("send init to prefix holder: {e}"));
            }
            match read_frame::<HolderReply>(&mut parent_sock) {
                Ok(HolderReply::Ready(installed_vec)) => {
                    let installed: FxHashMap<usize, Hash> = installed_vec.into_iter().collect();
                    let rejected_prefix: FxHashSet<usize> = requested_indices
                        .into_iter()
                        .filter(|k| !installed.contains_key(k))
                        .collect();
                    let mut name_to_idx: FxHashMap<String, usize> =
                        FxHashMap::with_capacity_and_hasher(layout.names.len(), Default::default());
                    for (k, name) in layout.names.iter().enumerate() {
                        name_to_idx.insert(name.clone(), k);
                    }
                    let ws_modules: Vec<RegisteredModule> = (layout.deps..layout.names.len())
                        .map(|k| RegisteredModule {
                            name: layout.names[k].clone(),
                            imports: layout.imports[k].clone(),
                            is_module: layout.module[k],
                            file: layout.files[k].clone(),
                            olean: layout.oleans[k].clone(),
                        })
                        .collect();
                    Ok(PrefixHolderHandle {
                        pid,
                        pidfd,
                        exited: std::cell::Cell::new(false),
                        sock: parent_sock,
                        cancel_tx,
                        deps: layout.deps,
                        extensible: layout.dep_end == layout.deps,
                        layout_key,
                        ws_natives_key,
                        cwd: req.cwd.clone(),
                        leap_only,
                        ws_modules,
                        name_to_idx,
                        installed,
                        rejected_prefix,
                    })
                }
                Ok(_) => {
                    if !recovery::exited(&pidfd) {
                        leap_sys::process::kill_and_reap(pid);
                    }
                    Err("unexpected init reply from prefix holder".into())
                }
                Err(e) => {
                    if !recovery::exited(&pidfd) {
                        leap_sys::process::kill_and_reap(pid);
                    }
                    Err(format!("prefix holder failed to initialize: {e}"))
                }
            }
        }
    }
}

/// Register a workspace's module graph on `base` after forking from `BuildBase`.
fn attach_workspace_layout(base: &mut BuildBase, layout: &Layout) -> (Vec<usize>, Vec<u32>) {
    for k in layout.deps..layout.names.len() {
        lean_meta::add_build_module(&layout.names[k]);
    }
    let extended = base.cx.artifacts.extended(&base.set, layout);
    let old_artifacts = std::mem::replace(&mut base.cx.artifacts, extended);
    std::mem::forget(old_artifacts);

    {
        let modules = base.cx.e.m.modules.as_mut().expect("daemon modules");
        for k in layout.deps..layout.names.len() {
            let name = crate::meta::discr::parse_name(&mut base.cx.e.m.st.names, &layout.names[k]);
            let imports: Vec<(u32, bool, bool, bool)> = layout.imports[k]
                .iter()
                .map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m')))
                .collect();
            modules.add_module(name, &imports, layout.module[k]);
        }
    }
    let all_ws: Vec<usize> = (layout.deps..layout.names.len()).collect();
    let all_ws_u32: Vec<u32> = all_ws.iter().map(|&k| k as u32).collect();
    base.cx.e.m.info.plan_views(
        base.cx.e.m.modules.as_ref().expect("daemon modules"),
        all_ws_u32.iter().copied(),
    );
    base.cx.e.m.modules.as_mut().expect("daemon modules").clear_closures();
    (all_ws, all_ws_u32)
}

/// Fork a one-shot `BuildRunner` directly from `BuildBase` when no cached workspace prefix needs to
/// be held in a `PrefixHolder` (e.g. cold builds and full-workspace rebuilds).
fn run_direct_runner(
    base: &mut BuildBase,
    req: &BuildRequest,
    uncached_count: usize,
    client_stream: &UnixStream,
    daemon_fds: &mut (Option<UnixListener>, Option<std::fs::File>),
) -> BuildResponse {
    super::memory::collapse_heap();
    match recovery::fork_child("a direct build runner") {
        Forked::Child => {
            leap_sys::process::set_new_process_group();
            drop(daemon_fds.0.take());
            drop(daemon_fds.1.take());
            run_direct_runner_child(base, req.clone(), uncached_count);
        }
        Forked::Parent(runner_pid, runner_pidfd) => {
            loop {
                let mut fds = [
                    libc::pollfd { fd: runner_pidfd.as_raw_fd(), events: libc::POLLIN, revents: 0 },
                    libc::pollfd {
                        fd: client_stream.as_raw_fd(),
                        events: libc::POLLIN | libc::POLLHUP | libc::POLLERR,
                        revents: 0,
                    },
                ];
                match leap_sys::process::poll_fds(&mut fds, -1) {
                    Ok(_) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        let _ = leap_sys::process::kill(runner_pid, true);
                        let _ = leap_sys::process::kill(runner_pid, false);
                        let _ = leap_sys::process::wait(runner_pid);
                        return BuildResponse::Error(format!("poll direct build runner: {e}"));
                    }
                }
                if fds[0].revents != 0 {
                    let raw = leap_sys::process::wait(runner_pid).unwrap_or(1 << 8);
                    let status = leap_sys::process::wait_status(raw);
                    let code = status.code().unwrap_or_else(|| {
                        use std::os::unix::process::ExitStatusExt;
                        128 + status.signal().unwrap_or(1)
                    });
                    return BuildResponse::Exit(code);
                }
                if fds[1].revents != 0 {
                    let _ = leap_sys::process::kill(runner_pid, true);
                    let _ = leap_sys::process::kill(runner_pid, false);
                    let _ = leap_sys::process::wait(runner_pid);
                    return BuildResponse::Exit(130);
                }
            }
        }
    }
}

fn run_direct_runner_child(base: &mut BuildBase, req: BuildRequest, uncached_count: usize) -> ! {
    crate::instr::after_fork();
    lean_rt::obj::after_fork();
    crate::elab::allocator_after_fork();
    crate::env::after_fork();
    lean_meta::note_inherited_images();

    if let Err(e) = std::env::set_current_dir(&req.cwd) {
        let _ = std::fs::write(&req.log_path, format!("chdir {}: {e}\n", req.cwd.display()));
        leap_sys::process::exit_now(1);
    }
    apply_caller_env(&req.env, req.jobs);

    if let Err(e) = std::fs::create_dir_all(&req.out_dir) {
        let _ = std::fs::write(&req.log_path, format!("create {}: {e}\n", req.out_dir.display()));
        leap_sys::process::exit_now(1);
    }
    let log_file = std::fs::File::options()
        .create(true)
        .write(true)
        .truncate(true)
        .open(&req.log_path)
        .expect("open daemon build log");
    let log_fd = log_file.as_raw_fd();
    let _ = leap_sys::process::dup2(log_fd, libc::STDOUT_FILENO);
    let _ = leap_sys::process::dup2(log_fd, libc::STDERR_FILENO);
    drop(log_file);

    let plan = Plan::load(&req.plan_path);
    let resolved = plan.resolve_natives_for_run(&req.plan_path);
    let settings = plan.settings();
    apply_plan_natives_and_precompiled(&resolved, &settings);
    let layout = Layout::plan(&base.set, &plan);
    let selected = layout.closure(&req.targets);
    let (all_ws, all_ws_u32) = attach_workspace_layout(base, &layout);

    let kernel_path = base.kernel_image.kernel_path();
    let kernel_sections = base.kernel_image.sections().to_vec();
    match crate::kernel::worker::BuildKernel::start() {
        Ok(kernel) => {
            base.cx.e.m.kernel = Some(kernel);
            install_dependencies_from_path(&mut base.cx, &kernel_path, kernel_sections);
            let mods: Vec<(u32, String)> = (layout.deps..layout.names.len())
                .map(|k| (k as u32, layout.names[k].clone()))
                .collect();
            if let Some(kernel) = &mut base.cx.e.m.kernel {
                kernel.register_modules(&mods).expect("register workspace modules in build kernel");
            }
            base.cx.e.m.root_kernels.sources.registered.extend(mods);
        }
        Err(reason) => {
            eprintln!("kernel check: {reason}");
            base.cx.unloaded = Some(reason);
        }
    }

    if uncached_count > 1 {
        warm_zygote_workspace_settings(&mut base.cx, &layout, &all_ws, &all_ws_u32, &settings);
    }
    base.cx.e.m.info.prepare_for_fork(&base.cx.e.m.st.names);

    let mut held = Held::new(layout.names.len());
    let lane_count = req
        .jobs
        .unwrap_or_else(|| recovery::lanes::count_for(uncached_count.max(1)));
    let lane_set = recovery::lanes::setup(&req.out_dir, layout.names.clone(), lane_count);
    base.cx.out = req.out_dir.clone();
    base.cx.artifacts.dir = lane_set.checkpoints.join("artifacts");

    let code = driver::run_warm_lanes(
        &mut base.cx,
        &base.set,
        &layout,
        &mut held,
        &req.out_dir,
        &req.targets,
        &lane_set,
        settings,
        plan.leap_only,
        plan.olean_only,
        resolved.fingerprints,
        &base.cache_source,
        &[],
    );
    if code != DAEMON_STALE_PREFIX {
        recovery::lanes::finish(&lane_set, &req.out_dir, &selected);
    }
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    leap_sys::process::exit_now(code)
}

/// Tier 2 (`PrefixHolder`): owns one workspace's registered layout, warm cached prefix, and base `BuildKernel`.
fn run_prefix_holder_child(
    base: &mut BuildBase,
    mut sock: UnixStream,
    mut cancel_rx: std::io::PipeReader,
) -> ! {
    crate::instr::after_fork();
    lean_rt::obj::after_fork();
    crate::elab::allocator_after_fork();
    crate::env::after_fork();
    lean_meta::note_inherited_images();

    let init: HolderInit = match read_frame(&mut sock) {
        Ok(i) => i,
        Err(_) => leap_sys::process::exit_now(1),
    };
    let plan = Plan::load(&init.plan_path);
    let resolved = plan.resolve_natives_for_run(&init.plan_path);
    let settings = plan.settings();
    apply_plan_natives_and_precompiled(&resolved, &settings);
    let mut layout = Layout::plan(&base.set, &plan);
    let (all_ws, all_ws_u32) = attach_workspace_layout(base, &layout);

    let kernel_path = base.kernel_image.kernel_path();
    let kernel_sections = base.kernel_image.sections().to_vec();
    match crate::kernel::worker::BuildKernel::start() {
        Ok(kernel) => {
            base.cx.e.m.kernel = Some(kernel);
            install_dependencies_from_path(&mut base.cx, &kernel_path, kernel_sections.clone());
            let mods: Vec<(u32, String)> = (layout.deps..layout.names.len())
                .map(|k| (k as u32, layout.names[k].clone()))
                .collect();
            if let Some(kernel) = &mut base.cx.e.m.kernel {
                kernel.register_modules(&mods).expect("register workspace modules in prefix kernel");
            }
            base.cx.e.m.root_kernels.sources.registered.extend(mods);
        }
        Err(reason) => {
            base.cx.unloaded = Some(reason);
        }
    }

    warm_zygote_workspace_settings(&mut base.cx, &layout, &all_ws, &all_ws_u32, &settings);

    let mut held = Held::new(layout.names.len());
    let cache = UserCache::open();
    let Some(installed) = restore_batch(&mut base.cx, &layout, &mut held, cache.store(), &init.initial_cached) else {
        leap_sys::process::exit_now(1);
    };
    let mut kernel_frozen = true;
    release_prefix_holder_memory(&mut base.cx);
    if write_frame(&mut sock, &HolderReply::Ready(installed)).is_err() {
        leap_sys::process::exit_now(0);
    }

    loop {
        let cmd: HolderCmd = match read_frame(&mut sock) {
            Ok(c) => c,
            Err(_) => leap_sys::process::exit_now(0),
        };
        match cmd {
            HolderCmd::Extend { plan_path, new_modules, delta_prefix } => {
                if !new_modules.is_empty() || !delta_prefix.is_empty() {
                    let ext_plan = Plan::load(&plan_path);
                    let ext_resolved = ext_plan.resolve_natives_for_run(&plan_path);
                    let ext_settings = ext_plan.settings();
                    apply_plan_natives_and_precompiled(&ext_resolved, &ext_settings);
                }
                let mut ok = true;
                if !new_modules.is_empty() {
                    let old_len = layout.names.len();
                    for m in new_modules {
                        layout.names.push(m.name);
                        layout.imports.push(m.imports);
                        layout.module.push(m.is_module);
                        layout.files.push(m.file);
                        layout.oleans.push(m.olean);
                        layout.stock.push(usize::MAX);
                        layout.sourceless.push(false);
                    }
                    let new_len = layout.names.len();
                    for k in old_len..new_len {
                        lean_meta::add_build_module(&layout.names[k]);
                    }
                    let extended = base.cx.artifacts.extended(&base.set, &layout);
                    let old_artifacts = std::mem::replace(&mut base.cx.artifacts, extended);
                    std::mem::forget(old_artifacts);
                    {
                        let modules = base.cx.e.m.modules.as_mut().expect("daemon modules");
                        for k in old_len..new_len {
                            let name = crate::meta::discr::parse_name(&mut base.cx.e.m.st.names, &layout.names[k]);
                            let imports: Vec<(u32, bool, bool, bool)> = layout.imports[k]
                                .iter()
                                .map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m')))
                                .collect();
                            modules.add_module(name, &imports, layout.module[k]);
                        }
                    }
                    let new_u32: Vec<u32> = (old_len..new_len).map(|k| k as u32).collect();
                    base.cx.e.m.info.plan_views(
                        base.cx.e.m.modules.as_ref().expect("daemon modules"),
                        new_u32.iter().copied(),
                    );
                    base.cx.e.m.modules.as_mut().expect("daemon modules").clear_closures();
                    let new_mods: Vec<(u32, String)> = (old_len..new_len)
                        .map(|k| (k as u32, layout.names[k].clone()))
                        .collect();
                    if let Some(kernel) = &mut base.cx.e.m.kernel {
                        if kernel.register_modules(&new_mods).is_err() {
                            ok = false;
                        }
                    }
                    base.cx.e.m.root_kernels.sources.registered.extend(new_mods);
                    held.present.resize(new_len, false);
                    held.on_stand_ins.resize(new_len, false);
                    held.stand_in.resize(new_len, false);
                    kernel_frozen = false;
                }
                let added = if !ok {
                    None
                } else if !delta_prefix.is_empty() {
                    let res = restore_batch(&mut base.cx, &layout, &mut held, cache.store(), &delta_prefix);
                    if res.is_some() {
                        kernel_frozen = true;
                        release_prefix_holder_memory(&mut base.cx);
                    }
                    res
                } else {
                    base.cx.e.m.info.prepare_for_fork(&base.cx.e.m.st.names);
                    Some(Vec::new())
                };
                let ok = added.is_some();
                if write_frame(&mut sock, &HolderReply::Extended(added)).is_err() || !ok {
                    leap_sys::process::exit_now(if ok { 0 } else { 1 });
                }
            }
            HolderCmd::Run { req, uncached_count, preverified_held } => {
                if let Some(kernel) = &mut base.cx.e.m.kernel {
                    if !kernel.alive() || (!kernel_frozen && kernel.publish_frozen().is_err()) {
                        leap_sys::process::exit_now(1);
                    }
                    kernel_frozen = true;
                }
                let k_prefix_pid = base.cx.e.m.kernel.as_ref().and_then(|k| k.worker_pid());
                let k_prefix_trust_log = base
                    .cx
                    .e
                    .m
                    .kernel
                    .as_ref()
                    .and_then(|k| k.trust_log_path().map(Path::to_path_buf));

                super::memory::collapse_heap();
                match recovery::fork_child("a build runner") {
                    Forked::Child => {
                        leap_sys::process::set_new_process_group();
                        drop(sock);
                        drop(cancel_rx);
                        run_build_runner_child(
                            base,
                            &mut layout,
                            &mut held,
                            req,
                            uncached_count,
                            &preverified_held,
                            k_prefix_pid,
                            k_prefix_trust_log,
                            &kernel_path,
                            &kernel_sections,
                        );
                    }
                    Forked::Parent(runner_pid, runner_pidfd) => {
                        let resp = wait_build_runner(runner_pid, &runner_pidfd, &mut cancel_rx);
                        let trust_ok = if uncached_count <= FORK_PROXY_UNCACHED_LIMIT
                            && let Some(kernel) = &mut base.cx.e.m.kernel
                        {
                            kernel.reset_build_trust().is_ok()
                        } else {
                            true
                        };
                        if write_frame(&mut sock, &HolderReply::Done(resp)).is_err() || !trust_ok {
                            leap_sys::process::exit_now(if trust_ok { 0 } else { 1 });
                        }
                    }
                }
            }
        }
    }
}

fn release_prefix_holder_memory(cx: &mut Cx) {
    lean_meta::release_image_pages(&mut cx.e);
    cx.e.m.env.release_mapped_pages();
    cx.e.m.st.ex.release_file_pages();
    lean_rt::obj::release_unused_small_objects();
    crate::elab::return_freed_memory();
}

/// Restore as many valid prefix modules from `batch` as possible into `PrefixHolder`.
/// Any entry rejected by visibility/stand-in validation (and its downstream dependents in `batch`) is
/// treated as a cache miss so `BuildRunner` rebuilds it from source with all normal checks.
/// Returns `None` only if freezing the kernel worker itself fails.
fn restore_batch(
    cx: &mut Cx,
    layout: &Layout,
    held: &mut Held,
    cache_store: &Path,
    batch: &[CachedModuleSpec],
) -> Option<Vec<(usize, Hash)>> {
    let mut installed = Vec::with_capacity(batch.len());
    if !batch.is_empty() {
        let mut verify_buf = vec![0u8; crate::artifact::VERIFY_BUF];
        for m in batch {
            if layout.imports[m.index]
                .iter()
                .any(|&(j, _)| j >= layout.deps && !held.present[j])
            {
                continue;
            }
            if checkpoint::restore_for_prefix_holder(
                cx,
                layout,
                cache_store,
                m.index,
                &layout.names[m.index],
                &m.artifact,
                m.public_hash,
                m.is_stand_in,
                held,
                &mut verify_buf,
            ) {
                installed.push((m.index, m.artifact));
            }
        }
        cx.e.reset();
    }
    cx.e.m.info.prepare_for_fork(&cx.e.m.st.names);
    cx.e.m.st.ex.release_file_pages();
    if let Some(kernel) = &mut cx.e.m.kernel
        && kernel.publish_frozen().is_err()
    {
        return None;
    }
    lean_rt::obj::release_unused_small_objects();
    crate::elab::return_freed_memory();
    Some(installed)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WaitEvent {
    Exited,
    Cancelled,
}

fn wait_runner_fds(exit_fd: i32, cancel_rx: &mut std::io::PipeReader) -> Result<WaitEvent, String> {
    loop {
        let mut fds = [
            libc::pollfd { fd: exit_fd, events: libc::POLLIN, revents: 0 },
            libc::pollfd { fd: cancel_rx.as_raw_fd(), events: libc::POLLIN, revents: 0 },
        ];
        match leap_sys::process::poll_fds(&mut fds, -1) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("poll build runner: {e}")),
        }
        if fds[0].revents != 0 {
            return Ok(WaitEvent::Exited);
        }
        if fds[1].revents != 0 {
            let mut buf = [0u8; 16];
            let _ = cancel_rx.read(&mut buf);
            return Ok(WaitEvent::Cancelled);
        }
    }
}

fn wait_build_runner(
    runner_pid: libc::pid_t,
    runner_pidfd: &std::os::fd::OwnedFd,
    cancel_rx: &mut std::io::PipeReader,
) -> BuildResponse {
    match wait_runner_fds(runner_pidfd.as_raw_fd(), cancel_rx) {
        Ok(WaitEvent::Exited) => {
            let raw = leap_sys::process::wait(runner_pid).unwrap_or(1 << 8);
            let status = leap_sys::process::wait_status(raw);
            let code = status.code().unwrap_or_else(|| {
                use std::os::unix::process::ExitStatusExt;
                128 + status.signal().unwrap_or(1)
            });
            BuildResponse::Exit(code)
        }
        Ok(WaitEvent::Cancelled) => {
            // Kill both the child's process group and its direct PID in case cancellation arrived
            // before `BuildRunner` called `set_new_process_group`.
            let _ = leap_sys::process::kill(runner_pid, true);
            let _ = leap_sys::process::kill(runner_pid, false);
            let _ = leap_sys::process::wait(runner_pid);
            BuildResponse::Exit(130)
        }
        Err(msg) => {
            let _ = leap_sys::process::kill(runner_pid, true);
            let _ = leap_sys::process::kill(runner_pid, false);
            let _ = leap_sys::process::wait(runner_pid);
            BuildResponse::Error(msg)
        }
    }
}

fn compute_env_updates(
    existing: &[(std::ffi::OsString, std::ffi::OsString)],
    caller_env: &[(Vec<u8>, Vec<u8>)],
    jobs: Option<usize>,
) -> (Vec<std::ffi::OsString>, Vec<(std::ffi::OsString, std::ffi::OsString)>) {
    use std::ffi::{OsStr, OsString};
    use std::os::unix::ffi::OsStringExt;

    let mut desired: FxHashMap<OsString, OsString> = FxHashMap::default();
    for (k, v) in caller_env {
        let key = OsString::from_vec(k.clone());
        if recovery::LANE_VARIABLES.iter().any(|&lane| key == OsStr::new(lane)) {
            continue;
        }
        desired.insert(key, OsString::from_vec(v.clone()));
    }
    if let Some(j) = jobs {
        desired.insert(OsString::from("LEAP_BUILD_LANES"), OsString::from(j.to_string()));
    }

    let mut current: FxHashMap<&OsStr, &OsStr> = FxHashMap::default();
    let mut to_remove = Vec::new();
    for (k, v) in existing {
        current.insert(k.as_os_str(), v.as_os_str());
        if !desired.contains_key(k) {
            to_remove.push(k.clone());
        }
    }
    let mut to_set = Vec::new();
    for (k, v) in desired {
        if current.get(k.as_os_str()).copied() != Some(v.as_os_str()) {
            to_set.push((k, v));
        }
    }
    (to_remove, to_set)
}

fn apply_caller_env(caller_env: &[(Vec<u8>, Vec<u8>)], jobs: Option<usize>) {
    let existing: Vec<(std::ffi::OsString, std::ffi::OsString)> = std::env::vars_os().collect();
    let (to_remove, to_set) = compute_env_updates(&existing, caller_env, jobs);
    for key in to_remove {
        leap_sys::process::remove_env_var(&key);
    }
    for (key, val) in to_set {
        leap_sys::process::set_env_var(&key, &val);
    }
}

/// Tier 3 (`BuildRunner`): runs one `leap build` invocation using `PrefixHolder`'s CoW state.
#[allow(clippy::too_many_arguments)]
fn run_build_runner_child(
    base: &mut BuildBase,
    layout: &mut Layout,
    held: &mut Held,
    req: BuildRequest,
    uncached_count: usize,
    preverified_held: &[checkpoint::PreverifiedHeld],
    k_prefix_pid: Option<u32>,
    k_prefix_trust_log: Option<PathBuf>,
    kernel_path: &Path,
    kernel_sections: &[(u32, Hash)],
) -> ! {
    crate::instr::after_fork();
    lean_rt::obj::after_fork();
    crate::elab::allocator_after_fork();
    crate::env::after_fork();
    lean_meta::note_inherited_images();

    if let Err(e) = std::env::set_current_dir(&req.cwd) {
        let _ = std::fs::write(&req.log_path, format!("chdir {}: {e}\n", req.cwd.display()));
        leap_sys::process::exit_now(1);
    }
    apply_caller_env(&req.env, req.jobs);

    if let Err(e) = std::fs::create_dir_all(&req.out_dir) {
        let _ = std::fs::write(&req.log_path, format!("create {}: {e}\n", req.out_dir.display()));
        leap_sys::process::exit_now(1);
    }
    let log_file = std::fs::File::options()
        .create(true)
        .write(true)
        .truncate(true)
        .open(&req.log_path)
        .expect("open daemon build log");
    let log_fd = log_file.as_raw_fd();
    let _ = leap_sys::process::dup2(log_fd, libc::STDOUT_FILENO);
    let _ = leap_sys::process::dup2(log_fd, libc::STDERR_FILENO);
    drop(log_file);

    // Replace inherited `PrefixHolder` kernel handle without touching its pipes.
    if let Some(inherited_kernel) = base.cx.e.m.kernel.take() {
        std::mem::forget(inherited_kernel);
    }
    if uncached_count <= FORK_PROXY_UNCACHED_LIMIT
        && let Some(pid) = k_prefix_pid
    {
        base.cx.e.m.kernel = Some(crate::kernel::worker::BuildKernel::fork_proxy(
            pid,
            k_prefix_trust_log,
        ));
    } else if k_prefix_pid.is_some() {
        match crate::kernel::worker::BuildKernel::start() {
            Ok(mut kernel) => {
                kernel
                    .load_bootstrap_image(kernel_path, kernel_sections.to_vec())
                    .expect("load bootstrap image in build runner");
                let mods: Vec<(u32, String)> = (layout.deps..layout.names.len())
                    .map(|k| (k as u32, layout.names[k].clone()))
                    .collect();
                kernel.register_modules(&mods).expect("register modules in build runner");
                for (native, at, from_cache) in &base.cx.e.m.kernel_replayed {
                    let res = if *from_cache {
                        kernel.import_cached_section_async(native.clone(), at.clone())
                    } else {
                        kernel.import_section_async(native.clone(), at.clone())
                    };
                    res.expect("replay prefix sections in build runner kernel");
                }
                kernel.publish_frozen().expect("publish frozen in build runner kernel");
                base.cx.e.m.root_kernels.sources.trust_log =
                    kernel.trust_log_path().map(Path::to_path_buf);
                base.cx.e.m.kernel = Some(kernel);
            }
            Err(reason) => {
                eprintln!("kernel check: {reason}");
                base.cx.unloaded = Some(reason);
            }
        }
    }

    let plan = Plan::load(&req.plan_path);
    let resolved = plan.resolve_natives_for_run(&req.plan_path);
    let settings = plan.settings();
    apply_plan_natives_and_precompiled(&resolved, &settings);
    let fresh_layout = Layout::plan(&base.set, &plan);
    let mut fresh_by_name: FxHashMap<&str, (PathBuf, Option<PathBuf>)> =
        FxHashMap::with_capacity_and_hasher(fresh_layout.names.len(), Default::default());
    for k in fresh_layout.deps..fresh_layout.names.len() {
        fresh_by_name.insert(
            fresh_layout.names[k].as_str(),
            (fresh_layout.files[k].clone(), fresh_layout.oleans[k].clone()),
        );
    }
    for k in layout.deps..layout.names.len() {
        if let Some((file, olean)) = fresh_by_name.get(layout.names[k].as_str()) {
            layout.files[k] = file.clone();
            layout.oleans[k] = olean.clone();
        }
    }
    let selected = layout.closure(&req.targets);

    let lane_count = req
        .jobs
        .unwrap_or_else(|| recovery::lanes::count_for(uncached_count.max(1)));
    let lane_set = recovery::lanes::setup(&req.out_dir, layout.names.clone(), lane_count);
    base.cx.out = req.out_dir.clone();
    base.cx.artifacts.dir = lane_set.checkpoints.join("artifacts");

    let code = driver::run_warm_lanes(
        &mut base.cx,
        &base.set,
        layout,
        held,
        &req.out_dir,
        &req.targets,
        &lane_set,
        settings,
        plan.leap_only,
        plan.olean_only,
        resolved.fingerprints,
        &base.cache_source,
        preverified_held,
    );
    if code != DAEMON_STALE_PREFIX {
        recovery::lanes::finish(&lane_set, &req.out_dir, &selected);
    }
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    leap_sys::process::exit_now(code)
}

#[cfg(test)]
mod tests {
    use super::{BuildRequest, DaemonSpec, WaitEvent, compute_env_updates, ensure_private_socket_dir, wait_runner_fds};
    use std::collections::BTreeMap;
    use std::ffi::OsString;
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStringExt;
    use std::path::PathBuf;

    #[test]
    fn compute_env_updates_preserves_non_unicode_and_removals() {
        let lane_var = super::recovery::LANE_VARIABLES[0];
        let existing = vec![
            (OsString::from("UNCHANGED"), OsString::from("same")),
            (OsString::from("LEAP_TEST_COLOR"), OsString::from("red")),
            (OsString::from("STALE_PREV_CALLER"), OsString::from("secret")),
            (OsString::from(lane_var), OsString::from("1")),
            (OsString::from_vec(b"OLD_NON_UTF8_\xff".to_vec()), OsString::from_vec(b"old_\xfe".to_vec())),
        ];
        let caller_env = vec![
            (b"UNCHANGED".to_vec(), b"same".to_vec()),
            (b"LEAP_TEST_COLOR".to_vec(), b"blue".to_vec()),
            (lane_var.as_bytes().to_vec(), b"99".to_vec()),
            (b"NEW_NON_UTF8_\xff".to_vec(), b"val_\xfe\xff".to_vec()),
        ];

        let (mut to_remove, mut to_set) = compute_env_updates(&existing, &caller_env, Some(3));
        to_remove.sort();
        to_set.sort();

        assert_eq!(
            to_remove,
            vec![
                OsString::from(lane_var),
                OsString::from_vec(b"OLD_NON_UTF8_\xff".to_vec()),
                OsString::from("STALE_PREV_CALLER"),
            ],
        );
        assert_eq!(
            to_set,
            vec![
                (OsString::from("LEAP_BUILD_LANES"), OsString::from("3")),
                (OsString::from("LEAP_TEST_COLOR"), OsString::from("blue")),
                (OsString::from_vec(b"NEW_NON_UTF8_\xff".to_vec()), OsString::from_vec(b"val_\xfe\xff".to_vec())),
            ],
        );

        // Unsetting LEAP_TEST_COLOR removes it cleanly when jobs is None.
        let existing_blue = vec![
            (OsString::from("LEAP_TEST_COLOR"), OsString::from("blue")),
            (OsString::from("LEAP_BUILD_LANES"), OsString::from("3")),
        ];
        let (mut rem2, set2) = compute_env_updates(&existing_blue, &[], None);
        rem2.sort();
        assert_eq!(
            rem2,
            vec![OsString::from("LEAP_BUILD_LANES"), OsString::from("LEAP_TEST_COLOR")],
        );
        assert!(set2.is_empty());

        // `BuildRequest`'s `Debug` redacts caller env contents.
        let req = BuildRequest {
            plan_path: PathBuf::from("plan.json"),
            out_dir: PathBuf::from("out"),
            log_path: PathBuf::from("out.log"),
            cwd: PathBuf::from("."),
            targets: vec!["M".into()],
            jobs: None,
            env: vec![(b"SECRET_TOKEN".to_vec(), b"super-secret-value".to_vec())],
            preverified_hits: Vec::new(),
        };
        let dbg = format!("{req:?}");
        assert!(!dbg.contains("super-secret-value"), "Debug must redact env values: {dbg}");
        assert!(!dbg.contains("SECRET_TOKEN"), "Debug must redact env keys: {dbg}");
        assert!(dbg.contains("<1 vars>"), "Debug should show var count: {dbg}");
    }

    #[test]
    fn cancel_at_completion_pipe_and_daemon_spec_isolation() {
        // 1. DaemonSpec socket identity separates LEAP_BUILD_CACHE and LEAP_ELAB_SYNC.
        let base_spec = DaemonSpec {
            build_id: "id".into(),
            exe: PathBuf::from("/bin/leap"),
            cache_dir: PathBuf::from("/tmp/cache"),
            base_dir: PathBuf::from("/tmp/base"),
            base_key: [1; 32],
            toolchain: None,
            native_mode: None,
            src_search_path: None,
            build_cache: None,
            elab_sync: None,
            cgroup: Some("0::/user.slice/a.scope".into()),
            natives: BTreeMap::new(),
            native_keys: BTreeMap::new(),
            precompiled: Vec::new(),
        };
        let with_bc = DaemonSpec { build_cache: Some("/tmp/bc-a".into()), ..base_spec.clone() };
        let with_sync = DaemonSpec { elab_sync: Some("1".into()), ..base_spec.clone() };
        let with_cg = DaemonSpec { cgroup: Some("0::/user.slice/b.scope".into()), ..base_spec.clone() };
        assert_ne!(base_spec.socket_hash(), with_bc.socket_hash());
        assert_ne!(base_spec.socket_hash(), with_sync.socket_hash());
        assert_ne!(base_spec.socket_hash(), with_cg.socket_hash());
        assert_ne!(with_bc.socket_hash(), with_sync.socket_hash());

        // 1b. Peer isolation: socket directory enforces 0o700 and rejects group/world permissions or symlinks.
        {
            use std::os::unix::fs::{MetadataExt, PermissionsExt};
            let root = std::env::temp_dir().join(format!("leap-daemon-sockdir-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&root);
            let uid = leap_sys::process::effective_uid();
            let ok_dir = root.join("private");
            ensure_private_socket_dir(&ok_dir, uid).unwrap();
            assert_eq!(std::fs::symlink_metadata(&ok_dir).unwrap().mode() & 0o777, 0o700);
            let wide_dir = root.join("wide");
            std::fs::create_dir_all(&wide_dir).unwrap();
            std::fs::set_permissions(&wide_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
            assert!(ensure_private_socket_dir(&wide_dir, uid).is_err(), "0755 socket dir must be rejected");
            let link_dir = root.join("link");
            std::os::unix::fs::symlink(&ok_dir, &link_dir).unwrap();
            assert!(ensure_private_socket_dir(&link_dir, uid).is_err(), "symlink socket dir must be rejected");
            let _ = std::fs::remove_dir_all(&root);
        }

        // 2. Cancel-at-completion: exit_fd becomes ready AND a cancel byte is queued on the holder pipe.
        //    `wait_runner_fds` reports `Exited` (preferring runner completion), leaving the cancel byte
        //    queued on that pipe; retiring the cancelled holder gives the next request a fresh pipe that
        //    succeeds cleanly instead of immediately seeing `Cancelled` (exit 130).
        let (exit_rx1, exit_tx1) = std::io::pipe().unwrap();
        let (mut cancel_rx1, mut cancel_tx1) = std::io::pipe().unwrap();
        drop(exit_tx1);
        cancel_tx1.write_all(b"C").unwrap();
        assert_eq!(wait_runner_fds(exit_rx1.as_raw_fd(), &mut cancel_rx1).unwrap(), WaitEvent::Exited);
        // Reusing the unretired pipe on a still-running next build would immediately observe the stale cancel byte.
        let (exit_rx_reused, _exit_tx_reused) = std::io::pipe().unwrap();
        assert_eq!(wait_runner_fds(exit_rx_reused.as_raw_fd(), &mut cancel_rx1).unwrap(), WaitEvent::Cancelled);
        // After retiring the cancelled holder, the fresh holder's pipe lets the next build finish cleanly.
        let (exit_rx2, exit_tx2) = std::io::pipe().unwrap();
        let (mut cancel_rx2, _cancel_tx2) = std::io::pipe().unwrap();
        drop(exit_tx2);
        assert_eq!(wait_runner_fds(exit_rx2.as_raw_fd(), &mut cancel_rx2).unwrap(), WaitEvent::Exited);
    }

    #[test]
    fn effective_resource_limits_shares_uncapped_scopes_and_isolates_caps() {
        let root = std::env::temp_dir().join(format!("leap-daemon-limits-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let slice = root.join("user.slice/app.slice");
        let scope_a = slice.join("run-a.scope");
        let scope_b = slice.join("run-b.scope");
        let capped_a = slice.join("capped-a.scope");
        let capped_b = slice.join("capped-b.scope");
        for d in [&scope_a, &scope_b, &capped_a, &capped_b] {
            std::fs::create_dir_all(d).unwrap();
            std::fs::write(d.join("memory.max"), "max\n").unwrap();
            std::fs::write(d.join("memory.high"), "max\n").unwrap();
            std::fs::write(d.join("cpu.max"), "max 100000\n").unwrap();
            std::fs::write(d.join("cpuset.cpus.effective"), "0-15\n").unwrap();
        }
        std::fs::write(slice.join("memory.max"), "max\n").unwrap();
        std::fs::write(capped_a.join("memory.max"), "4294967296\n").unwrap();
        std::fs::write(capped_b.join("memory.max"), "4294967296\n").unwrap();

        let status_16 = "Name:\tleap\nCpus_allowed_list:\t0-15\n";
        let status_8 = "Name:\tleap\nCpus_allowed_list:\t0-7\n";
        let a = super::effective_resource_limits_from(
            Some("0::/user.slice/app.slice/run-a.scope\n"),
            &root,
            Some(status_16),
        );
        let b = super::effective_resource_limits_from(
            Some("0::/user.slice/app.slice/run-b.scope\n"),
            &root,
            Some(status_16),
        );
        let b_8 = super::effective_resource_limits_from(
            Some("0::/user.slice/app.slice/run-b.scope\n"),
            &root,
            Some(status_8),
        );
        let cap_a = super::effective_resource_limits_from(
            Some("0::/user.slice/app.slice/capped-a.scope\n"),
            &root,
            Some(status_16),
        );
        let cap_b = super::effective_resource_limits_from(
            Some("0::/user.slice/app.slice/capped-b.scope\n"),
            &root,
            Some(status_16),
        );
        assert_eq!(a, b, "uncapped transient scopes with identical limits must share one daemon");
        assert_ne!(a, b_8, "different taskset CPU masks must not share a daemon");
        assert_ne!(a, cap_a, "memory-capped scope must not share with uncapped scope");
        assert_ne!(cap_a, cap_b, "separate leaf memory-capped scopes must stay isolated");
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn extensible_holder_reuses_prefix_across_sibling_targets() {
        use super::{CacheAnalysis, CachedModuleSpec, Layout, PrefixHolderHandle, RegisteredModule, layout_fingerprint, plan_holder_reuse};
        use rustc_hash::{FxHashMap, FxHashSet};
        use std::os::unix::net::UnixStream;
        use std::path::Path;

        let make_layout = |ws: &[(&str, Vec<(usize, &str)>, bool)]| -> Layout {
            let mut names = vec!["Init".to_owned()];
            let mut imports = vec![Vec::new()];
            let mut module = vec![false];
            let mut files = vec![PathBuf::new()];
            let mut oleans = vec![None];
            for (name, imps, is_mod) in ws {
                names.push((*name).to_owned());
                imports.push(imps.iter().map(|(j, f)| (*j, (*f).to_owned())).collect());
                module.push(*is_mod);
                files.push(PathBuf::from(format!("{name}.lean")));
                oleans.push(None);
            }
            let n = names.len();
            Layout {
                names,
                imports,
                stock: vec![usize::MAX; n],
                files,
                module,
                deps: 1,
                dep_end: 1,
                unbuildable: FxHashMap::default(),
                sourceless: vec![false; n],
                oleans,
            }
        };

        // Target A (DagSim-like): Shared(1), OnlyA(2), TargetA(3)
        let lay_a = make_layout(&[
            ("Shared", vec![(0, "")], true),
            ("OnlyA", vec![(1, "p")], true),
            ("TargetA", vec![(2, "p")], false),
        ]);
        let (sock, _peer) = UnixStream::pair().unwrap();
        let (_rx, cancel_tx) = std::io::pipe().unwrap();
        let pid = std::process::id() as libc::pid_t;
        let (dummy_fd, _dummy_tx) = std::io::pipe().unwrap();
        let pidfd = std::os::fd::OwnedFd::from(dummy_fd);
        let h_shared = [1u8; 32];
        let h_only_a = [2u8; 32];
        let h_only_b = [3u8; 32];
        let mut name_to_idx = FxHashMap::default();
        for (k, name) in lay_a.names.iter().enumerate() {
            name_to_idx.insert(name.clone(), k);
        }
        let ws_modules: Vec<RegisteredModule> = (1..lay_a.names.len())
            .map(|k| RegisteredModule {
                name: lay_a.names[k].clone(),
                imports: lay_a.imports[k].clone(),
                is_module: lay_a.module[k],
                file: lay_a.files[k].clone(),
                olean: lay_a.oleans[k].clone(),
            })
            .collect();
        let mut installed = FxHashMap::default();
        installed.insert(1, h_shared);
        installed.insert(2, h_only_a);
        let mut holder = PrefixHolderHandle {
            pid,
            pidfd,
            exited: std::cell::Cell::new(false),
            sock,
            cancel_tx,
            deps: 1,
            extensible: true,
            layout_key: layout_fingerprint(&lay_a),
            ws_natives_key: [0u8; 32],
            cwd: PathBuf::from("/ws"),
            leap_only: false,
            ws_modules,
            name_to_idx,
            installed,
            rejected_prefix: FxHashSet::default(),
        };

        // Switch to sibling Target B (KernelSound-like): Shared(1), OnlyB(2), TargetB(3).
        let lay_b = make_layout(&[
            ("Shared", vec![(0, "")], true),
            ("OnlyB", vec![(1, "p")], true),
            ("TargetB", vec![(2, "p")], false),
        ]);
        let analysis_b = CacheAnalysis {
            exact_hits: vec![None, Some((h_shared, h_shared, false)), Some((h_only_b, h_only_b, false)), None],
            needed_prefix: vec![
                CachedModuleSpec { index: 1, artifact: h_shared, public_hash: h_shared, is_stand_in: false },
                CachedModuleSpec { index: 2, artifact: h_only_b, public_hash: h_only_b, is_stand_in: false },
            ],
            uncached_modules: vec![3],
        };
        let rp = plan_holder_reuse(&holder, &lay_b, layout_fingerprint(&lay_b), [0u8; 32], &analysis_b, Path::new("/ws"), false)
            .expect("sibling target must reuse holder");
        assert_eq!(rp.new_modules.len(), 2, "OnlyB and TargetB should be appended");
        assert_eq!(rp.new_modules[0].name, "OnlyB");
        assert_eq!(rp.new_modules[0].imports, vec![(1, "p".to_owned())]);
        assert_eq!(rp.new_modules[1].name, "TargetB");
        assert_eq!(rp.new_modules[1].imports, vec![(4, "p".to_owned())]);
        assert_eq!(rp.delta_prefix.len(), 1, "Shared is already installed; only OnlyB needs restore");
        assert_eq!(rp.delta_prefix[0].index, 4);
        assert_eq!(rp.req_to_holder, vec![0, 1, 4, 5]);

        // Apply extension to holder state, then return to Target A -> zero new modules, zero restores.
        for m in rp.new_modules {
            let idx = holder.deps + holder.ws_modules.len();
            holder.name_to_idx.insert(m.name.clone(), idx);
            holder.ws_modules.push(m);
        }
        holder.installed.insert(4, h_only_b);

        let analysis_a = CacheAnalysis {
            exact_hits: vec![None, Some((h_shared, h_shared, false)), Some((h_only_a, h_only_a, false)), None],
            needed_prefix: vec![
                CachedModuleSpec { index: 1, artifact: h_shared, public_hash: h_shared, is_stand_in: false },
                CachedModuleSpec { index: 2, artifact: h_only_a, public_hash: h_only_a, is_stand_in: false },
            ],
            uncached_modules: vec![3],
        };
        let rp_ret = plan_holder_reuse(&holder, &lay_a, layout_fingerprint(&lay_a), [0u8; 32], &analysis_a, Path::new("/ws"), false)
            .expect("returning to Target A must reuse holder");
        assert!(rp_ret.new_modules.is_empty());
        assert!(rp_ret.delta_prefix.is_empty(), "returning to Target A must restore zero modules");
        assert_eq!(rp_ret.req_to_holder, vec![0, 1, 2, 3]);

        // Changing Shared's installed hash must invalidate the holder.
        let analysis_stale = CacheAnalysis {
            exact_hits: vec![None, Some(([9u8; 32], [9u8; 32], false)), Some((h_only_a, h_only_a, false)), None],
            needed_prefix: vec![],
            uncached_modules: vec![3],
        };
        assert!(
            plan_holder_reuse(&holder, &lay_a, layout_fingerprint(&lay_a), [0u8; 32], &analysis_stale, Path::new("/ws"), false).is_none(),
            "stale installed module must invalidate holder"
        );

        // Changing OnlyB's header/imports must invalidate the holder.
        let lay_b_hdr = make_layout(&[
            ("Shared", vec![(0, "")], true),
            ("OnlyB", vec![(1, "p")], false),
            ("TargetB", vec![(2, "p")], false),
        ]);
        assert!(
            plan_holder_reuse(&holder, &lay_b_hdr, layout_fingerprint(&lay_b_hdr), [0u8; 32], &analysis_b, Path::new("/ws"), false).is_none(),
            "changed is_module header must invalidate holder"
        );

        // Changing workspace native libraries must invalidate the holder.
        assert!(
            plan_holder_reuse(&holder, &lay_a, layout_fingerprint(&lay_a), [7u8; 32], &analysis_a, Path::new("/ws"), false).is_none(),
            "changed workspace native fingerprint must invalidate holder"
        );

        // Mark exited so Drop doesn't kill our own test PID.
        holder.exited.set(true);
    }
}
