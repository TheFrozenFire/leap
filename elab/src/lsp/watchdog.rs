//! LSP Watchdog / Coordinator process (`lean --server`, `lake serve`, `leap serve`).
//!
//! Owns the client stdio JSON-RPC stream, performs the `initialize`/`initialized` handshake,
//! resolves workspace plans & dependency sets, spawns and supervises one isolated
//! `leap-elab lsp-worker` child process per open file, handles header-change worker restarts,
//! routes notifications/requests/cancellations, and enforces clean LSP `shutdown`/`exit`.
use crate::lsp::jsonrpc::{self, ErrorCode, Message, RequestId};
use crate::lsp::protocol::*;
use rustc_hash::FxHashMap;
use serde_json::{Value, json};
use std::fs::File;
use std::io::{self, BufReader, BufWriter};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;

enum Event {
    Client(io::Result<Option<Message>>),
    WorkerMsg { uri: String, generation: u64, msg: Message },
    WorkerEof { uri: String, generation: u64 },
}

struct WorkerHandle {
    generation: u64,
    child: Child,
    stdin: BufWriter<ChildStdin>,
    latest_version: i64,
    dependency_build_mode: DependencyBuildMode,
}

impl WorkerHandle {
    fn send(&mut self, msg: &Message) -> io::Result<()> {
        jsonrpc::write_message(&mut self.stdin, msg)
    }

    fn terminate(mut self) {
        let _ = self.send(&Message::notification("exit", Value::Null));
        drop(self.stdin);
        for _ in 0..20 {
            if let Ok(Some(_)) = self.child.try_wait() {
                return;
            }
            thread::sleep(std::time::Duration::from_millis(10));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct PendingRequest {
    uri: String,
    method: String,
    params: Value,
}

struct Watchdog {
    out: BufWriter<File>,
    tx: Sender<Event>,
    workers: FxHashMap<String, WorkerHandle>,
    pending_requests: FxHashMap<RequestId, PendingRequest>,
    next_gen: u64,
    incremental_diagnostic_support: bool,
    silent_diagnostic_support: bool,
    has_widgets: bool,
    init_params_json: String,
    workspace_dir: String,
    lake_mode: bool,
}

impl Watchdog {
    fn write_client(&mut self, msg: &Message) -> io::Result<()> {
        jsonrpc::write_message(&mut self.out, msg)
    }

    fn spawn_worker(
        &mut self,
        uri: String,
        version: i64,
        text: String,
        dependency_build_mode: DependencyBuildMode,
        preserve_waiters: bool,
    ) -> io::Result<()> {
        if let Some(old) = self.workers.remove(&uri) {
            if !preserve_waiters {
                self.fail_pending_for_uri(&uri, ErrorCode::WorkerExited, "File worker restarted.");
            }
            old.terminate();
        }
        let generation = self.next_gen;
        self.next_gen += 1;

        let setup = crate::cli::resolve_lsp_document(
            &uri,
            &text,
            Path::new(&self.workspace_dir),
            self.lake_mode,
            dependency_build_mode,
        );

        let exe = std::env::current_exe()?;
        let parent = unsafe { libc::getpid() };
        let mut cmd = Command::new(exe);
        cmd.arg("lsp-worker")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        if !setup.src_search_path.is_empty() {
            cmd.env("LEAN_SRC_PATH", &setup.src_search_path);
        }
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::process::CommandExt;
            unsafe {
                cmd.pre_exec(move || {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        libc::_exit(1);
                    }
                    Ok(())
                });
            }
        }
        let mut child = cmd.spawn()?;

        let child_stdin = child.stdin.take().expect("piped worker stdin");
        let child_stdout = child.stdout.take().expect("piped worker stdout");
        let tx = self.tx.clone();
        let reader_uri = uri.clone();
        thread::spawn(move || {
            let mut reader = BufReader::new(child_stdout);
            loop {
                match jsonrpc::read_message(&mut reader) {
                    Ok(Some(msg)) => {
                        if tx.send(Event::WorkerMsg { uri: reader_uri.clone(), generation, msg }).is_err() {
                            break;
                        }
                    }
                    Ok(None) | Err(_) => {
                        let _ = tx.send(Event::WorkerEof { uri: reader_uri, generation });
                        break;
                    }
                }
            }
        });

        let mut handle = WorkerHandle {
            generation,
            child,
            stdin: BufWriter::new(child_stdin),
            latest_version: version,
            dependency_build_mode,
        };
        let init_params = WorkerInitParams {
            uri: uri.clone(),
            version,
            text,
            dependency_build_mode,
            incremental_diagnostic_support: self.incremental_diagnostic_support,
            silent_diagnostic_support: self.silent_diagnostic_support,
            has_widgets: self.has_widgets,
            init_params_json: self.init_params_json.clone(),
            set_dir: setup.set_dir.display().to_string(),
            file_path: setup.file_path.display().to_string(),
            module_name: setup.module_name,
            module_settings: setup.module_settings,
            natives: setup.natives,
            precompiled: setup.precompiled,
            startup_error: setup.startup_error,
        };
        let init_msg = Message::notification(
            "$/leap/workerInit",
            serde_json::to_value(init_params).expect("serialize WorkerInitParams"),
        );
        handle.send(&init_msg)?;

        // Re-forward preserved pending requests (e.g. `waitForDiagnostics` across a header-change restart).
        if preserve_waiters {
            let to_resend: Vec<(RequestId, String, Value)> = self
                .pending_requests
                .iter()
                .filter(|(_, req)| req.uri == uri)
                .map(|(id, req)| (id.clone(), req.method.clone(), req.params.clone()))
                .collect();
            for (id, method, params) in to_resend {
                let _ = handle.send(&Message::request(id, method, params));
            }
        }

        self.workers.insert(uri, handle);
        Ok(())
    }

    fn fail_pending_for_uri(&mut self, uri: &str, code: ErrorCode, reason: &str) {
        let ids: Vec<RequestId> = self
            .pending_requests
            .iter()
            .filter_map(|(id, req)| (req.uri == uri).then(|| id.clone()))
            .collect();
        for id in ids {
            self.pending_requests.remove(&id);
            let _ = self.write_client(&Message::error(id, code, reason));
        }
    }

    fn close_all_workers(&mut self) {
        let workers: Vec<WorkerHandle> = self.workers.drain().map(|(_, w)| w).collect();
        for w in workers {
            w.terminate();
        }
        self.pending_requests.clear();
    }

    fn handle_client_notification(&mut self, method: String, params: Value) -> io::Result<bool> {
        match method.as_str() {
            "exit" => return Ok(true),
            "textDocument/didOpen" => {
                match serde_json::from_value::<DidOpenTextDocumentParams>(params) {
                    Ok(open) => {
                        let build_mode = open.dependency_build_mode.unwrap_or_default();
                        if let Err(e) = self.spawn_worker(
                            open.text_document.uri.clone(),
                            open.text_document.version,
                            open.text_document.text,
                            build_mode,
                            false,
                        ) {
                            eprintln!("leap-lsp: failed to start file worker for {}: {e}", open.text_document.uri);
                        }
                    }
                    Err(e) => eprintln!("leap-lsp: invalid didOpen params: {e}"),
                }
            }
            "textDocument/didChange" => {
                if let Ok(change) = serde_json::from_value::<DidChangeTextDocumentParams>(params.clone()) {
                    let uri = change.text_document.uri.clone();
                    if let Some(worker) = self.workers.get_mut(&uri) {
                        if let Some(v) = change.text_document.version {
                            worker.latest_version = v;
                        }
                        let _ = worker.send(&Message::notification(method, params));
                    }
                }
            }
            "textDocument/didSave" | "$/lean/rpc/keepAlive" | "$/lean/rpc/release" => {
                if let Some(uri) = extract_uri(&params).map(str::to_owned)
                    && let Some(worker) = self.workers.get_mut(&uri)
                {
                    let _ = worker.send(&Message::notification(method, params));
                }
            }
            "textDocument/didClose" => {
                if let Ok(close) = serde_json::from_value::<DidCloseTextDocumentParams>(params) {
                    let uri = close.text_document.uri;
                    if let Some(worker) = self.workers.remove(&uri) {
                        self.fail_pending_for_uri(&uri, ErrorCode::WorkerExited, "Document closed.");
                        worker.terminate();
                    }
                    let clear = PublishDiagnosticsParams {
                        uri,
                        version: None,
                        is_incremental: self.incremental_diagnostic_support.then_some(false),
                        diagnostics: Vec::new(),
                    };
                    self.write_client(&Message::notification(
                        "textDocument/publishDiagnostics",
                        serde_json::to_value(clear).expect("serialize clear diagnostics"),
                    ))?;
                }
            }
            "$/cancelRequest" => {
                if let Ok(cancel) = serde_json::from_value::<CancelParams>(params.clone())
                    && let Some(uri) = self.pending_requests.get(&cancel.id).map(|r| r.uri.clone())
                    && let Some(worker) = self.workers.get_mut(&uri)
                {
                    let _ = worker.send(&Message::notification(method, params));
                }
            }
            "workspace/didChangeWatchedFiles" | "$/setTrace" => {}
            _ => {}
        }
        Ok(false)
    }

    fn handle_client_request(&mut self, id: RequestId, method: String, params: Value) -> io::Result<bool> {
        if method == "shutdown" {
            self.close_all_workers();
            self.write_client(&Message::response(id, Value::Null))?;
            return Ok(true);
        }
        if !is_supported_worker_request(&method) {
            self.write_client(&Message::error(
                id,
                ErrorCode::MethodNotFound,
                format!("No request handler found for '{method}'"),
            ))?;
            return Ok(false);
        }
        let Some(uri) = extract_uri(&params).map(str::to_owned) else {
            self.write_client(&Message::error(
                id,
                ErrorCode::InvalidParams,
                format!("Cannot determine document URI for '{method}'"),
            ))?;
            return Ok(false);
        };
        let Some(worker) = self.workers.get_mut(&uri) else {
            self.write_client(&Message::error(
                id,
                ErrorCode::InvalidParams,
                format!("Cannot find file worker for '{uri}'"),
            ))?;
            return Ok(false);
        };
        self.pending_requests.insert(
            id.clone(),
            PendingRequest { uri, method: method.clone(), params: params.clone() },
        );
        if let Err(e) = worker.send(&Message::request(id.clone(), method, params)) {
            self.pending_requests.remove(&id);
            self.write_client(&Message::error(
                id,
                ErrorCode::WorkerCrashed,
                format!("Failed to forward request to file worker: {e}"),
            ))?;
        }
        Ok(false)
    }
}

fn is_supported_worker_request(method: &str) -> bool {
    matches!(
        method,
        "textDocument/waitForDiagnostics"
            | "textDocument/documentColor"
            | "textDocument/hover"
            | "textDocument/definition"
            | "textDocument/declaration"
            | "textDocument/typeDefinition"
            | "$/lean/plainGoal"
            | "$/lean/plainTermGoal"
            | "$/lean/rpc/connect"
            | "$/lean/rpc/call"
    )
}

/// Run the LSP watchdog/coordinator over stdio.
pub fn run(_args: &[String], lake_mode: bool) -> i32 {
    let mut stdout = match crate::lsp::take_protocol_stdout() {
        Ok(w) => w,
        Err(e) => {
            eprintln!("leap-lsp: failed to detach protocol stdout: {e}");
            return 1;
        }
    };
    let mut stdin = BufReader::new(io::stdin());

    // 1. Handshake: wait for `initialize`, rejecting other requests with ServerNotInitialized.
    let (init_params, init_params_json): (InitializeParams, String) = loop {
        match jsonrpc::read_message(&mut stdin) {
            Ok(Some(Message::Request { id, method, params })) => {
                if method == "initialize" {
                    let raw_json = params.to_string();
                    let parsed = serde_json::from_value::<InitializeParams>(params).unwrap_or_default();
                    let result = serde_json::to_value(m1_initialize_result()).expect("serialize InitializeResult");
                    if jsonrpc::write_message(&mut stdout, &Message::response(id, result)).is_err() {
                        return 1;
                    }
                    break (parsed, raw_json);
                }
                let _ = jsonrpc::write_message(
                    &mut stdout,
                    &Message::error(id, ErrorCode::ServerNotInitialized, "Server not initialized."),
                );
            }
            Ok(Some(Message::Notification { method, .. })) if method == "exit" => return 1,
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => return 1,
        }
    };

    // 2. Wait for `initialized` notification.
    loop {
        match jsonrpc::read_message(&mut stdin) {
            Ok(Some(Message::Notification { method, .. })) if method == "initialized" => break,
            Ok(Some(Message::Notification { method, .. })) if method == "exit" => return 1,
            Ok(Some(Message::Request { id, method, .. })) if method == "shutdown" => {
                let _ = jsonrpc::write_message(&mut stdout, &Message::response(id, Value::Null));
                return run_post_shutdown(&mut stdin, &mut stdout);
            }
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => return 1,
        }
    }

    // 3. Register `.lean` file watcher (matching stock's Watchdog.lean:1616).
    let register_req = Message::request(
        RequestId::Str("register_lean_watcher".into()),
        "client/registerCapability",
        json!({
            "registrations": [{
                "id": "lean_watcher",
                "method": "workspace/didChangeWatchedFiles",
                "registerOptions": {
                    "watchers": [{ "globPattern": "**/*.lean" }]
                }
            }]
        }),
    );
    if jsonrpc::write_message(&mut stdout, &register_req).is_err() {
        return 1;
    }

    let lean_caps = init_params.capabilities.lean.unwrap_or_default();
    let has_widgets = init_params
        .initialization_options
        .as_ref()
        .and_then(|v| v.get("hasWidgets"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let workspace_dir = init_params
        .root_uri
        .as_deref()
        .and_then(uri_to_path)
        .map(|p| p.display().to_string())
        .or(init_params.root_path)
        .unwrap_or_else(|| {
            std::env::current_dir()
                .map(|p| p.display().to_string())
                .unwrap_or_default()
        });

    let (tx, rx): (Sender<Event>, Receiver<Event>) = mpsc::channel();
    let client_tx = tx.clone();
    thread::spawn(move || {
        loop {
            let msg = jsonrpc::read_message(&mut stdin);
            let done = matches!(&msg, Ok(None) | Err(_));
            if client_tx.send(Event::Client(msg)).is_err() || done {
                break;
            }
        }
    });

    let mut wd = Watchdog {
        out: stdout,
        tx,
        workers: FxHashMap::default(),
        pending_requests: FxHashMap::default(),
        next_gen: 1,
        incremental_diagnostic_support: lean_caps.incremental_diagnostic_support,
        silent_diagnostic_support: lean_caps.silent_diagnostic_support,
        has_widgets,
        init_params_json,
        workspace_dir,
        lake_mode,
    };

    let mut shutdown_requested = false;
    while let Ok(ev) = rx.recv() {
        match ev {
            Event::Client(Ok(Some(msg))) => {
                if shutdown_requested {
                    match msg {
                        Message::Notification { method, .. } if method == "exit" => return 0,
                        Message::Request { id, .. } => {
                            let _ = wd.write_client(&Message::error(
                                id,
                                ErrorCode::InvalidRequest,
                                "Request received after 'shutdown' request.",
                            ));
                        }
                        _ => {}
                    }
                    continue;
                }
                match msg {
                    Message::Notification { method, params } => {
                        match wd.handle_client_notification(method, params) {
                            Ok(true) => {
                                wd.close_all_workers();
                                return 1;
                            }
                            Ok(false) => {}
                            Err(_) => {
                                wd.close_all_workers();
                                return 1;
                            }
                        }
                    }
                    Message::Request { id, method, params } => {
                        match wd.handle_client_request(id, method, params) {
                            Ok(true) => shutdown_requested = true,
                            Ok(false) => {}
                            Err(_) => {
                                wd.close_all_workers();
                                return 1;
                            }
                        }
                    }
                    Message::Response { .. } | Message::ResponseError { .. } => {}
                }
            }
            Event::Client(Ok(None)) => {
                wd.close_all_workers();
                return if shutdown_requested { 0 } else { 1 };
            }
            Event::Client(Err(_)) => {
                wd.close_all_workers();
                return 1;
            }
            Event::WorkerMsg { uri, generation, msg } => {
                let is_current = wd.workers.get(&uri).is_some_and(|w| w.generation == generation);
                if !is_current {
                    continue;
                }
                if let Message::Notification { ref method, ref params } = msg
                    && method == "$/leap/headerChanged"
                {
                    if let Ok(hc) = serde_json::from_value::<HeaderChangedParams>(params.clone()) {
                        let build_mode = wd
                            .workers
                            .get(&uri)
                            .map_or(DependencyBuildMode::Never, |w| w.dependency_build_mode);
                        if let Err(e) = wd.spawn_worker(hc.uri, hc.version, hc.text, build_mode, true) {
                            eprintln!("leap-lsp: failed to restart worker on header change for {uri}: {e}");
                        }
                    }
                    continue;
                }
                match &msg {
                    Message::Response { id, .. } | Message::ResponseError { id, .. } => {
                        wd.pending_requests.remove(id);
                    }
                    _ => {}
                }
                if wd.write_client(&msg).is_err() {
                    wd.close_all_workers();
                    return 1;
                }
            }
            Event::WorkerEof { uri, generation } => {
                if wd.workers.get(&uri).is_some_and(|w| w.generation == generation) {
                    if let Some(mut w) = wd.workers.remove(&uri) {
                        let _ = w.child.wait();
                    }
                    wd.fail_pending_for_uri(&uri, ErrorCode::WorkerCrashed, "File worker crashed.");
                }
            }
        }
    }

    wd.close_all_workers();
    if shutdown_requested { 0 } else { 1 }
}

fn run_post_shutdown(stdin: &mut BufReader<io::Stdin>, stdout: &mut BufWriter<File>) -> i32 {
    loop {
        match jsonrpc::read_message(stdin) {
            Ok(Some(Message::Notification { method, .. })) if method == "exit" => return 0,
            Ok(Some(Message::Request { id, .. })) => {
                let _ = jsonrpc::write_message(
                    stdout,
                    &Message::error(
                        id,
                        ErrorCode::InvalidRequest,
                        "Request received after 'shutdown' request.",
                    ),
                );
            }
            Ok(Some(_)) => {}
            Ok(None) => return 0,
            Err(_) => return 1,
        }
    }
}
