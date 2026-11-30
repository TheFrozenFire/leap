//! Per-file LSP worker process (`leap-elab lsp-worker`).
//!
//! Runs a dedicated stdin reader thread that tracks the newest document version and answers
//! lightweight requests (`textDocument/documentColor`) immediately, while the main thread
//! owns the `LspSession` (incremental elaborator + command snapshots + kernel worker) and
//! cooperatively cancels stale elaborations whenever a newer `didChange` arrives.
use crate::build::lsp_env::{
    ElaborateEvent, ElaborateOutcome, LspSession, SessionConfig, fatal_header_diagnostic,
};
use crate::lsp::file_map::FileMap;
use crate::lsp::jsonrpc::{self, ErrorCode, Message, RequestId};
use crate::lsp::protocol::*;
use serde_json::{Value, json};
use std::fs::File;
use std::io::{self, BufReader, BufWriter};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;

enum WorkerEvent {
    DidChange(DidChangeTextDocumentParams),
    WaitForDiagnostics { id: RequestId, version: i64 },
    Cancel(RequestId),
    Exit,
}

struct WorkerIo {
    out: Arc<Mutex<BufWriter<File>>>,
    uri: String,
    incremental_diagnostic_support: bool,
    /// Accumulated diagnostics for the current version (used when client lacks `incrementalDiagnosticSupport`).
    accumulated_diags: Vec<LeanDiagnostic>,
}

impl WorkerIo {
    fn write_msg(&self, msg: &Message) -> io::Result<()> {
        let mut guard = self.out.lock().expect("stdout lock");
        jsonrpc::write_message(&mut *guard, msg)
    }

    fn emit_progress(&self, version: i64, processing: Vec<LeanFileProgressProcessingInfo>) -> io::Result<()> {
        let params = LeanFileProgressParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: self.uri.clone(),
                version: Some(version),
            },
            processing,
        };
        self.write_msg(&Message::notification(
            "$/lean/fileProgress",
            serde_json::to_value(params).expect("serialize LeanFileProgressParams"),
        ))
    }

    fn emit_diagnostics(&mut self, version: i64, diagnostics: Vec<LeanDiagnostic>, incremental: bool) -> io::Result<()> {
        if !incremental {
            self.accumulated_diags = diagnostics.clone();
        } else {
            self.accumulated_diags.extend(diagnostics.iter().cloned());
        }
        let (payload, is_inc) = if self.incremental_diagnostic_support {
            (diagnostics, Some(incremental))
        } else {
            (self.accumulated_diags.clone(), None)
        };
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(version),
            is_incremental: is_inc,
            diagnostics: payload,
        };
        self.write_msg(&Message::notification(
            "textDocument/publishDiagnostics",
            serde_json::to_value(params).expect("serialize PublishDiagnosticsParams"),
        ))
    }
}

pub fn run(_args: &[String]) -> i32 {
    lean_rt::obj::prepare_file_build_allocator();

    let protocol_out = match crate::lsp::take_protocol_stdout() {
        Ok(w) => Arc::new(Mutex::new(w)),
        Err(e) => {
            eprintln!("leap-lsp-worker: failed to detach protocol stdout: {e}");
            return 1;
        }
    };
    let mut stdin = BufReader::new(io::stdin());

    let init: WorkerInitParams = match jsonrpc::read_message(&mut stdin) {
        Ok(Some(Message::Notification { method, params })) if method == "$/leap/workerInit" => {
            match serde_json::from_value(params) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("leap-lsp-worker: invalid workerInit params: {e}");
                    return 1;
                }
            }
        }
        Ok(None) => return 0,
        _ => return 1,
    };

    let latest_version = Arc::new(AtomicI64::new(init.version));
    let exiting = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<WorkerEvent>();

    // Dedicated stdin reader thread so `didChange` preempts in-flight elaboration immediately
    // and `textDocument/documentColor` never blocks on elaboration.
    let reader_latest = latest_version.clone();
    let reader_exiting = exiting.clone();
    let reader_out = protocol_out.clone();
    thread::spawn(move || {
        loop {
            match jsonrpc::read_message(&mut stdin) {
                Ok(Some(Message::Notification { method, params })) => match method.as_str() {
                    "exit" => {
                        reader_exiting.store(true, Ordering::Release);
                        crate::lsp::set_cancelled(true);
                        let _ = tx.send(WorkerEvent::Exit);
                        break;
                    }
                    "textDocument/didChange" => {
                        if let Ok(change) = serde_json::from_value::<DidChangeTextDocumentParams>(params) {
                            let next_v = change
                                .text_document
                                .version
                                .unwrap_or_else(|| reader_latest.load(Ordering::Acquire) + 1);
                            reader_latest.store(next_v, Ordering::Release);
                            crate::lsp::set_cancelled(true);
                            if tx.send(WorkerEvent::DidChange(change)).is_err() {
                                break;
                            }
                        }
                    }
                    "$/cancelRequest" => {
                        if let Ok(cancel) = serde_json::from_value::<CancelParams>(params) {
                            let _ = tx.send(WorkerEvent::Cancel(cancel.id));
                        }
                    }
                    "textDocument/didSave" => {}
                    _ => {}
                },
                Ok(Some(Message::Request { id, method, params })) => match method.as_str() {
                    "textDocument/documentColor" => {
                        let mut guard = reader_out.lock().expect("stdout lock");
                        let _ = jsonrpc::write_message(&mut *guard, &Message::response(id, Value::Array(Vec::new())));
                    }
                    "textDocument/waitForDiagnostics" => {
                        match serde_json::from_value::<WaitForDiagnosticsParams>(params) {
                            Ok(wait) => {
                                if tx.send(WorkerEvent::WaitForDiagnostics { id, version: wait.version }).is_err() {
                                    break;
                                }
                            }
                            Err(e) => {
                                let mut guard = reader_out.lock().expect("stdout lock");
                                let _ = jsonrpc::write_message(
                                    &mut *guard,
                                    &Message::error(id, ErrorCode::InvalidParams, format!("invalid waitForDiagnostics params: {e}")),
                                );
                            }
                        }
                    }
                    _ => {
                        let mut guard = reader_out.lock().expect("stdout lock");
                        let _ = jsonrpc::write_message(
                            &mut *guard,
                            &Message::error(id, ErrorCode::MethodNotFound, format!("No request handler found for '{method}'")),
                        );
                    }
                },
                Ok(Some(_)) => {}
                Ok(None) | Err(_) => {
                    reader_exiting.store(true, Ordering::Release);
                    crate::lsp::set_cancelled(true);
                    let _ = tx.send(WorkerEvent::Exit);
                    break;
                }
            }
        }
    });

    let mut io_out = WorkerIo {
        out: protocol_out,
        uri: init.uri.clone(),
        incremental_diagnostic_support: init.incremental_diagnostic_support,
        accumulated_diags: Vec::new(),
    };
    let mut file_map = FileMap::new(&init.text);
    let mut version = init.version;
    let mut processed_version: i64 = -1;
    let mut waiters: Vec<(RequestId, i64)> = Vec::new();
    let stats_enabled = std::env::var_os("LEAP_LSP_STATS").is_some();

    let flush_waiters = |io_out: &WorkerIo, waiters: &mut Vec<(RequestId, i64)>, processed: i64| -> io::Result<()> {
        let mut remaining = Vec::new();
        for (id, target) in waiters.drain(..) {
            if target <= processed {
                io_out.write_msg(&Message::response(id, json!({})))?;
            } else {
                remaining.push((id, target));
            }
        }
        *waiters = remaining;
        Ok(())
    };

    // Emit initial processing range immediately so client sees progress while loading deps.
    let _ = io_out.emit_progress(
        version,
        vec![LeanFileProgressProcessingInfo {
            range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
            kind: LeanFileProgressKind::Processing as u8,
        }],
    );

    // Open incremental session (or enter fatal-header recovery mode if header/imports failed).
    let mut session: Option<LspSession> = if let Some(err) = init.startup_error {
        let diag = fatal_header_diagnostic(&file_map, 0, err);
        let _ = io_out.emit_diagnostics(version, vec![diag], false);
        let _ = io_out.emit_progress(
            version,
            vec![LeanFileProgressProcessingInfo {
                range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                kind: LeanFileProgressKind::FatalError as u8,
            }],
        );
        processed_version = version;
        None
    } else {
        let config = SessionConfig {
            set_dir: PathBuf::from(&init.set_dir),
            file_path: PathBuf::from(&init.file_path),
            module_name: init.module_name.clone(),
            settings: init.module_settings.clone(),
            natives: init.natives.iter().map(|(k, v)| (k.clone(), PathBuf::from(v))).collect(),
            precompiled: init.precompiled.clone(),
            silent_diagnostic_support: init.silent_diagnostic_support,
        };
        match LspSession::open(config, &file_map) {
            Ok(s) => Some(s),
            Err((pos, err)) => {
                let diag = fatal_header_diagnostic(&file_map, pos, err);
                let _ = io_out.emit_diagnostics(version, vec![diag], false);
                let _ = io_out.emit_progress(
                    version,
                    vec![LeanFileProgressProcessingInfo {
                        range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                        kind: LeanFileProgressKind::FatalError as u8,
                    }],
                );
                processed_version = version;
                None
            }
        }
    };

    let mut need_elaborate = session.is_some();
    let mut is_initial = true;

    loop {
        if need_elaborate {
            if latest_version.load(Ordering::Acquire) > version || exiting.load(Ordering::Acquire) {
                need_elaborate = false;
            } else {
                crate::lsp::set_cancelled(false);
                if latest_version.load(Ordering::Acquire) > version || exiting.load(Ordering::Acquire) {
                    crate::lsp::set_cancelled(true);
                    need_elaborate = false;
                }
            }
        }

        if need_elaborate {
            let outcome = if let Some(sess) = session.as_mut() {
                let my_version = version;
                let latest_ref = &latest_version;
                let exiting_ref = &exiting;
                let is_cancelled = || {
                    latest_ref.load(Ordering::Acquire) > my_version || exiting_ref.load(Ordering::Acquire)
                };
                sess.elaborate(&file_map, is_initial, &is_cancelled, |ev| match ev {
                    ElaborateEvent::Progress { start_byte, end_byte } => {
                        let range = Range {
                            start: file_map.utf8_to_lsp(start_byte),
                            end: file_map.utf8_to_lsp(end_byte),
                        };
                        let _ = io_out.emit_progress(
                            my_version,
                            vec![LeanFileProgressProcessingInfo {
                                range,
                                kind: LeanFileProgressKind::Processing as u8,
                            }],
                        );
                    }
                    ElaborateEvent::Diagnostics { diagnostics, is_incremental } => {
                        let _ = io_out.emit_diagnostics(my_version, diagnostics, is_incremental);
                    }
                    ElaborateEvent::Fatal { diagnostics } => {
                        let _ = io_out.emit_diagnostics(my_version, diagnostics, false);
                        let _ = io_out.emit_progress(
                            my_version,
                            vec![LeanFileProgressProcessingInfo {
                                range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                                kind: LeanFileProgressKind::FatalError as u8,
                            }],
                        );
                    }
                })
            } else {
                ElaborateOutcome::HeaderChanged
            };

            is_initial = false;
            need_elaborate = false;

            match outcome {
                ElaborateOutcome::Done { reused_commands, elaborated_commands, kernel_resubmitted } => {
                    if stats_enabled {
                        eprintln!(
                            "leap-lsp-stats: uri={} version={} reused={} elaborated={} kernel_resubmitted={}",
                            io_out.uri, version, reused_commands, elaborated_commands, kernel_resubmitted
                        );
                    }
                    if io_out.emit_progress(version, Vec::new()).is_err() {
                        return 1;
                    }
                    processed_version = version;
                    if flush_waiters(&io_out, &mut waiters, processed_version).is_err() {
                        return 1;
                    }
                }
                ElaborateOutcome::FatalHeader => {
                    processed_version = version;
                    if flush_waiters(&io_out, &mut waiters, processed_version).is_err() {
                        return 1;
                    }
                }
                ElaborateOutcome::HeaderChanged => {
                    let params = HeaderChangedParams {
                        uri: io_out.uri.clone(),
                        version,
                        text: file_map.text().to_owned(),
                    };
                    let _ = io_out.write_msg(&Message::notification(
                        "$/leap/headerChanged",
                        serde_json::to_value(params).expect("serialize HeaderChangedParams"),
                    ));
                    return 0;
                }
                ElaborateOutcome::Cancelled => {}
            }
        }

        // Wait for at least one event, then drain all currently queued events so rapid typing coalesces.
        let first = match rx.recv() {
            Ok(ev) => ev,
            Err(_) => return 0,
        };
        let mut events = vec![first];
        while let Ok(ev) = rx.try_recv() {
            events.push(ev);
        }

        let mut restart_for_header = false;
        for ev in events {
            match ev {
                WorkerEvent::Exit => return 0,
                WorkerEvent::DidChange(change) => {
                    if let Some(v) = change.text_document.version {
                        version = v;
                    }
                    if !change.content_changes.is_empty() {
                        file_map.apply_changes(&change.content_changes);
                        if session.is_none() {
                            restart_for_header = true;
                        } else {
                            need_elaborate = true;
                        }
                    } else if version > processed_version && !need_elaborate && !restart_for_header {
                        processed_version = version;
                        let _ = flush_waiters(&io_out, &mut waiters, processed_version);
                    }
                }
                WorkerEvent::WaitForDiagnostics { id, version: target } => {
                    if target <= processed_version && !need_elaborate && !restart_for_header {
                        if io_out.write_msg(&Message::response(id, json!({}))).is_err() {
                            return 1;
                        }
                    } else {
                        waiters.push((id, target));
                    }
                }
                WorkerEvent::Cancel(cancel_id) => {
                    if let Some(idx) = waiters.iter().position(|(id, _)| *id == cancel_id) {
                        let (id, _) = waiters.remove(idx);
                        let _ = io_out.write_msg(&Message::error(id, ErrorCode::RequestCancelled, ""));
                    }
                }
            }
        }
        if restart_for_header {
            let params = HeaderChangedParams {
                uri: io_out.uri.clone(),
                version,
                text: file_map.text().to_owned(),
            };
            let _ = io_out.write_msg(&Message::notification(
                "$/leap/headerChanged",
                serde_json::to_value(params).expect("serialize HeaderChangedParams"),
            ));
            return 0;
        }
    }
}
