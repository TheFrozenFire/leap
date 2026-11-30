//! Per-file LSP worker process (`leap-elab lsp-worker`).
//!
//! Owns one open `.lean` document, tracks incremental UTF-16 edits in `FileMap`,
//! publishes `textDocument/publishDiagnostics` and `$/lean/fileProgress`, and serves
//! per-document requests (`textDocument/waitForDiagnostics`, `textDocument/documentColor`).
use crate::lsp::file_map::FileMap;
use crate::lsp::jsonrpc::{self, ErrorCode, Message, RequestId};
use crate::lsp::protocol::*;
use serde_json::{Value, json};
use std::io::{self, BufReader, BufWriter};

struct WorkerState {
    uri: String,
    version: i64,
    processed_version: i64,
    file_map: FileMap,
    incremental_diagnostic_support: bool,
    waiters: Vec<(RequestId, i64)>,
}

impl WorkerState {
    fn emit_progress(&self, out: &mut BufWriter<io::Stdout>, processing: Vec<LeanFileProgressProcessingInfo>) -> io::Result<()> {
        let params = LeanFileProgressParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: self.uri.clone(),
                version: Some(self.version),
            },
            processing,
        };
        jsonrpc::write_message(
            out,
            &Message::notification(
                "$/lean/fileProgress",
                serde_json::to_value(params).expect("serialize LeanFileProgressParams"),
            ),
        )
    }

    fn emit_diagnostics(&self, out: &mut BufWriter<io::Stdout>, diagnostics: Vec<LeanDiagnostic>, incremental: bool) -> io::Result<()> {
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(self.version),
            is_incremental: self.incremental_diagnostic_support.then_some(incremental),
            diagnostics,
        };
        jsonrpc::write_message(
            out,
            &Message::notification(
                "textDocument/publishDiagnostics",
                serde_json::to_value(params).expect("serialize PublishDiagnosticsParams"),
            ),
        )
    }

    fn process_current(&mut self, out: &mut BufWriter<io::Stdout>) -> io::Result<()> {
        let full_range = Range {
            start: Position { line: 0, character: 0 },
            end: self.file_map.end_position(),
        };
        self.emit_progress(
            out,
            vec![LeanFileProgressProcessingInfo {
                range: full_range,
                kind: LeanFileProgressKind::Processing as u8,
            }],
        )?;
        // Slice 1 lifecycle worker: emits empty diagnostics and completion progress.
        // Slice 2 plugs leap's incremental command elaborator and snapshots here.
        self.emit_diagnostics(out, Vec::new(), false)?;
        self.emit_progress(out, Vec::new())?;
        self.processed_version = self.version;
        self.flush_waiters(out)
    }

    fn flush_waiters(&mut self, out: &mut BufWriter<io::Stdout>) -> io::Result<()> {
        let processed = self.processed_version;
        let mut remaining = Vec::new();
        for (id, target_version) in self.waiters.drain(..) {
            if target_version <= processed {
                jsonrpc::write_message(out, &Message::response(id, json!({})))?;
            } else {
                remaining.push((id, target_version));
            }
        }
        self.waiters = remaining;
        Ok(())
    }
}

pub fn run(_args: &[String]) -> i32 {
    let mut stdin = BufReader::new(io::stdin());
    let mut stdout = BufWriter::new(io::stdout());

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

    let mut state = WorkerState {
        uri: init.uri,
        version: init.version,
        processed_version: -1,
        file_map: FileMap::new(&init.text),
        incremental_diagnostic_support: init.incremental_diagnostic_support,
        waiters: Vec::new(),
    };

    if state.process_current(&mut stdout).is_err() {
        return 1;
    }

    loop {
        match jsonrpc::read_message(&mut stdin) {
            Ok(Some(Message::Notification { method, params })) => match method.as_str() {
                "exit" => return 0,
                "textDocument/didChange" => {
                    if let Ok(change) = serde_json::from_value::<DidChangeTextDocumentParams>(params) {
                        if let Some(v) = change.text_document.version {
                            state.version = v;
                        }
                        if !change.content_changes.is_empty() {
                            state.file_map.apply_changes(&change.content_changes);
                            if state.process_current(&mut stdout).is_err() {
                                return 1;
                            }
                        } else if state.flush_waiters(&mut stdout).is_err() {
                            return 1;
                        }
                    }
                }
                "$/cancelRequest" => {
                    if let Ok(cancel) = serde_json::from_value::<CancelParams>(params)
                        && let Some(idx) = state.waiters.iter().position(|(id, _)| *id == cancel.id)
                    {
                        let (id, _) = state.waiters.remove(idx);
                        let _ = jsonrpc::write_message(
                            &mut stdout,
                            &Message::error(id, ErrorCode::RequestCancelled, ""),
                        );
                    }
                }
                "textDocument/didSave" => {}
                _ => {}
            },
            Ok(Some(Message::Request { id, method, params })) => match method.as_str() {
                "textDocument/documentColor" => {
                    if jsonrpc::write_message(&mut stdout, &Message::response(id, Value::Array(Vec::new()))).is_err() {
                        return 1;
                    }
                }
                "textDocument/waitForDiagnostics" => {
                    match serde_json::from_value::<WaitForDiagnosticsParams>(params) {
                        Ok(wait) => {
                            if wait.version <= state.processed_version {
                                if jsonrpc::write_message(&mut stdout, &Message::response(id, json!({}))).is_err() {
                                    return 1;
                                }
                            } else {
                                state.waiters.push((id, wait.version));
                            }
                        }
                        Err(e) => {
                            let _ = jsonrpc::write_message(
                                &mut stdout,
                                &Message::error(id, ErrorCode::InvalidParams, format!("invalid waitForDiagnostics params: {e}")),
                            );
                        }
                    }
                }
                _ => {
                    let _ = jsonrpc::write_message(
                        &mut stdout,
                        &Message::error(id, ErrorCode::MethodNotFound, format!("No request handler found for '{method}'")),
                    );
                }
            },
            Ok(Some(_)) => {}
            Ok(None) => return 0,
            Err(_) => return 1,
        }
    }
}
