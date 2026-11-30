//! Leap's Lean 4.35 Language Server Protocol implementation (`ideas/language-server.md`).
//!
//! Architecture:
//! - Watchdog/coordinator (`watchdog.rs`): speaks LSP on stdio, manages per-file worker processes,
//!   routes document sync and requests, and resolves workspace plans.
//! - File worker (`worker.rs`): owns one open `.lean` document, applies UTF-16 incremental edits
//!   (`file_map.rs`), and publishes diagnostics and `$/lean/fileProgress`.
pub mod file_map;
pub mod jsonrpc;
pub mod protocol;
pub mod watchdog;
pub mod worker;

/// Run the LSP watchdog/coordinator (`lean --server`, `lake serve`, `leap serve`).
pub fn serve(args: &[String], lake_mode: bool) -> i32 {
    watchdog::run(args, lake_mode)
}

/// Run a per-file LSP worker (`leap-elab lsp-worker` / `lean --worker`).
pub fn worker(args: &[String]) -> i32 {
    worker::run(args)
}
