//! Criterion benches for `whnf`, `is_def_eq`, and `intern_slow`. Cargo compiles a bench as its own
//! crate, and the library exports only `artifact`, so this root repeats the binary's module list.
//! Keep that list identical to `main.rs`.
use leap_elab::artifact;
mod build;
mod cli;
mod launch;
mod lsp;
mod shared;
mod elab;
mod env;
mod expr;
mod branch_terms;
mod instr;
mod info;
mod ingest;
mod json;
mod kernel;
mod known;
mod lean_map;
mod level;
mod meta;
mod modules;
mod name;
mod parse;
mod core;
mod pp;
mod pretty;
mod tactic_dump;
mod record;
mod record_bin;
mod stack;
mod syntax;
mod term;
mod units;
mod snapshot;
pub use snapshot::{load, load_with_artifacts};

include!("global_alloc.rs");

mod hot_path;

fn main() {
    // Match a file build's small-object chunks and mimalloc tuning. The chunk layout locks on the
    // first Lean allocation, so this runs before any bench builds a term.
    lean_rt::obj::prepare_file_build_allocator();
    leap_sys::allocator::configure_build_allocator();
    hot_path::benches();
}
