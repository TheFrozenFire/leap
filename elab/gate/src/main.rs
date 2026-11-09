#[macro_use]
#[path = "../../../kernel/src/verified_macros.rs"]
pub mod verified_macros;
#[macro_use]
#[path = "../../../kernel/src/verified_engine_macros.rs"]
pub mod verified_engine_macros;
#[path = "../../../kernel/src/arena.rs"]
pub mod arena;
#[path = "../../../kernel/src/builtins.rs"]
pub mod builtins;
#[path = "../../../kernel/src/check.rs"]
pub mod check;
/// The kernel module with the snapshot code as a child (see build.rs).
#[allow(clippy::all)]
pub mod env {
    include!(concat!(env!("OUT_DIR"), "/env.rs"));
}
#[path = "../../../kernel/src/error.rs"]
pub mod error;
#[path = "../../../kernel/src/error_ast.rs"]
pub mod error_ast;
#[path = "../../../kernel/src/declaration.rs"]
pub mod declaration;
#[path = "../../../kernel/src/flat.rs"]
pub mod flat;
#[path = "../../../kernel/src/storage.rs"]
pub mod storage;
#[path = "../../../kernel/src/expr_ast.rs"]
pub mod expr_ast;
#[path = "../../../kernel/src/inductive.rs"]
pub mod inductive;
#[path = "../../../kernel/src/ingest.rs"]
pub mod ingest;
#[path = "../../../kernel/src/json.rs"]
pub mod json;
#[path = "../../../kernel/src/level_ast.rs"]
pub mod level_ast;
#[path = "../../../kernel/src/native.rs"]
pub mod native;
#[path = "../../../kernel/src/nbe.rs"]
pub mod nbe;
/// The kernel's `parse` module, with the gate's trusted reader as a child module.
pub mod parse {
    include!(concat!(env!("OUT_DIR"), "/parse.rs"));
}
#[path = "../../../kernel/src/quotient.rs"]
pub mod quotient;
#[path = "../../../kernel/src/scope_backend.rs"]
pub mod scope_backend;
#[path = "../../../kernel/src/scope_store.rs"]
pub mod scope_store;
#[path = "../../../kernel/src/small_args.rs"]
pub mod small_args;
#[path = "../../../kernel/src/table.rs"]
pub mod table;
/// The kernel module with the snapshot code as a child (see build.rs).
#[allow(clippy::all)]
pub mod term {
    include!(concat!(env!("OUT_DIR"), "/term.rs"));
}
#[path = "../../../kernel/src/universe.rs"]
pub mod universe;
/// The kernel module with the snapshot code as a child (see build.rs).
#[allow(clippy::all)]
pub mod verified_arena {
    include!(concat!(env!("OUT_DIR"), "/verified_arena.rs"));
}
/// The kernel module with the snapshot code as a child (see build.rs).
#[allow(clippy::all)]
pub mod verified_cache {
    include!(concat!(env!("OUT_DIR"), "/verified_cache.rs"));
}
#[path = "../../../kernel/src/verified_driver.rs"]
pub mod verified_driver;
/// The kernel module with the snapshot code as a child (see build.rs).
#[allow(clippy::all)]
pub mod verified_interner {
    include!(concat!(env!("OUT_DIR"), "/verified_interner.rs"));
}
#[path = "../../../kernel/src/verified_leaf_scope.rs"]
pub mod verified_leaf_scope;
#[path = "../../../kernel/src/verified_level.rs"]
pub mod verified_level;
#[path = "../../../kernel/src/verified_level_scope.rs"]
pub mod verified_level_scope;
#[path = "../../../kernel/src/verified_level_store.rs"]
pub mod verified_level_store;
#[path = "../../../kernel/src/verified_level_subst.rs"]
pub mod verified_level_subst;
#[path = "../../../kernel/src/verified_metadata.rs"]
pub mod verified_metadata;
#[path = "../../../kernel/src/verified_node_eq.rs"]
pub mod verified_node_eq;
#[path = "../../../kernel/src/verified_scope.rs"]
pub mod verified_scope;
#[path = "../../../kernel/src/verified_scope_engine.rs"]
pub mod verified_scope_engine;
#[path = "../../../kernel/src/verified_shift.rs"]
pub mod verified_shift;
#[path = "../../../kernel/src/verified_structural.rs"]
pub mod verified_structural;
#[path = "../../../kernel/src/verified_universe.rs"]
pub mod verified_universe;

mod gate;
mod modules;
mod snapshot;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let run: Box<dyn FnOnce() -> i32 + Send> = match args.len() {
        5 => Box::new(move || gate::run(&args[1], &args[2], &args[3], &args[4])),
        3 if args[1] == "modules" => Box::new(move || modules::run(&args[2])),
        _ => {
            eprintln!("usage: leap-gate EXPORT CORPUS FRAGMENTS OUT | leap-gate modules EXPORT");
            std::process::exit(2);
        }
    };
    let worker = std::thread::Builder::new().name("gate".into()).stack_size(parse::STACK_BYTES).spawn(run).expect("gate thread");
    std::process::exit(worker.join().map_or(1, |r| r));
}
