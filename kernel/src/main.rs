#[macro_use]
mod verified_macros;
#[macro_use]
mod verified_engine_macros;
mod arena;
mod builtins;
mod check;
#[cfg(feature = "diagnostic")]
mod diagnostic;
mod env;
mod error;
mod error_ast;
mod expr_ast;
mod inductive;
mod ingest;
mod json;
mod level_ast;
#[cfg(test)]
mod model_tests;
mod native;
mod nbe;
mod parse;
mod quotient;
mod scope_backend;
mod scope_store;
mod small_args;
mod table;
mod term;
mod universe;
mod verified_arena;
mod verified_cache;
mod verified_driver;
mod verified_interner;
mod verified_leaf_scope;
mod verified_level;
mod verified_level_scope;
mod verified_level_store;
mod verified_level_subst;
mod verified_metadata;
mod verified_node_eq;
mod verified_scope;
mod verified_scope_engine;
mod verified_shift;
mod verified_structural;
mod verified_universe;
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => match v.parse::<std::num::NonZeroUsize>() {
            Ok(n) => n,
            Err(_) => {
                eprintln!("KERNEL_THREADS must be a positive integer");
                std::process::exit(1)
            }
        },
        Err(_) => std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
    };
    let worker = std::thread::Builder::new()
        .name("commit".into())
        .stack_size(parse::STACK_BYTES)
        .spawn(move || {
            let mut input = parse::Input::new(threads);
            // The export's size, when standard input is a file.
            let size = std::fs::metadata("/dev/stdin")
                .ok()
                .filter(|m| m.is_file())
                .map(|m| m.len());
            let r = input.read(std::io::stdin(), size);
            let status = verified_driver::status(r.as_ref().err());
            match r {
                Ok(()) => {
                    eprintln!(
                        "checked {} declaration groups ({} threads configured)",
                        input.count, threads
                    );
                }
                Err(e) => {
                    eprintln!("{e}");
                }
            }
            status
        });
    let result = match worker {
        Ok(worker) => worker.join(),
        Err(error) => {
            eprintln!("cannot create checker thread: {error}");
            std::process::exit(1)
        }
    };
    std::process::exit(result.unwrap_or_else(|_| {
        eprintln!("checker internal panic");
        1
    }));
}
