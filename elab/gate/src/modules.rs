//! `leap-gate modules EXPORT`: the kernel check of a file build (bench/file-build.md). Reads EXPORT, the export of a
//! project's dependencies, trusting it (through its snapshot, `snapshot.rs`), then serves the build driver: each
//! line on stdin is the path of a module's records (export records, the module's constants in the order its
//! commands added them), which the kernel checks and adds to the environment; each answer on stdout is one line,
//! `{"ok":BOOL,"error":null|STRING,"cpu":SECONDS}`. The environment grows module by module, so a module's records
//! may mention the constants of the modules before it.
use std::io::{BufRead, Write};

pub fn run(export: &str) -> i32 {
    let threads = std::env::var("KERNEL_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(std::num::NonZeroUsize::new(4).expect("4 is positive"));
    let mut input = match crate::snapshot::environment(export, threads) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    eprintln!("export read: {} declarations", input.count);
    let stdout = std::io::stdout();
    for line in std::io::stdin().lock().lines() {
        let path = line.expect("a request");
        let t0 = crate::gate::cpu_ticks();
        let r = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}")).and_then(|text| crate::gate::feed(&mut input, &text));
        let cpu = (crate::gate::cpu_ticks() - t0) as f64 / crate::gate::TICKS_PER_SEC as f64;
        let answer = serde_json::json!({"ok": r.is_ok(), "error": r.err(), "cpu": cpu});
        let mut w = stdout.lock();
        writeln!(w, "{answer}").expect("answer");
        w.flush().expect("answer");
    }
    // The process ends here; tearing the environment down would only cost time.
    std::mem::forget(input);
    0
}
