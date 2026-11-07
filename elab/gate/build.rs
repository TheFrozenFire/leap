//! Compiles copies of the kernel modules whose private state the environment snapshot reads and
//! restores, each with the gate's snapshot code as a child module (`snap`). The copies differ from
//! the kernel's files only in that: inner attributes and doc comments become comments, nested module
//! paths are absolute, and the child module is appended. Also derives `GATE_SNAPSHOT_VERSION`, a
//! hash of the sources that determine a snapshot (the kernel's, and the gate's but for the checking
//! loop `gate.rs` and `main.rs`), which a snapshot must match to be loaded.
use std::hash::{Hash, Hasher};
use std::path::Path;

const COPIED: [&str; 5] = ["verified_arena", "verified_interner", "verified_cache", "term", "env"];

fn main() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let kernel = Path::new(&manifest).join("../../kernel/src").canonicalize().expect("kernel sources");
    let gate = Path::new(&manifest).join("src").canonicalize().expect("gate sources");
    let out = std::env::var("OUT_DIR").unwrap();
    for name in COPIED {
        let src = kernel.join(format!("{name}.rs"));
        println!("cargo:rerun-if-changed={}", src.display());
        let text = std::fs::read_to_string(&src).expect("kernel module");
        let mut copy = String::new();
        for line in text.lines() {
            let t = line.trim_start();
            if t.starts_with("#![") || t.starts_with("//!") {
                copy.push_str("// ");
                copy.push_str(line);
            } else if let Some(rest) = t.strip_prefix("#[path = \"") {
                let file = rest.trim_end_matches("\"]");
                copy.push_str(&format!("#[path = \"{}\"]", kernel.join(file).display()));
            } else {
                copy.push_str(line);
            }
            copy.push('\n');
        }
        copy.push_str(&format!("#[path = \"{}\"]\npub mod snap;\n", gate.join("snap").join(format!("{name}.rs")).display()));
        std::fs::write(Path::new(&out).join(format!("{name}.rs")), copy).expect("write copy");
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    for dir in [&kernel, &gate] {
        println!("cargo:rerun-if-changed={}", dir.display());
        let mut files: Vec<_> = walk(dir).into_iter().filter(|f| *dir == kernel || !f.ends_with("gate.rs") && !f.ends_with("main.rs")).collect();
        files.sort();
        for f in files {
            f.to_string_lossy().rsplit('/').next().hash(&mut h);
            std::fs::read(&f).unwrap().hash(&mut h);
        }
    }
    println!("cargo:rustc-env=GATE_SNAPSHOT_VERSION={:016x}", h.finish());
}

fn walk(dir: &Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            out.extend(walk(&p));
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
    out
}
