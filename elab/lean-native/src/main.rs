//! `lean-native build LEAN_PATH OUT HOT MODULE...`: compile the IR of the modules' import closure to native code, as
//! the library `OUT/native.so` that `LEAP_NATIVE` names to leap, the functions the file HOT names placed together.
//! `lean-native profile LEAN_PATH OUT MODULE...`: the same library, each function marking that it ran, for leap's
//! report of the functions that ran (`LEAP_NATIVE_HOT_OUT`), which a build's HOT file is.
//!
//! Each module's object file is cached in `OUT/cache` by the hash of its IR image and of this compiler, so a module is
//! compiled again only when its IR or the compiler changes. LLVM is the Rust toolchain's (`llvm-tools`: `opt`, `llc`,
//! `rust-lld`), pinned with it.
mod emit;

use lean_rt::images::{Images, mk_name};
use lean_rt::name::name_string;
use lean_rt::obj::*;
use std::path::{Path, PathBuf};
use std::process::Command;

/// What the compiled code depends on besides a module's IR: this compiler and the runtime's native interface.
fn compiler_id() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(include_bytes!("emit.rs"));
    h.update(include_bytes!("main.rs"));
    h.update(include_bytes!("../../lean-rt/src/native.rs"));
    h.update(&lean_rt::native::VERSION.to_le_bytes());
    h.update(OPT.join(" ").as_bytes());
    *h.finalize().as_bytes()
}

const OPT: &[&str] = &["-O2", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3"];
const LLC: &[&str] = &["-O2", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3", "-relocation-model=pic", "-filetype=obj"];

fn tools() -> PathBuf {
    let out = Command::new("rustc").args(["--print", "sysroot"]).output().expect("rustc");
    let sysroot = String::from_utf8(out.stdout).unwrap();
    PathBuf::from(sysroot.trim()).join("lib/rustlib/x86_64-unknown-linux-gnu/bin")
}

fn run(cmd: &mut Command) -> Result<(), String> {
    let out = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{cmd:?} failed:\n{}", String::from_utf8_lossy(&out.stderr)));
    }
    Ok(())
}

/// Compile LLVM IR `ll` to the object file `obj`, through a temporary next to it.
fn compile(bin: &Path, ll: &Path, obj: &Path) -> Result<(), String> {
    let bc = ll.with_extension("bc");
    let tmp = obj.with_extension("o.tmp");
    run(Command::new(bin.join("opt")).args(OPT).arg(ll).arg("-o").arg(&bc))?;
    run(Command::new(bin.join("llc")).args(LLC).arg(&bc).arg("-o").arg(&tmp))?;
    std::fs::rename(&tmp, obj).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&bc);
    let _ = std::fs::remove_file(ll);
    Ok(())
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let profile = args.get(1).map(String::as_str) == Some("profile");
    let first = if profile { 4 } else { 5 };
    if args.len() <= first || !(profile || args[1] == "build") {
        eprintln!("usage: lean-native build LEAN_PATH OUT HOT MODULE... | lean-native profile LEAN_PATH OUT MODULE...");
        std::process::exit(2);
    }
    let search: Vec<PathBuf> = args[2].split(':').map(Into::into).collect();
    let out = PathBuf::from(&args[3]);
    let cache = out.join("cache");
    let work = out.join("work");
    std::fs::create_dir_all(&cache).unwrap();
    std::fs::create_dir_all(&work).unwrap();
    let roots: Vec<O> = args[first..].iter().map(|m| mk_name(m)).collect();
    let mut im = Images::new(search);
    im.load(&roots).unwrap_or_else(|e| panic!("{e}"));
    let id = compiler_id();
    let bin = tools();
    let layout = emit::Layout {
        profile,
        hot: if profile { Default::default() } else {
            std::fs::read_to_string(&args[4]).unwrap_or_else(|e| panic!("{}: {e}", args[4])).lines().map(String::from).collect()
        },
    };

    // Emit the modules not cached yet; compile them in parallel.
    let t = std::time::Instant::now();
    let mut objects = Vec::new();
    let mut symbols = Vec::new();
    let mut jobs = Vec::new();
    let mut functions = 0usize;
    for m in &im.modules {
        let name = name_string(m.name);
        let Some(decls) = Images::entries(m.ir.root, "Lean.IR.declMapExt") else { continue };
        let decls: Vec<O> = (0..unsafe { array_size(decls) }).map(|i| unsafe { array_get(decls, i) }).collect();
        if decls.is_empty() {
            continue;
        }
        functions += decls.len();
        let image = lean_rt::native::image_hash(&m.path).unwrap_or_else(|e| panic!("{name}: {e}"));
        let mut h = blake3::Hasher::new();
        h.update(&id);
        h.update(&image);
        h.update(name.as_bytes());
        h.update(&[layout.profile as u8]);
        let mut hot: Vec<String> = decls.iter().map(|&d| name_string(unsafe { ctor_get(d, 0) })).filter(|n| layout.hot.contains(n)).collect();
        hot.sort();
        for n in &hot {
            h.update(n.as_bytes());
            h.update(b"\n");
        }
        let key = hex(&h.finalize().as_bytes()[..16]);
        let symbol = format!("leap_desc_{key}");
        let obj = cache.join(format!("{key}.o"));
        if !obj.exists() {
            let ll = work.join(format!("{key}.ll"));
            std::fs::write(&ll, emit::emit_module(m.name, &image, (m.ir.begin, m.ir.size), &decls, &symbol, &layout)).unwrap();
            jobs.push((name.clone(), ll, obj.clone()));
        }
        objects.push(obj);
        symbols.push(symbol);
    }
    eprintln!("{} modules ({} declarations), {} to compile; emitted in {:?}", objects.len(), functions, jobs.len(), t.elapsed());
    let jobs = std::sync::Mutex::new(jobs);
    let failed = std::sync::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let Some((name, ll, obj)) = jobs.lock().unwrap().pop() else { break };
                if let Err(e) = compile(&bin, &ll, &obj) {
                    failed.lock().unwrap().push(format!("{name}: {e}"));
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    if !failed.is_empty() {
        for f in &failed {
            eprintln!("{f}");
        }
        std::process::exit(1);
    }
    eprintln!("compiled in {:?}", t.elapsed());

    // The index, and the library.
    let ll = work.join("index.ll");
    std::fs::write(&ll, emit::emit_index(&symbols)).unwrap();
    let index = work.join("index.o");
    compile(&bin, &ll, &index).unwrap_or_else(|e| panic!("{e}"));
    let lib = out.join("native.so.tmp");
    let mut link = Command::new(bin.join("rust-lld"));
    link.args(["-flavor", "gnu", "-shared", "--gc-sections", "-o"]).arg(&lib).arg(&index).args(&objects);
    run(&mut link).unwrap_or_else(|e| panic!("{e}"));
    std::fs::rename(&lib, out.join("native.so")).unwrap();
    let _ = std::fs::remove_file(&index);
    eprintln!("linked {} in {:?}", out.join("native.so").display(), t.elapsed());
}
