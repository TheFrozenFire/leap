//! Lean 4.35's IR compiled ahead of time to native code through LLVM, for lean-rt (`lean_rt::native`): the emitter
//! ([`emit`]), and the steps from LLVM IR to a library. LLVM is the Rust toolchain's (`llvm-tools`: `opt`, `llc`,
//! `rust-lld`), pinned with it.
pub mod emit;

use lean_rt::obj::*;
use std::path::{Path, PathBuf};
use std::process::Command;

/// What the compiled code depends on besides a module's IR: this compiler and the runtime's native interface.
pub fn compiler_id() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(include_bytes!("emit.rs"));
    h.update(include_bytes!("lib.rs"));
    h.update(include_bytes!("../../lean-rt/src/native.rs"));
    h.update(include_bytes!("../../lean-rt/src/prog.rs"));
    h.update(&lean_rt::native::VERSION.to_le_bytes());
    h.update(OPT.join(" ").as_bytes());
    *h.finalize().as_bytes()
}

const OPT: &[&str] = &["-O2", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3"];
const LLC: &[&str] = &["-O2", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3", "-relocation-model=pic", "-filetype=obj"];

/// Where the toolchain's LLVM tools are.
pub fn tools() -> PathBuf {
    let out = Command::new("rustc").args(["--print", "sysroot"]).output().expect("rustc");
    let sysroot = String::from_utf8(out.stdout).unwrap();
    PathBuf::from(sysroot.trim()).join("lib/rustlib/x86_64-unknown-linux-gnu/bin")
}

pub fn run(cmd: &mut Command) -> Result<(), String> {
    let out = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{cmd:?} failed:\n{}", String::from_utf8_lossy(&out.stderr)));
    }
    Ok(())
}

/// Compile LLVM IR `ll` to the object file `obj`, through a temporary next to it.
pub fn compile(bin: &Path, ll: &Path, obj: &Path) -> Result<(), String> {
    let bc = ll.with_extension("bc");
    let tmp = obj.with_extension("o.tmp");
    run(Command::new(bin.join("opt")).args(OPT).arg(ll).arg("-o").arg(&bc))?;
    run(Command::new(bin.join("llc")).args(LLC).arg(&bc).arg("-o").arg(&tmp))?;
    std::fs::rename(&tmp, obj).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&bc);
    let _ = std::fs::remove_file(ll);
    Ok(())
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}


/// Link the index of the modules `symbols` (compiled through `work`) and their `objects` into the library `lib`,
/// through a temporary next to it.
pub fn link(bin: &Path, work: &Path, symbols: &[String], objects: &[PathBuf], lib: &Path) -> Result<(), String> {
    static LINKS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = LINKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let ll = work.join(format!("index-{}-{n}.ll", std::process::id()));
    std::fs::write(&ll, emit::emit_index(symbols)).map_err(|e| e.to_string())?;
    let index = ll.with_extension("o");
    compile(bin, &ll, &index)?;
    let tmp = lib.with_extension(format!("so.tmp{}-{n}", std::process::id()));
    run(Command::new(bin.join("rust-lld")).args(["-flavor", "gnu", "-shared", "--gc-sections", "-o"]).arg(&tmp).arg(&index).args(objects))?;
    std::fs::rename(&tmp, lib).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&index);
    Ok(())
}

/// A module's library as a build makes it, for the module's importers: its key, by which `dir` caches it, and what
/// is left to do when it is not cached yet.
pub enum ModuleLibrary {
    Cached(PathBuf),
    /// The module's LLVM IR, written: compiling and linking it, which [`ModuleLibrary::finish`] does, need no Lean
    /// object and may run on another thread.
    Pending { bin: PathBuf, ll: PathBuf, obj: PathBuf, symbol: String, lib: PathBuf, work: PathBuf },
}

/// The library of a module the build made, whose IR `decls` are objects of the region at `image` (where they and
/// their literals are), `image_hash` its content: in `dir`, by the hash of the content and of this compiler.
pub fn module_library(dir: &Path, name: O, image_hash: &[u8; 32], image: (usize, usize), decls: &[O]) -> Result<ModuleLibrary, String> {
    let mut h = blake3::Hasher::new();
    h.update(&compiler_id());
    h.update(image_hash);
    h.update(lean_rt::name::name_string(name).as_bytes());
    let key = hex(&h.finalize().as_bytes()[..16]);
    let lib = dir.join(format!("{key}.so"));
    if lib.exists() {
        return Ok(ModuleLibrary::Cached(lib));
    }
    let work = dir.join("work");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let symbol = format!("leap_desc_{key}");
    let layout = emit::Layout { profile: false, hot: Default::default() };
    let ll = work.join(format!("{key}.ll"));
    std::fs::write(&ll, emit::emit_module(name, image_hash, image, decls, &symbol, &layout)).map_err(|e| e.to_string())?;
    Ok(ModuleLibrary::Pending { bin: tools(), obj: work.join(format!("{key}.o")), ll, symbol, lib, work })
}

impl ModuleLibrary {
    /// The library, compiled and linked if it was not cached.
    pub fn finish(self) -> Result<PathBuf, String> {
        match self {
            ModuleLibrary::Cached(lib) => Ok(lib),
            ModuleLibrary::Pending { bin, ll, obj, symbol, lib, work } => {
                compile(&bin, &ll, &obj)?;
                link(&bin, &work, &[symbol], std::slice::from_ref(&obj), &lib)?;
                let _ = std::fs::remove_file(&obj);
                Ok(lib)
            }
        }
    }
}
