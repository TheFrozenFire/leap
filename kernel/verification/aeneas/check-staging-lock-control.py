#!/usr/bin/env python3
"""Negative controls for check-staging-lock.py: confirm real Charon-elaborated MIR mutations are refused.

Usage: CHARON=... check-staging-lock-control.py
"""
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("staging_lock", here / "check-staging-lock.py")
staging_lock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(staging_lock)

CARGO = """[package]
name = "leap_kernel"
version = "0.1.0"
edition = "2024"
"""

BASE_WRITE_STAGED = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    let file = match writer.into_inner() {
        Ok(file) => file,
        Err(error) => return Err(staged.discard(error.into_error())),
    };
    if let Err(error) = file.sync_all() {
        return Err(staged.discard(error));
    }
    Ok(staged)
}"""

BASE_WRITE_BOOTSTRAP = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let result = match write_staged(destination) {
        Ok(staged) => staged.rename(destination),
        Err(error) => Err(error),
    };
    crate::storage::page_cache::unlock(guard);
    result
}"""


def crate(write_staged=BASE_WRITE_STAGED, write_bootstrap=BASE_WRITE_BOOTSTRAP, extra="", static_decl="static STAGING_LOCK: Mutex<()> = Mutex::new(());"):
    return f"""pub mod storage {{
    pub mod page_cache {{
        pub fn unlock<T>(guard: std::sync::MutexGuard<'_, T>) {{ drop(guard); }}
    }}
}}
pub mod snapshot {{
    use std::fs::{{self, File, OpenOptions}};
    use std::io::{{self, BufWriter}};
    use std::path::{{Path, PathBuf}};
    use std::sync::{{Mutex, PoisonError}};

    pub struct Staged {{
        path: PathBuf,
        settled: bool,
    }}

    impl Staged {{
        pub fn create(destination: &Path) -> io::Result<(Staged, File)> {{
            let path = destination.to_path_buf();
            let file = OpenOptions::new().write(true).create_new(true).open(&path)?;
            Ok((Staged {{ path, settled: false }}, file))
        }}
        pub fn rename(mut self, destination: &Path) -> io::Result<()> {{
            if let Err(error) = fs::rename(&self.path, destination) {{
                return Err(self.discard(error));
            }}
            self.settled = true;
            Ok(())
        }}
        pub fn discard(mut self, error: io::Error) -> io::Error {{
            let _ = fs::remove_file(&self.path);
            self.settled = true;
            error
        }}
    }}

    impl Drop for Staged {{
        fn drop(&mut self) {{
            if !self.settled {{
                let _ = fs::remove_file(&self.path);
            }}
        }}
    }}

    {static_decl}

    {write_staged}

    {write_bootstrap}

    {extra}
}}
"""


def compile_(work, source):
    (work / "src" / "lib.rs").write_text(source)
    llbc = work / "elaborated.llbc"
    if llbc.exists():
        llbc.unlink()
    run = subprocess.run([os.environ["CHARON"], "cargo", "--mir", "elaborated", "--dest-file", str(llbc)],
                         cwd=work, capture_output=True, text=True,
                         env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")})
    if run.returncode != 0:
        raise SystemExit(f"charon failed on control crate:\n{run.stdout}{run.stderr}\n{source}")
    return llbc


def check(llbc):
    try:
        staging_lock.main(str(llbc))
    except SystemExit as refusal:
        return str(refusal)
    return None


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        (work / "src").mkdir()
        (work / "Cargo.toml").write_text(CARGO)
        base = compile_(work, crate())
        # Pin the control crate's own STAGING_LOCK and write_bootstrap lexemes
        translated = json.load(open(base))["translated"]
        files = {f["id"]: f for f in translated["files"]}
        pins = []
        for kind, decls in (("global", translated["global_decls"]), ("fun", translated["fun_decls"])):
            for decl in decls:
                name = staging_lock.guards.path(decl["item_meta"]) if decl else None
                if decl and any(p[:2] == (kind, name) for p in staging_lock.PINNED):
                    _, text = staging_lock.sources.span_text(files, decl, name)
                    pins.append((kind, name, " ".join(staging_lock.sources.lexemes(text, name))))
        staging_lock.PINNED = pins
        if len(pins) != 2 or check(base) is not None:
            raise SystemExit(f"the control's base crate failed: {check(base)}")

        swapped_ws = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    let _holder = (writer, staged);
    let _ = destination.exists();
    panic!("force unwind drop of tuple with wrong field order")
}"""
        swapped_ws_explicit = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    use std::io::Write;
    let (staged, file) = Staged::create(destination)?;
    let mut _file_first = BufWriter::with_capacity(1 << 22, file);
    let _staged_second = staged;
    let _ = _file_first.flush();
    Ok(_staged_second)
}"""
        swapped_wb_order = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let staged = write_staged(destination)?;
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let result = staged.rename(destination);
    crate::storage::page_cache::unlock(guard);
    result
}"""
        swapped_wb_unwind = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let staged = write_staged(destination)?;
    let _staged_first = staged;
    let _guard_second = guard;
    let _ = destination.exists();
    crate::storage::page_cache::unlock(_guard_second);
    _staged_first.rename(destination)
}"""

        changes = [
            ("a second Mutex::new(())", crate(extra="pub fn rogue() -> Mutex<()> { Mutex::new(()) }"),
             "calls Mutex::new at unit or type-variable payload"),
            ("a generic Mutex::new<T>", crate(extra="pub fn make_mutex<T>(x: T) -> Mutex<T> { Mutex::new(x) }"),
             "calls Mutex::new at unit or type-variable payload"),
            ("a rogue OpenOptions::open outside Staged::create",
             crate(extra="pub fn rogue_open(p: &Path) -> io::Result<File> { OpenOptions::new().write(true).open(p) }"),
             "calls file site std::fs::{impl}::open outside allowed"),
            ("swapped unwind drop order in write_staged (Staged dropped before BufWriter)",
             crate(write_staged=swapped_ws_explicit),
             "drops Staged before BufOrFile"),
            ("write_staged called before STAGING_LOCK.lock()",
             crate(write_bootstrap=swapped_wb_order),
             "unexpected normal control-flow call paths"),
            ("swapped unwind drop order in write_bootstrap (MutexGuard dropped before Staged)",
             crate(write_bootstrap=swapped_wb_unwind),
             "drops Guard before Staged"),
            ("mutated write_bootstrap source lexeme",
             crate(write_bootstrap=BASE_WRITE_BOOTSTRAP.replace("let result =", "let _unused = (); let result =")),
             "source lexemes are not the reviewed ones"),
        ]
        for what, source, reason in changes:
            refusal = check(compile_(work, source))
            if refusal is None or reason not in refusal:
                raise SystemExit(f"check-staging-lock did not refuse {what} with '{reason}': {refusal}")
            print(f"refused ({what}): {next(l for l in refusal.splitlines() if reason in l)}")
    print(f"check-staging-lock-control: base crate OK and {len(changes)} controls refused")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("usage: check-staging-lock-control.py")
    main()
