//! Links libuv 1.48 as stock Lean links it: the static library of the pinned toolchain, copied alone into the build's
//! output directory so that the toolchain's other libraries stay off the search path.
use std::path::PathBuf;

fn main() {
    let home = std::env::var("HOME").unwrap();
    let lib = PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.35.0/lib/libuv.a");
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    std::fs::copy(&lib, out.join("libuv.a")).unwrap_or_else(|e| panic!("{}: {e}", lib.display()));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=uv");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed={}", lib.display());
}
