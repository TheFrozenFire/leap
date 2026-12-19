fn main() {
    println!("cargo:rerun-if-changed=src/allocator.c");
    println!("cargo:rerun-if-changed=src/profile.c");
    let mimalloc = std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers");
    cc::Build::new()
        .include(mimalloc)
        .file("src/allocator.c")
        .file("src/profile.c")
        .compile("leap_build_allocator");

    // libuv is referenced from this crate. Rustc places an upstream crate's native libraries just after that crate, and
    // a dependent earlier on the link line cannot see a library linked with a later crate. Copy the toolchain archive
    // alone so the rest of the toolchain stays off the search path. `-bundle`: rustc 1.100 drops a plain `static=`
    // library from an upstream crate unless it was packed into the rlib.
    let manifest = std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let toolchain = std::fs::read_to_string(manifest.join("../lean-meta/lean-toolchain")).unwrap();
    let version = toolchain.trim().strip_prefix("leanprover/lean4:v").unwrap_or_else(|| panic!("lean-toolchain: {toolchain}"));
    let uv = std::path::PathBuf::from(std::env::var("HOME").unwrap())
        .join(".elan/toolchains")
        .join(format!("leanprover--lean4---v{version}"))
        .join("lib/libuv.a");
    let out = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap());
    std::fs::copy(&uv, out.join("libuv.a")).unwrap_or_else(|e| panic!("{}: {e}", uv.display()));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static:-bundle=uv");
    println!("cargo:rerun-if-changed={}", uv.display());
    println!("cargo:rerun-if-changed={}", manifest.join("../lean-meta/lean-toolchain").display());
}
