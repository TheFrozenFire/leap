fn main() {
    println!("cargo:rerun-if-changed=src/allocator.c");
    let mimalloc = std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers");
    cc::Build::new()
        .include(mimalloc)
        .file("src/allocator.c")
        .compile("leap_build_allocator");
}
