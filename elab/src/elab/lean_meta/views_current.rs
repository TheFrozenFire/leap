//! lean-rt's typed views are those `leap-views` generates from the meta layer's image.

/// `elab/lean-rt/src/views.rs` is what `lake exe leap-views` makes of `views.list` at the meta layer's toolchain.
#[test]
fn views_are_current() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let out = std::process::Command::new("lake").args(["exe", "leap-views", "../lean-rt/src/views.list"])
        .current_dir(root.join("lean-meta")).output().expect("running lake exe leap-views");
    assert!(out.status.success(), "leap-views failed: {}", String::from_utf8_lossy(&out.stderr));
    let checked_in = std::fs::read_to_string(root.join("lean-rt/src/views.rs")).expect("views.rs");
    assert!(out.stdout == checked_in.as_bytes(),
        "elab/lean-rt/src/views.rs is not current: regenerate it with `lake exe leap-views ../lean-rt/src/views.list > ../lean-rt/src/views.rs` in elab/lean-meta");
}
