use sha2::{Digest, Sha256};
use std::{fs, path::{Path, PathBuf}, process::Command};

fn bytes(hash: &mut blake3::Hasher, value: &[u8]) {
    hash.update(&(value.len() as u64).to_le_bytes());
    hash.update(value);
}

fn input(hash: &mut blake3::Hasher, path: &Path) {
    println!("cargo:rerun-if-changed={}", path.display());
    bytes(hash, path.as_os_str().as_encoded_bytes());
    if path.is_dir() {
        let mut entries: Vec<_> = fs::read_dir(path).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        for entry in entries { input(hash, &entry); }
    } else {
        bytes(hash, &fs::read(path).unwrap());
    }
}

fn lean_sources(dir: &Path, sources: &mut Vec<PathBuf>) {
    println!("cargo:rerun-if-changed={}", dir.display());
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if entry.file_type().unwrap().is_dir() {
            lean_sources(&path, sources);
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            sources.push(path);
        }
    }
}

fn leapmeta_key(build_id: &mut blake3::Hasher) {
    let root = Path::new("lean-meta");
    let mut files = vec![root.join("LeapMeta.lean")];
    lean_sources(&root.join("LeapMeta"), &mut files);
    let mut sources: Vec<_> = files.into_iter().map(|file| {
        let relative = file.strip_prefix(root).unwrap();
        let name = relative.iter().map(|part| part.to_str().expect("UTF-8 Lean source path"))
            .collect::<Vec<_>>().join("/");
        (name, file)
    }).collect();
    sources.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));

    // Match the source framing in bench/remote/leapmeta-key.py.
    let mut key = Sha256::new();
    for (name, file) in sources {
        println!("cargo:rerun-if-changed={}", file.display());
        let source = fs::read(&file).unwrap();
        key.update(name.as_bytes());
        key.update(b"\0");
        key.update(source.len().to_string().as_bytes());
        key.update(b"\0");
        key.update(&source);
        bytes(build_id, file.as_os_str().as_encoded_bytes());
        bytes(build_id, &source);
    }
    println!("cargo:rustc-env=LEAP_META_KEY={:x}", key.finalize());
}

fn main() {
    let mimalloc = std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers");
    cc::Build::new().include(mimalloc).file("src/build/allocator.c").compile("leap_build_allocator");
    let mut hash = blake3::Hasher::new();
    for path in ["build.rs", "Cargo.toml", "Cargo.lock", "src",
        "lean-rt/build.rs", "lean-rt/Cargo.toml", "lean-rt/Cargo.lock", "lean-rt/src",
        "../kernel/build.rs", "../kernel/Cargo.toml", "../kernel/Cargo.lock", "../kernel/src"]
    {
        input(&mut hash, Path::new(path));
    }
    leapmeta_key(&mut hash);
    let rustc = std::env::var_os("RUSTC").unwrap();
    let version = Command::new(rustc).arg("-vV").output().unwrap();
    assert!(version.status.success());
    bytes(&mut hash, &version.stdout);
    for name in ["TARGET", "PROFILE", "OPT_LEVEL", "DEBUG", "CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS",
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_INCREMENTAL"]
    {
        println!("cargo:rerun-if-env-changed={name}");
        bytes(&mut hash, name.as_bytes());
        bytes(&mut hash, std::env::var(name).unwrap_or_default().as_bytes());
    }
    let mut config: Vec<_> = std::env::vars().filter(|(key, _)| key.starts_with("CARGO_CFG_")
        || key.starts_with("CARGO_FEATURE_") || key.starts_with("CARGO_PROFILE_")).collect();
    config.sort();
    for (key, value) in config {
        println!("cargo:rerun-if-env-changed={key}");
        bytes(&mut hash, key.as_bytes());
        bytes(&mut hash, value.as_bytes());
    }
    println!("cargo:rustc-env=LEAP_BUILD_ID={}", hash.finalize());
}
