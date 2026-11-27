//! Resolve the build-type, package and library options for the selected Lake targets.
use serde_json::value::RawValue;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// `leap-lake-options` (elab/lean-meta/LakeOptions.lean): beside the LeapMeta build on `LEAP_LEAN_PATH`, or this
/// tree's.
pub(crate) fn resolver() -> PathBuf {
    let image = std::env::var_os("LEAP_LEAN_PATH")
        .and_then(|path| std::env::split_paths(&path).find(|dir| dir.join("LeapMeta.olean").is_file()));
    let bin = image.and_then(|path| path.parent()?.parent().map(|build| build.join("bin")))
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("lean-meta/.lake/build/bin"));
    let path = bin.join("leap-lake-options");
    path.canonicalize().unwrap_or_else(|e| panic!("{}: {e}; build the resolver with lake build in elab/lean-meta", path.display()))
}

pub(super) fn resolve(project: &Path, workspace: Option<&Path>, deps: &Path, modules: &[&str]) -> HashMap<String, Box<RawValue>> {
    let Some(dir) = workspace.or_else(|| ["lakefile.lean", "lakefile.toml"].iter()
        .any(|name| project.join(name).is_file()).then_some(project)) else { return HashMap::new() };
    let targets = deps.join("lake-modules.txt");
    std::fs::write(&targets, modules.join("\n")).expect("write Lake target list");
    let prefix = Command::new("lean").current_dir(dir).arg("--print-prefix").output().expect("locate the workspace toolchain");
    assert!(prefix.status.success(), "Lean toolchain in {}: {}", dir.display(), String::from_utf8_lossy(&prefix.stderr));
    let prefix = std::str::from_utf8(&prefix.stdout).expect("Lean prefix").trim();
    let result = Command::new(resolver()).current_dir(dir).arg("options")
        .arg(targets.canonicalize().expect("absolute target list")).arg(prefix)
        .stderr(Stdio::inherit()).output().expect("run Lake option resolver");
    assert!(result.status.success(), "Lake option resolution in {} failed: {}", dir.display(), String::from_utf8_lossy(&result.stdout));
    serde_json::from_slice(&result.stdout).expect("resolved Lake module options")
}
