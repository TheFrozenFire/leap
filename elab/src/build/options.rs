//! Resolve the build-type, package and library options for the selected Lake targets.
use serde_json::value::RawValue;
use std::collections::HashMap;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

pub(super) fn resolve(project: &Path, workspace: Option<&Path>, deps: &Path, modules: &[&str]) -> HashMap<String, Box<RawValue>> {
    let Some(dir) = workspace.or_else(|| ["lakefile.lean", "lakefile.toml"].iter()
        .any(|name| project.join(name).is_file()).then_some(project)) else { return HashMap::new() };
    let targets = deps.join("lake-modules.txt");
    std::fs::write(&targets, modules.join("\n")).expect("write Lake target list");
    // Lake's workspace loader needs the builtin initializers and native symbols of the Lake executable.
    let prefix = Command::new("lean").current_dir(dir).arg("--print-prefix").output().expect("locate the workspace toolchain");
    assert!(prefix.status.success(), "Lean toolchain in {}: {}", dir.display(), String::from_utf8_lossy(&prefix.stderr));
    let plugin = Path::new(std::str::from_utf8(&prefix.stdout).expect("Lean prefix").trim()).join("lib/lean/libLake_shared.so");
    let mut child = Command::new("lean").current_dir(dir)
        .arg(format!("--plugin={}", plugin.display())).args(["--stdin", "--run", "LakeOptions.lean"]).arg(targets.canonicalize().expect("absolute target list"))
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("start Lake option resolver");
    child.stdin.take().unwrap().write_all(include_bytes!("../../../bench/file-build/LakeOptions.lean"))
        .expect("send Lake option resolver");
    let result = child.wait_with_output().expect("wait for Lake option resolver");
    assert!(result.status.success(), "Lake option resolution in {} failed: {}", dir.display(), String::from_utf8_lossy(&result.stdout));
    serde_json::from_slice(&result.stdout).expect("resolved Lake module options")
}
