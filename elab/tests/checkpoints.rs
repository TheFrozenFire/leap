use std::path::PathBuf;
use std::process::Command;

struct Project(PathBuf);

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn scoped_simp_and_instance_survive_failed_branch() {
    let scratch = PathBuf::from(std::env::var_os("HOME").expect("home directory"))
        .join("code/leap-scratch");
    let dependencies = scratch.join("verif-elab/comppoly-env");
    let lean_path = std::fs::read_to_string(dependencies.join("lean-path.txt"))
        .expect("file-build test data; run cargo test through bench/remote/remote-run");
    let meta = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("lean-meta/.lake/build/lib/lean");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let project = Project(std::env::temp_dir().join(format!("leap-checkpoints-{}-{nonce}", std::process::id())));
    std::fs::create_dir(&project.0).unwrap();
    std::fs::write(project.0.join("CompPoly.lean"), include_str!("fixtures/scoped_rollback.lean")).unwrap();
    let out = project.0.join("out");
    let result = Command::new(env!("CARGO_BIN_EXE_leap-elab"))
        .arg("build")
        .arg(&project.0)
        .arg(dependencies.join("modules"))
        .arg(dependencies.join("meta"))
        .arg(scratch.join("parse/stock/comppoly/export.jsonl"))
        .arg(scratch.join("kernel-deps/comppoly.ndjson"))
        .arg(&out)
        .arg("CompPoly")
        .env("LEAP_LEAN_PATH", format!("{}:{}", lean_path.trim(), meta.display()))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success(), "fixture build aborted: {stderr}");
    let status = std::fs::read_to_string(out.join("status.jsonl")).unwrap();
    let rows: Vec<serde_json::Value> = status.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    assert_eq!(rows.len(), 1, "{status}\n{stderr}");
    assert_eq!(rows[0]["module"], "CompPoly", "{status}\n{stderr}");
    assert_eq!(rows[0]["status"], "built", "{status}\n{stderr}");
    assert_eq!(rows[0]["onStandIns"], false, "{status}\n{stderr}");
}
