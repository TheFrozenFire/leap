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
    check_project(&[("CompPoly", include_str!("fixtures/scoped_rollback.lean"))]);
}

#[test]
fn local_simp_entries_end_with_their_module() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/local_simp_producer.lean")),
        ("CompPoly", include_str!("fixtures/local_simp_consumer.lean")),
    ]);
}

#[test]
fn instance_reducibility_is_visible_from_header_onward() {
    check_project(&[("CompPoly", include_str!("fixtures/instance_header_reducibility.lean"))]);
}

#[test]
fn deferred_compilation_publishes_in_the_producer_module() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("fixtures/compiler_importer.lean")),
    ]);
    let producer = ir_names(&project, "CompPoly.Bivariate.Bytes");
    let importer = ir_names(&project, "CompPoly");
    assert!(producer.iter().any(|name| name == "compilerFixtureProducer"), "{producer:?}");
    assert!(!producer.iter().any(|name| name.starts_with("compilerFixtureUnused")), "{producer:?}");
    assert!(!importer.iter().any(|name| name.starts_with("compilerFixtureProducer")), "{importer:?}");
}

fn ir_names(project: &Project, module: &str) -> Vec<String> {
    use lean_rt::obj::{array_get, array_size, ctor_get};

    let path = project.0.join("out").join(format!("{module}.entries"));
    let region = lean_rt::region::read(&path, &[]).unwrap();
    let ir = unsafe { ctor_get(region.root, 3) };
    lean_rt::images::Images::index_entries(ir).get("Lean.IR.declMapExt")
        .map_or_else(Vec::new, |&decls| unsafe {
            (0..array_size(decls)).map(|k| {
                lean_rt::name::name_string(ctor_get(array_get(decls, k), 0))
            }).collect()
        })
}

fn check_project(files: &[(&str, &str)]) -> Project {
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
    for &(name, source) in files {
        let path = project.0.join(name.replace('.', "/")).with_extension("lean");
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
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
    assert_eq!(rows.len(), files.len(), "{status}\n{stderr}");
    for (row, &(name, _)) in rows.iter().zip(files) {
        assert_eq!(row["module"], name, "{status}\n{stderr}");
        assert_eq!(row["status"], "built", "{status}\n{stderr}");
        assert_eq!(row["onStandIns"], false, "{status}\n{stderr}");
    }
    project
}
