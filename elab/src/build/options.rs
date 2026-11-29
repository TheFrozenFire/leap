//! Resolve the build-type, package and library options for the selected Lake targets: leap's resolver
//! (`LakeOptions`' `options`, run from leap's build of it over the toolchain set, [`crate::cli::lake_options`]) on the
//! project's Lake workspace.
use serde_json::value::RawValue;
use std::collections::HashMap;
use std::path::Path;

pub(super) fn resolve(project: &Path, workspace: Option<&Path>, deps: &Path, modules: &[&str]) -> HashMap<String, Box<RawValue>> {
    let Some(dir) = workspace.or_else(|| ["lakefile.lean", "lakefile.toml"].iter()
        .any(|name| project.join(name).is_file()).then_some(project)) else { return HashMap::new() };
    let targets = deps.join("lake-modules.txt");
    std::fs::write(&targets, modules.join("\n")).expect("write Lake target list");
    let output = crate::cli::lake_options(dir, &targets.canonicalize().expect("absolute target list"));
    serde_json::from_slice(&output).expect("resolved Lake module options")
}
