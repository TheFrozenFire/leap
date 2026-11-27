//! File builds (bench/file-build.md): our stack builds every module of a project from its source, against the stock
//! export of the project's dependencies and our own outputs of its imports, and the equivalence check compares each
//! module's output with stock's.
mod artifacts;
pub(crate) mod deps;
pub(crate) mod cache;
mod checkpoint;
pub mod driver;
pub mod equiv;
#[cfg(test)]
mod format_fixtures;
pub mod layout;
pub(crate) mod module_data;
pub(crate) mod memory;
mod options;
pub(crate) mod recovery;
pub mod write;

/// What follows a build's OUT argument: `--parser-bootstrap EXPORT`, `--lake-workspace DIR`, `--toolchain`,
/// `--header-references`, the modules to build, and last `--run-main ARG…`.
pub struct Targets<'a> {
    pub only: Vec<String>,
    /// The stock parser export for a stage-0 build of Lean core.
    pub parser_bootstrap: Option<&'a std::path::Path>,
    pub lake_workspace: Option<&'a std::path::Path>,
    /// The build is of the toolchain (`--toolchain`): every module is stock's, stood in, as the toolchain's prebuilt
    /// modules are what Lake builds projects over.
    pub toolchain: bool,
    /// `--header-references`: the stock export's project modules are their import headers (the Lean-test lane's: a
    /// test's reference is the header stock builds), so a module that differs from its reference stays the build's
    /// own, for its importers to build on, rather than stock's standing in for it.
    pub header_references: bool,
    /// `--run-main ARG…`, the rest of the arguments: once the single module named builds, its `main` runs with the
    /// shell arguments ARG… as `lean --run` runs it, its output (standard output and error) in OUT/MODULE.run and its
    /// exit code in OUT/MODULE.run-exit.
    pub run_main: Option<&'a [String]>,
}

pub fn targets(rest: &[String]) -> Targets<'_> {
    let mut t = Targets { only: Vec::new(), parser_bootstrap: None, lake_workspace: None, toolchain: false, header_references: false, run_main: None };
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--parser-bootstrap" => { t.parser_bootstrap = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            "--lake-workspace" => { t.lake_workspace = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            "--toolchain" => { t.toolchain = true; i += 1; }
            "--header-references" => { t.header_references = true; i += 1; }
            "--run-main" => { t.run_main = Some(&rest[i + 1..]); break; }
            _ => { t.only.push(rest[i].clone()); i += 1; }
        }
    }
    assert!(t.run_main.is_none() || t.only.len() == 1, "--run-main runs the main of the single module named");
    t
}
