//! File builds (bench/file-build.md): our stack builds every module of a project from its source, against the stock
//! export of the project's dependencies and our own outputs of its imports, and the equivalence check compares each
//! module's output with stock's.
mod artifacts;
pub(crate) mod deps;
pub(crate) mod cache;
mod checkpoint;
pub mod driver;
pub mod equiv;
pub mod layout;
mod module_data;
pub(crate) mod memory;
mod options;
pub(crate) mod recovery;
pub mod write;

/// What follows a build's OUT argument: `--parser-bootstrap EXPORT`, `--lake-workspace DIR`, and the modules to build.
pub struct Targets<'a> {
    pub only: Vec<String>,
    pub parser_bootstrap: Option<&'a std::path::Path>,
    pub lake_workspace: Option<&'a std::path::Path>,
}

pub fn targets(rest: &[String]) -> Targets<'_> {
    let mut t = Targets { only: Vec::new(), parser_bootstrap: None, lake_workspace: None };
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--parser-bootstrap" => { t.parser_bootstrap = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            "--lake-workspace" => { t.lake_workspace = Some(std::path::Path::new(&rest[i + 1])); i += 2; }
            _ => { t.only.push(rest[i].clone()); i += 1; }
        }
    }
    t
}
