//! File builds (bench/file-build.md): our stack builds every module of a project from its source, against the stock
//! export of the project's dependencies and our own outputs of its imports, and the equivalence check compares each
//! module's output with stock's.
mod artifacts;
pub(crate) mod cache;
mod checkpoint;
pub mod driver;
pub mod equiv;
pub mod layout;
pub(crate) mod memory;
mod options;
pub(crate) mod recovery;
pub mod write;
