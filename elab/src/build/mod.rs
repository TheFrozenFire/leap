//! File builds (bench/file-build.md): our stack builds every module of a project from its source, against the stock
//! export of the project's dependencies and our own outputs of its imports, and the equivalence check compares each
//! module's output with stock's.
pub mod driver;
pub mod compat;
pub mod equiv;
pub mod layout;
pub mod provenance;
pub mod write;
