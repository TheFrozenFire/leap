//! The architecture of this build. One module per `target_arch`; callers use [`TARGET`] and the fiber
//! operations, and the selected module supplies them.
//!
//! The fiber switch's `unsafe` stays in `crate::tasks::fiber`. A Rust file with no row in
//! `bench/gate/unsafe-budget.tsv` has a budget of zero, and a branch cannot raise that budget, so an
//! architecture module holds no `unsafe`.
#[cfg(target_arch = "x86_64")]
mod x86_64;
#[cfg(target_arch = "x86_64")]
pub use x86_64::TARGET;
#[cfg(target_arch = "x86_64")]
pub(crate) use x86_64::{fiber_slots, fiber_sp, fiber_switch_asm, fiber_trampoline_asm};

#[cfg(not(target_arch = "x86_64"))]
compile_error!("leap has no arch module for this target");

/// LLVM and Rust target of this build. `cpu` is the codegen baseline (`llc -mcpu`, and the rustc
/// `-Ctarget-cpu` release builds pass). `rustlib` is the directory under `lib/rustlib/` that holds `opt` and `llc`.
pub struct Target {
    pub triple: &'static str,
    pub cpu: &'static str,
    pub rustlib: &'static str,
}
