//! The architecture of this build. One module per `target_arch`; callers use [`TARGET`] and the fiber
//! operations, and the selected module supplies them.
//!
//! [`switch`](crate::arch::switch) and [`prepare`](crate::arch::prepare) are `unsafe` and live in that module.
//! `bench/gate/unsafe-budget.py` allows a new file under this directory to hold up to as many `unsafe` sites as
//! the change removed from files that already had them, and the budget table has to record the new count.
#[cfg(target_arch = "x86_64")]
mod x86_64;
#[cfg(target_arch = "x86_64")]
pub use x86_64::TARGET;
#[cfg(target_arch = "x86_64")]
pub use x86_64::switch;
#[cfg(target_arch = "x86_64")]
pub(crate) use x86_64::{fault_pc, prepare};

#[cfg(target_arch = "aarch64")]
mod aarch64;
#[cfg(target_arch = "aarch64")]
pub use aarch64::TARGET;
#[cfg(target_arch = "aarch64")]
pub use aarch64::switch;
#[cfg(target_arch = "aarch64")]
pub(crate) use aarch64::{fault_pc, prepare};

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
compile_error!("leap has no arch module for this target");

/// LLVM and Rust target of this build. `cpu` is the codegen baseline (`llc -mcpu`, and the rustc
/// `-Ctarget-cpu` release builds pass). `rustlib` is the directory under `lib/rustlib/` that holds `opt` and `llc`.
pub struct Target {
    pub triple: &'static str,
    pub cpu: &'static str,
    pub rustlib: &'static str,
}
