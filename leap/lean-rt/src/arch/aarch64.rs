//! Linux aarch64, AAPCS64. The codegen baseline is `generic` (armv8-a), not a vendor CPU: every aarch64
//! build of this module has to run on more than one core.
use super::Target;

pub const TARGET: Target = Target {
    triple: "aarch64-unknown-linux-gnu",
    cpu: "generic",
    rustlib: "aarch64-unknown-linux-gnu",
};

/// The faulting instruction pointer in a `SIGSEGV` context (`mcontext_t.pc`).
pub fn fault_pc(context: *mut std::ffi::c_void) -> usize {
    unsafe { (*(context as *const libc::ucontext_t)).uc_mcontext.pc as usize }
}

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// Callee-saved registers are `x19`–`x30` and the low 64 bits of `v8`–`v15` (`d8`–`d15`). `fpcr` and `fpsr` are
/// saved with them: they are the floating-point control and status, as MXCSR and the x87 control word are on x86-64.
/// `x18` is the platform register and is left alone.
///
/// # Safety
/// `to` is a stack pointer [`switch`](switch) saved or [`prepare`] made, of a fiber not running.
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut *mut u8, to: *mut u8) {
    std::arch::naked_asm!(
        "stp x29, x30, [sp, #-16]!",
        "stp x27, x28, [sp, #-16]!",
        "stp x25, x26, [sp, #-16]!",
        "stp x23, x24, [sp, #-16]!",
        "stp x21, x22, [sp, #-16]!",
        "stp x19, x20, [sp, #-16]!",
        "stp d14, d15, [sp, #-16]!",
        "stp d12, d13, [sp, #-16]!",
        "stp d10, d11, [sp, #-16]!",
        "stp d8, d9, [sp, #-16]!",
        "mrs x9, fpcr",
        "mrs x10, fpsr",
        "stp x9, x10, [sp, #-16]!",
        "mov x9, sp",
        "str x9, [x0]",
        "mov sp, x1",
        "ldp x9, x10, [sp], #16",
        "msr fpcr, x9",
        "msr fpsr, x10",
        "ldp d8, d9, [sp], #16",
        "ldp d10, d11, [sp], #16",
        "ldp d12, d13, [sp], #16",
        "ldp d14, d15, [sp], #16",
        "ldp x19, x20, [sp], #16",
        "ldp x21, x22, [sp], #16",
        "ldp x23, x24, [sp], #16",
        "ldp x25, x26, [sp], #16",
        "ldp x27, x28, [sp], #16",
        "ldp x29, x30, [sp], #16",
        "ret",
    )
}

/// A new fiber's first code: its entry (`x20`) with its argument (`x19`) passed in `x0`. The entry never returns.
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    std::arch::naked_asm!("mov x0, x19", "blr x20", "brk #1")
}

/// One saved frame: the `fpcr`/`fpsr` pair, `d8`–`d15`, `x19`–`x30`.
const FRAME_BYTES: usize = 22 * 8;

/// Stack pointer of a new fiber whose top address is `top`: 16-byte aligned, then one saved frame.
pub fn fiber_sp(top: usize) -> usize {
    (top & !15) - FRAME_BYTES
}

/// The words [`switch`] restores, low address first. `x19` is the argument, `x20` is the entry, and `x30` is
/// [`trampoline`]. The floating-point registers and the other callee-saved registers start at zero; `fpcr` and
/// `fpsr` start at the architectural default.
pub fn fiber_slots(entry: u64, arg: u64, trampoline: u64) -> [u64; 22] {
    let mut slots = [0u64; 22];
    slots[10] = arg;
    slots[11] = entry;
    slots[21] = trampoline;
    slots
}

/// The stack pointer of a fiber that, switched to, runs `entry(arg)`. `top` is the stack's highest address.
pub fn prepare(top: usize, entry: extern "C" fn(usize) -> !, arg: usize) -> *mut u8 {
    let sp = fiber_sp(top) as *mut u64;
    let slots = fiber_slots(
        entry as usize as u64,
        arg as u64,
        trampoline as *const () as usize as u64,
    );
    unsafe {
        for (i, word) in slots.into_iter().enumerate() {
            *sp.add(i) = word;
        }
    }
    sp as *mut u8
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generic_baseline() {
        assert_eq!(TARGET.triple, "aarch64-unknown-linux-gnu");
        assert_eq!(TARGET.cpu, "generic");
        assert_eq!(TARGET.rustlib, "aarch64-unknown-linux-gnu");
    }

    #[test]
    fn frame_matches_the_switch() {
        let slots = fiber_slots(0x1111, 0x2222, 0x3333);
        let mut expect = [0u64; 22];
        expect[10] = 0x2222;
        expect[11] = 0x1111;
        expect[21] = 0x3333;
        assert_eq!(slots, expect);
        assert_eq!(fiber_sp(0x10000), 0x10000 - FRAME_BYTES);
        assert_eq!(fiber_sp(0x10008), 0x10000 - FRAME_BYTES);
        assert_eq!(FRAME_BYTES % 16, 0);
    }

    #[test]
    fn platform_header_names_this_target() {
        let header = include_str!("../../../lean-sysroot/include/lean/version.h");
        assert!(
            header.contains(&format!("\"{}\"", TARGET.triple)),
            "{header}"
        );
    }
}
