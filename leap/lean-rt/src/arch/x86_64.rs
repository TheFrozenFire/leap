//! Linux x86-64, System V, codegen baseline x86-64-v3 (AVX2).
use super::Target;

pub const TARGET: Target = Target {
    triple: "x86_64-unknown-linux-gnu",
    cpu: "x86-64-v3",
    rustlib: "x86_64-unknown-linux-gnu",
};

/// The body of `tasks::fiber::switch`: callee-saved registers and the x87/MXCSR control words.
macro_rules! fiber_switch_asm {
    () => {
        ::std::arch::naked_asm!(
            "push rbp",
            "push rbx",
            "push r12",
            "push r13",
            "push r14",
            "push r15",
            "sub rsp, 8",
            "stmxcsr [rsp]",
            "fnstcw [rsp + 4]",
            "mov [rdi], rsp",
            "mov rsp, rsi",
            "ldmxcsr [rsp]",
            "fldcw [rsp + 4]",
            "add rsp, 8",
            "pop r15",
            "pop r14",
            "pop r13",
            "pop r12",
            "pop rbx",
            "pop rbp",
            "ret",
        )
    };
}
pub(crate) use fiber_switch_asm;

/// The body of `tasks::fiber::trampoline`: entry in `r13`, argument in `r12`. The entry never returns.
macro_rules! fiber_trampoline_asm {
    () => {
        ::std::arch::naked_asm!("mov rdi, r12", "call r13", "ud2")
    };
}
pub(crate) use fiber_trampoline_asm;

/// Stack pointer of a new fiber whose top address is `top`: 16-byte aligned, then one saved frame.
pub fn fiber_sp(top: usize) -> usize {
    (top & !15) - 64
}

/// The eight words `fiber_switch_asm` restores, low address first: MXCSR and the x87 control word, `r15`, `r14`,
/// `r13` (entry), `r12` (argument), `rbx`, `rbp`, and the return address (`trampoline`).
pub fn fiber_slots(entry: u64, arg: u64, trampoline: u64) -> [u64; 8] {
    [0x1f80 | (0x037f << 32), 0, 0, entry, arg, 0, 0, trampoline]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn x86_64_v3_baseline() {
        assert_eq!(TARGET.triple, "x86_64-unknown-linux-gnu");
        assert_eq!(TARGET.cpu, "x86-64-v3");
        assert_eq!(TARGET.rustlib, "x86_64-unknown-linux-gnu");
    }

    #[test]
    fn frame_matches_the_switch() {
        let slots = fiber_slots(0x1111, 0x2222, 0x3333);
        assert_eq!(
            slots,
            [0x1f80 | (0x037f << 32), 0, 0, 0x1111, 0x2222, 0, 0, 0x3333]
        );
        assert_eq!(fiber_sp(0x10000), 0x10000 - 64);
        assert_eq!(fiber_sp(0x10008), 0x10000 - 64);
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
