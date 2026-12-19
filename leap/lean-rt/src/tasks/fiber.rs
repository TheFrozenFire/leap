//! Fibers: a machine stack and a saved context, switched on one OS thread.
//!
//! A suspended fiber's context is its stack pointer. [`switch`] runs this build's architecture module
//! ([`crate::arch`]): it saves the callee-saved registers and the floating-point control words, and restores another
//! fiber's the same way. A new fiber's stack is laid out as if it had been suspended at the start of [`trampoline`],
//! which calls its entry.


/// A fiber's stack, as large as the elaboration thread's: deep elaborations run on fibers too.
pub const STACK_BYTES: usize = 1 << 30;
/// The inaccessible pages below a stack, which turn an overflow into a fault rather than a write past it.
const GUARD_BYTES: usize = 1 << 16;

/// A reserved stack (`STACK_BYTES`, committed as it is touched) with a guard below it.
pub struct Stack {
    base: *mut u8,
}

impl Stack {
    pub fn new() -> Stack {
        let size = STACK_BYTES + GUARD_BYTES;
        let base = unsafe {
            libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(base != libc::MAP_FAILED, "reserving a fiber's stack");
        unsafe { libc::mprotect(base, GUARD_BYTES, libc::PROT_NONE) };
        Stack { base: base as *mut u8 }
    }
    /// The stack's highest address, where it starts.
    pub fn top(&self) -> usize {
        self.base as usize + GUARD_BYTES + STACK_BYTES
    }
    /// The guard below the stack, `[low, high)`.
    pub fn guard(&self) -> (usize, usize) {
        (self.base as usize, self.base as usize + GUARD_BYTES)
    }
    /// Give the pages a finished fiber touched back to the system, keeping the reservation.
    pub fn release(&self) {
        unsafe { libc::madvise(self.base.add(GUARD_BYTES) as *mut libc::c_void, STACK_BYTES, libc::MADV_DONTNEED) };
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.base as *mut libc::c_void, STACK_BYTES + GUARD_BYTES) };
    }
}

/// A suspended fiber's stack pointer.
pub type Sp = *mut u8;

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut Sp, to: Sp) {
    crate::arch::fiber_switch_asm!()
}

/// A new fiber's first code. Its entry and argument are where this architecture's trampoline reads them. The entry
/// never returns.
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    crate::arch::fiber_trampoline_asm!()
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
pub fn prepare(stack: &Stack, entry: extern "C" fn(usize) -> !, arg: usize) -> Sp {
    let sp = crate::arch::fiber_sp(stack.top()) as *mut u64;
    let slots = crate::arch::fiber_slots(entry as usize as u64, arg as u64, trampoline as *const () as usize as u64);
    unsafe {
        for (i, word) in slots.into_iter().enumerate() {
            *sp.add(i) = word;
        }
    }
    sp as Sp
}
