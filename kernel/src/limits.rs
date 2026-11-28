//! Lean's limits on a declaration check: the heartbeat budget `addDecl` passes (`Core.getMaxHeartbeats`) and its
//! cancellation token. As stock's kernel calls `check_system` when it infers a type, takes a weak head step or compares
//! two terms, the engine takes a heartbeat at each type inference, head reduction step and conversion step, and stops
//! the check with `deterministicTimeout` once the budget is spent, or `interrupted` once the check is cancelled.
use crate::error::KernelException;
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};

static NEVER: AtomicBool = AtomicBool::new(false);

thread_local! {
    /// The heartbeats left to the running check on this thread.
    static LEFT: Cell<u64> = const { Cell::new(u64::MAX) };
    /// The running check's cancellation flag.
    static CANCEL: Cell<&'static AtomicBool> = Cell::new(&NEVER);
}

/// Run `f` with a budget of `heartbeats`, none with 0 (as Lean's `maxHeartbeats 0`), cancelled once `cancel` is set
/// (an async-signal-safe store, so a signal handler can set it). The budget applies to each declaration `f` declares.
pub fn with_limits<T>(heartbeats: u64, cancel: &'static AtomicBool, f: impl FnOnce() -> T) -> T {
    Limits { heartbeats: if heartbeats == 0 { u64::MAX } else { heartbeats }, cancel }.apply(f)
}

/// The limits of a check, for the declarations it hands to other threads.
#[derive(Clone, Copy)]
pub(crate) struct Limits {
    heartbeats: u64,
    cancel: &'static AtomicBool,
}

impl Limits {
    /// The running check's on this thread.
    pub(crate) fn current() -> Self {
        Limits { heartbeats: LEFT.get(), cancel: CANCEL.get() }
    }

    pub(crate) fn apply<T>(self, f: impl FnOnce() -> T) -> T {
        let left = LEFT.replace(self.heartbeats);
        let flag = CANCEL.replace(self.cancel);
        let r = f();
        LEFT.set(left);
        CANCEL.set(flag);
        r
    }
}

/// Take a heartbeat: the exception that stops the check, if it is cancelled or its budget is spent.
#[inline]
pub(crate) fn beat() -> Option<KernelException> {
    if CANCEL.get().load(Ordering::Relaxed) {
        return Some(KernelException::Interrupted);
    }
    let left = LEFT.get();
    if left == 0 {
        return Some(KernelException::DeterministicTimeout);
    }
    if left != u64::MAX {
        LEFT.set(left - 1);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
    use crate::env::Hints;
    use crate::term::Node;

    #[test]
    fn budget_is_spent_and_restored() {
        static FLAG: AtomicBool = AtomicBool::new(false);
        with_limits(2, &FLAG, || {
            assert!(beat().is_none());
            assert!(beat().is_none());
            assert!(matches!(beat(), Some(KernelException::DeterministicTimeout)));
            with_limits(0, &NEVER, || assert!(beat().is_none()));
            assert!(matches!(beat(), Some(KernelException::DeterministicTimeout)));
        });
        assert!(beat().is_none());
    }

    /// `q : P (Nat.succ (Nat.succ Nat.zero)) := p` for `p : P two`, `two := Nat.succ (Nat.succ Nat.zero)`: a check that
    /// unfolds `two`, within `heartbeats`, cancelled with `cancel` set.
    fn declare_unfolding(heartbeats: u64, cancel: &'static AtomicBool) -> Result<(), crate::error::Error> {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, two, pn, p, q] = ["Nat", "Nat.zero", "Nat.succ", "two", "P", "p", "q"].map(|n| input.env.name(n));
        let nt = input.t.constant(nat, &[]);
        let st = input.t.node(Node::Pi(nt, nt));
        let signature = |name, ty| Signature { name, params: vec![], ty };
        input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
            signature: signature(nat, ty), indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: signature(zero, nt), fields: 0, unsafe_: false },
                Constructor { signature: signature(succ, st), fields: 1, unsafe_: false }],
        }] })).unwrap();
        let (z, s) = (input.t.constant(zero, &[]), input.t.constant(succ, &[]));
        let literal = input.t.app(s, z);
        let literal = input.t.app(s, literal);
        input.declare(Declaration::Definition { signature: signature(two, nt), value: literal, hints: Hints::Regular(1), safety: Safety::Safe }).unwrap();
        let family = input.t.node(Node::Pi(nt, ty));
        input.declare(Declaration::Axiom { signature: signature(pn, family), unsafe_: false }).unwrap();
        let (pf, tf) = (input.t.constant(pn, &[]), input.t.constant(two, &[]));
        let pt = input.t.app(pf, tf);
        input.declare(Declaration::Axiom { signature: signature(p, pt), unsafe_: false }).unwrap();
        let qt = input.t.app(pf, literal);
        let value = input.t.constant(p, &[]);
        input.flush().unwrap();
        with_limits(heartbeats, cancel, || input.declare(Declaration::Definition {
            signature: signature(q, qt), value, hints: Hints::Abbrev, safety: Safety::Safe,
        }))?;
        input.flush()
    }

    #[test]
    fn a_check_stops_at_its_limits() {
        static CANCELLED: AtomicBool = AtomicBool::new(true);
        assert!(declare_unfolding(0, &NEVER).is_ok());
        assert!(declare_unfolding(1000, &NEVER).is_ok());
        let timeout = declare_unfolding(1, &NEVER).unwrap_err();
        assert!(matches!(timeout.exception(), KernelException::DeterministicTimeout), "{timeout:?}");
        let interrupted = declare_unfolding(0, &CANCELLED).unwrap_err();
        assert!(matches!(interrupted.exception(), KernelException::Interrupted), "{interrupted:?}");
    }
}
