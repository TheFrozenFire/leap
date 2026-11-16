//! Exclusive instruction counts at the Lean/native boundaries, enabled with `LEAP_PROFILE_META`.
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind { Terms, Environment, ExtensionBuild }

#[derive(Clone, Copy, Default)]
struct Counts {
    enabled: bool,
    active: Option<Kind>,
    since: u64,
    totals: [u64; 3],
}

impl Counts {
    fn tick(&mut self, now: u64) {
        if let Some(kind) = self.active { self.totals[kind as usize] += now - self.since; }
        self.since = now;
    }
}

thread_local! { static COUNTS: Cell<Counts> = const { Cell::new(Counts { enabled: false, active: None, since: 0, totals: [0; 3] }) }; }

pub(super) fn enable() { COUNTS.set(Counts { enabled: true, ..Counts::default() }); }

/// A nested boundary charges only its own category; recursive calls in the same category need no counter read.
pub(super) struct Span { previous: Option<Kind>, changed: bool }

#[inline]
pub(super) fn enter(kind: Kind) -> Span {
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        if !counts.enabled || counts.active == Some(kind) { return Span { previous: None, changed: false }; }
        counts.tick(crate::instr::raw());
        let previous = counts.active;
        counts.active = Some(kind);
        cell.set(counts);
        Span { previous, changed: true }
    })
}

/// Exclude an arbitrary Lean callback while still counting boundaries it reaches.
pub(super) fn pause() -> Span {
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        if !counts.enabled || counts.active.is_none() { return Span { previous: None, changed: false }; }
        counts.tick(crate::instr::raw());
        let previous = counts.active.take();
        cell.set(counts);
        Span { previous, changed: true }
    })
}

impl Drop for Span {
    fn drop(&mut self) {
        if !self.changed { return; }
        COUNTS.with(|cell| {
            let mut counts = cell.get();
            counts.tick(crate::instr::raw());
            counts.active = self.previous;
            cell.set(counts);
        });
    }
}

pub(super) fn take() -> [u64; 3] {
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        if counts.active.is_some() { counts.tick(crate::instr::raw()); }
        let totals = std::mem::take(&mut counts.totals);
        cell.set(counts);
        totals
    })
}

/// Calls into Lean's own implementation for what the engine does not take (an unmapped Meta configuration, a fast
/// path's general case), by site and reason: how many, and their inclusive instructions. Always counted.
thread_local! {
    static LEAN_CALLS: std::cell::RefCell<rustc_hash::FxHashMap<(&'static str, &'static str), (u64, u64)>> =
        std::cell::RefCell::new(Default::default());
}

/// A call into Lean's implementation at `site` for `reason`, counted until dropped.
pub(super) struct LeanCall { key: (&'static str, &'static str), start: u64 }

pub(super) fn lean_call(site: &'static str, reason: &'static str) -> LeanCall {
    LeanCall { key: (site, reason), start: crate::instr::raw() }
}

impl Drop for LeanCall {
    fn drop(&mut self) {
        let d = crate::instr::raw() - self.start;
        LEAN_CALLS.with(|m| {
            let mut m = m.borrow_mut();
            let c = m.entry(self.key).or_default();
            c.0 += 1;
            c.1 += d;
        });
    }
}

/// The Lean-implementation calls since the last take, the most instructions first.
pub(super) fn take_lean_calls() -> Vec<((&'static str, &'static str), (u64, u64))> {
    let mut v: Vec<_> = LEAN_CALLS.with(|m| std::mem::take(&mut *m.borrow_mut())).into_iter().collect();
    v.sort_unstable_by(|a, b| b.1.1.cmp(&a.1.1));
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_boundaries_partition_instructions_and_unwind_on_error() {
        if crate::instr::raw() == 0 { return; }
        enable();
        let error = (|| -> Result<(), ()> {
            let _outer = enter(Kind::Environment);
            {
                let _inner = enter(Kind::Terms);
                let _recursive = enter(Kind::Terms);
                std::hint::black_box((0..4096u64).fold(0u64, |a, b| a.wrapping_add(b)));
            }
            Err(())
        })();
        assert!(error.is_err());
        assert!(COUNTS.get().active.is_none());
        let [terms, environment, build] = take();
        assert!(terms > 0 && environment > 0);
        assert_eq!(build, 0);
        assert_eq!(take(), [0; 3]);
    }
}
