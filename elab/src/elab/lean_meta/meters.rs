//! Exclusive instruction counts at the Lean/native boundaries, enabled with `LEAP_PROFILE_META`.
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind { Terms, Environment, ExtensionBuild, Overlay }

#[derive(Clone, Copy, Default)]
struct Counts {
    active: Option<Kind>,
    since: u64,
    totals: [u64; 4],
}

impl Counts {
    fn tick(&mut self, now: u64) {
        if let Some(kind) = self.active { self.totals[kind as usize] += now - self.since; }
        self.since = now;
    }
}

thread_local! {
    static ENABLED: Cell<bool> = const { Cell::new(false) };
    static COUNTS: Cell<Counts> = const { Cell::new(Counts { active: None, since: 0, totals: [0; 4] }) };
}

pub(super) fn enable() {
    COUNTS.set(Counts::default());
    ENABLED.set(true);
}

/// A nested boundary charges only its own category; recursive calls in the same category need no counter read.
pub(super) struct Span { previous: Option<Kind>, changed: bool }

#[inline]
pub(super) fn enter(kind: Kind) -> Span {
    if !ENABLED.get() { return Span { previous: None, changed: false }; }
    enter_enabled(kind)
}

#[cold]
fn enter_enabled(kind: Kind) -> Span {
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        if counts.active == Some(kind) { return Span { previous: None, changed: false }; }
        counts.tick(crate::instr::raw());
        let previous = counts.active;
        counts.active = Some(kind);
        cell.set(counts);
        Span { previous, changed: true }
    })
}

/// Exclude an arbitrary Lean callback while still counting boundaries it reaches.
pub(super) fn pause() -> Span {
    if !ENABLED.get() { return Span { previous: None, changed: false }; }
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        if counts.active.is_none() { return Span { previous: None, changed: false }; }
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

pub(super) fn take() -> [u64; 4] {
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        if counts.active.is_some() { counts.tick(crate::instr::raw()); }
        let totals = std::mem::take(&mut counts.totals);
        cell.set(counts);
        totals
    })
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
        let [terms, environment, build, overlay] = take();
        assert!(terms > 0 && environment > 0);
        assert_eq!((build, overlay), (0, 0));
        assert_eq!(take(), [0; 4]);
    }
}
