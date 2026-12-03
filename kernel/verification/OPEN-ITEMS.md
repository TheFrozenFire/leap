# Pre-merge items for PR #1

- Verify `LeapRefinement` and repair `Layered` against the whole-kernel extraction with `-Coverflow-checks=no` on `kernel-metatheory-repin-wrap`.
- Route the two-level list `[u32::MAX, u32::MAX]` through `list_ids` in `nbe::Engine::list`. Level interning permits `u32::MAX` as a handle, and this pair packs to the empty marker reserved by `list2`.
- Establish the range of `plen + extra.len()` before `nbe::Engine::neutral_apply_slice` branches on the total. The Aeneas slice model exposes a `usize` length bound. The proof needs the tighter bounds of the Rust slices or a checked sum.
- Finish M4 Part II and Part I, and complete the two-family audits for M1–M5.
- Keep the explicit native `Nat` premise `hNatStep` in the PR #1 theorem.
