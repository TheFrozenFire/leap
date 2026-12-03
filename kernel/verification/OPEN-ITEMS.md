# Pre-merge items for PR #1

- Verify `LeapRefinement` and repair `Layered` against the whole-kernel extraction with `-Coverflow-checks=no` on `kernel-metatheory-repin-wrap`.
- Route the two-level list `[u32::MAX, u32::MAX]` through `list_ids` in `nbe::Engine::list`. Level interning permits `u32::MAX` as a handle, and this pair packs to the empty marker reserved by `list2`.
- Establish the range of `plen + extra.len()` before `nbe::Engine::neutral_apply_slice` branches on the total. The Aeneas slice model exposes a `usize` length bound. The proof needs the tighter bounds of the Rust slices or a checked sum.
- In `nbe::Engine::extend`, compute `p.len.checked_add(1).expect("environment length overflow")` on a cache miss and use it in both node allocation paths. The environment invariants used by the refinement allow a parent whose length reaches `u32::MAX`.
- In `nbe::Engine::fresh`, require `level < u32::MAX` before interning a binder variable. Callers advance the binder depth after a successful call, and `scope_backend::Storage::free_variable` reserves the same upper endpoint.
- In `nbe::Engine::nat_from_whnf`, check the successor count before incrementing it. The loop specification adds the exact count to the resulting numeral, so the increment needs a range guard or a bound on the number of successor steps.
- In projection, iota reduction, and structure eta, check constructor arity sums before using them to test spine saturation or reserve arguments. Check the recursor's major-premise index before indexing its arguments and the field index before narrowing it to `u32` during structure eta expansion.
- In `snapshot::encode`, check the node count plus the name count plus the leaf bucket with `u32::checked_add` before emitting `HINT_TABLE`. Use that checked count in both encoding paths so the directory has an offset for every key.
- Finish M4 Part II and Part I, and complete the two-family audits for M1–M5.
- Keep the explicit native `Nat` premise `hNatStep` in the PR #1 theorem.
