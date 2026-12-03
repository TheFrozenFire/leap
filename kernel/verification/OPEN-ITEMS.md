# Pre-merge items for PR #1

- Finish M4 Part II and Part I, and complete the two-family audits for M1–M5.

## Extraction pin and range guards

PR #1 pins the whole-crate extraction to `origin/main` commit `9c021e91fe`, with `-Coverflow-checks=no`, zero Rust patches, and `aeneas-pp` at `03c159c3`.

- [x] Two sentinel checks in `1b8b62dbbb`. The level pair `[u32::MAX, u32::MAX]` uses `list_ids` because its packed key is the `list2` empty marker. The check protects both lookup and insertion in `list2`. `neutral_apply_slice` checks the combined spine length before using it.
- [x] Seven wrap guards in `c214434cbb`. The kernel checks the extended environment length, fresh binder level, numeral successor count, declaration arity sums, snapshot hint key count, spelling-context generation, and name arena index.

## Native Nat equations

Under Option C (Gregor, 2026-12-03), PR #1 merges with the explicit `hNatStep` premise. Hold `land` for `origin/kernel-native-equations` (`6948886c6a`) until PR #1 merges. Then land that branch on `main` and discharge `hNatStep` in PR #2.
