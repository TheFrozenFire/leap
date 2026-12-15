# Pull request checks

Open a pull request against `main`. GitHub runs **Leap PR** on the proposed merge and cancels superseded runs when you push. Open **Checks** and select a failed job to see its command and diagnostics. Push fixes to the same branch. A green check leaves the pull request open for review.

- **Landing guards** checks for unintended reversions, mismatched generated calls and changes to heartbeat accounting or unsafe budgets. The checks come from the base revision.
- **Compilation and tests** checks all Rust targets, builds LeapMeta and runs the elaborator and runtime tests. The toolchain versions live in [rust-toolchain.toml](elab/rust-toolchain.toml) and [lean-toolchain](elab/lean-meta/lean-toolchain).
- **CLI smoke and performance** tests native calls and dependency invalidation, then measures `leap build` after an edit and again with no changes. The Actions summary shows both medians, percentage changes and raw samples. Each pair uses the same runner, fixture and published toolchain data, with separate caches. The order alternates over four pairs.

A regression turns the check red when the medians and at least three pairs exceed both thresholds. Wall time must grow by more than 10% and 50 ms. Peak anonymous and shared memory must grow by more than 3% and 16 MiB. If a change affects the toolchain format or LeapMeta, ask a maintainer to run the comparison with matching dependency sets.

These measurements cover the [small CLI project](bench/leap-build/root). The [internal landing and validation suites](bench/remote/README.md#land) also exercise Lean core, Lean tests and verification projects using private snapshots. Maintainers use the usual landing process for those checks.
