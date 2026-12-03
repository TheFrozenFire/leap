# Pre-merge items for PR #1

- Re-pin the whole-kernel extraction to `origin/main` at `b77df9e147` or later with `-Coverflow-checks=no`, and repair `LeapRefinement` and `Layered` on `kernel-metatheory-repin-wrap`.
- Prepare a Rust cleanup branch for `main`. Keep `env.rs:511` from overwriting an existing `name_map` entry, call `transaction_ready()?` in `parse/views.rs::enter_module`, and use `checked_add` for the bound index in `term.rs:301` (`abstract_range`).
- Establish or enforce the range bounds for the combined spine endpoint in `nbe.rs::neutral_apply_slice`, the store-local context ID in `nbe.rs::new_local_context`, and the queued job indices in `parse.rs::declaration` and `reorder_jobs`. Spines store the start and length as separate `u32`s, the context ID keys retained local values, and deferred submission needs a bound below the reserved job IDs. Add any further guards required by the proofs.
- Finish M4 Part II and Part I, and complete the two-family audits for M1–M5.
- Decide whether to retain the explicit native `Nat` premise `hNatStep` or discharge it against `kernel/src/nat_reference/*.ndjson`.
