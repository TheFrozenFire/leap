# Ideas

Design documents for parts of leap.

- [A Lean stack in Rust](rust-stack.md): the long-run design, an elaborator around one engine shared with leap-kernel, with metaprogramming kept in Lean.
- [Native module artifacts](module-artifacts.md): the memory-mapped, content-addressed file each built module is stored as.
- [Info's imported view and the module's overlay](info-view-overlays.md): how elaboration data splits into the imports' view and the module's own changes.
- [Parallel elaboration within a module](intra-module-parallelism.md): theorem proofs on task workers beside the command thread.
- [How leap counts heartbeats](heartbeats.md): the heartbeat metric, its rules and its checks.
- [What leap's kernel guarantee covers](kernel-soundness/production-applicability.md): the scope of the kernel's soundness theorems and the conditions they need.
