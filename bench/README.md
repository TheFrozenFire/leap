# Benchmarks

Real workloads that every speed claim in leap is measured against, and the tooling to measure them. A workload is pinned to exact revisions and a toolchain so results stay comparable.

Each measurement reports where time goes: Lake and dependency resolution, elaboration, loading compiled files, export, and kernel replay, cold and warm.

Candidate workloads:

- Proximity Prize submissions on Lean 4.34 ([zksecurity/dean-agents](https://github.com/zksecurity/dean-agents)), the workload dean's production numbers come from.
- better.codes submissions, where verification takes hours.
- Mathlib slices of increasing size.
- Aegis verification tasks from [EasyProver](../refs/easyprover.md): Rust translated to Lean with Aeneas.

Measurements:

- [Kernel share](kernel-share.md): the kernel is about 5% of CPU time on a random sample of Mathlib and CompPoly files and roughly 10 to 20% of a full Mathlib build; import and elaboration dominate.
- [Certificate size](certificate-size.md): a Mathlib check by rust-opus is about 770 M judgments plus 500 M cache hits, at about 1,350 instructions per judgment; at most 2% lies in failed search.
- [Edit loop](edit-loop.md): on CompPoly, single-file feedback takes 2 to 5 s and the kernel is irrelevant to it; editing a widely imported module rebuilds 77 to 262 modules (1 to 5 minutes), because `import all` defeats Lake's early cutoff and a new public declaration invalidates every importer.
- [Mathlib slices](mathlib-slices.md): the hill-climbing numbers for a faster build stack, `check` (16 files re-elaborated, 315 G instructions) and `build` (cold 240-module slice, 1,109 G instructions); cold builds are bound by the import chain, not total work.
- [Elaboration profile](elaboration-profile.md): on Mathlib files, import is 19% of CPU, the term core (`isDefEq`, `whnf`, `inferType`, `instantiateMVars`) 28%, interpreted metaprograms 14%, the kernel 4%; a stack that keeps Lean's metaprogramming API gains about 3×, at most 5×, unless it does less work. On software-verification projects instance search shrinks to 8 to 19% and the term core, much of it under `simp`, grows.
- [Elaborator sensitivity](elaborator-sensitivity.md): flipping one unification heuristic breaks 13 of 96 random Mathlib files, and 15 break under at least one of eight such options; a Mathlib fork on a different elaborator needs proof repairs, not only new metaprograms.
- [Term-mode elaboration](term-elab.md): 991 term-mode Mathlib declarations to elaborate on top of Mathlib's environment, checked by leap-kernel against the stock declarations; stock Lean takes 158.2 G instructions.
- [Verification elaboration](verif-elab.md): 1,036 declarations, term-mode and tactic proofs, from CompPoly, CompStark and the Aeneas Lean library, elaborated against their projects' environments under the same gate; stock Lean takes 350.9 G instructions.
- [File builds](file-build.md): the end-to-end milestone; our stack builds every module of CompPoly, CompStark and the Aeneas Lean library from source (own parser, every command, leap-kernel, own module outputs, no fallback to stock), measured by modules built, equivalence to stock and instructions against stock `lean`.

Large runs (file builds, boards, the validation's suites, the kernel's proof builds) run on Boat VMs through [remote-run](remote/README.md), the remote counterpart of the host's `heavy-run`.

The progress dashboard (`dashboard/`, served on the tailnet at https://gregor-main.lemur-diatonic.ts.net:8443) charts coverage, speed and memory against stock over main's history. `dashboard/collect.py` runs at the end of the validation lane, the dependency lane, the Lean test suite and the daily wall-time ground truth: it appends each finished run to `~/sites/leap/data/history.ndjson` and regenerates the page in `~/sites/leap/current`, which `dashboard/leap-dashboard.service` serves. It also charts Aeneas end to end (`closure-board.py`, below) as each validation or dependency part completes, and publishes its ranked roots as `~/sites/leap/current/aeneas-e2e.json`. The guard closures' stock peak memory (the process tree's PSS, file-backed pages included, and the cgroup's anonymous memory, as ours is measured both ways) is measured by `file-build/stock-guard-memory.py` into `~/code/leap-scratch/baseline-run/guard-memory`, again by the daily ground truth when the guard modules, the project, its toolchain or the measurement change.

`closure-board.py PROJECT` is the end-to-end board of a project's whole import closure, dependencies included, from the newest results on disk: the project's own modules from the newest validation of its file build, and each dependency module from the newest completed dependency part that built it (the one built at the newest revision, the last to complete among one revision's; `core`, `lean`, `mathlib` or `small`, in the lane's runs or in a part run by hand in the lane's layout: `validate-deps/MMDD-HHMM-SHA/revision`, the part's directory from `remote/deps-part.sh`, and `PART.done`). Per package it counts the closure's modules built on own imports, compatible, and ours end to end (with every module they import), with the results they came from; it ranks the roots, the modules that are not ours, by the closure modules they block, and marks those whose imports are all ours end to end as ready. The dependency board ends with Aeneas's, and the dashboard reads it.
