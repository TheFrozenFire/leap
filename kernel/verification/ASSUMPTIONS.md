# When does the kernel soundness argument apply to Leap?

**The proof is in progress. This page makes no claim that a released Leap executable is verified.** There are two questions to answer independently. Does the formal proof establish the result for every execution allowed by its model? Does the program we ship actually run within that model?

## What a successful check means

The [session theorem](refinement/layered/Layered/Theorem.lean) concerns a history of calls and answers. Its [conclusion](refinement/src/LeapRefinement/Statement/Soundness.lean) requires a well-formed environment that accounts for what the kernel accepted and the answers it gave. The consistency guarantee applies to a collection of declarations that includes its dependencies and uses only the standard safe axioms at their specified types (`propext`, `Classical.choice`, `Quot.sound`).

For example, a build may continue after a proof is rejected. [Recovery](../../elab/src/kernel/worker.rs) can discard the body and install a named axiom instead. A downstream theorem may then depend on that axiom. Check its dependencies with `#print axioms` in the environment you intend to use. A successful build alone cannot tell you whether the original proof was accepted. In the [recovery example](../../elab/tests/fixtures/caught_kernel_refusal_use.lean), `kernelProbeBad` depends on an axiom of its own name, while `flippedRetried` has no axiom dependencies. The [release notes](../../release/CHANGELOG.md) explain how the recovery budget can differ from stock Lean.

The [multi-process theorem](refinement/layered/Layered/Stateful/DagSim.lean) also relates imports and snapshots to their producers. It requires a consistent account of which process supplied which data. Its conclusion allows a specific alternative to soundness, namely two distinct sections written by the processes with the same BLAKE3 digest. Applying the soundness conclusion requires ruling out that collision for the sections in question.

## What to trust and what to check

| Condition | Evidence you can inspect | Limit of that evidence |
| --- | --- | --- |
| The kernel in the executable is the one modeled in Lean. | [Extraction recipe](aeneas/REPRODUCE.md), [pinned inputs and tool versions](refinement/generated/Kernel/Generated.stamp), [image check](audit/check-image.py) and the release’s binary digests. | A source match cannot establish that the compiler or extraction tools preserve semantics. A binary digest identifies a file, without establishing how it behaves. |
| The logical foundations and modeled library operations behave as specified. | [Base assumptions](../../ideas/kernel-soundness/stateful-layer-premises.md) list the Lean axioms, the additional large-cardinal assumption for consistency, and the laws used for Rust libraries. [Host rules](refinement/src/LeapRefinement/Host/WellBehaved.lean) specify memory, synchronization, threads and files. | These are assumptions about the proof system and the environment. Checking the kernel against the rules does not verify the compiler, the operating system or the libraries. |
| The client uses the right input and respects ownership. | [Caller rules](refinement/src/LeapRefinement/Statement/Host.lean), [worker requests](../../elab/src/kernel/worker.rs) and [checker dispatch tests](../src/parse/checkers.rs). | Each path must respect borrowing, pair calls with their exits and retire an input after an unwind. A count of shared pointers cannot show that the last owner outlives every reader. |
| Imported data comes from the intended producer and stays intact. | [Snapshot writer and backing](../src/snapshot.rs), [checkpoint validation](../../elab/src/build/checkpoint.rs) and [multi-process rules](refinement/layered/Layered/Stateful/DagHost.lean). | A successful rename cannot rule out interference with the staging file. Mapped bytes must remain stable while in use. Authorization to load an existing file alone does not establish who produced it. |
| Every way to reach or influence the kernel has been accounted for. | [Compiler inventory and replay instructions](consumer-inventory/README.md), [native adapters](../../elab/lean-rt/src/native/abi.rs), [foreign calls](../../elab/lean-rt/src/capi.rs) and [process startup](../../elab/src/kernel/worker.rs). | Direct call lists miss possible callbacks, loaded code and communication between processes. A possible target is not necessarily the actual target. Each relevant command, worker and subprocess needs its own assessment. |

## How to check a particular build

From a Git checkout with the stamped source revision available, run the following against the revision under review.

```sh
python3 -I kernel/verification/audit/check-image.py HEAD
```

This checks the source tree, extraction recipe, generated files and kernel interface fingerprint against the statement. To check the proof itself, follow the [build and audit instructions](README.md#checking-the-refinement-exports) and inspect the [proof plan](../../ideas/kernel-soundness/stateful-layer-plan.md) for open dependencies of both results. Lean can build a theorem that depends on an admitted step.

For a distributed executable, start with the record for **that exact release**. For example, the [v0.1.5 record](consumer-inventory/releases/v0.1.5/release.json) identifies the source, compiler and executable digests. Its [CLI](consumer-inventory/releases/v0.1.5/cli.json) and [elaborator and worker](consumer-inventory/releases/v0.1.5/elaborator-worker.json) inventories describe the compiled operations. Both files mark coverage as `unestablished`. They apply only to that build. Follow the [inventory checks](consumer-inventory/README.md) to compare the archive and binaries with the record.

A release assessment should identify the exact distribution, inventory and proof revisions. For each process, link the evidence for its entry points, callbacks, request handling, resource lifetimes and error paths. Mark unresolved paths explicitly. If a matching record or an argument is missing, coverage remains unestablished. A successful audit of the kernel worker alone leaves the client and other processes open.

See the [elaborator guide](../../elab/KERNEL-CALLERS.md) for concrete change scenarios and [the full account of the call boundary](../../ideas/kernel-soundness/stateful-layer-m6.md#1-call-alphabet-and-release-coverage) for the proof obligations.
