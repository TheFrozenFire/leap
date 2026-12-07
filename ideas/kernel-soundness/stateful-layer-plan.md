# Stateful layer: diagnosis, simplifications and route

Draft by the two standing reviewers. Rust references are to `kernel/src` at `f7b82d7bdb`, the commit the proof trunk is stamped at; Lean references are to the proof trunk at `84f9fc8adc` unless a branch is named. A claim is marked *read* (with file and line), *measured* (with the command) or *inferred*.

The stateful layer is the proof that every state reachable through the kernel's call sequences satisfies what the per-call results assume. Sections 1.2 and 1.3 list the obligations that appeared in that layer during proof, each with the kernel state or behaviour that forces it. Section 1.5 groups them by cause. Section 2 lists kernel changes that would remove obligations at no cost in speed. Section 3 compares the two routes. Section 4 is the plan for the recommended one.

## 1. Diagnosis

### 1.1 The state of an input

`parse::Input` has 46 fields (`parse.rs:219-292`, read). They fall into five classes.

| Class | Fields | What a later call assumes of them |
|---|---|---|
| Logical content | `t` (hash-consed terms and levels), `env` (rows, names, name keys, name map, intern table), `count`, `views`, `clique`, `string_package`, `root`, `root_view` | The rows are the accepted declarations, each closed over earlier rows; handles denote the same name, level or term for as long as they exist. |
| Reader index maps | `names`, `levels`, `exprs` | A file index denotes the handle it was given. |
| Job machinery | `threads`, `jobs`, `defer_submit`, `recording_deps`, `dep_graph`, `pending`, `pending_batch`, `large_checking_release`, `stores` | A queued job is checkable later against an environment that already holds later rows. |
| Caches of the logical content | `checks` (values, native verdicts, verdict key, generation), `base_verdicts`, `context`, `context_source`, `context_reset`, `generations`, `dependencies`, `dep_todo`, `level_param_ids`, `level_masks`, `param_mask_table`, `param_mask_ids`, `expr_param_ok`, `param_todo`, `param_marked`, `fingerprints` | Each entry is the value of a function of the logical content at the time it is read. |
| Transaction bookkeeping | `transaction`, `dependency_undo`, `transaction_failed` | A rollback restores the logical content of the checkpoint. |

Twenty of the 46 fields are caches or their scratch space. No cache is needed to say what the kernel accepts; each exists for speed.

Three facts about how these fields behave across calls decide most of what follows. All three are read.

- **A failed call poisons the input.** Every mutating entry point starts with `transaction_ready()` and wraps its result in `transaction_result` (`declaration.rs:224,244`; `parse.rs:542-544`, `675-677`, `1961-1963`; `parse/trusted.rs:17-19`; `parse/views.rs:532`, `572`, `596`, `618`, `628`; `artifact/mod.rs:203`). After any `Err` the flag is set (`parse/transaction.rs:486-491`) and every such entry point refuses (`:478-485`) until `rollback` clears it (`:594`). The contract in the source is "After failure, roll back the active checkpoint or discard the input" (`parse.rs:1957-1959`).
- **Rollback rebuilds the caches and keeps only prefixes and journals.** `rollback` (`parse/transaction.rs:565-596`) joins the workers, clears `jobs`, drops `stores` and `checks` entirely and sets `context_reset` (`clear_checking_stores`, `:599-603`), rewinds `t` to the checkpoint's counts, forgets the fingerprints, rewinds names and name keys and rolls back the journaled maps (`env.rs:252-268`), rolls back the three index maps, undoes the dependency marks, clears `expr_param_ok` and `level_masks`, and restores `count`, `string_package` and the views. What it reads of the failed state is: the arenas up to the checkpoint's counts, the journals of the maps, the undo list, and `base_verdicts`.
- **The value store of an inductive or quotient check does not outlive its package.** `finish_package` resets `checks` to a store with no values and no generation, keeping the verdict map and its key, on both outcomes (`parse.rs:991-996`, `nbe.rs:664-666`). Between calls `checks` is therefore a verdict map and nothing else. Worker stores (`stores`) do keep values from batch to batch.

### 1.2 The inductive line and the block records

Sources: the handoff notes of the inductive worker and the native-arithmetic worker, and the reviews of the items as they came. "Kind" is one of: *intra-call* (state that exists only between the entry and return of one call), *cross-call* (state a later call reads), *statement* (forced by what the end statement asks, not by kernel state).

| Obligation or change | What forces it | Kind |
|---|---|---|
| The four checker frames restated with entry facts (`ComputationRulesFrame`, `OriginalCtorsFrame`, `OccurrencesFrame`, `RestoredFrame`; `Check/GenerateNested.lean:171-260` and `Check/GenerateInnerBasics.lean:108-123` on `checker-frames`) | Each of these runs selects its store with `package_store` (`parse.rs:1936-1944`), which keeps the input store's values unless its generation differs from the context's (`nbe.rs:708-715`). So "a well-formed store in, a well-formed store out" is false without facts about the store that came in. | intra-call |
| The two-branch store fact, the generation bound and the key equation in those frames | `for_context` keeps values on generation `None` as well as on an equal generation (`nbe.rs:709`); a capture can create a context of generation `generations + 1` (`parse/views.rs:813-814`); a kept verdict map is valid only under an equal key (`nbe.rs:678-683`). | intra-call |
| `CacheTracked` in place of the clean-cache facts, and the relaxed output equation | Inside a block, a row inserted at a spelling bumps `synthetic_installs` (`env.rs:667`, `:721`), so the cached context's source key is stale at the next checker run, and `Input::context` then writes `context`, `context_source`, `context_reset` and `generations` (`parse/views.rs:805-820`). | intra-call |
| `GenerateNestedOK`, `GenerateNestedLit`, `GenerateNestedFlags`, `NestedAddTypedPhys`, and the five frames named as antecedents | `check_block` inserts the block's rows in stages inside `generate_nested` (`inductive.rs:743-744`, `3069-3119`), with a checker run between stages, auxiliary declarations saved and restored on the nested route (`:3095`, `env.rs:717-721`), and validation last (`:762`). Every fact a later stage needs about an earlier stage's rows is an obligation about a half-built environment. | intra-call |
| `GenerateNestedFrame` on every outcome, and the checker frames on refused runs | The session invariant is required of a failed input in full, so a refused block must leave a well-formed store, receipts and environment. | intra-call, and avoidable: see 1.5 |
| Finding C (a refused unsafe block with a reserved member breaks `EnvOK.reservedSafe` part-way) and the front refusal in the kernel | Same cause: the environment invariant was required at a point of a run that is going to be refused. | intra-call, and avoidable |
| `M1InputFacts` (cached context, closed declarations, unpacked name map, base receipts, dependency closure, literal admission, queued jobs) | Seven facts about caches and queues that every input step must keep and no invariant carried. | cross-call |
| `HolderOK` for `checks` and for `base_verdicts`; `NativeAt` and `hNatStep` | The verdict map survives across packages and, for the base, for the input's life (`parse.rs:247-250`). A verdict is used without re-checking the schema, so the invariant must give, for every positive entry, the fact the schema check established, and the theory needs the equation that fact implies in the world of the cut. | cross-call |
| `ready_live` | The physical world of a synchronous declare must be coupled to the theory world of the cut before it. Only the queued job's readiness had a producer. | cross-call |
| `BlockRecordFacts.rows` (`ExactFreshRows`), `.cut` (`CutWF`, `RowsClosed`), `.arm` (`BlockArm`) | The end statement describes what an accepted block installs row by row, in canonical order, with exact kinds, identities and flags (`EndStatement/Realizes.lean:260-385`). | statement |
| `TermNamesIn` | `ExactFreshRows` compares a submitted type read in the pre-call name keys with the installed type read in the post-call keys. That needs every name handle in a stored term to be interned, which the public builders assert (`parse.rs:473-485`) and no invariant recorded. | cross-call |
| `nameKeyDenotes_inj`, reflexivity of `ExprTreeEq`, `installed_absent` | Consequences of describing rows through captured arenas before and after the call. | statement |
| The three `ordered_ctors` conjuncts, `IndFromBlock` and `CtorFromBlock` carried into the nested premise | `add_typed` builds `inds` and `ctors` from the block and passes them through `block_header` and `check_block`; theorems stated at the inner functions lose the tie to the block unless it is carried. | intra-call |

### 1.3 The session line

To be written by the co-reviewer: the state changes B2 to B6, the readiness facts, the generation context of a cut, and rollback.

### 1.4 The gaps in the signed module statement

To be written by the co-reviewer: findings A to C against the batch 2b statement.

### 1.5 What the rows have in common

This subsection is the first reviewer's reading of 1.2. It is to be revised against 1.3 and 1.4.

1. **The invariant was demanded of failed inputs.** The kernel's contract after a failure is rollback or discard, and rollback rebuilds every cache and keeps only prefixes and journals (1.1). The proof nevertheless required the full invariant (well-formed store, receipts, environment invariant, cached context) at the output of a refused call. Every "on every outcome" frame, finding C and the kernel change it led to come from that requirement and from nothing in the kernel. What a failed input must satisfy is only that rollback restores the checkpoint: its arenas are physically well formed and extend the checkpoint's, its journals and undo list are faithful, and `base_verdicts` is unchanged. The rollback lemma on the trunk takes the full core of the failed input but uses of it only the arenas' well-formedness, the unpacked maps and the prefixes (`Session/Rollback.lean:161-200`, read). Those are properties of append-only arenas and journaled maps. Whether they hold without any fact about what a checker run did depends on one thing to be checked: that the arena's own operations keep its physical invariant whatever handles they are given. Failures that the kernel recovers from inside a call (the cold re-check of a failed batch, `parse.rs:1794-1800`) are not covered by this point and are listed in 1.3.
2. **Caches were handled one by one as they were met.** Twenty fields cache a function of the logical content. Each needs the same two things: every write stores the function's value, and every operation either keeps the function's value at the stored keys or invalidates the entry. The proof discovered the caches in the order the walks reached them (the store, then its generation, then the verdict key, then the context source, then the dependency marks), and each discovery changed the invariant every step lemma re-establishes. An inventory of fields against operations, made before any proof, would have fixed the invariant once.
3. **Intermediate states of one call were given named, global obligations.** Most of 1.2 is about the inside of `check_block`. These obligations are legitimate, but they are local: they concern states no other call can see. They became part of the cross-call churn because the frames were stated on every outcome (point 1) and over the whole input (point 2), so a change to either reopened them.
4. **The end statement describes history physically.** Records carry captured arenas, and installed rows are compared with submitted declarations across two arena states. That is where `TermNamesIn`, the injectivity of name keys and the tree-equality lemmas come from. These are per-call facts and do not churn, but they are a fixed cost of the statement's shape that each declaration kind pays again.

## 2. Rust simplifications

To be drafted by the co-reviewer, with additions from 1.2. Each candidate states what it removes, why it cannot cost speed, and what is measured.

Candidates from 1.2, for that list:

- **None is needed for failed inputs.** Point 1 of 1.5 is a change to the proof's invariant, not to the kernel. The front refusal of candidate 8 stays correct and becomes unnecessary for the proof.
- **Capture the context once per block stage sequence.** Not proposed: a block that declares a spelled name needs the later stages to resolve it, so the capture is semantic.
- **Reset `checks` at the entry of a package as well as at its exit.** `finish_package` already resets on exit. If every path into `package_store` from a public entry starts from a reset store, the first branch of the store fact is the only one at a call boundary. Speed hypothesis: no change, since the store is already empty there; to be confirmed by reading every caller, then measured.

## 3. Route decision

Each reviewer writes an independent recommendation before reading the other's; the reconciled text replaces this paragraph.

## 4. Plan per milestone

Written after section 3 is agreed.
