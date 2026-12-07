# Stateful layer: diagnosis, simplifications and route

Draft by the two standing reviewers. Rust references are to `kernel/src` at `f7b82d7bdb`, the commit the proof trunk is stamped at; Lean references are to the proof trunk at `84f9fc8adc` unless a branch is named. A claim is marked *read* (with file and line), *measured* (with the command) or *inferred*.

The stateful layer is the proof that every state reachable through the kernel's call sequences satisfies what the per-call results assume. The route is fixed: a Lean state machine for the operations the kernel's callers use (declare, flush, query, checkpoint, rollback, and import later), built on the Lean value kernel and proved sound there, and a simulation of the Rust against it call by call. Sections 1.2 and 1.3 list the obligations that appeared in the stateful layer during proof, each with the kernel state or behaviour that forces it. Section 1.5 groups them by cause. Section 2 lists kernel changes that would make the simulation easier at no cost in speed. Section 3 is the design of the route. Section 4 is the plan per milestone.

## 0. One reading of the route does not work

**The machine's declare cannot be the executable checker `checkDecl`, with the simulation "where the Rust accepts, `checkDecl` returns an environment".** The machine has to carry the value kernel's state and take the *conclusion* of the value kernel's soundness theorem as its condition for accepting. Two pieces of evidence, both read.

1. **The executable checker declines declarations by class.** `checkDeclRes` returns `.error true` "on fuel exhaustion or a declined unsupported class (such as a zero-capable nested block failing zero-rank discovery, or a `NoRec` decline)" (`metalean/Metalean/Checker/Value/Check.lean:1654-1657`), and its consistency theorems state that "nothing is claimed for nested blocks that can live at level zero" (`Checker/Value/CheckSound.lean`, the docstrings of `checkDecls_consistent` and `checkDecls_classical_consistent`). Wherever the Rust kernel accepts a declaration of such a class, an executable machine refuses it, and the simulation is false at that call. Restricting the theorem to what the executable machine accepts would be a new coverage limit. That the Rust kernel accepts such declarations is inferred (it follows Lean's verdicts, and Lean admits nested inductive propositions); the inductive worker should confirm it with one accepted test of that shape.
2. **Nothing proves that the model returns where the Rust does, and the engine's caches make that a completeness property.** The Rust engine concludes a conversion from a recorded earlier result (`record_congruence`, `nbe.rs:741-748`) and reuses memoized weak head normal forms (`Layered/Nbe/Physical/CacheOK.lean:837-839`). To show that the model returns `true` with some fuel at each such use, one must show that a fresh computation in the model reaches the recorded answer. That is not a consequence of soundness. The existing refinement of the engine (`Layered/Nbe`, 105 files, measured with `git ls-tree`) proves the other direction only: every result of the engine is sound (`derives_sound`, `Nbe/Sound/DerivesSound.lean:27`).

What works is in section 3.2: the machine accepts a declaration exactly under the predicate that `checkDecl_sound` concludes (`Checker/Value/CheckSound.lean:4184-4196`). `checkDecl` is then one producer of that predicate, usable wherever it supports the class, and the Rust simulation is the other producer, from the per-call results that exist.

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

1. **The invariant was demanded of failed inputs.** The kernel's contract after a failure is rollback or discard, and rollback rebuilds every cache and keeps only prefixes and journals (1.1). The proof nevertheless required the full invariant (well-formed store, receipts, environment invariant, cached context) at the output of a refused call. Every "on every outcome" frame, finding C and the kernel change it led to come from that requirement and from nothing in the kernel. What a failed input must satisfy is only that rollback restores the checkpoint: its arenas are physically well formed and extend the checkpoint's, its journals and undo list are faithful, and `base_verdicts` is unchanged. The rollback lemma on the trunk takes the full core of the failed input but uses of it only the arenas' well-formedness, the unpacked maps and the prefixes (`Session/Rollback.lean:161-200`, read). Those are properties of append-only arenas and journaled maps. The term store's own caches do not survive either: `rewind` releases the substitution, abstraction and block caches and clears the values, truncates the nodes and their metadata, keeps the free-name registrations below the mark, and removes the hash hint of each removed node (`scope_backend.rs:540-569`, read). So what the rewind needs of the nodes above the mark is that each has the hint its own content hashes to, which inserting a node establishes whatever its children are. One thing remains to be checked in Lean: that the model of inserting a node keeps that physical invariant without a premise on the children. Failures that the kernel recovers from inside a call (the cold re-check of a failed batch, `parse.rs:1794-1800`) are not covered by this point and are listed in 1.3.
2. **Caches were handled one by one as they were met.** Twenty fields cache a function of the logical content. Each needs the same two things: every write stores the function's value, and every operation either keeps the function's value at the stored keys or invalidates the entry. The proof discovered the caches in the order the walks reached them (the store, then its generation, then the verdict key, then the context source, then the dependency marks), and each discovery changed the invariant every step lemma re-establishes. An inventory of fields against operations, made before any proof, would have fixed the invariant once.
3. **Intermediate states of one call were given named, global obligations.** Most of 1.2 is about the inside of `check_block`. These obligations are legitimate, but they are local: they concern states no other call can see. They became part of the cross-call churn because the frames were stated on every outcome (point 1) and over the whole input (point 2), so a change to either reopened them.
4. **The end statement describes history physically.** Records carry captured arenas, and installed rows are compared with submitted declarations across two arena states. That is where `TermNamesIn`, the injectivity of name keys and the tree-equality lemmas come from. These are per-call facts and do not churn, but they are a fixed cost of the statement's shape that each declaration kind pays again.

## 2. Rust simplifications

To be drafted by the co-reviewer, with additions from 1.2. Each candidate states what it removes, why it cannot cost speed, and what is measured.

Candidates from 1.2, for that list:

- **None is needed for failed inputs.** Point 1 of 1.5 is a change to the proof's invariant, not to the kernel. The front refusal of candidate 8 stays correct and becomes unnecessary for the proof.
- **Capture the context once per block stage sequence.** Not proposed: a block that declares a spelled name needs the later stages to resolve it, so the capture is semantic.
- **Reset `checks` at the entry of a package as well as at its exit.** `finish_package` already resets on exit. If every path into `package_store` from a public entry starts from a reset store, the first branch of the store fact is the only one at a call boundary. Speed hypothesis: no change, since the store is already empty there; to be confirmed by reading every caller, then measured.

## 3. The route

This section is the first reviewer's draft. It is to be revised by both reviewers before it is a joint text.

### 3.1 What carries over

| Existing work | Size (files, lines; measured on the trunk with `git ls-tree` and `wc`) | Role under this route |
|---|---|---|
| The value kernel, `metalean/Metalean/Checker/Value` | 23, 65,705 | The machine's environment (`KEnv`, `KEntry`, `KAccel`), its denotation into the typing calculus (`KEnv.Denotes`), and the soundness theorems the machine's soundness is assembled from (`checkDecl_sound`, `checkDecls_sound`, the `verifyNat*_sound` family for the native operations). Unchanged. |
| The refinement of the engine, `Layered/Nbe` | 105, 103,076 | The body of every simulation proof that runs a checker: a Rust engine result gives a derivation, and `derives_sound` gives its typing. Unchanged, except that the physical invariant is no longer asked of failed runs. |
| The per-call refinement, `Layered/Check` | 351, 214,381 | The bodies of the simulation theorems for constants, quotients and the flat inductive route, and the block's physical half. Reused; the statements that conclude the full core on every outcome are re-cut to the shape of 3.4. |
| The session theory, `theory/SessionTheory` | 63, 18,675 | The inductive admission (`BlockEvidence`, `StepBlockC`) and the reading of rows. Reused as the producer of the machine's acceptance condition for inductive blocks. Its cuts and diagrams of worlds are needed again only at the module milestone. |
| The stateful proofs, `Layered/Session` | 56, 13,283 | Replaced by 3.3 and 3.4. Individual lemmas are reused: the rollback of the maps and views, the arena rewind, the journal of the environment. |
| The end statement and the module statement, `LeapRefinement/EndStatement` | 20, 11,747 | Kept as signed. Derived from the machine's soundness and the simulation by one bridge (milestone 5). |

### 3.2 The machine

**State.**

```lean
structure M where
  kE      : KEnv                 -- the settled declarations, by position
  ka      : KAccel               -- the native operations verified against kE
  pending : List Submitted       -- declarations installed and not yet checked, in order
  marks   : List Mark            -- the open checkpoints, innermost first
  failed  : Bool
```

A `Submitted` is a declaration as the caller gave it, as abstract syntax over positions. A `Mark` is the sizes of `kE` and `pending` at the checkpoint. Every field is determined by the calls made and their results; none records how the Rust reached its state.

**Acceptance.** The condition under which the machine may admit a declaration is the conclusion of `checkDecl_sound`, as a predicate:

```lean
def Admit (kE : KEnv) (ka : KAccel) (d : KDecl) (ke : KEntry) : Prop :=
  d.MatchesEntry ke ∧
  ∀ {ζ₀} (E₀ : Env ζ₀), EnvWF E₀ → KEnv.Denotes kE E₀ → ka.Valid E₀ →
    ∃ sig (entry : Entry ζ₀ sig), EntryWF E₀ entry ∧ entry.SetSupported E₀ ∧
      EnvWF (E₀.snoc entry) ∧ KEnv.Denotes (kE.push ke) (E₀.snoc entry)
```

`checkDecl_sound` is the lemma `checkDecl fuel kE d ka = some (kE.push ke) → Admit kE ka d ke`.

**Operations**, as a relation `Step : M → Call → Outcome → M → Prop`. In every case an `Err` outcome gives `{ m with failed := true }` and constrains nothing else, and every operation but rollback refuses a failed state.

| Call | `Ok` step |
|---|---|
| declare, checked at once | `kE := kE.push ke` for some `ke` with `Admit kE ka d ke`; a native operation's entry may extend `ka` under `KAccel.Valid`. |
| declare, deferred | `pending := pending ++ [d]`. |
| flush | `pending := []` and `kE` grows by one entry per pending declaration, in order, each admitted over the environment before it. |
| query | The state is unchanged; the answer is one the value kernel's judgments admit over `kE` (the typing or conversion the query reports). |
| checkpoint | Flush, then push a mark. |
| commit | Flush, then pop the mark. |
| rollback | Truncate `kE` and `pending` to the mark, restrict `ka` to it, pop the mark, clear `failed`. |

**Soundness of the machine** is one invariant: there is a well-formed environment that `kE` denotes and under which `ka` is valid. Admission preserves it by the definition of `Admit`; truncation preserves it because a prefix of a denoting environment denotes the prefix (a lemma about `KEnv.Denotes`, to be proved); the rest do not touch `kE`. Consistency of the reached environment is `checkDecls_classical_consistent` re-proved over `Admit` in place of `checkDecls`, with the scope its docstring states.

### 3.3 The simulation relation

`Rep s m` relates a Rust input to a machine state. It is fixed before any simulation proof and has three parts.

1. **Denotation.** Each declared name of `s.env` has a position in `m.kE` or in `m.pending`, in installation order. A term or level handle of `s.t` denotes a `KExpr` or level over those positions; the relation is defined on the current arenas, is preserved when they grow, and restricts under a rewind. A handle denotes only if every name inside it is interned. Each row of `s.env` denotes the entry or the pending declaration at its position.
2. **Caches.** One clause for each of the twenty cache fields of 1.1: every entry is the value at `m` of the function the field caches. The spelling context is the resolution of the fixed spellings over the rows; a positive native verdict is an operation that `m.ka` holds; a dependency mark is the declared-ness of a node's constants; a fingerprint is the fingerprint of the value it is stored for; the universe masks are those of the nodes they are stored for. A worker store's values satisfy the engine's store invariant for the generation they carry.
3. **Jobs.** Each queued job is a pending declaration of `m`, with the context its position resolves and with terms closed over the rows before it.

`RepFailed s m` relates a failed input to the machine state before the failing call. It says only what rollback reads (1.1): the arenas are physically well formed and extend those at each open mark, the journals of the maps and the undo list are faithful to each open mark, and `base_verdicts` is unchanged.

### 3.4 The simulation theorems

One per entry point, all of one shape:

```lean
Rep s m → call s = ok (r, s') →
  ∃ m', Step m call r m' ∧ (r = .Ok _ → Rep s' m') ∧ (r = .Err _ → RepFailed s' m)
```

and for rollback, `RepFailed s m ∨ Rep s m` at the entry and `Rep s' m'` at the exit. Whatever the proof of one of these needs about the states between entry and return is local to it and is not an interface object. The checker frames, the facts about a half-built block, and the links between a block and the vectors built from it are of this kind.

**Failures the kernel recovers from inside a call are the exception** and are listed with what each recovery reads: the cold re-check of a failed reordered batch (`parse.rs:1794-1800`, `:1985-1987`, `:2114-2116`), the probe for an identical redeclaration, and the nested route's saved declarations (`inductive.rs:3095`, `env.rs:717-721`). For these the proof needs an invariant after the inner failure, stated in the proof of that entry point.

### 3.5 The obligations of section 1 under this design

| Obligation | Where it goes |
|---|---|
| Checker frames on refused runs; `GenerateNestedFrame` on every outcome; finding C | Gone: `RepFailed` asks nothing of the store, the receipts or the environment invariant. |
| Checker frames on accepted runs with their entry facts; `GenerateNestedOK`, `Lit`, `Flags`; `NestedAddTypedPhys`; the constructor links | Lemmas inside the block's simulation proof. |
| `M1InputFacts`, `CachedContextOK`, `HolderOK`, `FingerprintsValidFor`, dependency closure, `CacheTracked` at a call boundary | The cache part of `Rep`. |
| `ready_live` | `Rep` at the entry of the call. |
| `NativeAt`, `hNatStep` | `KAccel.Valid`, which the machine's invariant carries; its producer is the `verifyNat*_sound` family applied to the schema fact a positive verdict records. |
| `TermNamesIn`, injectivity of name keys, reflexivity of tree equality | Part of the definition of denotation, proved once. |
| `ExactFreshRows`, `CutWF`, `RowsClosed` | Milestone 5: derived once from denotation for all declaration kinds, when the signed end statement is recovered. |
| `BlockArm` | The producer of `Admit` for an inductive block, from `BlockEvidence`. The theory work the inductive worker estimated as multi-day is unchanged by this route. |
| The module statement's gaps A to C | Milestone 6. The external premise is to be stated on the rows the Lean decoder yields (`ModuleWire.decodeSection`), which removes the free slot map. |

### 3.6 Design choices still open

1. **Positions against roles.** The per-call refinement on the trunk concludes typing in a logical world with a binding table of occurrences and role coordinates, and already has a state-and-step structure over it: a `CheckedWorld` pairs the physical world with a `LogicalWorld` that carries a well-formed environment, and a `DeclStreamStep` extends that environment and preserves the agreement `WorldAgreesC` between the two (`Check/DeclStreamSoundness.lean:781-800`, read). The value kernel's environment is positional. Both describe one `Env` of the typing calculus, so the bridge is small if the machine's state names that environment: `Rep`'s denotation part is then `WorldAgreesC` at a logical world whose environment is the one `m.kE` denotes, and `Admit` is stated at the machine's own environment and not for every environment `kE` denotes. That makes the well-formed environment a field of `M` (a dependent record), which is the choice to confirm before milestone 1 is signed. The alternative, a machine that carries the logical world and no `KEnv`, reuses the trunk unchanged but is not built on the value kernel.
2. **The end statement.** Keep it as signed and prove it from the machine (milestone 5), or restate it over the machine. The second changes what the theorem says and is not ours to choose.
3. **Whether the kernel accepts a class the executable checker declines** (section 0, point 1). If it does not, `checkDecl` could serve as the machine's reference for more than testing.

## 4. Plan per milestone

First draft. Every interface below is owned by the two reviewers: a change after its first signature needs both. Sizes are in lines of Lean and are estimates from the size of the nearest existing piece, named in each row; they are not measurements. None of these milestones is yet at the standard of a paper argument down to named lemmas. Milestones 1 and 2 must reach that standard before any proof starts, and the table of milestone 2 is the test that the plan is complete.

| Milestone | Interface | Contents | Reuses | Size estimate and its basis |
|---|---|---|---|---|
| 1. The machine and its soundness | `M`, `Submitted`, `Mark`, `Admit`, `Step`, the invariant, the statement of soundness and of consistency | The definitions of 3.2; the invariant under every step; the prefix lemma for `KEnv.Denotes`; consistency over `Admit` | `checkDecl_sound`, `checkDecls_sound`, `checkDecls_classical_consistent` | 1,500 to 3,000. Basis: the last 300 lines of `CheckSound.lean` do the same over `checkDecls`. |
| 2. The relation and the field table | `Rep`, `RepFailed`, the denotation of handles and rows, one clause per cache field; the table of every field of `Input`, `Environment`, `Terms`, `Store` and `ModuleViews` against every entry point, each cell one of untouched, restored, invalidated, or updated under a named clause | Definitions; monotonicity of denotation under arena growth and its restriction under rewind; a tactic or lemma schema for "untouched" cells | `Layered/Terms` (15 files, 4,703 lines), the arena and name-table lemmas of `Layered/Check` | 4,000 to 7,000 for the definitions and the denotation lemmas. The table has about 110 fields by about 8 entry points; most cells are frames. Basis: `Layered/Terms` and `Session/Core.lean`. |
| 3. Simulation of the synchronous calls | The simulation theorem of 3.4 for declare of an axiom, definition, theorem, opaque constant, quotient, mutual definitions and an inductive block; for query; for the builders | One proof per kind, each from the per-call results on the trunk; the producers of `Admit` | `Check/DeclStreamSoundness.lean`, `Check/InductiveEndToEnd.lean`, the block's physical half, `BlockEvidence` | Constants and quotient: 3,000 to 6,000 of new glue. Flat inductive: 4,000 to 8,000. Nested inductive: not estimated; it contains the six frames the inductive worker counted at 3 to 10 units each, and `blockArm_of_evidence`, which is theory work. |
| 4. Simulation of flush, checkpoint, commit and rollback | The simulation theorems for these four; the list of recovered inner failures with their invariants | Deferred jobs checked against an environment that holds later rows; the batch and its cold re-check; the rewind | `Session/Rollback.lean`, the job-readiness and dispatch lemmas of `session-m1` | 5,000 to 10,000. Basis: `Layered/Session` is 13,283 lines for the same calls under the old invariant. This is the milestone with the least reusable statement text. |
| 5. The end statement | A theorem: an execution of the Rust is simulated by a run of the machine, and the signed `KernelSound` follows | The bridge from denotation to the physical description of rows that the end statement asks, once for all declaration kinds | `LeapRefinement/EndStatement` as signed | 4,000 to 8,000. Basis: the record-side lemmas written this week for one declaration kind (`BlockCalls`, `block-rows`, `block-cut`) are about 2,000 lines. |
| 6. Import | The machine's import step and its simulation; the amended external premise | The decoder, the replay, the external premise on decoded rows | `ModuleWire`, the module theory, the batch 2b statement | Not estimated before the gaps of 1.4 are answered. |

**Order.** 1 and 2 first and in parallel, each to a signed paper plan before proof. 3 and 4 after both. 5 after 3 and 4. 6 last.

**What this plan does not yet contain**, and must before it is a plan in the sense asked: the exact Lean text of `Submitted`, `Mark` and `Step`; the clauses of `Rep` field by field; the field table; the paper proof of each simulation theorem down to named lemmas; and the answers to the three open choices of 3.6.
