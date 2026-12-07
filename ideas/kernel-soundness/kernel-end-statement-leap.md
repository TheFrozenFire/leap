# The kernel's end statement in leap's terms (draft)

This is a draft of the end statement written for a reader who knows leap's calls into the kernel, Lean terms, and metalean's typing rules, and nothing else. It stands next to the signed statement ([kernel-end-statement.md](kernel-end-statement.md), `KernelSound`), which it does not replace until it is agreed. It does not mention the kernel's state, its journal, cuts, captured arenas or world families, and it does not mention the model the proof uses.

Part 1 is the statement. Part 2 compares it with the signed statement element by element. Part 3 answers why the signed statement has the shape it has. The Lean text has not been compiled.

## Part 1. The statement

### 1.1 What the reader is given

**The calls.** `Call` and `CallReturn` are leap's calls and what each returns, as the signed statement lists them (`EndStatement/Calls.lean:98-138`): creating an input; the four builders for names, universe levels and term nodes; declare; flush; checkpoint, commit and rollback; the three queries; the inspections and the two naming calls; the two memory calls.

**A transcript** is what leap sees of a run: the calls made, in order, each with what it returned.

```lean
structure Event where
  call : Call
  ret : CallReturn call

abbrev Transcript := List Event

/-- `tr` is what some run of build `b` showed: the calls that returned, and their returns. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop
```

`Runs` is the only place the kernel's code enters. It says that the extracted kernel, run from the start on these calls (including concurrent process logs where public calls on distinct inputs overlap under Rust's aliasing rule, projected into `tr` in return order), returned these values; a call that panicked or did not return ends the transcript before it. For a deployed build `b`, that every kernel entry leap's elaborator and CLI call belongs to `Call` is a second conclusion of the theorem, as in the signed statement (`InventoryModeled`, `EndStatement/Calls.lean:831`). The reader does not need `Runs`'s definition to read the theorem.

**Trees.** A name is a structural name. A universe level and a term are trees (`ULevel`, `Term`); a declaration over trees is `Decl`, with one constructor per kind leap can submit. These are the definitions of sections 1 and 3 of [stateful-layer-m1a.md](stateful-layer-m1a.md), which belong to the statement and not to the model: they are the syntax leap builds.

**Reading a tree as a Lean term.** `Roles E` says which constant, inductive type, constructor, recursor or quotient primitive of the environment `E` each declared name is. `Reads E ρ ps Γ t e` says the tree `t` is the term `e` of `E`: a constant is the term of its role at the given universe levels, a numeric literal is the unary numeral of the declared `Nat`, a string literal the corresponding term of the declared `String`, a projection the calculus's projection of the declared structure, and every other node is the same node of the calculus.

### 1.2 What a handle stands for

The builders return handles. Leap can compute what each stands for from the builder calls alone; the kernel also returns handles leap did not build, in query answers and in inspected rows, and leap learns what those stand for by inspecting them. The statement says there is one consistent reading of all of them.

```lean
/-- What each handle of one input stands for at one point of a transcript. -/
structure Meaning where
  name : U32 → Option Name
  level : U32 → Option ULevel
  term : U32 → Option Term

/-- `ms i` is the meaning after the first `i` events. -/
structure Readable (tr : Transcript) (ms : Nat → InputId → Meaning) : Prop where
  /-- A builder's result stands for the node it was given, over what its arguments stand for. -/
  built : ∀ i ev, tr[i]? = some ev → BuilderAgrees (ms i) ev (ms (i + 1))
  /-- An inspection of a name, level or node returns what the handle stands for. -/
  inspected : ∀ i ev, tr[i]? = some ev → InspectionAgrees (ms (i + 1)) ev
  /-- A handle keeps what it stands for, until an `Ok` rollback on that input past the point it was made; calls on other inputs leave this input's meanings unchanged. -/
  kept : ∀ i ev iid, tr[i]? = some ev → (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) → (ms i iid) ≤ (ms (i + 1) iid)
  /-- Calls on another input leave this input's meanings identical. -/
  otherInput : ∀ i ev iid, tr[i]? = some ev → ev.input ≠ iid → ms (i + 1) iid = ms i iid
  /-- An `Ok` rollback returns that input to the meaning at its checkpoint. -/
  restored : ∀ i j ev, tr[i]? = some ev → ev.RollsBackTo tr j → ms (i + 1) ev.input = ms j ev.input
```

`BuilderAgrees m ev m'` is, for `strName prefix s` returning `n`: `m'.name n = (m.name prefix).map (·.str s)`; likewise a numeric component; for `level u` returning `l`: `m'.level l` is the tree of `u` with its child handles read in `m`; for `node x` returning `e`: `m'.term e` is the tree of `x` with its child handles read in `m`. Handle `0` is the anonymous name and the level zero. `InspectionAgrees` is the same equations read from the return of `nameKey`, `getLevel` and `getNode`. `≤` is extension of the three maps.

### 1.3 The declarations leap has been told are accepted

Leap can compute this list from the transcript, per input. A declaration is *settled* once a flush has succeeded after it; queries, checkpoints and commits flush.

```lean
/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def accepted (tr : Transcript) (ms : Nat → InputId → Meaning) (iid : InputId) : List Decl
```

It is defined by one pass over the transcript, keeping a list of declarations each marked pending or settled, and a saved copy of the list per checkpoint token:
- `declare d` returning `Ok`: append `d`, read in the meaning at that point, as pending; if every name it declares is already in the list, change nothing.
- `flush`, a query, `checkpoint` or `commit` returning `Ok`: mark every entry settled. A `checkpoint` also saves the list under the token it returns.
- `rollback` to a token, returning `Ok`: the list becomes the copy saved under that token.
- any call returning `Err`: change nothing.

`accepted` is the settled entries. Pending declarations and declarations after a failure are not in it, and the theorem says nothing about them.

### 1.4 The theorem

```lean
theorem kernel_sound (b : BuildIdentity) :
    NonVacuous b ∧
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, Readable tr ms ∧
      ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
        -- shorthand below: write `(E i hi iid, ρ i hi iid)` for the environment and roles of `envAt i hi iid`
        (∀ i (hi : i ≤ tr.length) iid,
          EnvWF (E i hi iid) ∧                                                    -- metalean's typing rules
          Realizes (E i hi iid) (ρ i hi iid) (accepted (tr.take i) ms iid) ∧      -- 2. accepted declarations
          (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr i →
              AnswerHolds (E i hi iid) (ρ i hi iid) (ms (j + 1) iid) ev) ∧        -- 3. queries and inspections
          (StandardAxioms (accepted (tr.take i) ms iid) → Consistent (E i hi iid))) ∧ -- 4. consistency
        -- Stability: between rollbacks on `iid`, later environments extend earlier ones.
        (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid, i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
          EnvExtends (E i₀ hi₀ iid) (ρ i₀ hi₀ iid) (E i hi iid) (ρ i hi iid))
```

**0. Non-vacuity (`NonVacuous b`).** There exists a run `Runs b tr₁` that builds `D : Type := Prop`, declares it `Ok`, and flushes `Ok`, and a run `Runs b tr₂` that builds `D : Prop := Prop`, declares it `Ok`, and gets `Err` from `flush`. This rules out a vacuous `Runs` or an always-refusing kernel.

**1. Handles** is `Readable`.

**2. Accepted declarations.** `Realizes E ρ ds` says that `E` is the environment of exactly the safe declarations of `ds`, in order:
- *every declared name has its type.* For each safe declaration of `ds` and each name it declares with a type, the type's tree reads as a type of `E`, and the name's term in `E` has that type. For an inductive block this is each type former and each constructor at the type leap submitted.
- *definitions unfold and theorems are proved.* A definition's term is convertible to the reading of its value. A theorem's and an opaque constant's value reads as a term of the stated type.
- *nothing else is there.* The entries of `E`, in order, are one per safe declaration of `ds` in order (the four quotient members share one entry), and every axiom of `E` is an axiom declaration of `ds`.
- *unsafe and partial declarations are outside.* They are in `accepted` and not in `E`; no safe declaration's reading mentions one.

**3. Queries and inspections.** `AnswerHolds E ρ m ev` is by the kind of call, for a call that returned normally with `Ok` (for the three queries, the judgment holds under every well-formed reading of the first `n` binders of the input — matching Lean's kernel, which does not type-check the caller's local context — and for `whnfUnder`/`defEqUnder`, for well-typed input term(s)):
- `whnfUnder e n` returning `r`: under those `n` binders, the body of what `r` stands for is convertible in `E` to the body of what `e` stands for, at the input's type.
- `inferUnder e n` returning `r`: under those `n` binders, the body of `e` has the type that the body of `r` stands for.
- `defEqUnder a b n` returning `true`: under those `n` binders the two bodies are convertible in `E`. Returning `false` claims nothing.
- an inspection of a declared name returning a row: the row is what the rules define for that name. Its type reads as the type of the name's term in `E`. A constructor row is a constructor of its inductive type with the stated field count. A recursor row is the recursor of its inductive type: its type reads as the calculus's recursor type, its rules cover every constructor in order, and each rule's right-hand side is that constructor's minor applied to its fields and induction hypotheses (so it satisfies the calculus's computation rule without being a trivial self-redex).

**4. Consistency.** `StandardAxioms ds` holds when every safe axiom declaration of `ds` is `propext`, `Quot.sound` or `Classical.choice` at its standard statement. `Consistent E` is that no closed term of `E` has type `False` (`∀ P : Prop, P`).

### 1.5 What the theorem assumes

Nothing about the kernel's behaviour and nothing about how leap calls it. It rests on the base named in [stateful-layer-premises.md](stateful-layer-premises.md), section 0: the toolchain and the extraction, the laws of the Rust library code the kernel calls, the thread and atomic primitives, and the metatheory's axioms.

Two conditions do appear, and both are about what is asked, not about the kernel. Every query answer is claimed for a well-formed local context (the first `n` binders of the input), and a `whnfUnder` or `defEqUnder` answer for input that is well typed under it, because the kernel, like Lean's, does not check a query's local context (`parse/query.rs:1-4`). And consistency is claimed for the standard axioms; for any other axiom leap declares, clauses 1 to 3 still hold and clause 4 claims nothing.

Clause 3 for `inferUnder` is true of the kernel only once `Input::query` refuses a term that contains a free-variable node and a parameter list with a duplicate; it does neither at `f7b82d7bdb` ([stateful-layer-premises.md](stateful-layer-premises.md), row E2′). These are checks the kernel gains, not conditions on leap.

### 1.6 Multi-process extension (snapshots, module artifacts, and views)

When snapshot I/O, `freeze`/`thaw`, and module artifacts enter `Call` (milestone 6 / M4), cross-process transfer is stated as a companion theorem over a finite acyclic family of runs `tr₁, …, trₙ` (`∀ k, Runs b tr_k`) with **no external-root premise**: whenever run `tr_k` loads a snapshot or imports a module artifact byte vector, those bytes equal the exact bytes emitted by an earlier `write`/`commit_module_artifact` in some `tr_j` (`j < k`) — and every `thaw` borrows a `Frozen` value from an earlier `freeze` in the same run. Then every run `tr_k` satisfies the exact same four clauses (`Readable`, `EnvWF`/`Realizes` over the accepted declarations including loaded/imported ones in installed order, `AnswerHolds`, and `Consistent` under `StandardAxioms`).

The condition on the family is about bytes, not about the kernel: what a run reads is what an earlier run of the same build wrote. It is the one thing the companion theorem asks of the world around the kernel. Bytes that no run in the family wrote are outside it; in particular an input filled by the unchecked trusted reader from an export the kernel did not check is not covered by any clause.

## Part 2. The signed statement, element by element

Every element of the signed statement ([kernel-end-statement.md](kernel-end-statement.md), §§1–7) is classified into one of:
- **(i)** a short clause the new draft gains, in leap's terms (folded into Part 1 above);
- **(ii)** already implied by the draft, and why;
- **(iii)** not needed for what Gregor wants, and why.

| # | Element of signed `KernelSound` (§1–§7) | Class | Assessment against the new draft |
|---|---|---|---|
| 1 | **Settled vs pending declarations** (§1.2, §1.3, `freshReceipt`, `settledState`) | **(ii)** | `accepted` (§1.3) keeps `declare` entries pending until a later `Ok` flush, query, checkpoint, or commit settles them; only settled declarations enter `Realizes`. If a query or checkpoint flushes successfully and then returns `Err`, `accepted` conservatively leaves them pending rather than claiming anything unsettled. |
| 2 | **Fresh vs identical redeclarations** (§1.3, §3.1, `duplicateReceipt`) | **(ii)** | `accepted` (§1.3) leaves the list unchanged when `declare d` returns `Ok` and every submitted name is already present. A buggy kernel that silently overwrote a row on a conflicting redeclaration would violate `AnswerHolds` on row inspection and violate `Realizes`/`AnswerHolds` on subsequent checks and queries. |
| 3 | **Safe vs flagged (`unsafe`/`partial`) declarations and mutual definitions** (§3.1, `SafeDecl`) | **(ii)** | §1.4 item 2 keeps flagged declarations in `accepted` (so duplicate checks see them) and outside `E`, requiring that no safe declaration's reading mentions one. Flagged bodies receive no typing claim, matching signed §9. |
| 4 | **Errors and compulsory observations at error returns** (§1.2, §1.3, `retainedPrefix`, `PhysicalAt` on `Err`, `opens(ev)`, `drained(post)`) | **(iii)** | Internal post-error state (`transaction_failed`, debris rows in `env.decls`, embedded opening-flush barriers) is proof machinery for keeping the simulation inductive, not a soundness claim leap's reader needs. In the draft, an `Err` changes nothing in `accepted`; because `Runs` executes the real kernel, if a buggy kernel failed to poison after a failed flush and later accepted bad declarations, `kernel_sound` still fails at that later `Ok` call. |
| 5 | **Rollbacks and the provisional suffix** (§1.3, `savedFrame`, `rollbackCp`) | **(i) + (ii)** | `accepted` (§1.3) restores the checkpoint's saved list on `Ok` rollback (discarding the provisional suffix), `Readable.restored` restores handle meanings, and `∀ i` certifies pre-rollback queries at their own return point `i = j + 1`. **Gained in Part 1:** per-input framing on `Ok` rollback (`Readable.kept`/`otherInput`/`restored`) and environment stability (`EnvExtends` between non-rollback points, §1.4) so environments do not jump arbitrarily between steps. |
| 6 | **Selections and evidence plans (`Selection`, `Plans`, `EvidencePlan`, `Coherent`)** (§4.1, §4.2) | **(iii)** | Selections existed solely so that a rolled-back corrupt outside byte import could not spoil a clean branch when a single-process theorem takes caller-supplied `RootPremises`. With cross-process products closed by chaining certified runs (§1.6, zero external-root premises), every point of every run holds unconditionally and no selection quantifier is needed. |
| 7 | **Overlapping public calls on distinct inputs** (2026-12-07 amendment, `ExecPinned` concurrent log) | **(i)** | **Gained in Part 1 (§1.1, §1.2):** `Runs b tr` covers concurrent process logs whose public calls on distinct inputs overlap under Rust's aliasing rule, projected into `tr` in return order, and `Readable.otherInput` explicitly frames every other input's handle meanings. |
| 8 | **Submitted-source and generated-recursor correspondence** (§3.2 `SubmittedIndCorresp`, `GeneratedRecCorresp`, vs `PositionalInductiveOnlySound`) | **(i) + (ii)** | §1.4 item 2 requires every former and constructor to have the type leap submitted (excluding the weaker positional-only reading), and item 3 requires every inspected recursor to have the calculus's recursor type and computation rules. **Gained in Part 1 (§1.4 item 3):** explicitly require recursor rules to cover every constructor in order with RHS equal to that constructor's minor applied to its fields and induction hypotheses, defeating the self-redex rule (`rec … (C x)`) of signed §8. |
| 9 | **Imports, snapshots, and artifact bytes from other processes (`BaseEq`, `ReplayEq`, `productObs`, `freeze`/`thaw`, module views)** (§1.1 M4, §4.1) | **(i)** | **Gained in Part 1 (§1.6):** closed under the no-unproved-premises rule by a companion DAG-of-runs theorem over `Runs b tr₁, …, Runs b trₙ` where each loaded snapshot or imported module artifact's bytes equal the exact bytes emitted by an earlier run `tr_j` in the family (and `thaw` borrows a `Frozen` value from an earlier `freeze` in the same run). Module views, partial masks, and copy-renaming (`declaration_name`, `enter_module`, `enter_root_view`) enter as the view-routed `accepted` list when M4/milestone 6 is added. |
| 10 | **External roots (`RootAssignment`, `RootPremises`, `ExternalBytesEq`, trusted export reader)** (§4.1, §5.3) | **(iii)** | Under the no-unproved-premises rule, `kernel_sound` and its §1.6 multi-process extension take **zero external-root premises**. Every leap-built snapshot or artifact comes from an earlier checked `leap-kernel` run (matching leap's end-to-end milestone with no stock contribution). If `snapshot::create` runs the checking reader, the kernel checks the bytes itself (zero premise); if a caller invokes the unchecked *trusted* reader (`read_trusted`) on foreign stock bytes, that is an explicit unchecked trust boundary outside the zero-premise theorem, not a premise hidden inside `kernel_sound`. |
| 11 | **Panics and divergence** (§1, §5.1, §9) | **(ii)** | §1.1 (`Runs`) states that only normally returning calls extend `tr`; a panic or divergence ends the transcript before it, and reusing an input after a caught unwind is outside `Runs` (in leap's `panic = "abort"` build, a panic terminates the process). |
| 12 | **`M1Witnesses` (non-vacuity)** (§4.2, §6) | **(i)** | **Gained in Part 1 (§1.4 item 0, `NonVacuous b`):** two 3-line transcript witnesses in leap's terms (`D : Type := Prop` accepted; `D : Prop := Prop` refused on flush), ruling out a vacuous `Runs` or an always-refusing kernel. |
| 13 | **Call alphabet, consumer coverage (`LeapAlphabet b`, `InventoryModeled b`), `M1`–`M4` slices, NDJSON reader** (§1.1, §6) | **(i) + (iii)** | **Gained in Part 1 (§1.1):** build-coverage check that every kernel ABI entry called by leap's elaborator and CLI belongs to `Call` (and the NDJSON reader joins `Call` when its alphabet is added). The four internal slices `M1 ⊆ M2 ⊆ M3 ⊆ M4` are proof staging and are not needed in the end statement itself. |
| 14 | **Caller `Live p` premise and interim `InHouseShellOps`** (§1.1, §4.2, §5.2) | **(ii)** | Deliberately absent from Part 1 (§1.5): the theorem targets the final statement (no `InHouseShellOps`) and takes no `Live` premise on the caller (closed per [stateful-layer-premises.md](stateful-layer-premises.md) E2 by proving out-of-range handles do not return normally, adding bounds checks where missing). |
| 15 | **Query local-context and operand-typing qualifiers** (§4.1 `QueryPost`) | **(i)** | **Gained in Part 1 (§1.4 item 3):** explicitly qualify the three queries by "under every well-formed reading of the first `n` binders" (since `parse/query.rs:3` does not type-check the local context) and, for `whnfUnder`/`defEqUnder`, well-typed input term(s) — without which item 3 would be false of the real kernel. |
| 16 | **Consistency premises (`ModeledPrefix`, `S`, `ext`, `m₀`, axiom witnesses `hv`) and bidirectional `AxiomLedger`** (§3.3, §7) | **(ii)** | Part 1 eliminates every caller-supplied binder from signed §7 (`S`, `ext`, `m₀`, non-axiom support, `hv`): non-axiom support is proved internally (with the zero-capable nested check of `m1c`), the bidirectional axiom ledger is "every axiom of `E` is an axiom declaration of `ds`" (§1.4 item 2), and consistency is stated for `StandardAxioms` (`propext`, `Quot.sound`, `Classical.choice`). |
| 17 | **Internal physical & world-family machinery (`Journal`, `PhysicalAt`, `CutOK`, `WorldFamily`, `BindingTableAt`, captured arenas, `HostState`)** (§1.3, §2.1, §3.3, §4.1) | **(iii)** | These are internal proof structures (what `Model.K`, `Rep`, and `RepFailed` handle inside the proof). Every genuine soundness property they guarded — handle stability, no dropped/altered declarations, pre-rollback query anchoring, axiom accounting, recursor rule shape — is stated directly in leap's terms by `Readable`, `accepted`, `Realizes`, and `AnswerHolds`. |

## Part 3. Why the signed statement has the shape it has

Five pressures during the earlier review rounds, and one caveat about the comparison, produced the 703-line signed statement (`KernelSound`) instead of the draft above:

1. **Adversarial spec-hardening aimed at the end statement instead of the proof.** Each review round asked what a buggy kernel or dishonest prover could sneak past the statement (a silently dropped declaration, a reused handle after rollback aliasing an old query, a recursor rule whose RHS is its own redex, a mismatched duplicate, a corrupt rolled-back import). Each hole was patched by adding a dedicated structural obligation directly into the headline theorem (`freshReceipt`, `duplicateReceipt`, `currentState`, `savedFrame`, `retainedPrefix`, `PhysicalAt`, `Selection`, `EvidencePlan`) rather than checking whether a simpler transcript-level invariant (`Readable` + `accepted` + `Realizes` + `AnswerHolds`) already blocked the real soundness bug.
2. **Exposing the proof's internal vocabulary in the statement.** Because the proof was being built bottom-up over `SessionTheory` (`Cut`, `BindingTable`, `TWorld`, `TDiagram`, `RowReadsWith`) and Aeneas's concrete `HostState` (`env.decls`, `jobs`, `pending`, `transaction_failed`), the statement was written directly in those types so the last step from proof to statement would be thin. That forced any reader of the statement to learn captured arenas, journals, cuts, and world families instead of hiding them behind an existential handle meaning `ms` and a plain transcript.
3. **Forcing single-process untrusted external bytes into the main theorem.** Rather than stating a session theorem plus a multi-process DAG theorem where an exporting run of `leap-kernel` justifies the importing run's bytes (§1.6), the signed statement tried to cover arbitrary single-process runs that import opaque outside bytes — including runs that import corrupt outside bytes under a checkpoint and roll them back. That single choice forced `EvidencePlan`, `Selection`, `RootAssignment`, `RootPremises`, `ExternalBytesEq`, `exactPlacement`, and `WorldFamily` into the headline theorem signature, accounting for most of its size and opacity.
4. **Pinning down non-soundness operational details at the top level.** Every observable detail of the Rust API — what `env.decls` holds while a job is still pending, whether `transaction_failed` is set on each error path, whether an error after an opening flush retained a barrier, what `identical_redeclaration` matched — was written into `PhysicalAt` and `boundaryEffects`. Those facts are necessary *inside the proof* (to make the simulation invariant `Rep`/`RepFailed` inductive), not things a user needs in a soundness theorem.
5. **Pushing unproved obligations into theorem binders.** Where a proof was not yet written — model support and axiom witnesses in `KernelConsistentStmt` (`S`, `ext`, `m₀`, `hv`), the concurrent shell (`InHouseShellOps`), and handle-range checks (`Live`) — the rounds moved them into hypotheses of the signed statement so the statement could be signed and matched against existing trunk lemmas, rather than requiring every kernel fact to be proved and leaving only the user's axioms and the toolchain outside.
6. **The draft is shorter partly because it is not finished.** Its predicates (`Reads`, `Realizes`, `AnswerHolds`, `accepted`) are described here and not yet written out in Lean. Written out, the clause for an inspected recursor row alone is some sixty lines in the signed statement's form, and that bulk comes back. The difference that remains is in kind: it comes back as definitions about Lean terms and leap's calls, which a reader of the calculus can check, and not as definitions about the kernel's state.
