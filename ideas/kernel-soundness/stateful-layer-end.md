# Stateful layer: milestone 5, final assembly to `kernel_sound`

This file is the paper plan of milestone 5 of the [stateful layer plan](stateful-layer-plan.md): the final step from model soundness (milestones 1a, 1b, 1c) and call-level simulation (milestones 2, 3, 4) to the adopted end statement `kernel_sound` in [kernel-end-statement-leap.md](kernel-end-statement-leap.md). It replaces the retired milestone 5 that rebuilt the physical `KernelSound` of the superseded [kernel-end-statement.md](kernel-end-statement.md) and `EndStatement/`.

The text has not been compiled. Lean references are to the proof trunk `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `E/` is `kernel/verification/refinement/src/LeapRefinement/EndStatement/`, `H/` is `kernel/verification/refinement/host/Host/`. No lemma here takes an unproved premise about the kernel's runs.

**Status: authored by Astra; awaiting Fable's cross-check and co-signature.**

## 1. Inputs and target

### 1.1 Inputs assumed from earlier milestones and host adequacy

1. **Model soundness (milestones 1a, 1b, 1c; [stateful-layer-m1a.md](stateful-layer-m1a.md) §§5–7):**
   - `inv_init : Inv K.init`
   - `inv_step : Inv k → Step k c o k' → Inv k'`
   - **Deterministic step extension `extendPred`:** for any `P : Pred` with `P.rows = logical before`, `RowsOf before d rs`, and `CheckEv P d rs`, an extended predecessor `P' : Pred` with `P'.rows = P.rows ++ logical [⟨d, rs, true⟩]` and a prefix morphism `EnvExtends P.E P.ρ P'.E P'.ρ` (from `extend_const`, `extend_quot`, `block_wf` + `block_supported`, or `P' := P` for flagged declarations). Composing `extendPred` along any prefix of `checkedPrefix k.entries` yields `sound_of_inv` with **prefix monotonicity**: if `es₁ <+: es₂ <+: checkedPrefix k.entries`, then the environment for `es₁` extends into the environment for `es₂`.
   - `K_consistent : Inv k → P.rows = logical (checkedPrefix k.entries) → StandardAxioms P → P.E.Con`
2. **Per-call simulation (milestones 2, 3, 4; [stateful-layer-plan.md](stateful-layer-plan.md) §3.4):**
   - For every public call `c ∈ Call` returning normally on live input `iid` from `Rep s k` (or `RepFailed s k` for rollback and non-`transaction_ready` calls), a step `Step k (modelCall m c) (modelOutcome m' r) k'` preserving `Rep` / `RepFailed` (with `Rep` after `Ok` rollback), together with:
     - **Builder denotation:** `strName`, `numName`, `level`, `node` preserve all existing handle denotations (`TermsGrow` / `NamesGrow`, [stateful-layer-frame.md](stateful-layer-frame.md)) and map the returned handle to the built tree (`BuilderAgrees`).
     - **Inspection denotation:** `nameKey`, `getLevel`, `getNode` return the stored key/level/node matching the input's denotation map (`InspectionAgrees`); `getDecl` returning `Ok rawRow` returns the row stored in `s.env.decls` for that name, whose tree decoding `Row.read m rawRow` equals the unique `Row` installed by `k.entries` for that name.
     - **Rollback rewind:** `rollbackCp` returning `Ok ()` restores `s.t` and `s.env.names` to the exact checkpoint counts (`TermsPrefix` / `NamesPrefix`), restoring handle denotation identically to the checkpoint state.
     - **Non-vacuity witnesses:** concrete executions in `Runs b` of the two 4-call transcripts of `NonVacuous b` (building `D : Type := Prop` accepted on flush; building `D : Prop := Prop` refused on flush), analogous to `E/Witnesses.lean`.
3. **Host adequacy (`Runs b tr` and `InventoryModeled b`):**
   - `Runs b tr` unwinds to a concurrent execution log whose normally returning public calls project to `tr` in return order (`ExecToConcurrent` / `returned_concurrent_adequate`, [host-interface.md](host-interface.md)), giving at each index `i ≤ tr.length` a host state `σ_i` with per-input Rust states `σ_i.inputs iid : Option Input` where calls on `ev.input ≠ iid` leave `σ_i.inputs iid` unchanged and `InputId`s are allocated monotonically (never reused after drop).
   - `InventoryModeled b` (`E/Calls.lean:831`): every kernel entry leap's elaborator and CLI invoke belongs to `Call`.

### 1.2 Target theorem

`kernel_sound b` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.4): `NonVacuous b` (and `InventoryModeled b`), and for every `tr` with `Runs b tr`, an `ms : Nat → InputId → Meaning` satisfying `Readable tr ms` and an `envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ, Σ E : Env ζ, Roles E` such that:
1. At every `i ≤ tr.length` and `iid`: `EnvWF`, `Realizes (E i hi iid) (ρ i hi iid) (accepted (tr.take i) ms iid)`, `AnswerHolds` for every prior event `j < i` on `iid` with `SinceLastRollback tr i`, and `StandardAxioms → Consistent`.
2. Between any `i₀ ≤ i` with `NoRollbackBetween tr iid i₀ i`: `EnvExtends (E i₀ hi₀ iid) (ρ i₀ hi₀ iid) (E i hi iid) (ρ i hi iid)`.

## 2. Proof structure: five lemma groups

### 2.1 Handle meanings and `Readable` (`meaning_readable`)

Define `meaningOf (inp : Input) : Meaning` directly from the physical arena denotation relations of milestone 2 ([stateful-layer-frame.md](stateful-layer-frame.md)): `name h` decodes `inp.env.name_keys[h]`, `level h` decodes `inp.t.u.levels[h]`, and `term h` decodes `inp.t.scope.nodes[h]` (with `0` denoting `.anonymous` and `.zero` as fixed by `NameKeysOK` / `LevelArenaWF`).

A subtle point arises on **dropped inputs**: `Readable.kept` requires `ms i iid ≤ ms (i + 1) iid` whenever event `i` is not an `Ok` rollback on `iid`. If `ms` fell back to `Meaning.empty` when the caller dropped `iid`, `Readable.kept` would fail at the drop step. Therefore define `ms` recursively with **freeze-on-drop**:

```lean
def meaningAt (σ : Nat → HostState) : Nat → InputId → Meaning
  | 0,     _   => Meaning.empty
  | i + 1, iid =>
      match (σ (i + 1)).inputs iid with
      | some inp => meaningOf inp
      | none     => meaningAt σ i iid
```

Because `InputId`s are never reused after drop and no call can target a dropped input, freezing `ms i iid` at drop never conflicts with any subsequent event.

**Lemma `meaning_readable`.** Given `Runs b tr` witnessing `σ` and the trace simulation invariant (`Rep ∨ RepFailed` for every live input at every `i`), `Readable tr (meaningAt σ)` holds:
- `built`: for a builder on live `iid`, `TermsGrow` / `NamesGrow` preserves all prior handles and the builder's simulation theorem gives `BuilderAgrees`.
- `inspected`: for `nameKey`, `getLevel`, `getNode` on live `iid`, the inspection's simulation theorem reads the same arena slot as `meaningOf`, giving `InspectionAgrees`.
- `kept`: every non-rollback call on live `iid` preserves `TermsPrefix` / `NamesPrefix` (so `meaningOf inp_i ≤ meaningOf inp_{i+1}`); calls on other inputs or drops keep `ms (i + 1) iid = ms i iid`.
- `otherInput`: host framing leaves `(σ (i + 1)).inputs iid = (σ i).inputs iid` when `ev.input ≠ iid` (and if `iid` was dropped during step `i`, `meaningAt` freezes it to `ms i iid`).
- `restored`: for `ev` rolling back `iid` to checkpoint index `j`, `RepMarks` / `Rollback` restores `inp_{i+1}` to the exact arena lengths of `inp_j` with `TermsPrefix` / `NamesPrefix`, so `meaningOf inp_{i+1} = meaningOf inp_j = ms j iid`. ∎

### 2.2 Trace simulation, `accepted` lockstep, and monotone `Pred` chain (`trace_sim`)

A second subtle point arises between `Model.K` and `accepted`: in `Model.K`, an immediate declaration (inductive, quotient, flagged, mutual) enters `k.entries` with `checked = true` immediately on `declare`, whereas `accepted` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.3) marks **every** `Ok` `declare` pending until a subsequent `Ok` `flush`, query, `checkpoint`, or `commit` settles it. Consequently `accepted (tr.take i) ms iid` is not always equal to `(checkedPrefix (k_i iid).entries).map (·.decl)`; instead it is always a **prefix** of it, and becomes equal on every settling call and on every `Ok` rollback.

**Invariant `TraceInv i`.** For every `iid`, maintain a model state `k i iid : K` (frozen at its last value if `iid` has been dropped), an explicit monotone chain of `Pred`s `chain i iid : List Pred` of length `1 + (checkedPrefix (k i iid).entries).length` whose `r`-th element denotes `logical ((k i iid).entries.take r)` and satisfies `EnvExtends` from `r` to `r + 1`, and the lockstep relation with `acceptedState (tr.take i) ms iid`:
1. `Inv (k i iid)` and (when `σ_i.inputs iid = some inp`) `if (k i iid).failed then RepFailed inp (k i iid) else Rep inp (k i iid)`.
2. `st.decls.map (·.1) = (k i iid).entries.map (·.decl)` (same submitted declarations in order; identical redeclarations change neither).
3. **Settled-prefix lockstep:** every settled entry of `st.decls` precedes every unsettled entry, `m := (st.decls.filter (·.2)).length ≤ (checkedPrefix (k i iid).entries).length`, and `accepted (tr.take i) ms iid = ((k i iid).entries.take m).map (·.decl)`.
4. **Saved checkpoint lockstep:** every `(tid, snap)` in `st.saved` corresponds to the matching open mark `n ∈ (k i iid).marks` with `snap` all-settled and `snap.map (·.1) = ((k i iid).entries.take n).map (·.decl)` (because `checkpoint` flushes first, so `m = n = k.entries.length` at checkpoint time), and `chain` at index `n` is the exact chain saved at that checkpoint.
5. **No-rollback monotonicity:** if `i₀ ≤ i` and `NoRollbackBetween tr iid i₀ i`, then `(k i₀ iid).entries.take m₀` is a prefix of `(k i iid).entries.take m` AND `(chain i₀ iid)[m₀]` is identical to `(chain i iid)[m₀]` (hence extends into `(chain i iid)[m]` by transitivity of `EnvExtends`).

**Lemma `trace_sim`.** By induction on `i ≤ tr.length`, using the per-call simulation theorems of milestones 3–4, `inv_step`, and `extendPred`:
- `i = 0`: `k 0 iid = K.init`, `chain 0 iid = [Pred.seed]`, `st = AcceptedState.empty`.
- `i → i + 1` on `ev = tr[i]` targeting `iid` (all other inputs unchanged):
  - `declare` (`Ok`, identical): neither `k`, `chain`, nor `st` changes.
  - `declare` (`Ok`, fresh deferred): `k.entries` appends `⟨d, rs, false⟩`; `checkedPrefix` and `chain` unchanged; `st.decls` appends `(d, false)`, so `m` is unchanged.
  - `declare` (`Ok`, fresh immediate): `k.entries` appends `⟨d, rs, true⟩`; `chain` extends by one `extendPred` step if `checkedPrefix` grew; `st.decls` appends `(d, false)`, so `m` is unchanged (still `≤ checkedPrefix.length`).
  - `flush`, `query`, `checkpoint`, `commit` (`Ok`): `k` becomes `k.flushed`; `chain` extends via `extendPred` across every previously unchecked entry in order (preserving all earlier `chain[r]` for `r ≤ old checkedPrefix.length`, hence preserving `NoRollbackBetween` monotonicity!); `st.decls` marks all entries settled, giving `m = k.entries.length = checkedPrefix.length`. `checkpoint` pushes `(tid, st.decls)` matching `k.marks`; `commit` pops `tid`.
  - `rollback` (`Ok` to `tid`): `k` truncates to `n`, `chain` truncates to `n + 1` (matching checkpoint `j`'s exact `chain`), `st` restores `snap` (all settled, length `n`).
  - `Err` (poisoning or non-poisoning, including `refusedAfter` where `k` flushed before refusing): `st` is unchanged (`m` unchanged), `chain` only extends (never mutates its prefix up to `m`), and `Rep` / `RepFailed` is preserved by §3.4.

Setting `P_i := (chain i iid)[m_i]` defines `envAt i hi iid := ⟨P_i.ζ, P_i.E, P_i.ρ⟩`. Clause 2 (`EnvExtends` between non-rollback indices `i₀ ≤ i`) is immediate from `TraceInv` item 5. ∎

### 2.3 `RowsDenote` + `RowsOf` → `Realizes` (`realizes_of_pred`)

**Lemma `realizes_of_pred`.** Fix `i ≤ tr.length` and `iid`, with `es := (k i iid).entries.take m_i` (`es.map (·.decl) = accepted (tr.take i) ms iid`) and `P_i` denoting `logical es`. Then `Realizes P_i.E P_i.ρ (es.map (·.decl))`:
- **Safe declarations in order:** by induction along `es` using `Inv.rows` (`RowsOf` for each entry in `es`):
  - safe constants (§6.2 of `m1a`): one row `[r]` installed, `P_i.denotes.reads` gives `RowReadsT` — typed type reading, head typing, definition convertibility to value reading, and theorem/opaque value typing (`ConstCheckEv` retained in `RowsDenote.reads` / `EnvWF`).
  - safe inductive blocks (§6.1 / `m1c`): `BlockLayout` installs formers, constructors, and recursors; `P_i.denotes.reads` gives each former and constructor its submitted type reading and head typing.
  - quotient members (§6.4): `.type` installs the quotient entry; `.ctor`/`.lift`/`.ind` bind to its remaining three roles without adding a new entry to `P_i.E`.
  - flagged declarations & mutual blocks (§6.3): `RowsOf` produces flagged rows (`unsafeFlag || partialFlag = true`), so `logical [e] = []`; they add no entry to `P_i.E`, have no `P_i.ρ.coord` binding, and no safe declaration's `Reads` can reference them because `Reads.const`/`Reads.proj` look up `P_i.ρ.coord`.
- **Exact entry correspondence and axiom ledger:** `P_i.denotes.bound` ensures every head of `P_i.E` above `punitEnv` is the role of some row in `logical es`, and `P_i.denotes.axioms` ensures every axiom head of `P_i.E` above `punitEnv` comes from a safe `.axiom` row in `logical es` (which by `RowsOf` comes only from a safe `.axiom` declaration in `es`). ∎

### 2.4 `Answers` + weakening + `getDecl` → `AnswerHolds` (`answer_holds_of_sim`)

Fix `j < i ≤ tr.length` with `tr[j]? = some ev`, `ev.input = some iid`, and `ev.SinceLastRollback tr i` (`NoRollbackBetween tr iid (j + 1) i`). By `TraceInv` item 5, `EnvExtends P_{j+1}.E P_{j+1}.ρ P_i.E P_i.ρ` holds (an `Env.Prefix` morphism `pre : P_{j+1}.E.as ⟶ P_i.E.as` with `RolesExtend`).

- **Queries (`whnfUnder`, `inferUnder`, `defEqUnder` returning `Ok`):** at step `j`, `Step.query` gives `Answers (k (j+1) iid).entries q ans`. Because a successful query flushes first, `m_{j+1} = (k (j+1) iid).entries.length`, so `P_{j+1}.rows = logical (k (j+1) iid).entries`. Applying `Answers` at `P_{j+1}` yields the Metalean judgment in `P_{j+1}.E` (and `ps.Nodup`). Transporting along `pre` via Metalean environment weakening (`HasType.map`, `Defeq.map`, `Reads.map`, `TypedReads.map`) gives the exact judgment in `P_i.E` at `P_i.ρ` required by `AnswerHolds`.
- **Row inspection (`getDecl` returning `Ok rawRow`):** at step `j`, the simulation theorem for `getDecl` says `Row.read (ms (j + 1) iid) rawRow = some row` where `row` is the unique row with `row.name` in `allRows (k (j + 1) iid).entries` (from some entry `e` at index `r < (k (j + 1) iid).entries.length`). Because `NoRollbackBetween tr iid (j + 1) i`, entry `e` is still at index `r` in `(k i iid).entries`:
  - If `P_i.ρ.coord row.name = some rc` (i.e., `row` is in `logical ((k i iid).entries.take m_i)`): `P_i.denotes.safe` gives `row.unsafeFlag = false ∧ row.partialFlag = false`, `P_i.denotes.reads` gives `RowReadsT P_i.E P_i.ρ row` (covering type, head typing, definition unfolding, former/ctor metadata, quotient role, and recursor type + rule typing/computation equation), and for a recursor row, `Inv.rows` at `e` supplies `BlockLayout` whose `GenerateViews` output gives the pre-conversion `OrientedRuleRhsTree` directly.
  - If `row.name` is declared by a settled flagged entry in `accepted (tr.take i) ms iid`, `Inv.rows` at `e` gives `row.unsafeFlag = true ∨ row.partialFlag = true`.
- **All other calls and `Err` returns:** `AnswerHolds` is `True`. ∎

### 2.5 Consistency, `NonVacuous b`, and assembly (`kernel_sound`)

- **Consistency:** if `StandardAxioms (accepted (tr.take i) ms iid)`, then by `Inv.rows` (`RowsOf` for safe axioms) every `.axiom` row in `P_i.rows` is one of `propext`, `Quot.sound`, or `Classical.choice` at its canonical type, so `StandardAxioms P_i` holds; `K_consistent` ([stateful-layer-m1a.md](stateful-layer-m1a.md) §7) yields `P_i.E.Con`, i.e., `Consistent P_i.E`.
- **`NonVacuous b` and `InventoryModeled b`:** the two concrete 4-call transcripts from milestone 3's witness executions plus `InventoryModeled b` (`E/Calls.lean:831`).
- **`kernel_sound b`:** pairs `NonVacuous b` with the function taking `tr` and `Runs b tr` to `ms := meaningAt σ`, `meaning_readable`, `envAt`, and per-index `P_i.wf`, `realizes_of_pred`, `answer_holds_of_sim`, `K_consistent`, and `TraceInv` item 5. ∎

## 3. Size estimate

| Component | Lines of Lean | Basis |
|---|---|---|
| `meaningOf`, `meaningAt` (freeze-on-drop), `meaning_readable` | 300–500 | Direct projection from milestone 2's `TermsGrow`/`NamesGrow`/`Rollback` lemmas; no captured-arena `PhysicalAt` records |
| `trace_sim` (`TraceInv`, monotone `Pred` chain, `accepted` lockstep, `EnvExtends`) | 400–700 | Induction over `tr.length` dispatching on the 13 `Step` constructors and `stepAccepted` |
| `realizes_of_pred` (`RowsDenote` + `RowsOf` → `Realizes`) | 350–600 | One short case per `Decl` kind (7 kinds) + 1-to-1 entry/axiom correspondence |
| `answer_holds_of_sim` (`Answers` weakening + `getDecl` + `OrientedRuleRhsTree`) | 350–600 | Weakening lemmas (`Reads.map`, `TypedReads.map`, `LocalTeleWF.map`) + projecting `RowReadsT`/`BlockLayout` to `RowMatchesE` |
| `K_consistent` bridge, `NonVacuous b`, `InventoryModeled b`, top-level `kernel_sound` | 250–400 | Reuses `E/Witnesses.lean` (~200 lines) and `E/Calls.lean:831` (~50 lines) |
| **Total (milestone 5)** | **1,650–2,800** | Compare to **4,000–7,500** for recovering retired signed `KernelSound` (and deletes the 11,747-line `EndStatement/` machinery once landed) |

## 4. Extension to milestone 6 (multi-process DAG companion theorem)

When snapshot I/O, `freeze`/`thaw`, and module artifacts enter `Call` in milestone 6, the §1.6 companion theorem over an acyclic family `tr₁, …, trₙ` reuses the exact same five lemma groups with three localized additions (~800–1,500 lines on top of milestone 6's per-call simulation):
1. `accepted` tracks view-routed and imported declarations (from loaded snapshots and replayed module sections) in installed order.
2. `trace_sim` runs by induction on `k = 1, …, n` in topological order of the byte-dependency DAG: each snapshot-load or module-import call in `tr_k` reads the exact byte vector emitted by an earlier `write`/`commit_module_artifact` in some `tr_j` (`j < k`), whose already-established `TraceInv` and `WriterDecodes` supply `Inv` and `Pred` for the imported entries without any external-root premise.
3. The unchecked trusted reader (`read_trusted` / `Kernel::load`) stays outside the theorem as the one-line benchmark-only boundary named in [kernel-end-statement-leap.md](kernel-end-statement-leap.md).
