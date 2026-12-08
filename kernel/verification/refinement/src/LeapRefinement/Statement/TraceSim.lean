module

public import LeapRefinement.Statement.ConsistencyBridge

/-!
# Trace-level model-to-statement simulation (`stateful-layer-end.md` §2.2)

Factors the pure model-to-`Transcript` lockstep proof out of M5 so that M2–M4 need only supply
per-call `Model.Step` simulation (`ModelEventSim`):
- `not_allPresent_of_rowsOf` / `allPresent_of_identical`: equates `Model.Identical` vs fresh
  `RowsOf` with `stepAccepted`'s primary-name presence check;
- `PredChain`: monotone chain of `Model.Pred`s over `checkedPrefix k.entries` satisfying
  `Realizes` and `EnvExtends` at every prefix;
- `AcceptedSync` + per-event step lemmas (`acceptedSync_{init,noop,flushed_only,declare_fresh,
  settle,checkpoint,commit,rollback}`): lockstep between `Model.K` and `acceptedState`;
- `traceInv_step`, `trace_sim_core`, and `envAt_of_trace_sim`.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv Step Call Outcome RowsOf Identical
  logical allRows checkedPrefix extendPred inv_init inv_step)

/-! ### `Identical` vs `RowsOf` against `stepAccepted`'s primary-name check -/

/-- Fresh `RowsOf` declarations fail `stepAccepted`'s all-present test: none of their primary
names appeared in any earlier declaration of `es`.
Proof idea: pick `n ∈ Decl.primaryNames d` (`primaryNames_nonempty_of_rowsOf`); `RowsOf` gives
`FreshName es n`, contradicting membership in `es.flatMap (fun e => Decl.primaryNames e.decl)` via
`primaryNames_subset_rowsOf` on earlier entries. -/
theorem not_allPresent_of_rowsOf {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) :
    (Decl.primaryNames d).all
      (· ∈ es.flatMap (fun e => Decl.primaryNames e.decl)) = false := by
  sorry

/-- Identical redeclarations pass `stepAccepted`'s all-present test: every primary name of `d`
was already declared as a primary name of an earlier entry in `es` (never a recursor row, because
`Identical` matches `Row.kind` against non-recursor kinds).
Proof idea: case split on `d` in `Model.Identical`, using `Inv.rows` + `row_name_shape_of_rowsOf`
on the owning entry of each matched row to recover `n ∈ Decl.primaryNames e.decl`. -/
theorem allPresent_of_identical {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {d : Decl} (hid : Identical es d) :
    (Decl.primaryNames d).all
      (· ∈ es.flatMap (fun e => Decl.primaryNames e.decl)) = true := by
  sorry

/-! ### Monotone `PredChain` over `checkedPrefix` -/

/-- A monotone chain of `Model.Pred`s witnessing `Realizes` and `EnvExtends` at every prefix
`0 ≤ r ≤ (checkedPrefix es).length`. -/
structure PredChain (es : List Entry) (chain : List Pred) : Prop where
  lenEq : chain.length = (checkedPrefix es).length + 1
  headSeed : chain[0]? = some Pred.seed
  rowsAt : ∀ r (hr : r < chain.length), (chain[r]'hr).rows = logical (es.take r)
  provenanceAt : ∀ r (hr : r < chain.length), (chain[r]'hr).Provenance
  realizesAt : ∀ r (hr : r < chain.length),
    Realizes (chain[r]'hr).E (Roles.ofModel (chain[r]'hr).ρ) ((es.take r).map (·.decl))
  extendsStep : ∀ r (hr : r + 1 < chain.length),
    EnvExtends (chain[r]'(Nat.lt_of_succ_lt hr)).E
      (Roles.ofModel (chain[r]'(Nat.lt_of_succ_lt hr)).ρ)
      (chain[r + 1]'hr).E (Roles.ofModel (chain[r + 1]'hr).ρ)

/-- `PredChain` transitivity: any `r₁ ≤ r₂ < chain.length` satisfies `EnvExtends`.
Proof idea: induction on `r₂ - r₁` using `EnvExtends.refl`, `EnvExtends.trans`, and
`hc.extendsStep`. -/
theorem PredChain.extends_le {es : List Entry} {chain : List Pred}
    (hc : PredChain es chain) {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (hr₂ : r₂ < chain.length) :
    EnvExtends (chain[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).E
      (Roles.ofModel (chain[r₁]'(Nat.lt_of_le_of_lt hle hr₂)).ρ)
      (chain[r₂]'hr₂).E (Roles.ofModel (chain[r₂]'hr₂).ρ) := by
  sorry

/-- Initial `PredChain` at `K.init`.
Proof idea: `realizes_seed`. -/
theorem predChain_init : PredChain List.nil ([Pred.seed]) := by
  sorry

/-- Extending a `PredChain` when appending one entry (checked or deferred), preserving the entire
existing prefix `chain` verbatim.
Proof idea: if `checkedPrefix` did not grow (e.g. deferred or preceded by a deferred entry), keep
`chain`; otherwise append `extendPred` via `realizes_step`. -/
theorem predChain_append_entry {es : List Entry} {e : Entry} {chain : List Pred}
    (h : Inv ⟨es ++ [e], List.nil, false⟩) (hc : PredChain es chain) :
    ∃ chain', PredChain (es ++ [e]) chain' ∧
      chain'.take chain.length = chain := by
  sorry

/-- Extending a `PredChain` across a flush (`k.flushed`), preserving the existing prefix `chain`
verbatim.
Proof idea: induct from `chain.length - 1` up to `es.length`, appending `extendPred` via
`realizes_step` at each newly checked entry. -/
theorem predChain_flush {k : K} {chain : List Pred}
    (h : Inv k) (hf : k.FlushOK) (hc : PredChain k.entries chain) :
    ∃ chain', PredChain k.flushed.entries chain' ∧
      chain'.take chain.length = chain := by
  sorry

/-- Truncating a `PredChain` on rollback to `cut ≤ (checkedPrefix es).length`.
Proof idea: `chain.take (cut + 1)` inherits `headSeed`, `rowsAt`, `realizesAt`, `extendsStep`
since `cut ≤ (checkedPrefix es).length` implies `checkedPrefix (es.take cut) = es.take cut`. -/
theorem predChain_rollback {es : List Entry} {chain : List Pred} {cut : Nat}
    (hc : PredChain es chain) (hcut : cut ≤ (checkedPrefix es).length) :
    PredChain (es.take cut) (chain.take (cut + 1)) := by
  sorry

/-! ### Lockstep between `Model.K` and `AcceptedState` -/

/-- Number of leading settled entries in `st.decls` (`·.2 = true`). -/
def settledCount (decls : List (Decl × Bool)) : Nat :=
  (decls.takeWhile (·.2)).length

/-- Lockstep invariant between model state `k`, open checkpoint token IDs `tids`, and
`st = acceptedState (tr.take i) ms iid`. -/
structure AcceptedSync (k : K) (tids : List TokenId) (st : AcceptedState) : Prop where
  declsEq : st.decls.map Prod.fst = k.entries.map (·.decl)
  settledPrefix : ∀ (j : Nat) (p : Decl × Bool), st.decls[j]? = some p →
    (p.2 = true ↔ j < settledCount st.decls)
  settledLeChecked : settledCount st.decls ≤ (checkedPrefix k.entries).length
  marksLen : k.marks.length = tids.length
  savedLen : st.saved.length = tids.length
  savedAt : ∀ (r : Nat) (hr : r < tids.length),
    let tid := tids[r]'hr
    let cut := k.marks[r]'(marksLen ▸ hr)
    let sv := st.saved[r]'(savedLen ▸ hr)
    sv.1 = tid ∧
    sv.2.map Prod.fst = (k.entries.take cut).map (·.decl) ∧
    (∀ p ∈ sv.2, p.2 = true) ∧
    cut ≤ (checkedPrefix k.entries).length

/-- Under `AcceptedSync`, `accepted` equals the first `settledCount` declarations of `k.entries`.
Proof idea: `settledPrefix` turns `st.decls.filter (·.2)` into `st.decls.take (settledCount st.decls)`. -/
theorem AcceptedSync.accepted_eq {k : K} {tids : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k tids st) :
    (st.decls.filter (·.2)).map Prod.fst =
      (k.entries.take (settledCount st.decls)).map (·.decl) := by
  sorry

/-! ### Per-event `AcceptedSync` step lemmas -/

/-- `AcceptedSync` at `K.init`, `tids = []`, `⟨List.nil, List.nil⟩`.
Proof idea: every list is empty. -/
theorem acceptedSync_init : AcceptedSync K.init List.nil ⟨List.nil, List.nil⟩ := by
  sorry

/-- `AcceptedSync` is preserved by any no-op or `failed := true` step that leaves `entries` and
`marks` unchanged.
Proof idea: `AcceptedSync` depends only on `k.entries` and `k.marks`. -/
theorem acceptedSync_noop {k k' : K} {tids : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k tids st)
    (he : k'.entries = k.entries) (hm : k'.marks = k.marks) :
    AcceptedSync k' tids st := by
  sorry

/-- `AcceptedSync` is preserved by `refusedAfter` (`k' = k.flushed`, `st` unchanged).
Proof idea: `k.flushed.entries` has the same `decl`s and a longer `checkedPrefix` (`k.entries.length`). -/
theorem acceptedSync_flushed_only {k : K} {tids : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k tids st) :
    AcceptedSync k.flushed tids st := by
  sorry

/-- `AcceptedSync` is preserved when a fresh declaration `d` is appended (`declareNow` or
`declareDeferred`) as pending `(d, false)` in `st.decls`.
Proof idea: `settledCount (st.decls ++ [(d, false)]) = settledCount st.decls` (since `false` stops
`takeWhile` if all prior were `true`, or lies after an earlier `false`), and `(checkedPrefix)` can
only grow; `k.entries.take cut` is unchanged since `cut ≤ k.entries.length`. -/
theorem acceptedSync_declare_fresh {k : K} {tids : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k tids st) (e : Entry) :
    AcceptedSync { k with entries := k.entries ++ [e] } tids
      { st with decls := st.decls ++ [(e.decl, false)] } := by
  sorry

/-- `AcceptedSync` is preserved when `k` flushes (`k.flushed`) and `st` marks all declarations
settled (`flush .ok`, `query .answer`).
Proof idea: every entry in `st.decls.map (·.1, true)` has `.2 = true`, so `settledCount = length`,
matching `(checkedPrefix k.flushed.entries).length = k.entries.length`. -/
theorem acceptedSync_settle {k : K} {tids : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k tids st) :
    AcceptedSync k.flushed tids
      { st with decls := st.decls.map fun p => (p.1, true) } := by
  sorry

/-- `AcceptedSync` is preserved on `checkpoint .ok tid` (flush + push mark `k.entries.length` and
saved snapshot `(tid, settled)`).
Proof idea: combine `acceptedSync_settle` with the new head entry at `r = 0` (`cut = k.entries.length`). -/
theorem acceptedSync_checkpoint {k : K} {tids : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k tids st) (tid : TokenId) :
    let settled := st.decls.map fun p => (p.1, true)
    AcceptedSync { k.flushed with marks := k.entries.length :: k.marks } (tid :: tids)
      ⟨settled, (tid, settled) :: st.saved⟩ := by
  sorry

/-- `AcceptedSync` is preserved on `commitCp .ok tid` (flush + pop matching top mark/saved entry).
Proof idea: `acceptedSync_settle` + `hs.savedAt (r + 1)` after popping head `(tid, _)`. -/
theorem acceptedSync_commit {k : K} {m : Nat} {ms : List Nat}
    {tid : TokenId} {rest : List TokenId} {st : AcceptedState}
    (hs : AcceptedSync k (tid :: rest) st) (hmarks : k.marks = m :: ms) :
    AcceptedSync { k.flushed with marks := ms } rest
      { decls := st.decls.map fun p => (p.1, true), saved := st.saved.tail } := by
  sorry

/-- `AcceptedSync` is preserved on `rollbackCp .ok tid` (truncate `k.entries` to top mark `m`,
restore top saved snapshot `sv.2`, pop both stacks).
Proof idea: `hs.savedAt 0` gives `sv.1 = tid`, `sv.2.map Prod.fst = (k.entries.take m).map (·.decl)`,
all settled, and `m ≤ (checkedPrefix k.entries).length`; remaining marks are `≤ m` by `Inv.marks`. -/
theorem acceptedSync_rollback {k : K} {m : Nat} {ms : List Nat}
    {tid : TokenId} {rest : List TokenId} {st : AcceptedState}
    (hinv : Inv k) (hs : AcceptedSync k (tid :: rest) st) (hmarks : k.marks = m :: ms) :
    ∃ sv tail, st.saved = (tid, sv) :: tail ∧
      AcceptedSync ⟨k.entries.take m, ms, false⟩ rest ⟨sv, tail⟩ := by
  sorry

/-! ### Abstract per-event model simulation interface and `trace_sim_core` -/

/-- Per-event agreement between a transcript event `ev` at index `i` (targeting `iid`) and a
model step `k → k'` with checkpoint token stack `tids → tids'`. -/
def ModelEventSim (ms : Nat → InputId → Meaning) (iid : InputId)
    (i : Nat) (ev : Event) (k k' : K) (tids tids' : List TokenId) : Prop :=
  if Call.targetInput ev.call ≠ some iid then
    k' = k ∧ tids' = tids
  else match ev.call, ev.ret with
  | .declare _ raw, .Ok () =>
      ∃ d, (ms i iid).readDecl raw = some d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Step k (.declare d) .ok k' ∧ tids' = tids
  | .declare _ _raw, .Err _ =>
      (∃ d, Step k (.declare d) .err k') ∧ tids' = tids
  | .flush _, .Ok () =>
      Step k .flush .ok k' ∧ tids' = tids
  | .flush _, .Err _ =>
      Step k .flush .err k' ∧ tids' = tids
  | .whnfUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM (ms (i + 1) iid).name = some ps ∧
        (ms (i + 1) iid).term e = some eTree ∧
        (ms (i + 1) iid).term res = some resTree ∧
        Step k (.query (.whnf ps eTree n.val)) (.answer (.term resTree)) k' ∧
        tids' = tids
  | .inferUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM (ms (i + 1) iid).name = some ps ∧
        (ms (i + 1) iid).term e = some eTree ∧
        (ms (i + 1) iid).term res = some resTree ∧
        Step k (.query (.infer ps eTree n.val)) (.answer (.term resTree)) k' ∧
        tids' = tids
  | .defEqUnder _ rawPs a b n, .Ok eqFlag =>
      ∃ ps aTree bTree,
        rawPs.mapM (ms (i + 1) iid).name = some ps ∧
        (ms (i + 1) iid).term a = some aTree ∧
        (ms (i + 1) iid).term b = some bTree ∧
        Step k (.query (.defEq ps aTree bTree n.val)) (.answer (.flag eqFlag)) k' ∧
        tids' = tids
  | .whnfUnder _ _ _ _, .Err _
  | .inferUnder _ _ _ _, .Err _
  | .defEqUnder _ _ _ _ _, .Err _ =>
      (∃ q, Step k (.query q) .err k') ∧ tids' = tids
  | .checkpoint _, .Ok tid =>
      Step k .checkpoint .ok k' ∧ tids' = tid :: tids
  | .checkpoint _, .Err _ =>
      Step k .checkpoint .err k' ∧ tids' = tids
  | .commitCp _ tid, .Ok () =>
      ∃ rest, tids = tid :: rest ∧ Step k .commit .ok k' ∧ tids' = rest
  | .commitCp _ _, .Err _ =>
      Step k .commit .err k' ∧ tids' = tids
  | .rollbackCp _ tid, .Ok () =>
      ∃ rest, tids = tid :: rest ∧ Step k .rollback .ok k' ∧ tids' = rest
  | .rollbackCp _ _, .Err _ =>
      Step k .rollback .err k' ∧ tids' = tids
  | .inspect _ (.getDecl rawName), .Ok rawRow =>
      k' = k ∧ tids' = tids ∧
      ∃ nm row,
        (ms (i + 1) iid).name rawName = some nm ∧
        (ms (i + 1) iid).readRow rawRow = some row ∧
        row.name = nm ∧
        row ∈ allRows k.entries
  | _, _ =>
      k' = k ∧ tids' = tids

/-- Trace-level lockstep invariant at prefix index `i` for input `iid`. -/
structure TraceInv (tr : Transcript) (ms : Nat → InputId → Meaning)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (chain : Nat → InputId → List Pred) (i : Nat) (iid : InputId) : Prop where
  inv : Inv (k i iid)
  stdQuots : StandardQuots (k i iid).entries
  chainOK : PredChain (k i iid).entries (chain i iid)
  sync : AcceptedSync (k i iid) (tids i iid) (acceptedState (tr.take i) ms iid)

/-- `StandardQuots` holds vacuously at `K.init` (`entries = []`).
Proof idea: `List.not_mem_nil`. -/
theorem standardQuots_init : StandardQuots K.init.entries := by
  sorry

/-- `StandardQuots` is derived inductively across every `ModelEventSim` step: single-process
`declare` (`kernel/src/quotient.rs:17-25, 46-50`) accepts `.quotient sig qk` only when
`sig.name = Model.quotName qk`, and every other `Model.Step` either keeps, flushes, or truncates
`k.entries`.
Proof idea: case split on `ModelEventSim` and `Model.Step`; `declareNow`/`declareDeferred` append
one entry discharged by the quotient-name clause of `ModelEventSim`, `flushed` preserves `decl`,
and `rollback` takes a prefix. -/
theorem standardQuots_step {ms : Nat → InputId → Meaning} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId}
    (hsq : StandardQuots k.entries)
    (hsim : ModelEventSim ms iid i ev k k' tids tids') :
    StandardQuots k'.entries := by
  sorry

/-- Single-step preservation of `Inv`, `StandardQuots`, `PredChain`, and `AcceptedSync` across one
event `ev` simulated by `ModelEventSim`, plus prefix preservation whenever `ev` is not an `Ok`
rollback on `iid`.
Proof idea: case split on `ModelEventSim`; dispatch each arm to `inv_step`, `predChain_{append_entry,
flush,rollback}`, `not_allPresent_of_rowsOf` / `allPresent_of_identical`, and the corresponding
`acceptedSync_*` lemma. -/
theorem traceInv_step {ms : Nat → InputId → Meaning} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} {st : AcceptedState} {chain : List Pred}
    (hinv : Inv k) (hsq : StandardQuots k.entries)
    (hc : PredChain k.entries chain) (hsync : AcceptedSync k tids st)
    (hsim : ModelEventSim ms iid i ev k k' tids tids') :
    let st' := stepAccepted ms iid i ev st
    ∃ chain',
      Inv k' ∧
      StandardQuots k'.entries ∧
      PredChain k'.entries chain' ∧
      AcceptedSync k' tids' st' ∧
      ((¬ ∃ tid, ev = ⟨.rollbackCp iid tid, .Ok ()⟩) →
        let m := settledCount st.decls
        let m' := settledCount st'.decls
        m ≤ m' ∧
        k.entries.take m = k'.entries.take m ∧
        chain[m]? = chain'[m]?) := by
  sorry

/-- Core trace simulation (`stateful-layer-end.md` §2.2): given a per-event model trace satisfying
`ModelEventSim` from `K.init`, produces `chain` satisfying `TraceInv` at every prefix `i ≤ tr.length`,
together with no-rollback monotonicity of `chain` and prefix preservation of settled entries.
Proof idea: build `chain` inductively on `i ≤ tr.length` via `Classical.choose` on `traceInv_step`
starting from `inv_init` / `predChain_init` / `acceptedSync_init`; derive multi-step no-rollback
monotonicity by induction on `i - i₀`. -/
theorem trace_sim_core (tr : Transcript) (ms : Nat → InputId → Meaning)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∃ chain : Nat → InputId → List Pred,
      (∀ i, i ≤ tr.length → ∀ iid, TraceInv tr ms k tids chain i iid) ∧
      (∀ i₀ i iid, i₀ ≤ i → i ≤ tr.length → NoRollbackBetween tr iid i₀ i →
        let m₀ := settledCount (acceptedState (tr.take i₀) ms iid).decls
        let m := settledCount (acceptedState (tr.take i) ms iid).decls
        m₀ ≤ m ∧
        (k i₀ iid).entries.take m₀ = (k i iid).entries.take m₀ ∧
        (chain i₀ iid)[m₀]? = (chain i iid)[m₀]?) := by
  sorry

/-- From `TraceInv` and no-rollback monotonicity, assemble `envAt` satisfying `EnvWF`, `Realizes`,
clause 4 per-part `Consistent` (via `consistent_of_part`), and no-rollback `EnvExtends`.
Proof idea: take `P_i := (chain i iid)[m_i]`; `EnvWF` is `P_i.wf`, `Realizes` is `chainOK.realizesAt`
+ `sync.accepted_eq`, `EnvExtends` is `PredChain.extends_le` + `(chain i₀ iid)[m₀]? = (chain i iid)[m₀]?`,
and clause 4 is `consistent_of_part` on `(k i iid).entries.take m_i` using `TraceInv.stdQuots`. -/
theorem envAt_of_trace_sim (tr : Transcript) (ms : Nat → InputId → Meaning)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
      (∀ i (hi : i ≤ tr.length) iid,
        let E := (envAt i hi iid).2.1
        let ρ := (envAt i hi iid).2.2
        EnvWF E ∧
        Realizes E ρ (accepted (tr.take i) ms iid) ∧
        (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
          DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
          ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
            EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
      (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
        i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
        EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
          (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  sorry

end Leap.Statement
