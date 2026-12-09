module

public import LeapRefinement.Statement.TraceSim

/-!
# Bridging `Model.Answers` and `RowReadsT` to `QueryAnswerHolds` / `InspectAnswerHolds` (`stateful-layer-end.md` §2.4)

Covers both halves of the split clause 3 and assembles the pure M5 trace theorem:
- **Queries (`inferUnder`, `whnfUnder`, `defEqUnder`) at their own post-state `j + 1`:**
  direct instantiation of `Model.Answers` at the flushed state's `Pred` (`P.rows = logical es`),
  using `reads_iff_model` and `typedReads_iff_model`.
- **Row inspections (`getDecl`) at any later `i > j` with `NoRollbackBetween tr iid (j + 1) i`:**
  projects `P_i.denotes.reads` (`RowReadsT`) + `Model.Provenance.{former_extra,recursor_rules_oriented}` to
  `RowMatchesE`, and uses row-name uniqueness across `allRows es` to certify `unsafeFlag ∨ partialFlag`
  for settled flagged declarations.
- **`kernel_sound_of_trace_sim`:** combines `trace_sim_core` with clauses 3a, 3b, 4, and stability.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv Step RowsOf BlockDecl BlockRows
  Query QueryAnswer Answers logical allRows flaggedNames checkedPrefix)

/-! ### Query-telescope bridges between `Model` and `Statement` -/

/-- `Statement.PeelTeleReads` agrees with `Model.PeelTeleReads` on `(P.E, P.ρ)`.
Proof idea: structural induction on `h`, using `reads_iff_model`. -/
theorem peelTeleReads_iff_model (P : Pred) {ps : List Name} (hnd : ps.Nodup)
    {bs : List (Term ⊕ (Term × Term))} {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m} :
    PeelTeleReads P.E (Roles.ofModel P.ρ) ps bs Ξ ↔ Model.PeelTeleReads P ps hnd bs Ξ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hr ih => exact .snocVar ih ((reads_iff_model hnd).mp hr)
    | snocLet _ ht hv ih =>
      exact .snocLet ih ((reads_iff_model hnd).mp ht) ((reads_iff_model hnd).mp hv)
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hr ih => exact .snocVar ih ((reads_iff_model hnd).mpr hr)
    | snocLet _ ht hv ih =>
      exact .snocLet ih ((reads_iff_model hnd).mpr ht) ((reads_iff_model hnd).mpr hv)

/-- `Statement.LocalTeleWF` agrees with `Model.LocalTeleWF`.
Proof idea: structural induction on `Ξ`. -/
theorem localTeleWF_iff_model {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {Ξ : LocalTele ζ ℓ n m} :
    LocalTeleWF E Ξ ↔ Model.LocalTeleWF E Ξ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hd ih => exact .snocVar ih ⟨_, hd⟩
    | snocLet _ ht hv ih => exact .snocLet ih ⟨_, ht⟩ hv
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hd ih => obtain ⟨u, hu⟩ := hd; exact .snocVar ih hu
    | snocLet _ ht hv ih => obtain ⟨u, hu⟩ := ht; exact .snocLet ih hu hv

/-- `Statement.ReturnedDomainsMatch` agrees with `Model.ReturnedDomainsMatch` on `(P.E, P.ρ)`.
Proof idea: structural induction on `h`, using `typedReads_iff_model`. -/
theorem returnedDomainsMatch_iff_model (P : Pred) {ps : List Name} (hnd : ps.Nodup)
    {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m} {doms : List Term} :
    ReturnedDomainsMatch P.E (Roles.ofModel P.ρ) ps Ξ doms ↔
      Model.ReturnedDomainsMatch P ps hnd Ξ doms := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ ht hdq ih => exact .snocVar ih ((typedReads_iff_model hnd).mp ht) hdq
    | snocLet _ ht hdq ih => exact .snocLet ih ((typedReads_iff_model hnd).mp ht) hdq
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ ht hdq ih => exact .snocVar ih ((typedReads_iff_model hnd).mpr ht) hdq
    | snocLet _ ht hdq ih => exact .snocLet ih ((typedReads_iff_model hnd).mpr ht) hdq

theorem peelBinders_eq_model (n : Nat) (t : Term) : peelBinders n t = Model.peelBinders n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [peelBinders, Model.peelBinders, ih]

theorem peelPis_eq_model (n : Nat) (t : Term) : peelPis n t = Model.peelPis n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [peelPis, Model.peelPis, ih]

/-! ### Queries at their own post-state (`j + 1`) from `Model.Answers` -/

/-- `Model.Answers es (.infer ps eTree n) (.term resTree)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate `PeelTeleReads`, `LocalTeleWF`,
`ReturnedDomainsMatch`, and `TypedReads` via the `*_iff_model` lemmas. -/
theorem queryAnswerHolds_infer_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : Meaning} {iid : InputId} {rawPs : List U32} {e res : U32} {n : Usize}
    {ps : List Name} {eTree resTree : Term}
    (hps : rawPs.mapM m.name = some ps) (he : m.term e = some eTree)
    (hres : m.term res = some resTree)
    (hAns : Answers es (.infer ps eTree n.val) (.term resTree)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.inferUnder iid rawPs e n, .Ok res⟩ := by
  obtain ⟨hnd, hA⟩ := hAns P hP
  refine ⟨ps, eTree, resTree, hps, he, hres, hnd, ?_⟩
  intro bs body hpeel mCtx Ξ hpt hwf
  obtain ⟨piDoms, resBody, e', T, uT, h1, h2, h3, h4, h5, h6⟩ :=
    hA bs body (by rw [← peelBinders_eq_model]; exact hpeel) mCtx Ξ
      ((peelTeleReads_iff_model P hnd).mp hpt) ((localTeleWF_iff_model _).mp hwf)
  exact ⟨piDoms, resBody, e', T, uT, by rw [peelPis_eq_model]; exact h1, (returnedDomainsMatch_iff_model P hnd).mpr h2,
    (typedReads_iff_model hnd).mpr h3, (typedReads_iff_model hnd).mpr h4, h5, h6⟩

/-- `Model.Answers es (.whnf ps eTree n) (.term resTree)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate via `*_iff_model`. -/
theorem queryAnswerHolds_whnf_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : Meaning} {iid : InputId} {rawPs : List U32} {e res : U32} {n : Usize}
    {ps : List Name} {eTree resTree : Term}
    (hps : rawPs.mapM m.name = some ps) (he : m.term e = some eTree)
    (hres : m.term res = some resTree)
    (hAns : Answers es (.whnf ps eTree n.val) (.term resTree)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.whnfUnder iid rawPs e n, .Ok res⟩ := by
  obtain ⟨hnd, hA⟩ := hAns P hP
  refine ⟨ps, eTree, resTree, hps, he, hres, hnd, ?_⟩
  intro bs body hpeel mCtx Ξ hpt hwf e' T hr hty
  obtain ⟨lamDoms, resBody, w, h1, h2, h3, h4⟩ :=
    hA bs body (by rw [← peelBinders_eq_model]; exact hpeel) mCtx Ξ
      ((peelTeleReads_iff_model P hnd).mp hpt) ((localTeleWF_iff_model _).mp hwf) e' T ((reads_iff_model hnd).mp hr) hty
  exact ⟨lamDoms, resBody, w, h1, (returnedDomainsMatch_iff_model P hnd).mpr h2,
    (typedReads_iff_model hnd).mpr h3, h4⟩

/-- `Model.Answers es (.defEq ps aTree bTree n) (.flag true)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate via `*_iff_model`. -/
theorem queryAnswerHolds_defEq_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : Meaning} {iid : InputId} {rawPs : List U32} {a b : U32} {n : Usize}
    {ps : List Name} {aTree bTree : Term}
    (hps : rawPs.mapM m.name = some ps) (ha : m.term a = some aTree)
    (hb : m.term b = some bTree)
    (hAns : Answers es (.defEq ps aTree bTree n.val) (.flag true)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.defEqUnder iid rawPs a b n, .Ok true⟩ := by
  obtain ⟨hnd, hA⟩ := hAns P hP
  refine ⟨ps, aTree, bTree, hps, ha, hb, hnd, ?_⟩
  intro bs₁ body₁ bs₂ body₂ hpeel₁ hpeel₂ mCtx Ξ hpt hwf e₁ e₂ T hr₁ hr₂ ht₁ ht₂
  exact hA bs₁ body₁ (by rw [← peelBinders_eq_model]; exact hpeel₁) mCtx Ξ
    ((peelTeleReads_iff_model P hnd).mp hpt) ((localTeleWF_iff_model _).mp hwf) bs₂ body₂
    (by rw [← peelBinders_eq_model]; exact hpeel₂) e₁ e₂ T ((reads_iff_model hnd).mp hr₁)
    ((reads_iff_model hnd).mp hr₂) ht₁ ht₂

/-- A successful query step flushes and establishes `Answers` at the flushed entries. -/
theorem step_query_answer {k k' : K} {q a} (h : Step k (.query q) (.answer a) k') :
    k' = k.flushed ∧ Answers k.flushed.entries q a := by
  cases h with
  | query _ _ hA => exact ⟨rfl, hA⟩

/-- When every declaration is settled, `settledCount` is the full length. -/
theorem settledCount_of_all {l : List (Decl × Bool)} (h : ∀ p ∈ l, p.2 = true) :
    settledCount l = l.length := by
  unfold settledCount
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.takeWhile_cons_of_pos (by simpa using h x List.mem_cons_self)]
    simp [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- After a successful query step with every declaration settled, the `Pred` at the settled index
denotes the full post-state and the answer holds there. -/
theorem query_pred_rows {k k' : K} {q a} {st' : AcceptedState} {tids' : List TokenId}
    {chain' : List Pred} (hs : Step k (.query q) (.answer a) k')
    (hall : ∀ p ∈ st'.decls, p.2 = true) (hchain : PredChain k'.entries chain')
    (hsync : AcceptedSync k' tids' st') (hm : settledCount st'.decls < chain'.length) :
    (chain'[settledCount st'.decls]'hm).rows = logical k'.entries ∧ Answers k'.entries q a := by
  obtain ⟨rfl, hA⟩ := step_query_answer hs
  refine ⟨?_, hA⟩
  rw [hchain.rowsAt, List.take_of_length_le]
  have hlen := congrArg List.length hsync.declsEq
  simp only [List.length_map] at hlen
  rw [settledCount_of_all hall, hlen]

/-- For any transcript event `ev` simulated by `ModelEventSim`, `QueryAnswerHolds` holds at the
post-state's `Pred` `(chain (j + 1) ev.input)[m]`.
Proof idea: non-query / error events are `True`; `Ok` query events step via `Step.query`, so
`k (j + 1) ev.input = (k j ev.input).flushed`, `m = (k (j + 1) ev.input).entries.length`,
`P.rows = logical (k (j + 1) ev.input).entries`, and the three `queryAnswerHolds_*_of_model`
lemmas apply directly. -/
theorem queryAnswerHolds_of_modelEventSim {ms : Nat → InputId → Meaning} {iid : InputId} {j : Nat}
    {ev : Event} {k k' : K} {tids tids' : List TokenId} {st st' : AcceptedState}
    {chain' : List Pred}
    (hinput : ev.input = iid)
    (hsim : ModelEventSim ms iid j ev k k' tids tids')
    (hst' : st' = stepAccepted ms iid j ev st)
    (hchain : PredChain k'.entries chain')
    (hsync : AcceptedSync k' tids' st') :
    let m := settledCount st'.decls
    let hm : m < chain'.length := by
      have h1 := hsync.settledLeChecked
      have h2 := hchain.lenEq
      omega
    QueryAnswerHolds (chain'[m]'hm).E (Roles.ofModel (chain'[m]'hm).ρ) (ms (j + 1) iid) ev := by
  intro m hm
  obtain ⟨c, ret⟩ := ev
  cases c with
  | whnfUnder iid' rawPs e n =>
    cases ret with
    | Err _ => exact trivial
    | Ok res =>
      simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
      subst hinput
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hs, -⟩ := hsim
      have hall : ∀ p ∈ st'.decls, p.2 = true := by
        subst hst'
        intro p hp
        simp only [stepAccepted, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
          List.mem_map] at hp
        obtain ⟨⟨d, b⟩, -, rfl⟩ := hp
        rfl
      obtain ⟨hrows, hA⟩ := query_pred_rows hs hall hchain hsync hm
      exact queryAnswerHolds_whnf_of_model hrows hps h₁ h₂ hA
  | inferUnder iid' rawPs e n =>
    cases ret with
    | Err _ => exact trivial
    | Ok res =>
      simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
      subst hinput
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hs, -⟩ := hsim
      have hall : ∀ p ∈ st'.decls, p.2 = true := by
        subst hst'
        intro p hp
        simp only [stepAccepted, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
          List.mem_map] at hp
        obtain ⟨⟨d, b⟩, -, rfl⟩ := hp
        rfl
      obtain ⟨hrows, hA⟩ := query_pred_rows hs hall hchain hsync hm
      exact queryAnswerHolds_infer_of_model hrows hps h₁ h₂ hA
  | defEqUnder iid' rawPs a b n =>
    cases ret with
    | Err _ => exact trivial
    | Ok flag =>
      cases flag with
      | false => exact trivial
      | true =>
        simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
        subst hinput
        simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
        obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hs, -⟩ := hsim
        have hall : ∀ p ∈ st'.decls, p.2 = true := by
          subst hst'
          intro p hp
          simp only [stepAccepted, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
            List.mem_map] at hp
          obtain ⟨⟨d, b⟩, -, rfl⟩ := hp
          rfl
        obtain ⟨hrows, hA⟩ := query_pred_rows hs hall hchain hsync hm
        exact queryAnswerHolds_defEq_of_model hrows hps h₁ h₂ hA
  | _ => exact trivial

/-! ### Row inspections (`getDecl`) at any later `i` via `RowReadsT` -/

/-- Every row installed for a flagged declaration (`Decl.safe d = false`) carries
`unsafeFlag = true ∨ partialFlag = true`.
Proof idea: case split on `d` in `RowsOf`; safe arms contradict `hflag`, single/mutual flagged
arms set `unsafeFlag` or `partialFlag`, and unsafe inductive blocks use `BlockRows.flagged_rows`. -/
theorem flagged_row_of_rowsOf {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) (hflag : Decl.safe d = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true := by
  intro r hr
  by_contra hcon
  have hs : r.unsafeFlag = false ∧ r.partialFlag = false := by
    cases hu : r.unsafeFlag <;> cases hp : r.partialFlag <;> simp_all
  rw [entry_safe_of_safe_row hrows hr hs] at hflag
  cases hflag

/-- Every model step other than a successful rollback keeps all installed rows. -/
theorem step_allRows_mono {k k' : K} {c : Model.Call} {o : Model.Outcome} (hs : Step k c o k')
    (hno : ¬ (c = .rollback ∧ o = .ok)) : ∀ r ∈ allRows k.entries, r ∈ allRows k'.entries := by
  have hfl : ∀ r ∈ allRows k.entries, r ∈ allRows k.flushed.entries := by
    intro r hr
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
    exact List.mem_flatMap.mpr ⟨{ e with checked := true }, List.mem_map_of_mem he, hre⟩
  cases hs
  all_goals first
    | exact fun r h => h
    | exact hfl
    | exact absurd ⟨rfl, rfl⟩ hno
    | (intro r hr
       obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
       exact List.mem_flatMap.mpr ⟨e, List.mem_append_left _ he, hre⟩)

/-- Every simulated event other than an `Ok` rollback of `iid` keeps all installed rows of `iid`. -/
theorem modelEventSim_allRows {ms : Nat → InputId → Meaning} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} (hsim : ModelEventSim ms iid i ev k k' tids tids')
    (hno : ¬ ∃ tid, ev = ⟨.rollbackCp iid tid, .Ok ()⟩) :
    ∀ r ∈ allRows k.entries, r ∈ allRows k'.entries := by
  obtain ⟨c, ret⟩ := ev
  by_cases hT : Call.targetInput c = some iid
  swap
  · simp only [ModelEventSim, ne_eq, hT, not_false_eq_true, ↓reduceIte] at hsim
    obtain ⟨rfl, -⟩ := hsim
    exact fun _ h => h
  have keep : ∀ {c' : Model.Call} {o : Model.Outcome}, Step k c' o k' → ¬ (c' = .rollback ∧ o = .ok) →
      ∀ r ∈ allRows k.entries, r ∈ allRows k'.entries := fun hs hn => step_allRows_mono hs hn
  cases c with
  | newInput t => simp [Call.targetInput] at hT
  | strName iid' p str | numName iid' p n | level iid' u | node iid' e | viewOp iid' op
  | releaseMem iid' | takeRelease iid' | inspect iid' op =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    unfold ModelEventSim at hsim
    simp only [Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
    first
      | (obtain ⟨rfl, -⟩ := hsim; exact fun _ h => h)
      | (split at hsim <;> first
          | contradiction
          | (obtain ⟨rfl, -⟩ := hsim; exact fun _ h => h))
  | declare iid' raw =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok u =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, -, -, hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨⟨_, hst⟩, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | flush iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret <;>
    · simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | whnfUnder iid' ps e n | inferUnder iid' ps e n | defEqUnder iid' ps e₁ e₂ n =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok res =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, _, _, -, -, -, hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨⟨_, hst⟩, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | checkpoint iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret <;>
    · simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | commitCp iid' tid =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok u =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, -, hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | rollbackCp iid' tid =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok u =>
      cases u
      exact absurd ⟨tid, rfl⟩ hno
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨-, h⟩; cases h)

/-- Without a rollback on `iid` between `i₀` and `i`, every row in `allRows (k i₀ iid).entries`
remains in `allRows (k i iid).entries`.
Proof idea: induction on `i - i₀`; every non-rollback `Model.Step` either keeps `entries` with
identical `(decl, rows)` (`flushed`, `refused*`, `checkpoint`, `commit`, `declareIdentical`,
`other`) or appends an entry (`declareNow`, `declareDeferred`). -/
theorem allRows_subset_of_noRollback {tr : Transcript} {ms : Nat → InputId → Meaning}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {i₀ i : Nat} {iid : InputId} (hle : i₀ ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid i₀ i) :
    ∀ r ∈ allRows (k i₀ iid).entries, r ∈ allRows (k i iid).entries := by
  induction i, hle using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j hle ih =>
    intro r hr
    have hj : j < tr.length := by omega
    have ih' := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega)) r hr
    have hev : tr[j]? = some tr[j] := List.getElem?_eq_getElem hj
    refine modelEventSim_allRows (hstep j tr[j] iid hev) ?_ r ih'
    rintro ⟨tid, htid⟩
    exact hno j tr[j] hle (by omega) hev (by rw [htid]; rfl) (by rw [htid]; trivial)

/-- Every row `row ∈ P.rows` of a `Pred` denoting an invariant history `es` with provenance and
realizing `es.map (·.decl)` matches `(P.E, P.ρ)` via `RowMatchesE`.
Proof idea:
- `P.denotes.safe` gives `unsafeFlag = false ∧ partialFlag = false`;
- `P.denotes.reads` gives `RowReadsT P.E P.ρ row`, upgraded to `TypedReads` via `Reads.coherent P.wf`;
- `.axiom`/`.definition`/`.opaque` get `rc = .const ...` from `hreal.kinds` on the owning entry in `es`
  (via `Inv.rows` + `allRows_names_nodup`);
- `.former` gets `nst = ι.nnested` and `all[s']` from `Model.Provenance.former_extra hprov`;
- `.ctor` gets `row.params.length = ι.nlevels` from `RowReadsT`'s `hHeadTy` at `ownLevels`;
- `.recursor` gets `E[.nil] ⊢ A ≡ (recrHeadSpecWithPerm ...).type : .sort u` from `hHeadTy` +
  `Defeq.uniqTy`, and rule ordering + `OrientedRuleRhs` from `Model.Provenance.recursor_rules_oriented hprov`;
- `.quotient` gets `rc = quotRole η qk` directly from `RowReadsT`. -/
theorem rowMatchesE_of_pred {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {P : Pred} (hP : P.rows = logical es) (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {row : Row} (hmem : row ∈ P.rows)
    {rc : RoleCoord (ζ := P.ζ)} (hrc : (Roles.ofModel P.ρ).coord row.name = some rc) :
    RowMatchesE P.E (Roles.ofModel P.ρ) row rc := by
  sorry

/-- `InspectAnswerHolds` for a `getDecl` event returning `rawRow` decoded to `row ∈ allRows es`,
evaluated at any `P` denoting and realizing a prefix `es.take mIdx` with provenance.
Proof idea:
- If `P.ρ.coord row.name = some rc`, `P.denotes.dom` puts some `row' ∈ P.rows = logical (es.take mIdx)`
  with `row'.name = row.name`; `allRows_names_nodup h` forces `row = eraseQuotMetaRow row'`, so
  `rowMatchesE_of_pred` (on `es.take mIdx` with `hprov` and `hreal`) discharges `RowMatchesE`.
- If `row.name ∈ Decl.primaryNames d` for some flagged `d ∈ ds`, `primaryNames_subset_rowsOf` gives
  `row' ∈ e.rows` with `row'.name = row.name`; `allRows_names_nodup h` forces `row = eraseQuotMetaRow row'`,
  and `flagged_row_of_rowsOf` discharges `row.unsafeFlag = true ∨ row.partialFlag = true`. -/
theorem inspectAnswerHolds_getDecl_of_model {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {mIdx : Nat} {P : Pred} (hP : P.rows = logical (es.take mIdx)) (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ((es.take mIdx).map (·.decl)))
    {m : Meaning} {iid : InputId} {rawName : U32} {rawRow : Kernel.env.Decl}
    {nm : Name} {row : Row}
    (hnm : m.name rawName = some nm) (hread : m.readRow rawRow = some row)
    (hnameEq : row.name = nm) (hin : ∀ r ∈ allRows es, r.name = nm → row = eraseQuotMetaRow r) :
    InspectAnswerHolds P.E (Roles.ofModel P.ρ) ((es.take mIdx).map (·.decl)) m
      ⟨.inspect iid (.getDecl rawName), .Ok rawRow⟩ := by
  sorry

/-! ### Top-level pure M5 trace assembly -/

/-- Pure M5 assembly: given a per-event model simulation (`ModelEventSim`) from `K.init` for a
transcript `tr` and handle meanings `ms`, constructs `envAt` satisfying all of `kernel_sound`'s
per-trace clauses (EnvWF, Realizes, clause 3a `InspectAnswerHolds`, clause 3b `QueryAnswerHolds`,
clause 4 per-part `Consistent`, and no-rollback `EnvExtends`).
Proof idea: build `chain` via `trace_sim_core` and define `envAt i hi iid` from
`(chain i iid)[settledCount (acceptedState (tr.take i) ms iid).decls]`:
- `EnvWF`, `Realizes`, clause 4, and stability follow directly as in `envAt_of_trace_sim`;
- clause 3a follows from `ModelEventSim`'s `getDecl` arm, `allRows_subset_of_noRollback`, and
  `inspectAnswerHolds_getDecl_of_model`;
- clause 3b follows from `queryAnswerHolds_of_modelEventSim`. -/
theorem kernel_sound_of_trace_sim (tr : Transcript) (ms : Nat → InputId → Meaning)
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
        (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
          InspectAnswerHolds E ρ (accepted (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
        (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
          DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
          ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
            EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
      (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
        QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
          (ms (j + 1) ev.input) ev) ∧
      (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
        i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
        EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
          (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  sorry

end Leap.Statement
