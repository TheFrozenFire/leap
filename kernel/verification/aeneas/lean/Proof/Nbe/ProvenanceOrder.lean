import Mathlib.Order.WellFounded

namespace Kernel.Proof.Nbe

/-! # The common well-founded order of the mutual obligations

An obligation instance records its kind, its **evidence**, and its **runs**:
- the evidence is the rank of everything it references that was recorded
  before it: provenance links, and the ghost evidence that values carry
  (closure certificates, designations' checking evidence). Evidence
  reachable from a referenced link or value is shared: it is charged once,
  combined by maximum;
- the runs are the sizes of the supplied derivations it consumes, added up.

The order is lexicographic: first the measure `evidence + runs`, then the
kind's rank, which puts the interpretation of a link above the soundness of
the runs it records (`obligationOrder`). Every transition between obligations
decreases it (`Transition.decreases`).
A transition either consumes runs (a step, a projection, a β, a body
evaluation) while referencing only parts of the caller's evidence, or descends
into evidence (a link's sub-links and recorded runs, a certificate's
inference), which drops the recorded runs the caller's link added to its rank.

The transitions are those the case lemmas make, with the arithmetic they
check:
- `simulation`: `PiSim`, `CtorSim`, `LitSim`, `StrCtorExcl`, `QuotSim` and
  `LamSim` calls among themselves (`pi_projRel`, `pi_projRelApp`, `pi_tag_def`,
  `pi_tag_iotaK`, `iota_ctor_link`, `iota_lit_link`, `beta_beta`);
- `typeJoin`: the bound-variable case of `sameInfer` (`pi_sameInfer_bound`);
- `interp`: coherence lemmas interpreting links and correspondences
  (`lam_result_coherent`, `slot_result_coherent`) and joins (`PiJoinB.den_eq`);
- `certInference`: a certificate's denotation (`cert_denotes`) and the
  slot's generic instantiations (`slot_result_coherent`);
- `linkSub` and `linkRun`: interpreting a link through its sub-links and
  recorded runs; an obligation on a recorded run keeps the link's evidence;
- `runSound`: a native case's call on B's run (`ctor_native_bool`,
  `native_delta_numeral`);
- `beta`: a run's β step entering the applied closure's body coherence, from
  the closure's ghost evidence;
- `appFromCell`: the application-body case with the function from a cell
  (`BodyCoherence` at the closure's body), where the closure's certificate is
  part of the cell's link evidence. Under shared evidence it decreases;
  `app_rank_fails` is the same call with the certificate charged twice. -/

/-- The mutual obligations. -/
inductive ObKind where
  | piSim | ctorSim | lamSim | litSim | strCtorExcl | quotSim
  | typeJoin | provInterp | inferDenotes | instDenotes | convInterp | runSound | joinSound
  | evalCert | bodyCoherence | instArgSound

/-- An obligation instance: its kind, shared evidence rank and consumed runs. -/
structure ObInst where
  kind : ObKind
  evidence : Nat
  runs : List Nat

/-- The measure: shared evidence plus runs. -/
def ObInst.measure (o : ObInst) : Nat := o.evidence + o.runs.sum

/-- The kind's rank: a link's interpretation above every obligation on the
derivations it records. -/
def ObKind.rank : ObKind → Nat
  | .provInterp => 1
  | _ => 0

/-- **The common well-founded order** on obligation instances: the measure,
then the kind's rank. -/
def obligationOrder : WellFoundedRelation ObInst :=
  invImage (fun o => (o.measure, o.kind.rank)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

/-- **The transitions between obligations**, each with the facts its case
lemma establishes. -/
inductive Transition : ObInst → ObInst → Prop
  /-- A simulation call: the new link's rank and the remaining runs are below
  the caller's link rank and runs (the `omega` facts of the simulation case
  lemmas). -/
  | simulation {k k' e e' rs rs'} : e' + rs'.sum < e + rs.sum →
      Transition ⟨k', e', rs'⟩ ⟨k, e, rs⟩
  /-- The bound-variable case of `sameInfer`: the checking evidence is part of
  the cell's link (`s₁ ≤ n`), the value typing part of B's inference
  (`sv < sB`). -/
  | typeJoin {n sA sB s s' s₁ sv} : s₁ ≤ n → sv < sB →
      Transition ⟨.typeJoin, 0, [s₁, sv]⟩ ⟨.piSim, n, [sA, sB, s, s']⟩
  /-- An interpretation of a link or correspondence whose rank uses only
  shared evidence (`b ≤ e`) and part of the caller's runs (`r < rs.sum`). -/
  | interp {k e rs b r} : b ≤ e → r < rs.sum → Transition ⟨.provInterp, b, [r]⟩ ⟨k, e, rs⟩
  /-- A certificate's or recorded comparison's inference, part of the shared
  evidence, from a caller that consumes a run. -/
  | certInference {k k' e rs s} : s ≤ e → 0 < rs.sum → Transition ⟨k', 0, [s]⟩ ⟨k, e, rs⟩
  /-- Descent into a link's sub-link: the link's rank is its sub-links' rank
  `m` plus its own recorded runs, which are positive. -/
  | linkSub {m m' own} : m' ≤ m → 0 < own →
      Transition ⟨.provInterp, m', []⟩ ⟨.provInterp, m + own, []⟩
  /-- Descent into one of a link's recorded runs `t`: the obligation on the
  run keeps the link's evidence `m`, which the values the run consumes carry,
  and is below the link's interpretation. -/
  | linkRun {k m own t} : t ≤ own → k ≠ .provInterp → Transition ⟨k, m, [t]⟩ ⟨.provInterp, m + own, []⟩
  /-- A native case's call on B's run, part of the caller's runs. -/
  | runSound {k e rs sB} : sB < rs.sum → Transition ⟨.runSound, 0, [sB]⟩ ⟨k, e, rs⟩
  /-- A run's β step: the applied closure's ghost evidence is shared, the body
  run is a proper part of the run. -/
  | beta {e s sβ g} : g ≤ e → sβ < s → Transition ⟨.bodyCoherence, e, [sβ]⟩ ⟨.runSound, e, [s]⟩
  /-- **The application body with the function from a cell.** The cell's link
  rank `n` covers the closure's captures `C`, its certificate `cs` and the
  argument's cells; the argument's designation records the generic check of
  `x` (`sxg + stx + sc`, inside the generic inference `sb`) and its actual
  evaluation `sX`; the body run `sβ` and `sX` are inside the actual
  evaluation `se`. -/
  | appFromCell {n sb se sv C cs sxg stx sc sX sβ} : C ≤ n → cs ≤ n →
      sxg + stx + sc < sb → sX + sβ < se →
      Transition ⟨.bodyCoherence, max (max C cs) n, [sxg + stx + sc, sX, sβ, sv]⟩
        ⟨.bodyCoherence, n, [sb, se, sv]⟩

/-- **Every transition decreases the common order.** -/
theorem Transition.decreases {a b : ObInst} (h : Transition a b) : obligationOrder.rel a b := by
  show Prod.Lex (· < ·) (· < ·) (a.measure, a.kind.rank) (b.measure, b.kind.rank)
  rw [Prod.lex_def]
  cases h with
  | simulation h => exact Or.inl h
  | typeJoin h₁ h₂ => left; simp [ObInst.measure]; omega
  | interp h₁ h₂ => left; simp [ObInst.measure]; omega
  | certInference h₁ h₂ => left; simp [ObInst.measure]; omega
  | linkSub h₁ h₂ => left; simp [ObInst.measure]; omega
  | linkRun h₁ h₂ =>
    rename_i k m own t
    by_cases ht : t < own
    · left; simp [ObInst.measure]; omega
    · right
      refine ⟨by simp [ObInst.measure]; omega, ?_⟩
      cases k <;> simp_all [ObKind.rank]
  | runSound h => left; simp [ObInst.measure]; omega
  | beta h₁ h₂ => left; simp [ObInst.measure]; omega
  | appFromCell h₁ h₂ h₃ h₄ => left; simp [ObInst.measure]; omega

/-- Chains of transitions are finite. -/
theorem Transition.wellFounded : WellFounded Transition :=
  Subrelation.wf (fun h => h.decreases) obligationOrder.wf

end Kernel.Proof.Nbe
