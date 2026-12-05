module

public import ModuleTheory.HomeQuotient

/-!
# The first clause of the module theorem: an item at home

`HomeRecordEvidence` dispatches a submission's evidence by its kind, as the session's
`RecordEvidence` does: the scoped constant evidence of a safe constant, `QuotEvidenceAt` of a
quotient, and for a block the block arm of the inductive milestone (`HomeBlockArm`). `home_arm`
extends the invariant by a submission at its home.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- What the inductive milestone delivers for a safe block at its home: the arm itself, for every
diagram with the invariant that does not yet hold the new cut. -/
noncomputable def HomeBlockArm (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (Base : BasePred)
    (h : ModuleCut Nat) (q : RecordView Nat) : Prop :=
  ∀ (D : TDiagramM) (hh : D.inDom h), Inv fullInd C O Base D → ¬ D.inDom (h.push (.submitted q)) →
    HomeCaptures fullInd C D h q hh →
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh))

/-- The evidence each home arm receives, by the kind of the submission. -/
noncomputable def HomeRecordEvidence (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat)
    (Base : BasePred) (h : ModuleCut Nat) (q : RecordView Nat) : Prop :=
  let o : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => True
  | true, .axiomRow sig false =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) sig none false
  | true, .definition d .safe =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) d.sig (some d.value) false
  | true, .theoremRow sig v =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) sig (some v) true
  | true, .opaqueRow sig v false =>
    ConstEvidenceAt C h o (.submittedSignature 0) (.submittedValue 0) sig (some v) false
  | true, .quotient sig k => QuotEvidenceAt C h q sig (SessionTheory.quotKind k)
  | true, .block _ _ => HomeBlockArm fullInd C O Base h q
  | true, _ => False

/-- An item at home: the session arm at its home cut, at captures. -/
theorem home_arm {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred} {D : TDiagramM}
    (inv : Inv fullInd C O Base D)
    (baseMono : ∀ (D' : TDiagramM), D.Le D' → ∀ h (hh : D.inDom h) (hh' : D'.inDom h),
      Base D h hh → Base D' h hh')
    {h : ModuleCut Nat} {q : RecordView Nat} (hh : D.inDom h)
    (home₀ : O.home₀ (O.orgRec (.submitted q)) = h)
    (atHome : O.homeItem (O.orgRec (.submitted q)) = .submitted q)
    (fresh : ¬ D.inDom (h.push (.submitted q))) (orgInj₁ : OrgInj id O (h.push (.submitted q)))
    (wf : CutWF id C (h.push (.submitted q))) (cells : ∀ r ∈ h.rows id, InstalledCellsMatch C r)
    (unique : QuotUniqueAt id C (h.push (.submitted q)))
    (ev : HomeRecordEvidence fullInd C O Base h q) (caps : HomeCaptures fullInd C D h q hh) :
    ∃ W₁ : TWorld, Inv fullInd C O Base (D.extend (h.push (.submitted q)) W₁ (TDiagramM.closes_push hh)) := by
  have shape := wf.submittedParts.2.2.1
  rcases hq : q.submitted with ⟨sig, _ | _⟩ | ⟨d, _ | _ | _⟩ | ⟨sig, v⟩ | ⟨sig, v, _ | _⟩ |
    ⟨np, ts⟩ | ⟨sig, k⟩ | ⟨ds, _ | _ | _⟩ <;>
  cases hs : q.submittedSafe <;>
  simp only [HomeRecordEvidence, hs, hq] at ev
  all_goals first
    | exact ev.elim
    | exact home_flagged inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs caps
    | exact home_axiom inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq ev caps
    | exact home_def inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq ev caps
    | exact ev D hh inv fresh caps
    | skip
  · -- a theorem
    refine home_opaque inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs ?_ (fun W₀ W₁ st => ?_)
      (by simp [submittedField, hq]) ev caps
    · simp only [ModuleRecordShape, RecordShape, hs, hq] at shape; exact shape
    · simp only [StepM, StepRecordAt, hs, hq, ↓reduceIte]; exact st
  · -- an opaque
    refine home_opaque inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs ?_ (fun W₀ W₁ st => ?_)
      (by simp [submittedField, hq]) ev caps
    · simp only [ModuleRecordShape, RecordShape, hs, hq] at shape; exact shape
    · simp only [StepM, StepRecordAt, hs, hq, ↓reduceIte]; exact st
  · -- a quotient
    cases k with
    | type => exact home_quot_type inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq ev caps
    | _ =>
      exact home_quot_member inv baseMono hh home₀ atHome fresh orgInj₁ wf cells hs hq (by decide) ev
        unique caps

end Leap.ModuleTheory
