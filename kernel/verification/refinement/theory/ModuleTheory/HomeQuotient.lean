module

public import ModuleTheory.ModuleArms
public import SessionTheory.ArmQuot

/-!
# The quotient arms at home

`QuotEvidenceAt` is the captured evidence of a quotient submission at home: the routed
prerequisites bind at the capture of its submitted signature, its submitted type is cell for cell
the canonical signature of its kind over those handles and its own universe parameters, and in
every coupled world of the predecessor the captured Eq is the canonical Eq and, for a member, the
captured family and constructor carry the roles of one quotient head over that Eq.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The captured evidence of a quotient submission of kind `kind` at home. -/
def QuotEvidenceAt (C : CaptureData Nat) (h : ModuleCut Nat) (q : RecordView Nat)
    (sig : SignatureView Nat) (kind : KQuotKind) : Prop :=
  let o : Placement := ⟨q.epoch, q.eventIdx, 0⟩
  let c := capAt id C h o (.submittedSignature 0)
  let qc := C.quotient o
  (kind = .type → qc.family = none ∧ qc.mkRow = none) ∧ (kind = .mk → qc.mkRow = none) ∧
  ∃ (ops : QuotOperands) (quot mk u v z : Nat),
    ops.Bind c qc ∧ (kind ≠ .type → ops.family = some quot) ∧ (kind = .ind → ops.mkHandle = some mk) ∧
    RawAt id c.cells sig.ty (quotSigRaw kind quot mk ops.eqFormer u v z) ∧
    c.cells.level z = some .zero ∧
    (match kind with
     | .lift => ∃ pu pv, sig.params = [pu, pv] ∧ pu ≠ pv ∧
         c.cells.level u = some (.param pu) ∧ c.cells.level v = some (.param pv)
     | _ => ∃ pu, sig.params = [pu] ∧ c.cells.level u = some (.param pu)) ∧
    ∀ W : TWorld, EnvWF W.E → CatOKM h W → CutSemM id C h W →
      ∃ ηEq, eqRole qc W ηEq ∧
        (kind ≠ .type → ∃ family ηQ, qc.family = some family ∧ W.coord family = some (.quotTy ηQ) ∧
          (W.E.get ηQ).eqHead = ηEq ∧
          (kind ≠ .mk → ∃ mk, qc.mkRow = some mk ∧ W.coord mk = some (.quotMk ηQ)))

end Leap.ModuleTheory
