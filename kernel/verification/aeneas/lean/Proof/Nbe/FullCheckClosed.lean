import Proof.Nbe.FullCheckTemplate
import Proof.Nbe.Sized
import Proof.Nbe.SemanticCompleteRuns

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- Every loose index of a fully checked term has a cell in the checking environment. -/
theorem inferFull_cells : ∀ size, ∀ {W Δ σ term type},
    DerivesS W Δ (.infer .full σ term type) size →
    ∀ i, Mentions W term i → (σ.cell i).isSome := by
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro W Δ σ term type check i mentioned
    cases check with
    | inferBound node cell _ =>
      cases mentioned <;> simp_all
    | inferFree node _ _ => cases mentioned <;> simp_all
    | inferSort node _ _ _ => cases mentioned <;> simp_all
    | inferConst node _ _ => cases mentioned <;> simp_all
    | inferNat node _ _ => cases mentioned <;> simp_all
    | inferStr node _ => cases mentioned <;> simp_all
    | appFullUses node function _ _ _ argument _ _ _ _ _ =>
      cases mentioned <;> simp_all
      · exact ih _ (by omega) function _ (by assumption)
      · exact ih _ (by omega) argument _ (by assumption)
    | appFullAvoids node function _ _ _ argument _ _ _ _ =>
      cases mentioned <;> simp_all
      · exact ih _ (by omega) function _ (by assumption)
      · exact ih _ (by omega) argument _ (by assumption)
    | lamFull node domain _ _ _ _ body _ =>
      cases mentioned <;> simp_all
      · exact ih _ (by omega) domain _ (by assumption)
      · simpa only [CEnv.cell_push_succ] using ih _ (by omega) body (i + 1) (by assumption)
    | inferPi node domain _ _ _ _ body _ =>
      cases mentioned <;> simp_all
      · exact ih _ (by omega) domain _ (by assumption)
      · simpa only [CEnv.cell_push_succ] using ih _ (by omega) body (i + 1) (by assumption)
    | letFull node annotation _ value _ _ _ _ body =>
      cases mentioned <;> simp_all
      · exact ih _ (by omega) annotation _ (by assumption)
      · exact ih _ (by omega) value _ (by assumption)
      · simpa only [CEnv.cell_push_succ] using ih _ (by omega) body (i + 1) (by assumption)
    | inferProj node subject _ _ =>
      cases mentioned <;> simp_all
      exact ih _ (by omega) subject _ (by assumption)

/-- A full declaration check under a cell-free root has no loose term indices. -/
theorem FullCheckTemplate.closed {W parameters term}
    (checked : FullCheckTemplate W parameters term) : TermClosed W term := by
  obtain ⟨frame, type, _, check⟩ := checked
  obtain ⟨size, sized⟩ := check.sized
  intro i mentioned
  simpa [CEnv.cell, CEnv.cells] using
    inferFull_cells size sized i mentioned

end Kernel.Proof.Nbe
