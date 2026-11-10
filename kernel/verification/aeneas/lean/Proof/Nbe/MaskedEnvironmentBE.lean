import Proof.Nbe.EnvironmentCellBE
import Proof.Nbe.EnvironmentRestrictionBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 2000000

/-- Captured cells selected by a bounded mask, with absent positions retained for de Bruijn addressing. -/
def CEnv.masked (σ : CEnv) (width mask : Nat) : CEnv :=
  .mk σ.subst ((List.range width).map (fun i => if mask.testBit i then σ.cell i else none))

/-- Masked addressing is exactly the source cell on selected in-range bits. -/
theorem CEnv.masked_cell (σ : CEnv) (width mask i : Nat) :
    (σ.masked width mask).cell i = if i < width ∧ mask.testBit i = true then σ.cell i else none := by
  by_cases hi : i < width
  · simp [CEnv.masked, CEnv.cell, CEnv.cells, hi]
  · simp [CEnv.masked, CEnv.cell, CEnv.cells, hi]

/-- High zero bits make mask restriction independent of the chosen storage width. -/
theorem CEnv.masked_cell_of_bound {mask width : Nat} (hb : mask < 2^width) (σ : CEnv) (i) :
    (σ.masked width mask).cell i = if mask.testBit i then σ.cell i else none := by
  rw [CEnv.masked_cell]
  by_cases hi : i < width
  · simp [hi]
  · have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega : width ≤ i)))
    simp [hi, hz]

/-- Mask restriction drops captured values without changing universe substitution. -/
theorem CEnv.masked_restricts (σ : CEnv) (width mask) : (σ.masked width mask).Restricts σ := by
  refine ⟨rfl, ?_⟩
  intro i a hi
  rw [CEnv.masked_cell] at hi
  split at hi
  · exact hi
  · cases hi

/-- Every copied index has a represented source value. -/
theorem EnvCell.pairs_source {R : Rd} {env σ indices values}
    (he : EnvRep R env σ) (h : List.Forall₂ (EnvCell R env) indices values) :
    ∀ i ∈ indices, (σ.cell i).isSome := by
  induction h with
  | nil => simp
  | cons hx hxs ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨a, ha, _⟩ := hx.read he
      rw [ha]; rfl
    · exact ih i hi

end Kernel.Proof.Nbe
