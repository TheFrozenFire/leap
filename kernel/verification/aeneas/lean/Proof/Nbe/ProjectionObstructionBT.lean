import Proof.Nbe.NeedsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- An unbound variable cannot evaluate in an empty captured environment. -/
theorem empty_bound_no_evalBT {W Δ e A}
    (hn : W.node e = some (.Bound 0#u32)) :
    ¬ EvalD W Δ (.mk id []) e A := by
  intro he
  cases he <;> simp_all [CEnv.cell, CEnv.cells]

/-- A Π whose domain is unbound has no domain derivation. -/
theorem unbound_pi_no_domainBT {W Δ e body D}
    (hn : W.node e = some (.Bound 0#u32)) :
    ¬ Derives W Δ (.dom (.pi e (.mk id []) body) D) := by
  intro hd
  cases hd with
  | domPi he => exact empty_bound_no_evalBT hn he

/-- A dependent Π can instantiate successfully while its domain cannot
materialize. Domain evidence is independent of the field-instantiation checks. -/
theorem piUses_instantiation_without_domainBT {W Δ e} (A : CVal)
    (hn : W.node e = some (.Bound 0#u32)) :
    let P := CVal.pi e (.mk id []) e
    IsPi P ∧ PiUses W P ∧ InstD W Δ P A A ∧
      ∀ D, ¬ Derives W Δ (.dom P D) := by
  refine ⟨trivial, ⟨_, .bound hn, .inr (.bound hn)⟩, .instPi (.bound hn ?_), ?_⟩
  · rfl
  · intro D
    exact unbound_pi_no_domainBT hn

end Kernel.Proof.Nbe
