import Proof.Nbe.Code

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Reordering a declaration's parameters can change the root substitution at the same universe arguments. -/
theorem rule_root_order_matters {p q : ConLeche.Name} (hpq : p ≠ q) :
    CEnv.root [p, q] [(fun _ => 0), (fun _ => 1)] ≠
      CEnv.root [q, p] [(fun _ => 0), (fun _ => 1)] := by
  intro he
  have hv := congrArg (fun σ : CEnv => σ.subst (fun _ => 0) p) he
  have hqp : q ≠ p := Ne.symm hpq
  simp [CEnv.root, CEnv.subst, substOf, hpq, hqp] at hv

end Kernel.Proof.Nbe
