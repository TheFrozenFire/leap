import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Materialization either returns the represented value unchanged or uses evaluation's footprint. -/
theorem ty_value_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    TyValueFootprintContract W names (Proof.Core.ty_value (Proof.Core.body fs)) := by
  constructor
  · intro self v out call G Δ a inv read below usable n prefixes bounded
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun r hr => by cases hr; exact ⟨a, read, bounded⟩⟩
  · exact ih.eval_footprint

/-- Binder-domain dispatch inherits evaluation and the certified domain-memo footprint. -/
theorem pi_domain_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    PiDomainFootprintContract W names (Proof.Core.pi_domain (Proof.Core.body fs)) :=
  ⟨fun _ => ih.eval_footprint, fun _ _ => ih.lam_domain_footprint, ih.lam_domain_footprint⟩

end Kernel.Proof.Nbe
