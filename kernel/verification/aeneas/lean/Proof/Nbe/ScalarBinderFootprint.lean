import Proof.Nbe.FamilyFootprint
import Proof.Nbe.UnderFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A scalar binder callback preserves the common local prefix of its capture and fresh argument. -/
theorem under_scalar_footprint {α W names}
    (fn : core.ops.function.FnOnce nbe.V (nbe.Engine × nbe.V)
      (core.result.Result α nbe.Failure × nbe.Engine))
    (callback : Scalar2FootprintContract W names (fun self p x => fn.call_once p (self, x))) :
    Scalar2FootprintContract W names (fun self dom p => nbe.Engine.under fn self dom p) := by
  intro self dom p out call G Δ D P inv hd hp bd bp ud up n prefixes withinD withinP
  have safe := under_footprint_contract fn (fun _ _ => True) call inv hd ud withinD (by
    intro en x G1 Δ1 result entry withinX invoked
    obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
    obtain ⟨bx, ux⟩ := entry.argument bd ud
    obtain ⟨foot, prefixes1⟩ := callback en p x result invoked G1 Δ1 P (.rigidVar Δ.depth D)
      entry.inv hp1 entry.reads bp1 bx up1 ux n entry.inv.prefixes withinP withinX
    exact ⟨foot, prefixes1, fun _ _ => trivial⟩)
  exact ⟨safe.1, safe.2.1⟩

end Kernel.Proof.Nbe
