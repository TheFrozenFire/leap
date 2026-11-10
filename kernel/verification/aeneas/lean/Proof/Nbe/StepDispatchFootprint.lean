import Proof.Nbe.UnfoldFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The reduction callback preserves the prefix of its immutable head-and-spine reading. -/
def StepClosureFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.step.closure → nbe.Engine →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ head sp v self out, f (head, sp, v) self = ok out → ∀ G Δ a,
    Inv W G Δ names self → (Rd.ofEngine names self).slotVal v = some (.Neutral head sp) →
    ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      StepFootprintPost W names n self out

/-- Head dispatch combines local evaluation, unfolding, recursor and quotient footprints. -/
theorem step_closure_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (unfold : UnfoldFootprintContract W names (Proof.Core.unfold fs))
    (iota : ConstStepFootprintContract W names (fun cls => cls = .Recursor) (Proof.Core.iota fs))
    (quot : ConstStepFootprintContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd)
      (Proof.Core.quot fs)) :
    StepClosureFootprintContract W names
      (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once
        (Proof.Core.body fs)) := by
  intro head sp v self out call G Δ a inv raw read below usable n prefixes bounded
  cases head with
  | Local lid =>
    exact local_step_footprint_body W names fs ih lid sp v self out call G Δ a inv raw read below
      usable n prefixes bounded
  | Var k ty =>
    dsimp only [Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once,
      Proof.Core.body] at call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩
  | Const c levels cls =>
    obtain ⟨ch, es, equal, rh, rs⟩ := reads_neutral raw read
    subst a
    cases rh with
    | const hname levelsRead =>
      dsimp only [Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once,
        Proof.Core.body] at call
      cases cls <;> dsimp! at call
      all_goals first
        | exact unfold self v c levels sp out call G Δ _ es inv raw read below usable n prefixes bounded
        | exact iota self c levels sp out call G Δ v _ _ es inv rfl raw read below usable n prefixes bounded
        | exact quot self c levels sp out call G Δ v _ _ es inv (Or.inl rfl) raw read below usable n prefixes bounded
        | exact quot self c levels sp out call G Δ v _ _ es inv (Or.inr rfl) raw read below usable n prefixes bounded
        | (cases Result.ok_injective call
           exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv⟩)

end Kernel.Proof.Nbe
