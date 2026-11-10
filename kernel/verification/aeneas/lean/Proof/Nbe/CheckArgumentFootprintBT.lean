import Proof.Nbe.CheckArgumentBT
import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Argument checking preserves the common prefix of the domain, source and captures. -/
def CheckArgumentFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → nbe.EnvId → U32 → nbe.V →
      Result (core.result.Result Unit nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self e env a dom out, f self e env a dom = ok out → ∀ G Δ σ D,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) dom D → σ.Below Δ.depth → D.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ dom → TermScoped W Δ.termLocals.length a → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n a →
    σ.LocalPrefix W n → D.LocalPrefix W n →
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2)

/-- Argument checking preserves its prefix through eager inference, conversion and mismatch diagnostics. -/
theorem check_argument_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    CheckArgumentFootprintContract W names (Proof.Core.check_argument (Proof.Core.body fs)) := by
  intro self e env a dom out call G Δ σ D inv he hD below belowD usable usableD terms n prefixes term within withinD
  dsimp only [Proof.Core.check_argument, Proof.Core.body] at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨b, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, en1⟩, inferred, call⟩ := bind_eq_ok call
  have inv0 := inv.withEager (self.eager || b)
  obtain ⟨foot1, prefixes1, result1⟩ := infer true _ env a _ inferred G Δ σ inv0 he below usable terms n prefixes term within
  obtain ⟨⟨en2, r1⟩, comparedPhase, call⟩ := bind_eq_ok call
  cases r with
  | Err err =>
    cases Result.ok_injective comparedPhase
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1⟩
  | Ok actual =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := ih.infer _ true env a _ inferred G Δ σ inv0 he below usable terms
    obtain ⟨T, hT, scopeT, originT, _⟩ := typed1 actual rfl
    obtain ⟨T', hT', withinT⟩ := result1 actual rfl
    cases Reads.functional hT' hT
    obtain ⟨⟨r2, en3⟩, compared, comparedPhase⟩ := bind_eq_ok comparedPhase
    cases Result.ok_injective comparedPhase
    have domUse : G1.UsableVal Δ1 dom := by
      change (G1.handles.val dom).Allows Δ1
      rw [ghost1.valBT hD]
      exact frame1.usable usableD
    have actualUse : G1.UsableVal Δ1 actual :=
      originT _ (frame1.usable (LocalOrigin.join_allows usable (termOrigin_allows W Δ a)))
    obtain ⟨foot2, prefixes2⟩ := conv en1 dom actual _ compared G1 Δ1 D T inv1 (hD.mono growth1) hT
      (frame1.depth ▸ belowD) (scopeT _ (frame1.depth ▸ below)) domUse actualUse n prefixes1 withinD withinT
    have foot02 : LocalFootprint n self en2 := foot1.trans foot2
    cases r1 with
    | Err err => cases Result.ok_injective call; exact ⟨foot02, prefixes2⟩
    | Ok verdict =>
      cases verdict with
      | true => cases Result.ok_injective call; exact ⟨foot02, prefixes2⟩
      | false =>
        obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ := ih.conv_types en1 dom actual _ compared G1 Δ1 D T
          inv1 (hD.mono growth1) hT (frame1.depth ▸ belowD) (scopeT _ (frame1.depth ▸ below)) domUse actualUse
        obtain ⟨⟨r3, en4⟩, inferredAgain, call⟩ := bind_eq_ok call
        have envUse : G2.UsableEnv Δ2 env := by
          change (G2.handles.env env).Allows Δ2
          rw [(ghost1.trans ghost2 growth1).envBT he]
          exact (frame1.trans frame2).usable usable
        obtain ⟨foot3, prefixes3, _⟩ := infer true _ env a _ inferredAgain G2 Δ2 σ (inv2.withEager _)
          (he.mono (growth1.trans growth2)) ((frame1.trans frame2).depth ▸ below) envUse
          (by rw [(frame1.trans frame2).termLocals]; exact terms) n prefixes2 term within
        cases r3 <;> cases Result.ok_injective call <;> exact ⟨foot02.trans foot3, prefixes3⟩

end Kernel.Proof.Nbe
