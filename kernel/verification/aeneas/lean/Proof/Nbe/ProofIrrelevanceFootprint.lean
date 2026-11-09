import Proof.Nbe.ProofIrrelevance
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Static proof hints preserve the local table at every declaration prefix. -/
def StaticProofFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (Option Bool × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ, Inv W G Δ names self →
    LocalFootprint 0 self out.2

/-- Signature construction creates no term-level local. -/
def SignatureFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → Result (nbe.Signature × nbe.Engine)) : Prop :=
  ∀ self constant out, f self constant = ok out → ∀ G Δ, Inv W G Δ names self →
    LocalFootprint 0 self out.2

/-- Static proof hints only inspect values and read or construct a declaration signature. -/
theorem static_proof_footprint_body {W names fs}
    (signature : SignatureFootprintContract W names (Proof.Core.signature fs)) :
    StaticProofFootprintContract W names (Proof.Core.static_proof (Proof.Core.body fs)) := by
  intro self v out call G Δ inv
  dsimp only [Proof.Core.static_proof, Proof.Core.body] at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨val, _, call⟩ := bind_eq_ok call
  split at call
  · split at call
    · obtain ⟨k, _, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call; exact .refl _ _
      · obtain ⟨hasProj, _, call⟩ := bind_eq_ok call
        split at call
        · cases Result.ok_injective call; exact .refl _ _
        · obtain ⟨⟨sig, en⟩, constructed, call⟩ := bind_eq_ok call
          obtain ⟨i, _, call⟩ := bind_eq_ok call
          obtain ⟨i1, _, call⟩ := bind_eq_ok call
          obtain ⟨i2, _, call⟩ := bind_eq_ok call
          obtain ⟨o, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact signature self _ _ constructed G Δ inv
    · cases Result.ok_injective call; exact .refl _ _
  · cases Result.ok_injective call; exact .refl _ _

/-- Proof irrelevance bounds hint lookup, both inferred types, proposition testing and type conversion. -/
theorem proof_irrelevant_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (hint : StaticProofFootprintContract W names (Proof.Core.static_proof fs))
    (value : ValFootprintContract W names (Proof.Core.value_type fs))
    (prop : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    Scalar2FootprintContract W names (Proof.Core.proof_irrelevant (Proof.Core.body fs)) := by
  intro self x y out call G Δ A B inv hx hy ba bb ux uy n prefixes withinA withinB
  obtain ⟨_, _, _, _, invout, _, _⟩ := proof_irrelevant_body W names fs ih self x y out call
    G Δ A B inv hx hy ba bb ux uy
  refine ⟨?_, invout.prefixes⟩
  dsimp only [Proof.Core.proof_irrelevant, Proof.Core.body] at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨isX, _, call⟩ := bind_eq_ok call
  cases isX with
  | true => cases Result.ok_injective call; exact .refl _ _
  | false =>
    obtain ⟨isY, _, call⟩ := bind_eq_ok call
    cases isY with
    | true => cases Result.ok_injective call; exact .refl _ _
    | false =>
      obtain ⟨⟨hintX, en1⟩, hintedX, call⟩ := bind_eq_ok call
      have foot1 := (hint self x _ hintedX G Δ inv).mono (Nat.zero_le n)
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := ih.static_proof self x _ hintedX G Δ inv
      obtain ⟨refuseX, _, call⟩ := bind_eq_ok call
      cases refuseX with
      | true => cases Result.ok_injective call; exact foot1
      | false =>
        obtain ⟨⟨hintY, en2⟩, hintedY, call⟩ := bind_eq_ok call
        have foot2 := (hint en1 y _ hintedY G1 Δ1 inv1).mono (Nat.zero_le n)
        obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ := ih.static_proof en1 y _ hintedY G1 Δ1 inv1
        have ghost02 := ghost1.trans ghost2 growth1
        have frame02 := frame1.trans frame2
        have growth02 := growth1.trans growth2
        have foot02 := foot1.trans foot2
        obtain ⟨refuseY, _, call⟩ := bind_eq_ok call
        cases refuseY with
        | true => cases Result.ok_injective call; exact foot02
        | false =>
          obtain ⟨⟨r3, en3⟩, typedX, call⟩ := bind_eq_ok call
          have ux2 := ghost02.usableVal frame02 hx ux
          obtain ⟨foot3, prefixes3, bound3⟩ := value en2 x _ typedX G2 Δ2 A inv2
            (hx.mono growth02) (frame02.depth ▸ ba) ux2 n inv2.prefixes withinA
          obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ := (ih.value_type.exact) en2 x _ typedX G2 Δ2 A inv2
            (hx.mono growth02) (frame02.depth ▸ ba) ux2
          have foot03 := foot02.trans foot3
          cases r3 with
          | Err err => cases Result.ok_injective call; exact foot03
          | Ok tx =>
            obtain ⟨T, ht, scopeT, useT, _⟩ := result3 tx rfl
            obtain ⟨T', ht', withinT⟩ := bound3 tx rfl
            cases Reads.functional ht' ht
            obtain ⟨⟨r4, en4⟩, tested, call⟩ := bind_eq_ok call
            have useT3 := useT _ (frame3.usable ux2)
            obtain ⟨foot4, prefixes4⟩ := prop en3 tx _ tested G3 Δ3 T inv3 ht
              (scopeT _ ((frame02.trans frame3).depth ▸ ba)) useT3 n prefixes3 withinT
            obtain ⟨G4, Δ4, ghost4, frame4, inv4, growth4, _⟩ := ih.is_prop_type en3 tx _ tested G3 Δ3 T inv3 ht
              (scopeT _ ((frame02.trans frame3).depth ▸ ba)) useT3
            have ghost04 := ghost02.trans (ghost3.trans ghost4 growth3) growth02
            have frame04 := frame02.trans (frame3.trans frame4)
            have growth04 := growth02.trans (growth3.trans growth4)
            have foot04 := foot03.trans foot4
            cases r4 with
            | Err err => cases Result.ok_injective call; exact foot04
            | Ok isProp =>
              cases isProp with
              | false => cases Result.ok_injective call; exact foot04
              | true =>
                obtain ⟨⟨r5, en5⟩, typedY, call⟩ := bind_eq_ok call
                have uy4 := ghost04.usableVal frame04 hy uy
                obtain ⟨foot5, prefixes5, bound5⟩ := value en4 y _ typedY G4 Δ4 B inv4
                  (hy.mono growth04) (frame04.depth ▸ bb) uy4 n prefixes4 withinB
                obtain ⟨G5, Δ5, ghost5, frame5, inv5, growth5, result5⟩ := (ih.value_type.exact) en4 y _ typedY G4 Δ4 B inv4
                  (hy.mono growth04) (frame04.depth ▸ bb) uy4
                have foot05 := foot04.trans foot5
                cases r5 with
                | Err err => cases Result.ok_injective call; exact foot05
                | Ok ty =>
                  obtain ⟨U, hu, scopeU, useU, _⟩ := result5 ty rfl
                  obtain ⟨U', hu', withinU⟩ := bound5 ty rfl
                  cases Reads.functional hu' hu
                  obtain ⟨⟨r6, en6⟩, compared, call⟩ := bind_eq_ok call
                  have useT5 := (ghost4.trans ghost5 growth4).usableVal (frame4.trans frame5) ht useT3
                  obtain ⟨foot6, _⟩ := conv en5 tx ty _ compared G5 Δ5 T U inv5
                    (ht.mono (growth4.trans growth5)) hu
                    (scopeT _ ((frame04.trans frame5).depth ▸ ba))
                    (scopeU _ ((frame04.trans frame5).depth ▸ bb)) useT5
                    (useU _ (frame5.usable uy4)) n prefixes5 withinT withinU
                  change (do
                    let mapped ← core.result.Result.map
                      (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption Bool) r6 ()
                    ok (mapped, en6)) = ok out at call
                  cases r6 <;>
                    simp only [core.result.Result.map,
                      core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once,
                      bind_ok] at call <;>
                    cases Result.ok_injective call <;> exact foot05.trans foot6

end Kernel.Proof.Nbe
