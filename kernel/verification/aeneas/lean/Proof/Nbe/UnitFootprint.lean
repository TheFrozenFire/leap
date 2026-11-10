import Proof.Nbe.Unit
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Unit conversion bounds both inferred types and the final type comparison by its operands' common prefix. -/
theorem conv_unit_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (value : ValFootprintContract W names (Proof.Core.value_type fs))
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs)) :
    Scalar2FootprintContract W names (Proof.Core.conv_unit (Proof.Core.body fs)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  obtain ⟨_, _, _, _, invout, _, _⟩ := conv_unit_body W names fs ih self x y out call G Δ a b inv hx hy ba bb ux uy
  refine ⟨?_, invout.prefixes⟩
  dsimp only [Proof.Core.conv_unit, Proof.Core.body] at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨xType, _, call⟩ := bind_eq_ok call
  cases xType with
  | true => cases Result.ok_injective call; exact .refl _ _
  | false =>
    obtain ⟨yType, _, call⟩ := bind_eq_ok call
    cases yType with
    | true => cases Result.ok_injective call; exact .refl _ _
    | false =>
      obtain ⟨⟨r1, en1⟩, typed, call⟩ := bind_eq_ok call
      obtain ⟨foot1, prefixes1, bound1⟩ := value self x _ typed G Δ a inv hx ba ux n prefixes withinA
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := (ih.value_type.exact) self x _ typed G Δ a inv hx ba ux
      cases r1 with
      | Err err => cases Result.ok_injective call; exact foot1
      | Ok t =>
        obtain ⟨T, ht, scopeT, useT, _⟩ := result1 t rfl
        obtain ⟨T', ht', withinT⟩ := bound1 t rfl
        cases Reads.functional ht' ht
        obtain ⟨⟨r2, en2⟩, reduced, call⟩ := bind_eq_ok call
        obtain ⟨foot2, prefixes2, bound2⟩ := whnf en1 t _ reduced G1 Δ1 T inv1 ht
          (scopeT _ (frame1.depth ▸ ba)) (useT _ (frame1.usable ux)) n prefixes1 withinT
        obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.whnf en1 t _ reduced G1 Δ1 T inv1 ht
          (scopeT _ (frame1.depth ▸ ba)) (useT _ (frame1.usable ux))
        have ghost02 := ghost1.trans ghost2 growth1
        have frame02 := frame1.trans frame2
        have growth02 := growth1.trans growth2
        have foot02 := foot1.trans foot2
        cases r2 with
        | Err err => cases Result.ok_injective call; exact foot02
        | Ok p =>
          obtain ⟨P, hp, scopeP, useP, _⟩ := result2 p rfl
          obtain ⟨P', hp', withinP⟩ := bound2 p rfl
          cases Reads.functional hp' hp
          have unchanged : ∀ r, ok (r, en2) = ok out → LocalFootprint n self out.2 := by
            intro r h
            cases Result.ok_injective h
            exact foot02
          obtain ⟨view, _, call⟩ := bind_eq_ok call
          obtain ⟨valP, _, call⟩ := bind_eq_ok call
          split at call
          · split at call
            · split at call
              · obtain ⟨structureTest, _, call⟩ := bind_eq_ok call
                cases structureTest with
                | false => exact unchanged _ call
                | true =>
                  simp only [ite_true] at call
                  obtain ⟨dr, _, call⟩ := bind_eq_ok call
                  cases dr with
                  | Err err => exact unchanged _ call
                  | Ok decl =>
                    dsimp only at call
                    split at call
                    · obtain ⟨ctor, _, call⟩ := bind_eq_ok call
                      obtain ⟨cr, _, call⟩ := bind_eq_ok call
                      cases cr with
                      | Err err => exact unchanged _ call
                      | Ok cd =>
                        obtain ⟨fieldless, _, call⟩ := bind_eq_ok call
                        cases fieldless with
                        | false => exact unchanged _ call
                        | true =>
                          simp only [ite_true] at call
                          obtain ⟨⟨r3, en3⟩, typedY, call⟩ := bind_eq_ok call
                          have uy2 := ghost02.usableVal frame02 hy uy
                          obtain ⟨foot3, prefixes3, bound3⟩ := value en2 y _ typedY G2 Δ2 b inv2
                            (hy.mono growth02) (frame02.depth ▸ bb) uy2 n prefixes2 withinB
                          obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ := (ih.value_type.exact) en2 y _ typedY G2 Δ2 b inv2
                            (hy.mono growth02) (frame02.depth ▸ bb) uy2
                          cases r3 with
                          | Err err => cases Result.ok_injective call; exact foot02.trans foot3
                          | Ok ty =>
                            obtain ⟨Y, hY, scopeY, useY, _⟩ := result3 ty rfl
                            obtain ⟨Y', hY', withinY⟩ := bound3 ty rfl
                            cases Reads.functional hY' hY
                            have up2 := useP _ (frame2.usable (useT _ (frame1.usable ux)))
                            have up3 := ghost3.usableVal frame3 hp up2
                            obtain ⟨foot4, _⟩ := conv en3 p ty out call G3 Δ3 P Y inv3 (hp.mono growth3) hY
                              (scopeP _ ((frame02.trans frame3).depth ▸ scopeT _ ba))
                              (scopeY _ (frame3.depth ▸ (frame02.depth ▸ bb))) up3 (useY _ (frame3.usable uy2))
                              n prefixes3 withinP withinY
                            exact (foot02.trans foot3).trans foot4
                    · exact unchanged _ call
              · exact unchanged _ call
            · exact unchanged _ call
          · exact unchanged _ call

end Kernel.Proof.Nbe
