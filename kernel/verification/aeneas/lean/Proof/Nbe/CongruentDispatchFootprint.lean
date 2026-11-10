import Proof.Nbe.CongruentBinderFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Binder congruence bounds both domains and the bodies compared under its fresh variable. -/
theorem compareBinders_footprint {W names fs} (ih : CoreSpec W names fs)
    (compare : CongruentFootprintContract W names (Proof.Core.congruent fs))
    (under : UnderCongruentFootprint W names (Proof.Core.under01Boolcongruent_stepclosure fs)) :
    CongruentFootprintContract W names (compareBinders fs) := by
  intro self x y budget out call G Δ a b inv hx hy ba bb ux uy n prefixes wa wb
  unfold compareBinders at call
  repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
  obtain ⟨⟨r1, en1⟩, first, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, foot1, prefixes1, result1⟩ :=
    ValContract.prefixRun ih.lam_domain ih.lam_domain_footprint first inv hx ba ux wa
  cases r1 with
  | Err err =>
    repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1⟩
  | Ok dx =>
    obtain ⟨D, hd, bd, ud, wd⟩ := result1 dx rfl
    repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
    obtain ⟨⟨r2, en2⟩, second, call⟩ := bind_eq_ok call
    obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, foot2, prefixes2, result2⟩ :=
      ValContract.prefixRun ih.lam_domain ih.lam_domain_footprint second inv1 (hy.mono growth1)
        (frame1.depth ▸ bb) (ghost1.usableVal frame1 hy uy) wb
    have ghost02 := ghost1.trans ghost2 growth1
    have frame02 := frame1.trans frame2
    have growth02 := growth1.trans growth2
    have foot02 := foot1.trans foot2
    cases r2 with
    | Err err =>
      repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      cases Result.ok_injective call
      exact ⟨foot02, prefixes2⟩
    | Ok dy =>
      obtain ⟨E, he, be, ue, we⟩ := result2 dy rfl
      repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
      obtain ⟨⟨r3, en3, budget1⟩, compared, call⟩ := bind_eq_ok call
      obtain ⟨foot3, prefixes3⟩ := compare en2 dx dy budget _ compared G2 Δ2 D E inv2 (hd.mono growth2) he
        (frame2.depth ▸ bd) be (ghost2.usableVal frame2 hd ud) ue n prefixes2 wd we
      obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, _⟩ := ih.congruent en2 dx dy budget _ compared
        G2 Δ2 D E inv2 (hd.mono growth2) he (frame2.depth ▸ bd) be (ghost2.usableVal frame2 hd ud) ue
      have foot03 := foot02.trans foot3
      cases r3 with
      | Err err =>
        repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
        cases Result.ok_injective call
        exact ⟨foot03, prefixes3⟩
      | Ok equal =>
        cases equal with
        | false =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          cases Result.ok_injective call
          exact ⟨foot03, prefixes3⟩
        | true =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          obtain ⟨view, _, call⟩ := bind_eq_ok call
          obtain ⟨runtime, _, call⟩ := bind_eq_ok call
          have finish : ∀ useApply,
              (do
                let (r, en, c) ← Proof.Core.under01Boolcongruent_stepclosure fs en3 dx (useApply, x, y, budget1)
                let (_, _, _, budget2) := c
                ok (r, en, budget2)) = ok out →
              LocalFootprint n self out.2.1 ∧ StorePrefixInv W (Rd.ofEngine names out.2.1) := by
            intro useApply invoked
            obtain ⟨⟨r, en4, capture⟩, entered, invoked⟩ := bind_eq_ok invoked
            rcases capture with ⟨useApply', x', y', budget2⟩
            cases Result.ok_injective invoked
            obtain ⟨foot4, prefixes4⟩ := under en3 dx useApply x y budget1 _ entered G3 Δ3 a b D inv3
              (hx.mono (growth02.trans growth3)) (hy.mono (growth02.trans growth3)) (hd.mono (growth2.trans growth3))
              ((frame02.trans frame3).depth ▸ ba) ((frame02.trans frame3).depth ▸ bb)
              (frame3.depth ▸ frame2.depth ▸ bd)
              ((ghost02.trans ghost3 growth02).usableVal (frame02.trans frame3) hx ux)
              ((ghost02.trans ghost3 growth02).usableVal (frame02.trans frame3) hy uy)
              (ghost3.usableVal frame3 (hd.mono growth2) (ghost2.usableVal frame2 hd ud))
              n prefixes3 wa wb wd
            exact ⟨foot03.trans foot4, prefixes4⟩
          cases runtime <;> exact finish _ call

/-- Structural congruence dispatch bounds neutral spines, binders and level comparison. -/
theorem congruent_step_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (compare : CongruentFootprintContract W names (Proof.Core.congruent fs))
    (under : UnderCongruentFootprint W names (Proof.Core.under01Boolcongruent_stepclosure fs))
    (loop : CongruentLoopFootprint W names fs) :
    CongruentFootprintContract W names (Proof.Core.congruent_step (Proof.Core.body fs)) := by
  intro self x y budget out h G Δ a b hi hx hy ba bb ux uy n prefixes wa wb
  dsimp only [Proof.Core.congruent_step, Proof.Core.body] at h
  have stop : ∀ result, ok (result, self, budget) = ok out →
      LocalFootprint n self out.2.1 ∧ StorePrefixInv W (Rd.ofEngine names out.2.1) := by
    intro result eq
    cases Result.ok_injective eq
    exact ⟨.refl _ _, prefixes⟩
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  obtain ⟨vx, hvx, h⟩ := bind_eq_ok h
  obtain ⟨vy, hvy, h⟩ := bind_eq_ok h
  cases vx with
  | Neutral rh sx =>
    cases vy with
    | Neutral rh1 sy =>
      obtain ⟨ch, xs, rfl, hhx, hspx⟩ := neutral_of_runtime hx hvx
      obtain ⟨ch1, ys, rfl, hhy, hspy⟩ := neutral_of_runtime hy hvy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨same, en1⟩, compared, h⟩ := bind_eq_ok h
      have foot := same_head_local_footprint hi hx hy compared n
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ :=
        NeedsBC.sameHead_spec W names self x y same en1 compared G Δ ch xs ch1 ys hi hx hy ux uy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      split at h
      · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv1
        obtain ⟨lenX, lenx, h⟩ := bind_eq_ok h
        obtain ⟨lenY, leny, h⟩ := bind_eq_ok h
        have lx := spine_len_spec inv1.store.spines (hspx.mono growth1.toStoreExtends) lenx
        have ly := spine_len_spec inv1.store.spines (hspy.mono growth1.toStoreExtends) leny
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        split at h
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h; exact ⟨foot, inv1.prefixes⟩
        · rename_i eq
          have len : xs.length = ys.length := by
            have eq : lenX.val = lenY.val := by simpa using eq
            omega
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨loopOut, traversed, h⟩ := bind_eq_ok h
          obtain ⟨nodeX, useX⟩ := neutral_spine_origins hi hx hvx
          obtain ⟨nodeY, useY⟩ := neutral_spine_origins hi hy hvy
          obtain ⟨sxnode, sxstored⟩ := Option.isSome_iff_exists.mp nodeX
          obtain ⟨synode, systored⟩ := Option.isSome_iff_exists.mp nodeY
          obtain ⟨foot2, prefixes2⟩ := loop en1 x y budget rh sx rh1 sy sx sy sx sy self.env
            en1.nodes en1.meta en1.env loopOut traversed G1 Δ1 xs ys (G.pairOrigin x y) inv1
            (hspx.mono growth1.toStoreExtends) (hspy.mono growth1.toStoreExtends) len (frame1.depth ▸ ba.2) (frame1.depth ▸ bb.2)
            (by rw [ghost1.spines _ _ sxstored]; exact useX.trans (.join_left _ _))
            (by rw [ghost1.spines _ _ systored]; exact useY.trans (.join_right ux uy))
            (frame1.allows (LocalOrigin.join_allows ux uy)) n inv1.prefixes wa.2 wb.2
          cases loopOut <;> simp only [bind_ok] at h <;> cases Result.ok_injective h <;> exact ⟨foot.trans foot2, prefixes2⟩
      · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h; exact ⟨foot, inv1.prefixes⟩
    | _ => all_goals simp only [bind_ok] at h; exact stop _ h
  | Lam d env body =>
    cases vy with
    | Lam d' env' body' =>
      simp only [bind_ok] at h
      exact compareBinders_footprint ih compare under self x y budget out h G Δ a b hi hx hy ba bb ux uy n prefixes wa wb
    | _ => all_goals simp only [bind_ok] at h; exact stop _ h
  | Pi d env body =>
    cases vy with
    | Pi d' env' body' =>
      simp only [bind_ok] at h
      exact compareBinders_footprint ih compare under self x y budget out h G Δ a b hi hx hy ba bb ux uy n prefixes wa wb
    | _ => all_goals simp only [bind_ok] at h; exact stop _ h
  | «Sort» l =>
    cases vy with
    | «Sort» l' =>
      obtain ⟨u, rfl, hu⟩ := sort_of_runtime hx hvx
      obtain ⟨v, rfl, hv⟩ := sort_of_runtime hy hvy
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨same, en1⟩, compared, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨ids, locals, eval⟩ := level_eq_prefix_state compared
      obtain ⟨_, _, _, _, _, growth, _⟩ := levelEq_spec hi hu hv compared
      exact ⟨.of_eq (congrArg (·.contents) ids), prefixes.transfer growth locals eval⟩
    | _ => all_goals simp only [bind_ok] at h; exact stop _ h
  | Nat ix =>
    cases vy with
    | Nat iy =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact stop _ h
    | _ => all_goals simp only [bind_ok] at h; exact stop _ h
  | LamType | Str | Unused => all_goals simp only [bind_ok] at h; exact stop _ h

end Kernel.Proof.Nbe
