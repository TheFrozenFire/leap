import Proof.Nbe.SpineCollectedPrefix

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A returned runtime spine comes from exactly the corresponding neutral value. -/
theorem view_spine_value {view v h sp} (call : nbe.View.spine view v = ok (h, sp)) :
    nbe.View.val view v = ok (.Neutral h sp) := by
  unfold nbe.View.spine at call
  obtain ⟨runtime, viewed, call⟩ := bind_eq_ok call
  cases runtime <;> simp at call
  rcases call with ⟨rfl, rfl⟩
  exact viewed

/-- Signature-mask acquisition creates no term-level local. -/
theorem spineMask_footprint {W names fs}
    (signature : SignatureFootprintContract W names (Proof.Core.signature fs))
    {self runtime en mask G Δ} (inv : Inv W G Δ names self)
    (call : spineMask fs self runtime = ok (en, mask)) (n : Nat) : LocalFootprint n self en := by
  cases runtime
  all_goals try (cases Result.ok_injective call; exact .refl _ _)
  rename_i head sp
  cases head
  all_goals try (cases Result.ok_injective call; exact .refl _ _)
  unfold spineMask at call
  obtain ⟨⟨sig, en1⟩, scanned, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact (signature self _ _ scanned G Δ inv).mono (Nat.zero_le n)

/-- Iterating the collected comparison pairs preserves their source-spine prefix. -/
theorem spineTail_footprint {W names fs self G Δ x y sx sy mask ch ex ey o out env0 n} {key : Nat → Prop}
    (loop : ConvSpinesLoopFootprint W names (Proof.Core.conv_spines_loop1 fs)) (inv : Inv W G Δ names self)
    (hmask : IgnorableMask W G.locals ch mask)
    (hx : Reads (Rd.ofEngine names self) .spine sx ex)
    (hy : Reads (Rd.ofEngine names self) .spine sy ey) (hlen : ex.length = ey.length)
    (hbx : ∀ k, key k → CElim.BelowAll k ex) (hby : ∀ k, key k → CElim.BelowAll k ey)
    (hux : UsableBy o (G.handles.spine sx)) (huy : UsableBy o (G.handles.spine sy))
    (hk : key Δ.depth) (ho : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (withinX : CElim.LocalPrefixAll W n ex) (withinY : CElim.LocalPrefixAll W n ey)
    (call : spineTail fs self x y sx sy mask env0 = ok out) :
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) := by
  unfold spineTail at call
  simp only [smallvec.SmallVec.new, alloc.vec.Vec.new, bind_ok] at call
  obtain ⟨⟨pairs, sx1, sy1⟩, collected, call⟩ := bind_eq_ok call
  obtain ⟨codes, reads, within⟩ := conv_spines_collect_prefix inv hmask sx sy _ ex ey [] _ collected hx hy hlen
    hbx hby hux huy (.nil) (fun _ _ _ _ _ hs _ => hs) withinX withinY (by intro p hp; cases hp)
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.deref, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok] at call
  dsimp! at call
  obtain ⟨result, compared, call⟩ := bind_eq_ok call
  have bound := loop _ self x y sx sy mask pairs sx1 sy1 _ env0 self.nodes self.meta self.env result compared
    G Δ codes key o inv hk ho (by simpa only [List.drop_zero, alloc.vec.Vec.val] using reads)
    n prefixes within
  cases result <;> dsimp! at call <;> cases Result.ok_injective call
  all_goals exact bound

/-- Spine conversion bounds signature scanning and every retained argument comparison. -/
theorem conv_spines_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (signature : SignatureFootprintContract W names (Proof.Core.signature fs))
    (loop : ConvSpinesLoopFootprint W names (Proof.Core.conv_spines_loop1 fs)) :
    Scalar2FootprintContract W names (Proof.Core.conv_spines (Proof.Core.body fs)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  rw [conv_spines_body_eq] at call
  unfold spinesEntry at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  cases Result.ok_injective viewed
  obtain ⟨⟨rh, sx⟩, spineX, call⟩ := bind_eq_ok call
  obtain ⟨⟨rh', sy⟩, spineY, call⟩ := bind_eq_ok call
  have runtimeX := view_spine_value spineX
  have runtimeY := view_spine_value spineY
  obtain ⟨ch, ex, rfl, headX, readsX⟩ := neutral_of_runtime hx runtimeX
  obtain ⟨ch', ey, rfl, headY, readsY⟩ := neutral_of_runtime hy runtimeY
  dsimp! at call
  split at call
  · cases Result.ok_injective call; exact ⟨.refl _ _, prefixes⟩
  · obtain ⟨lx, lenX, call⟩ := bind_eq_ok call
    obtain ⟨ly, lenY, call⟩ := bind_eq_ok call
    have lengthX := spine_len_spec inv.store.spines readsX lenX
    have lengthY := spine_len_spec inv.store.spines readsY lenY
    split at call
    · cases Result.ok_injective call; exact ⟨.refl _ _, prefixes⟩
    · rename_i sameLength
      have hlen : ex.length = ey.length := by
        have eq : lx.val = ly.val := by simpa using sameLength
        omega
      rw [runtimeX, bind_ok] at call
      obtain ⟨⟨en, mask⟩, maskCall, call⟩ := bind_eq_ok call
      have foot := spineMask_footprint signature inv maskCall n
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := spineMask_spec ih inv headX maskCall
      obtain ⟨existsX, originX⟩ := neutral_spine_origins inv hx runtimeX
      obtain ⟨existsY, originY⟩ := neutral_spine_origins inv hy runtimeY
      obtain ⟨nx, nodeX⟩ := Option.isSome_iff_exists.mp existsX
      obtain ⟨ny, nodeY⟩ := Option.isSome_iff_exists.mp existsY
      obtain ⟨foot2, prefixes2⟩ := spineTail_footprint loop inv1 (result1 mask rfl)
        (readsX.mono growth1) (readsY.mono growth1) hlen
        (key := fun k => (CVal.neutral ch ex).Below k ∧ (CVal.neutral ch' ey).Below k)
        (o := G.pairOrigin x y)
        (fun _ hk => hk.1.2) (fun _ hk => hk.2.2)
        (by rw [ghost1.spines _ _ nodeX]; exact originX.trans (.join_left _ _))
        (by rw [ghost1.spines _ _ nodeY]; exact originY.trans (.join_right ux uy))
        (frame1.depth ▸ And.intro ba bb) (frame1.allows (LocalOrigin.join_allows ux uy))
        inv1.prefixes withinA.2 withinB.2 call
      exact ⟨foot.trans foot2, prefixes2⟩

end Kernel.Proof.Nbe
