import Proof.Nbe.PrefixContracts
import Proof.Nbe.MemoPrefixSlots
import Proof.Nbe.Bodies
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Domain evaluation records a certificate for every local prefix containing its closure key. -/
theorem lam_domain_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (eval : EvalPrefixContract W names (Proof.Core.eval fs)) :
    ValuePrefixContract W names (Proof.Core.lam_domain (Proof.Core.body fs)) := by
  intro self v out h G Δ a hinv ha hb hu memos n hp hap
  obtain ⟨x, hx⟩ : ∃ x, (Rd.ofEngine names self).slotVal v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hso := hinv.handles.slots v slot hs
  have hcast := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.lam_domain, Proof.Core.body] at h
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    cases Result.ok_injective h
    exact ⟨⟨.refl _ _, hp, fun _ hv => by
      cases hv
      exact (memos.domains v slot hs (by simpa using hne)).replay ha hap⟩, memos⟩
  · obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
    simp only [hv1, hv2, bind_ok] at h
    have ha0 := ha
    cases ha with
    | @lam _ dom env body σ hv henv =>
      have hsl : slot.val = .Lam dom env body := Option.some.inj (hx.symm.trans hv)
      rw [hsl] at h hso
      simp only [bind_ok] at h
      obtain ⟨⟨r, en⟩, he, h⟩ := bind_eq_ok h
      have hue : G.UsableEnv Δ env := hso.2.1 Δ hu
      have safe := eval self env dom _ he G Δ σ hinv henv hb hue
        (hinv.termScopes.closures v _ hv hu).1 memos
      obtain ⟨⟨foot, prefixes, bounded⟩, memos1⟩ := safe n hp hap.1 hap.2.1
      obtain ⟨G1, Δ1, hg, hf, hi1, growth, result⟩ := ih.eval self env dom _ he G Δ σ hinv henv hb hue
        (hinv.termScopes.closures v _ hv hu).1
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨⟨foot, prefixes, fun _ hr => by cases hr⟩, memos1⟩
      | Ok d =>
        obtain ⟨D, hD, within⟩ := bounded d rfl
        obtain ⟨slot1, stored, _⟩ := Option.map_eq_some_iff.mp (growth.vals v _ hx)
        have stored' : en.s.vals.val[v.val]? = some slot1 := stored
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, stored'] at h
        cases h
        have write := StoreExtends.memo (Rd.ofEngine names en) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact stored) d
        have bound : MemoValuePrefix W (Rd.ofEngine names en) v d := by
          refine ⟨_, D, ha0.mono growth, hD, fun m keyWithin => ?_⟩
          obtain ⟨D', read', within'⟩ := (safe m hp keyWithin.1 keyWithin.2.1).1.2.2 d rfl
          exact Reads.functional read' hD ▸ within'
        exact ⟨⟨foot.trans (.of_eq rfl), prefixes.transfer write rfl rfl,
          fun r hr => by cases hr; exact ⟨D, hD.mono write, within⟩⟩,
          memos1.setDom hcast (by rw [hcast]; exact stored) bound⟩
    | @pi _ dom env body σ hv henv =>
      have hsl : slot.val = .Pi dom env body := Option.some.inj (hx.symm.trans hv)
      rw [hsl] at h hso
      simp only [bind_ok] at h
      obtain ⟨⟨r, en⟩, he, h⟩ := bind_eq_ok h
      have hue : G.UsableEnv Δ env := hso.2.1 Δ hu
      have safe := eval self env dom _ he G Δ σ hinv henv hb hue
        (hinv.termScopes.closures v _ hv hu).1 memos
      obtain ⟨⟨foot, prefixes, bounded⟩, memos1⟩ := safe n hp hap.1 hap.2.1
      obtain ⟨G1, Δ1, hg, hf, hi1, growth, result⟩ := ih.eval self env dom _ he G Δ σ hinv henv hb hue
        (hinv.termScopes.closures v _ hv hu).1
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨⟨foot, prefixes, fun _ hr => by cases hr⟩, memos1⟩
      | Ok d =>
        obtain ⟨D, hD, within⟩ := bounded d rfl
        obtain ⟨slot1, stored, _⟩ := Option.map_eq_some_iff.mp (growth.vals v _ hx)
        have stored' : en.s.vals.val[v.val]? = some slot1 := stored
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, stored'] at h
        cases h
        have write := StoreExtends.memo (Rd.ofEngine names en) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact stored) d
        have bound : MemoValuePrefix W (Rd.ofEngine names en) v d := by
          refine ⟨_, D, ha0.mono growth, hD, fun m keyWithin => ?_⟩
          obtain ⟨D', read', within'⟩ := (safe m hp keyWithin.1 keyWithin.2.1).1.2.2 d rfl
          exact Reads.functional read' hD ▸ within'
        exact ⟨⟨foot.trans (.of_eq rfl), prefixes.transfer write rfl rfl,
          fun r hr => by cases hr; exact ⟨D, hD.mono write, within⟩⟩,
          memos1.setDom hcast (by rw [hcast]; exact stored) bound⟩
    | @lamType _ d env body D σ hv hd henv =>
      have hsl : slot.val = .LamType d env body := Option.some.inj (hx.symm.trans hv)
      rw [hsl] at h hso
      have stored' : self.s.vals.val[v.val]? = some slot := hs
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, stored'] at h
      cases h
      have write := StoreExtends.memo (Rd.ofEngine names self) (UScalar.cast .Usize v) slot
        (by rw [hcast]; exact hs) d
      exact ⟨⟨.of_eq rfl, hp.transfer write rfl rfl,
        fun r hr => by cases hr; exact ⟨D, hd.mono write, hap.1⟩⟩,
        memos.setDom hcast (by rw [hcast]; exact hs) ⟨_, D, ha0, hd, fun _ bounded => bounded.1⟩⟩
    | neutral hv | sort hv | nat hv | str hv | unused hv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp at h

end Kernel.Proof.Nbe
