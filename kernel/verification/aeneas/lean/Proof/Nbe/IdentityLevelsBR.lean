import Proof.Nbe.LevelSupport
import Proof.Nbe.ReductionDefinition
import Proof.Levels.Identity

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The successful identity scan checks every paired parameter node. -/
theorem identityLevels_loop : ∀ s, ArenaWF s.u.levels → ∀ iter,
    nbe.View.identity_levels_loop iter s = ok (.inl ()) →
    (iter.fst.slice.val.drop iter.fst.i).length = (iter.snd.slice.val.drop iter.snd.i).length →
    List.Forall₂ (fun p l => (arenaData s.u.levels)[l.val]? = some (.Param p))
      (iter.fst.slice.val.drop iter.fst.i) (iter.snd.slice.val.drop iter.snd.i) := by
  intro s storage
  partial_induct nbe.View.identity_levels_loop
  intro recurse ih iter hc hlen
  dsimp only at hc
  simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.iter.traits.iterator.IteratorSliceIter,
    core.slice.iter.IteratorSliceIter.next] at hc
  split at hc
  · rename_i ha
    split at hc
    · rename_i hb
      simp only [bind_ok, lift] at hc
      dsimp! at hc
      simp only [bind_ok] at hc
      obtain ⟨node, hn, hc⟩ := bind_eq_ok hc
      have hn := Levels.arena_get hn storage
      rw [U32.cast_Usize_val_eq] at hn
      cases node <;> simp only [bind_ok] at hc
      all_goals try { simp at hc }
      next p =>
        split at hc
        · rename_i hp
          simp only [bind_ok, ite_true] at hc
          have hi := ih _ hc
          have ha' : iter.fst.i < iter.fst.slice.val.length := by simpa using ha
          have hb' : iter.snd.i < iter.snd.slice.val.length := by simpa using hb
          rw [List.drop_eq_getElem_cons ha', List.drop_eq_getElem_cons hb']
          refine .cons ?_ (hi ?_)
          · simp only [getElem, instGetElemSliceNatLtLengthVal] at hn
            simpa only [hp, getElem, instGetElemSliceNatLtLengthVal] using hn
          · simp only [List.length_drop] at hlen ⊢
            omega
        · simp at hc
    · have ha' : iter.fst.i < iter.fst.slice.val.length := by simpa using ha
      have hb' : iter.snd.slice.val.length ≤ iter.snd.i := by scalar_tac
      simp only [List.length_drop] at hlen
      omega
  · have ha' : iter.fst.slice.val.length ≤ iter.fst.i := by scalar_tac
    have hb' : iter.snd.slice.val.length ≤ iter.snd.i := by
      simp only [List.length_drop] at hlen
      omega
    rw [List.drop_eq_nil_iff.mpr ha', List.drop_eq_nil_iff.mpr hb']
    exact .nil

/-- An identity-level shortcut denotes the declaration's parameter assignment. -/
theorem identityLevels_spec {names : verified_arena.Arena env.NameKey} {self : nbe.Engine}
    {ps : Slice U32} {ks us l view}
    (storage : ArenaWF self.s.u.levels)
    (hv : nbe.Engine.view self = ok view)
    (hp : Levels.ParamsRead names ps.val ks)
    (hl : (Rd.ofEngine names self).LvlsReads l us)
    (hc : nbe.View.identity_levels view ps l = ok true) :
    us = paramLevels ks := by
  cases Result.ok_injective hv
  unfold nbe.View.identity_levels at hc
  obtain ⟨args, ha, hc⟩ := bind_eq_ok hc
  have hus := view_levels_spec hl ha
  dsimp only at hc
  split at hc
  · simp at hc
  · rename_i hlen
    have hlen' : ps.val.length = args.val.length := by scalar_tac
    simp only [core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok] at hc
    obtain ⟨res, hr, hc⟩ := bind_eq_ok hc
    cases res with
    | inr x => simp at hc
    | inl x =>
      have hrel := identityLevels_loop self.s storage _ hr (by simpa using hlen')
      simp only [List.drop_zero] at hrel
      have aux : ∀ {ps args ks us}, Levels.ParamsRead names ps ks →
          List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) args us →
          List.Forall₂ (fun p l => (arenaData self.s.u.levels)[l.val]? = some (.Param p)) ps args →
          us = paramLevels ks := by
        intro ps args ks us hp
        induction hp generalizing args us with
        | nil => intro hu hr; cases hr; cases hu; rfl
        | cons hp hps ih =>
          intro hu hr
          cases hr with
          | cons hn hns =>
            cases hu with
            | cons hv hvs =>
              obtain ⟨nm, hnm, rfl⟩ := hp
              have heq := hv.functional (show (Rd.ofEngine names self).LvlReads _
                  (fun φ => φ (ConLeche.Name.ofLeanName nm)) from ⟨_, Spec.LevelReads.param hn hnm, rfl⟩)
              simp only [paramLevels, List.map_cons, heq, ih hvs hns]
      exact aux hp hus hrel

/-- Substituting each declared parameter by itself is the identity assignment. -/
theorem substOf_paramLevels (ps : List ConLeche.Name) : substOf ps (paramLevels ps) = id := by
  funext φ p
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    simp only [substOf, paramLevels, List.map_cons, List.zip_cons_cons, List.find?_cons, Prod.fst]
    by_cases hqp : q = p
    · simp [hqp]
    · simp only [beq_eq_false_iff_ne.mpr hqp, Bool.false_eq_true, ite_false]
      exact ih

end Kernel.Proof.Nbe
