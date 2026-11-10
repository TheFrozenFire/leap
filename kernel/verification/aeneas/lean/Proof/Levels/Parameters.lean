import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

private theorem vec_push {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Parameter construction preserves the accumulated levels and appends the remaining structural parameters. -/
theorem param_levels_loop_spec (names : verified_arena.Arena env.NameKey) :
    ∀ iter self levels us ks out,
      UniversesWF names self →
      List.Forall₂ (LevelReads names self.levels) levels.val us →
      ParamsRead names (iter.slice.val.drop iter.i) ks →
      term.Universes.param_levels_loop iter self levels = ok out →
      UniversesWF names out.2 ∧ ArenaExtends self.levels out.2.levels ∧
        List.Forall₂ (LevelReads names out.2.levels) out.1.val (us ++ ks.map .param) := by
  partial_induct term.Universes.param_levels_loop
  intro f ih iter self levels us ks out hw hu hp h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    have hbound' : iter.i < iter.slice.val.length := by simpa using hbound
    rw [List.drop_eq_getElem_cons hbound'] at hp
    cases hp with
    | cons hn hps =>
      obtain ⟨ln, hn, rfl⟩ := hn
      simp only [bind_ok] at h
      change (do
        let (i, self') ← term.Universes.level self (.Param iter.slice[iter.i])
        let levels' ← alloc.vec.Vec.push levels i
        f { iter with i := iter.i + 1 } self' levels') = ok out at h
      obtain ⟨⟨i, self'⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨levels', hv, h⟩ := bind_eq_ok h
      have hl' := level_spec hw.storage (.param hn) hl
      have hw' := level_wf hw (.param hn) hl
      have hu' : List.Forall₂ (LevelReads names self'.levels) levels'.val
          (us ++ [.param (ConLeche.Name.ofLeanName ln)]) := by
        rw [vec_push hv]
        exact List.rel_append (hu.imp fun _ _ h => h.mono (.refl _) hl'.1)
          (.cons hl'.2 .nil)
      have hi := ih { iter with i := iter.i + 1 } self' levels' _ _ out hw' hu' hps h
      exact ⟨hi.1, hl'.1.trans hi.2.1, by simpa [List.append_assoc] using hi.2.2⟩
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    rw [List.drop_eq_nil_iff.mpr hi] at hp
    cases hp
    exact ⟨hw, .refl _, by simpa using hu⟩

/-- The public parameter constructor returns one readable parameter level for each declared structural name. -/
theorem param_levels_spec {names self ps ks levels self'}
    (hw : UniversesWF names self) (hp : ParamsRead names ps.val ks)
    (h : term.Universes.param_levels self ps = ok (levels, self')) :
    UniversesWF names self' ∧ ArenaExtends self.levels self'.levels ∧
      List.Forall₂ (LevelReads names self'.levels) levels.val (ks.map .param) := by
  unfold term.Universes.param_levels at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok] at h
  have hh := param_levels_loop_spec names _ self _ [] ks (levels, self') hw .nil
    (by simpa using hp) h
  simpa using hh

end Kernel.Proof.Levels
