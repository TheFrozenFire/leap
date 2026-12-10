import Layered.Session.Transactions
import Layered.Check.MapFlat

/-!
# Idle maps and views across a rollback

Rolling back an idle map or idle module views to a checkpoint taken outside any module drops one empty checkpoint frame.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Rolling back idle views -/

/-- A finite map whose lookups all fail has no entries. -/
theorem fm_entries_nil {K V : Type} [DecidableEq K] {c : KernelModel.FiniteMap K V} (h : ∀ k, fmLook c k = none) :
    c.entries = [] := by
  cases hc : c.entries with
  | nil => rfl
  | cons p ps =>
    have := h p.1
    simp [fmLook, hc] at this

theorem MapIdle.rollback {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 m = Result.ok m') : MapIdle m' k := by
  sorry

theorem owner_rollback_idle {o o' : storage.packed.OwnerMap} {u : storage.packed.OwnerUndo} {k : Nat}
    (hu : o.undo = some u) (he : u.entries.val = []) (hc : u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize))
    (h : storage.packed.OwnerMap.rollback o = Result.ok o') :
    o'.base = o.base ∧ o'.«local» = o.«local» ∧ o'.len = 0#usize ∧
      match o'.undo with
      | none => k = 0
      | some u' => 0 < k ∧ u'.entries.val = [] ∧ u'.checkpoints.val = List.replicate k (0#usize, 0#usize) := by
  unfold storage.packed.OwnerMap.rollback at h
  rw [hu] at h
  simp only at h
  obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho1⟩ := vec_pop_last hp
  rw [hc, List.replicate_succ', List.getLast?_concat] at ho1
  rw [hc, List.replicate_succ', List.dropLast_concat] at hv
  subst ho1
  obtain ⟨⟨mk, oldLen⟩, hexp, h⟩ := bind_eq_ok h
  simp only [core.option.Option.expect, ofOption] at hexp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hexp).symm
  obtain ⟨⟨hm, ou⟩, hl, h⟩ := bind_eq_ok h
  rw [storage.packed.OwnerMap.rollback_loop.eq_def] at hl
  simp only [alloc.vec.Vec.len, he] at hl
  have hlt : ¬ (Usize.ofNatCore ([] : List (U32 × Option (U32 × U32))).length (by simp) > 0#usize) := by
    simp
  simp only [List.length_nil] at hl
  split at hl
  · rename_i hgt; exact absurd hgt (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      exact hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_, he, hv⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      omega

/-- Rolling back idle views to a mark outside any module drops one empty checkpoint. -/
theorem ViewsIdle.rollback {inp : parse.Input} {k : Nat} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.rollback inp.views t ev mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  sorry

end Layered.Session
