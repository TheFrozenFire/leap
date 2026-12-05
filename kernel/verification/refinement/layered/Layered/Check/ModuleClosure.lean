import Layered.Check.ModuleScope
import LeapRefinement.Models.Host

/-! # Exact union of the parent closure words -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val vec_push_val)

namespace Layered.Check

def ClosureHas (closure : Slice U64) (word : Nat) (mask : U64) : Prop :=
  ∃ bits, closure.val[word]? = some bits ∧ bits.bv &&& mask.bv ≠ 0

private theorem closureHas_at_word {closure : Slice U64} {word : Nat} {value mask : U64}
    (h : closure.val[word]? = some value) :
    ClosureHas closure word mask ↔ value.bv &&& mask.bv ≠ 0 := by
  constructor
  · rintro ⟨bits, atWord, bit⟩
    rw [h] at atWord
    cases Option.some.inj atWord
    exact bit
  · exact fun bit => ⟨value, h, bit⟩

private theorem updateClosureHas {before after : Slice U64} {i : Usize} {prev incoming mask : U64}
    (read : Slice.index_usize before i = ok prev)
    (update : Slice.update before i (prev ||| incoming) = ok after) (word : Nat) :
    ClosureHas after word mask ↔
      ClosureHas before word mask ∨ (word = i.val ∧ incoming.bv &&& mask.bv ≠ 0) := by
  obtain ⟨bound, hPrev⟩ := slice_index_val read
  have beforeCell : before.val[i.val]? = some prev := by
    rw [List.getElem?_eq_getElem bound, hPrev]
  have updated : after.val = before.val.set i.val (prev ||| incoming) := by
    unfold Slice.update at update
    rw [beforeCell] at update
    cases Result.ok_injective update
    simp only [Slice.from_val]
  by_cases same : word = i.val
  · subst same
    have afterCell : after.val[i.val]? = some (prev ||| incoming) := by
      rw [updated, List.getElem?_set_self bound]
    rw [closureHas_at_word afterCell, closureHas_at_word beforeCell]
    simp only [true_and]
    change (prev.bv ||| incoming.bv) &&& mask.bv ≠ 0 ↔
      prev.bv &&& mask.bv ≠ 0 ∨ incoming.bv &&& mask.bv ≠ 0
    rw [BitVec.and_or_distrib_right]
    exact (not_congr BitVec.or_eq_zero_iff).trans not_and_or
  · simp [ClosureHas, updated, List.getElem?_set_ne (Ne.symm same), same]

private theorem union_closure_loop_has (imported : Slice U64) (word : Nat) (mask : U64) :
    ∀ (closure after : Slice U64) (i : Usize),
      parse.views.union_closure_loop imported closure i = ok after →
      (ClosureHas after word mask ↔ ClosureHas closure word mask ∨
        (i.val ≤ word ∧ ClosureHas imported word mask)) := by
  partial_induct parse.views.union_closure_loop
  intro loop ih closure after i h
  dsimp only at h
  by_cases more : i < Slice.len imported
  · simp only [more, ↓reduceIte] at h
    obtain ⟨incoming, hIncoming, h⟩ := bind_eq_ok h
    obtain ⟨prev, hPrev, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨next, hNext, h⟩ := bind_eq_ok h
    obtain ⟨bound, hWord⟩ := slice_index_val hIncoming
    have succ := usize_wrapping_succ_val i bound (by scalar_tac)
    rw [ih next after _ h, updateClosureHas hPrev hNext, succ]
    by_cases same : word = i.val
    · subst same
      have importedCell : imported.val[i.val]? = some incoming := by
        rw [List.getElem?_eq_getElem bound, hWord]
      simp [ClosureHas, importedCell]
    · have threshold : i.val + 1 ≤ word ↔ i.val ≤ word := by omega
      simp [same, threshold]
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    have done : imported.val.length ≤ i.val := by
      change ¬ i.val < (Slice.len imported).val at more
      simpa only [Slice.len_val] using Nat.le_of_not_gt more
    have absent : i.val ≤ word → ¬ ClosureHas imported word mask := by
      intro taken
      rw [ClosureHas, List.getElem?_eq_none (done.trans taken)]
      simp
    tauto

/-- A bit occurs in the resulting closure exactly when it occurs in either input closure. -/
theorem union_closure_has {closure imported after : Slice U64}
    (h : parse.views.union_closure closure imported = ok after) (word : Nat) (mask : U64) :
    ClosureHas after word mask ↔ ClosureHas closure word mask ∨ ClosureHas imported word mask := by
  simpa using union_closure_loop_has imported word mask closure after 0#usize h

/-- A successful parent loop visits the imports in order and unions exactly their stored closures. -/
theorem add_module_loop_parents (imports : Slice U32) (views : parse.views.ModuleViews) (moduleIndex : U32) :
    ∀ (closure closure' : alloc.vec.Vec U64) (parents parents' : alloc.vec.Vec U32)
      (i : Usize) (views' : parse.views.ModuleViews),
      parse.views.ModuleViews.add_module_loop imports views moduleIndex closure parents i =
        ok (.inr (views', closure', parents')) →
      ∃ remaining : List (U32 × alloc.vec.Vec U64),
        views' = views ∧
        List.Forall₂ (fun key (ord, bits) =>
          moduleMapGet views.modules key = ok (some ord) ∧
          storage.Base.Insts.CoreOpsIndexIndexUsizeT.index views.closures
            (UScalar.cast .Usize ord) = ok bits) (imports.val.drop i.val) remaining ∧
        parents'.val = parents.val ++ remaining.map Prod.fst ∧
        ∀ word mask, ClosureHas closure'.deref word mask ↔
          ClosureHas closure.deref word mask ∨ ∃ p ∈ remaining, ClosureHas p.2.deref word mask := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih closure closure' parents parents' i views' h
  dsimp only at h
  by_cases more : i < Slice.len imports
  · simp only [more, ↓reduceIte] at h
    obtain ⟨parent, hParent, h⟩ := bind_eq_ok h
    obtain ⟨ordinal, hOrdinal, h⟩ := bind_eq_ok h
    cases ordinal with
    | none =>
      iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some ord =>
      obtain ⟨parents₁, hPush, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨bits, hBits, h⟩ := bind_eq_ok h
      obtain ⟨merged, hUnion, h⟩ := bind_eq_ok h
      obtain ⟨remaining, rfl, hLookup, hParents, hClosure⟩ :=
        ih _ closure' parents₁ parents' _ views' h
      obtain ⟨bound, hKey⟩ := slice_index_val hParent
      have succ := usize_wrapping_succ_val i bound (by scalar_tac)
      refine ⟨(ord, bits) :: remaining, rfl, ?_, ?_, ?_⟩
      · rw [succ] at hLookup
        rw [List.drop_eq_getElem_cons bound, ← hKey]
        exact .cons ⟨hOrdinal, hBits⟩ hLookup
      · rw [hParents, vec_push_val hPush, List.append_assoc]
        rfl
      · intro word mask
        rw [hClosure word mask]
        have hMerge := union_closure_has hUnion word mask
        simp only [ClosureHas, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hMerge ⊢
        rw [hMerge]
        simp only [List.mem_cons]
        aesop
  · simp only [more, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using Sum.inr.inj (Result.ok_injective h)
    have done : imports.val.length ≤ i.val := by
      change ¬ i.val < (Slice.len imports).val at more
      simpa only [Slice.len_val] using Nat.le_of_not_gt more
    refine ⟨[], rfl, ?_, by simp, by simp⟩
    rw [List.drop_eq_nil_of_le done]
    exact .nil

end Layered.Check
