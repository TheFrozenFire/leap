import Layered.Check.HasOcc
import Layered.Check.Iter

/-!
# A Constructor's Written Result

`inductive::ind_app` (`inductive.rs:206-232`) reads a written application as one of the block's
types at the block's levels, applied to the given parameters and then to indices free of the block's
types (ideas/inductive-admission.md §4).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- `inductive::ind_app` (`inductive.rs:206-232`): an accepted read of `e` as the block type
`inds[i]` gives the decoded head, levels and arity, the parameter arguments are the given parameter
handles, and the index arguments, which it returns, have no occurrence of the block's types. -/
private theorem forall2_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {y : β}, List.Forall₂ R xs ys → y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, _, .nil, h => by cases h
  | _, _, _, .cons hr hrest, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨x, hx, hrx⟩ := forall2_mem_right hrest h
      exact ⟨x, .tail _ hx, hrx⟩

private theorem slice_index_from {s s' : Slice U32} {k : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s { start := k } =
      Result.ok s') : s'.val = s.val.drop k.val := by
  simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h; simp [Slice.drop]
  · simp at h

theorem ind_app_some {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {i : Usize} {idxs : alloc.vec.Vec U32} {raw : RawTerm}
    (hw : TermStoreWF ck.en.t.scope) (hr : RawTermDenotes (termCell ck.en.t.scope) e raw)
    (h : inductive.ind_app ck e inds params levels = Result.ok (some (i, idxs), ck')) :
    ck' = ck ∧ ∃ ind, inds.val[i.val]? = some ind ∧
      (RawTerm.spine raw).1 = .const ind.d.name levels.val ∧
      (RawTerm.spine raw).2.length = params.val.length + ind.indices.val ∧
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) params.val
        ((RawTerm.spine raw).2.take params.val.length) ∧
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) idxs.val
        ((RawTerm.spine raw).2.drop params.val.length) ∧
      ∃ ns : Slice U32, ns.val = inds.val.map (·.d.name) ∧
        ∀ r ∈ (RawTerm.spine raw).2.drop params.val.length,
          ¬ Occ ns.val
            (inductive.literal_has_occ ck.en.env (Array.to_slice term.NAT_LITERAL_NAMES) ns = Result.ok true)
            (inductive.literal_has_occ ck.en.env (Array.to_slice term.STRING_LITERAL_NAMES) ns
              = Result.ok true) r := by
  sorry

#print axioms ind_app_some

end Layered.Check
