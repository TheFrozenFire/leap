import Proof.Native.UniverseSequence

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Successful structural comparison of every pair in a name-list zip. -/
def NamesCompared (m : native.Match) (xs ys : List U32) : Prop :=
  xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, native.Match.name m p.1 p.2 = ok true

private theorem name_all_pairs : ∀ iter m out,
    StdModel.all (StdModel.zipIterator
      (core.iter.traits.iterator.IteratorSliceIter U32)
      (core.iter.traits.iterator.IteratorSliceIter U32))
      native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool
      iter m = ok (true, out) →
    ∀ p ∈ universePairs iter, native.Match.name m p.1 p.2 = ok true := by
  partial_induct StdModel.all
  intro rec ih iter m out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have hnext := universePairs_next hn
  cases item with
  | none => rw [hnext]; simp
  | some pair =>
    simp only [native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool,
      native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool.call_mut] at h
    obtain ⟨⟨yes, m'⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨value, hv, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    cases yes with
    | false => simp at h
    | true =>
      try simp only [↓reduceIte] at h
      have hs := ih next m out h
      rw [hnext]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hv
      · exact hs p hp

/-- The generated name-list test preserves the matcher and compares the full
lists, independently of the two environments' arena indices. -/
theorem match_names_compared {m out : native.Match} {a b : Slice U32}
    (h : native.Match.names m a b = ok (true, out)) :
    out = m ∧ NamesCompared m a.val b.val := by
  unfold native.Match.names at h
  dsimp only at h
  split at h
  · rename_i hlen
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok] at h
    obtain ⟨⟨yes, iter⟩, hall, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨rfl, ?_, ?_⟩
    · scalar_tac
    · simpa only [universePairs, List.drop_zero] using name_all_pairs _ _ _ hall
  · simp at h

/-- Every returning name-list comparison leaves the matcher unchanged. -/
theorem match_names_state {m : native.Match} {a b : Slice U32} {result}
    (h : native.Match.names m a b = ok result) : result.2 = m := by
  unfold native.Match.names at h
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  | split at h
  | (guard_cursor_bind h
     have hs := bind_eq_ok h
     clear h
     obtain ⟨value, hr, h⟩ := hs)
  all_goals cases Result.ok_injective h; rfl

/-- Pointwise structural name tests equate the mathematical lists. -/
theorem NamesCompared.reads {m : native.Match} {xs ys : List U32} {As Bs : List ConLeche.Name}
    (h : NamesCompared m xs ys)
    (hw : Spec.ArenaWF m.env.name_keys) (hw' : Spec.ArenaWF m.reference.input.env.name_keys)
    (ha : List.Forall₂ (Spec.CNameReads m.env) xs As)
    (hb : List.Forall₂ (Spec.CNameReads m.reference.input.env) ys Bs) : As = Bs := by
  rcases h with ⟨hlen, hn⟩
  induction ha generalizing ys Bs with
  | nil => cases hb <;> simp_all
  | @cons a A xs As head tail ih =>
    cases hb with
    | nil => simp at hlen
    | @cons b B ys Bs head' tail' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact congrArg₂ List.cons (match_name_reads hw hw' head head' (hn (a, b) (by simp)))
        (ih tail' hlen (fun p hp => hn p (by simp [hp])))

end Kernel.Proof.Native
