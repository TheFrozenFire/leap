import Proof.Native.Names

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

private noncomputable def sourceNameAll (iter) (m : native.Match) :=
  StdModel.all (StdModel.zipIterator
    (core.iter.traits.iterator.IteratorSliceIter U32)
    (core.iter.traits.iterator.IteratorSliceIter U32))
    native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool iter m

/-- Name-list iteration depends on the two environments, independently of term storage. -/
theorem name_all_terms (t : term.Terms) : ∀ iter m out,
    StdModel.all (StdModel.zipIterator
      (core.iter.traits.iterator.IteratorSliceIter U32)
      (core.iter.traits.iterator.IteratorSliceIter U32))
      native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool
      iter m = ok out →
    sourceNameAll iter {m with actual := t} = ok out := by
  partial_induct StdModel.all
  intro rec ih iter m out h
  unfold sourceNameAll
  rw [StdModel.all]
  dsimp only at h ⊢
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  rw [hn]
  simp only [bind_ok]
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some pair =>
    simp only [native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool,
      native.Match.names.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2U32Shared3U32Bool.call_mut,
      native.Match.name] at h ⊢
    obtain ⟨⟨yes, m'⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨value, hv, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    rw [hv]
    simp only [bind_ok]
    cases yes with
    | false => cases Result.ok_injective h; rfl
    | true => exact ih next m out h

/-- Name-list comparisons retain both their verdict and mutable memo state when the term store changes. -/
theorem match_names_terms {m : native.Match} {a b : Slice U32} {out} (t : term.Terms)
    (h : native.Match.names m a b = ok out) :
    native.Match.names {m with actual := t} a b = ok (out.1, {out.2 with actual := t}) := by
  unfold native.Match.names at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i heq
    simp only [heq, ↓reduceIte, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h ⊢
    obtain ⟨⟨yes, state⟩, hall, h⟩ := bind_eq_ok h
    have replay := name_all_terms t _ _ _ hall
    unfold sourceNameAll at replay
    change (do let (yes, _) ← sourceNameAll _ {m with actual := t}; ok (yes, {m with actual := t})) = _
    rw [name_all_terms t _ _ _ hall]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
    cases Result.ok_injective h
    simp
  · rename_i heq
    simp only [heq, ↓reduceIte] at h ⊢
    cases Result.ok_injective h
    rfl

end Kernel.Proof.Native
