import Proof.Native.LevelTraceGraph

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- The remaining paired universe arguments of the generated slice zip. -/
def universePairs (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32)
    (core.slice.iter.Iter U32)) : List (U32 × U32) :=
  (iter.fst.slice.val.drop iter.fst.i).zip (iter.snd.slice.val.drop iter.snd.i)

/-- The zip iterator consumes precisely the head of the remaining argument
pairs, or returns none exactly when that list is empty. -/
theorem universePairs_next {iter next : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32)
    (core.slice.iter.Iter U32)} {item}
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter U32)
      (core.iter.traits.iterator.IteratorSliceIter U32) iter = ok (item, next)) :
    match item with
    | none => universePairs iter = []
    | some pair => universePairs iter = pair :: universePairs next := by
  by_cases hleft : iter.fst.i < iter.fst.slice.len
  · by_cases hright : iter.snd.i < iter.snd.slice.len
    · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
        hleft, hright, ↓reduceDIte, bind_ok] at h
      cases Result.ok_injective h
      unfold universePairs
      rw [List.drop_eq_getElem_cons hleft, List.drop_eq_getElem_cons hright]
      rfl
    · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
        hleft, hright, ↓reduceDIte, bind_ok] at h
      cases Result.ok_injective h
      unfold universePairs
      have hd : iter.snd.slice.val.drop iter.snd.i = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using hright)
      rw [hd]
      simp
  · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
      hleft, ↓reduceDIte, bind_ok] at h
    cases Result.ok_injective h
    unfold universePairs
    have hd : iter.fst.slice.val.drop iter.fst.i = [] :=
      List.drop_eq_nil_iff.mpr (by simpa using hleft)
    rw [hd]
    rfl

/-- Successive finite universe-comparison traces. -/
inductive UniverseSequence : native.Match → List (U32 × U32) → native.Match → Prop
  | nil (m) : UniverseSequence m [] m
  | cons {m mid out a b rest} : LevelTrace m a b mid → UniverseSequence mid rest out →
      UniverseSequence m ((a, b) :: rest) out

/-- Successful completion of the generated constant-argument loop supplies
one successful comparison trace per zipped argument, in order. -/
theorem match_expr_loop_sequence (actual expected a us b vs s s1 s2 s3 t e t1 e1 im im1 im2 i nz
    v v1 v2 s4 v3 checkpoint captures capturing hm hm1) : ∀ iter m out,
    native.Match.expr_loop iter m actual expected a us b vs s s1 s2 s3 t e t1 e1 im im1 im2
      i nz v v1 v2 s4 v3 checkpoint captures capturing hm hm1 = ok (Sum.inl out) →
      UniverseSequence m (universePairs iter) out := by
  partial_induct native.Match.expr_loop
  intro rec ih iter m out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have hnext := universePairs_next hn
  cases item with
  | none =>
    cases Result.ok_injective h
    rw [hnext]
    exact .nil _
  | some pair =>
    obtain ⟨⟨success, mid⟩, hc, h⟩ := bind_eq_ok h
    cases success with
    | false => simp at h
    | true =>
      rw [hnext]
      exact .cons (match_level_trace _ _ _ _ hc) (ih _ _ _ h)

/-- A sequence preserves the comparator's immutable inputs. -/
theorem UniverseSequence.frame {m out pairs} (ht : UniverseSequence m pairs out) :
    MatchFrame m out := by
  induction ht with
  | nil => exact .refl _
  | cons head _ ih => exact head.frame.trans ih

/-- A sequence retains all old universe memo entries and records every pair
that was compared, while preserving the expression memo and dependencies. -/
theorem UniverseSequence.memo {m out pairs} (ht : UniverseSequence m pairs out) :
    out.dependencies = m.dependencies ∧ out.expressions = m.expressions ∧
    (∀ p ∈ cacheKeys m.levels, p ∈ cacheKeys out.levels) ∧
    ∀ p ∈ pairs, p ∈ cacheKeys out.levels := by
  induction ht with
  | nil => exact ⟨rfl, rfl, fun _ hp => hp, by simp⟩
  | cons head _ ih =>
    obtain ⟨hd, he, hr, hp⟩ := ih
    refine ⟨hd.trans head.memo.dependencies, he.trans head.memo.expressions,
      fun p hm => hr p (head.memo.retains p hm), ?_⟩
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hr _ head.memo.records
    · exact hp p hm

/-- A sequence preserves the closed local universe graph needed by the next
expression or declaration comparison. -/
theorem UniverseSequence.graph {m out pairs} (ht : UniverseSequence m pairs out)
    (storage : MatchStorage m) {holes} (hg : LevelGraphOpen m holes) : LevelGraphOpen out holes := by
  induction ht with
  | nil => exact hg
  | cons head _ ih => exact ih (storage.frame head.frame) (head.graph storage _ hg)

end Kernel.Proof.Native
