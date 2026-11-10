import Proof.Native.Matching
import Proof.Native.BoundReadings
import ConLeche.Kernel.Level

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- A fresh parameter comparison accepts the first declared parameter of each
declaration, irrespective of the two parameters' structural names. -/
theorem match_level_first_param {m : native.Match} {actual expected a b : U32} {hs}
    (hnew : std.collections.hash.set.HashSet.insert
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.levels
      (actual, expected) = ok (true, hs))
    (ha : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.actual.u.levels
      (UScalar.cast .Usize actual) = ok (.Param a))
    (hb : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.reference.input.t.u.levels
      (UScalar.cast .Usize expected) = ok (.Param b))
    (hp : m.params.val = [a]) (hq : m.reference_params.val = [b]) :
    native.Match.level m actual expected = ok (true, {m with levels := hs}) := by
  have hp' : m.params = Slice.from [a] (by simp; scalar_tac) :=
    Slice.ext _ _ (by simpa using hp)
  have hq' : m.reference_params = Slice.from [b] (by simp; scalar_tac) :=
    Slice.ext _ _ (by simpa using hq)
  unfold native.Match.level
  simp only [hnew, bind_ok, lift, ha, hb]
  simp only [core.slice.Slice.iter, bind_ok,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,
    StdModel.position]
  rw [StdModel.positionLoop, StdModel.positionLoop]
  simp [core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
    Slice.len, hp', hq', lift,
    native.Match.level.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool,
    native.Match.level.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut,
    native.Match.level.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool,
    native.Match.level.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool.call_mut,
    core.cmp.impls.PartialEqU32.eq]

/-- Hint erasure alone distinguishes two declarations whose only difference is
the name of their bound universe parameter. The matcher accepts corresponding
parameter positions, so its package reading must bind these names. -/
theorem readingEq_distinguishes_parameter_names (nm u v : ConLeche.Name)
    (hne : u ≠ v) :
    ¬ ReadingEq (.axiomInfo ⟨nm, [u], .sort (.param u)⟩)
      (.axiomInfo ⟨nm, [v], .sort (.param v)⟩) := by
  intro h
  have hs := congrArg ConLeche.ConstantVal.levelParams h.signature
  exact hne (List.singleton_inj.mp hs)

end Kernel.Proof.Native
