import Proof.Reader.TableLookups
import Proof.Levels.Polynomial
import Kernel.Funs
import Aeneas.Std.Scalar.EqOrd


open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec Classical

noncomputable section

/-- A successful freshness probe identifies the next dense index and excludes every sparse binding. -/
theorem index_fresh_result {m : parse.IndexMap} {n : U64}
    (h : parse.IndexMap.fresh m n = ok (some ())) :
    m.sparse.contents.entries = [] ∧ n.val = m.dense.val.length := by
  unfold parse.IndexMap.fresh at h
  simp only [std.collections.hash.map.HashMap.is_empty, bind_ok,
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar] at h
  split at h
  · rename_i he
    split at h
    · rename_i hb
      have hc := UScalar.cast_inBounds_spec .Usize n hb
      simp only [lift, spec_ok] at hc
      simp only [bind_ok, core.result.Result.ok, core.bool.Bool.then_some] at h
      split at h
      · rename_i hn
        refine ⟨by simpa using he, ?_⟩
        have hv := congrArg (fun x : Usize => x.val) (of_decide_eq_true hn)
        scalar_tac
      · simp at h
    · simp [bind_ok, core.result.Result.ok, core.bool.Bool.then_some] at h
  · simp [core.bool.Bool.then_some] at h

/-- Fresh dense insertion installs exactly the requested export index and preserves every other generated binding. -/
theorem index_fresh_push {m : parse.IndexMap} {n : U64} {id : U32}
    {dense : alloc.vec.Vec U32}
    (hf : parse.IndexMap.fresh m n = ok (some ()))
    (hp : alloc.vec.Vec.push m.dense id = ok dense) (ix : ingest.Index) :
    indexLookup { m with dense := dense } ix =
      if ix = .Small n then some id else indexLookup m ix := by
  obtain ⟨hs, hn⟩ := index_fresh_result hf
  have hd := Levels.vec_push_val hp
  have hempty (q : ingest.Index) : m.sparse.contents.lookup q = none := by
    simp [Model.FiniteMap.lookup, hs]
  cases ix with
  | Big b => simp [indexLookup, hempty]
  | Small k =>
    by_cases hk : k = n
    · subst k
      simp [indexLookup, hd, hn, hempty]
    · have hval : k.val ≠ m.dense.val.length := by
        intro he
        apply hk
        apply UScalar.eq_of_val_eq
        exact he.trans hn.symm
      simp only [indexLookup, hd, hempty, Option.or_none, ingest.Index.Small.injEq,
        hk, ↓reduceIte, List.getElem?_append]
      split
      · rfl
      · have hne : k.val - m.dense.val.length ≠ 0 := by omega
        simp [hne, List.getElem?_eq_none_iff.mpr (by omega : m.dense.val.length ≤ k.val)]

/-- A fresh dense insertion has complete mathematical coverage at its new source index. -/
theorem index_fresh_push_resolves {m : parse.IndexMap} {n : U64} {id : U32}
    {dense : alloc.vec.Vec U32}
    (hf : parse.IndexMap.fresh m n = ok (some ()))
    (hp : alloc.vec.Vec.push m.dense id = ok dense) :
    IndexResolves { m with dense := dense } n.val id := by
  refine ⟨.Small n, .small, ?_⟩
  simp [index_get_eq, index_fresh_push hf hp]

end

end Kernel.Proof.Reader
