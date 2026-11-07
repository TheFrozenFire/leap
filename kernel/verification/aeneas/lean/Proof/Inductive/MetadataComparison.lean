import Proof.Inductive.NodeEquality

open Aeneas Aeneas.Std Result WP Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A negative vector-versus-slice inequality verdict certifies exact ordered equality of name handles. -/
theorem recursor_group_eq {actual : alloc.vec.Vec U32} {expected : Slice U32}
    (h : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne alloc.alloc.Global
      core.cmp.PartialEqU32 actual expected = ok false) : actual.val = expected.val := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne at h
  obtain ⟨equal, he, h⟩ := bind_eq_ok h
  have equalTrue : equal = true := by cases equal <;> simp_all
  subst equal
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 actual.slice expected
    (by intro x y; simp [core.cmp.impls.PartialEqU32.ne, spec_ok])
  have he : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 actual.slice expected = ok true := by
    simpa [StdModel.sliceEq, core.slice.cmp.PartialEqSlice.eq,
      core.cmp.impls.PartialEqU32.eq, liftFun2, lift, bind_ok,
      alloc.vec.Vec.length, Slice.length, alloc.vec.Vec.val, UScalar.eq_equiv] using he
  rw [he] at hs
  have hs : actual.slice = expected := by simpa only [spec_ok, true_iff] using hs
  exact congrArg Slice.val hs

/-- The recursor metadata tuple comparison certifies all four argument counts and the K-like flag. -/
theorem recursor_counts_eq {ap ai am an ep ei em en : Usize} {ak ek : Bool}
    (h : TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqBool)
      (ap, ai, am, an, ak) (ep, ei, em, en, ek) = ok false) :
    ap = ep ∧ ai = ei ∧ am = em ∧ an = en ∧ ak = ek := by
  simp only [TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne,
    core.cmp.PartialEqShared, core.cmp.PartialEqUsize, core.cmp.PartialEqBool,
    core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, core.cmp.impls.PartialEqUsize.ne, core.cmp.impls.PartialEqBool.eq,
    liftFun2, lift, bind_ok] at h
  repeat' split at h
  all_goals simp_all
  exact ⟨UScalar.eq_of_val_eq ‹_›, UScalar.eq_of_val_eq ‹_›,
    UScalar.eq_of_val_eq ‹_›, UScalar.eq_of_val_eq ‹_›⟩

end Kernel.Proof.Inductive
