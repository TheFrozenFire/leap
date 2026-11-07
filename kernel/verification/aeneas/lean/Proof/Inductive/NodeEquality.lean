import Proof.Terms.NodeEq
import Aeneas.Std.Alloc.Vec

open Aeneas Aeneas.Std Result WP Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem vec_eq {a b : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 a b = ok true) : a = b := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.slice b.slice
    (by intro x y; simp [core.cmp.impls.PartialEqU32.ne, spec_ok])
  have h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 a.slice b.slice = ok true := by
    simpa [core.slice.cmp.PartialEqSlice.eq, alloc.vec.partial_eq.PartialEqVec.eq,
      core.cmp.impls.PartialEqU32.ne, core.cmp.impls.PartialEqU32.eq,
      liftFun2, lift, bind_ok, alloc.vec.Vec.length, Slice.length, alloc.vec.Vec.val, UScalar.eq_equiv] using h
  rw [h] at hs
  simp only [spec_ok, true_iff] at hs
  cases a
  cases b
  cases hs
  rfl

/-- Derived universe-argument equality compares the exact optional level vector. -/
theorem universe_args_eq {a b : expr_ast.universe_args.UniverseArgs}
    (h : expr_ast.universe_args.UniverseArgs.Insts.CoreCmpPartialEqUniverseArgs.eq a b = ok true) : a = b := by
  cases a <;> cases b <;>
    simp only [expr_ast.universe_args.UniverseArgs.Insts.CoreCmpPartialEqUniverseArgs.eq,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      alloc.sync.Arc.eq] at h
  all_goals try {simp_all}
  next a b => exact congrArg some (vec_eq h)

/-- A positive derived node equality verdict identifies the complete node, including levels and literal contents. -/
theorem node_eq {a b : expr_ast.Node}
    (h : expr_ast.Node.Insts.CoreCmpPartialEqNode.eq a b = ok true) : a = b := by
  cases a <;> cases b <;>
    simp [expr_ast.Node.Insts.CoreCmpPartialEqNode.eq, lift,
      core.cmp.impls.PartialEqU32.eq, alloc.sync.Arc.eq,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq,
      num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq] at h
  all_goals repeat' (split at h <;> simp_all)
  all_goals try {exact num_bigint.biguint.BigUint.ext h}
  next n us m vs =>
    have hu := universe_args_eq h
    subst_vars
    rfl

end Kernel.Proof.Inductive
