import Proof.Native.FixedReduction
import Proof.Native.FixedKeys
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

/-- Comparing fixed byte slices needs only their element lists; the dependent
length representation and bound proofs do not enter string equality. -/
@[cbv_eval] theorem slice_eq {α : Type _} (a b : Slice α) :
    (a = b) = (a.val = b.val) := propext (Slice.eq_iff a b)

@[cbv_eval] theorem str_eq (a b : Str) :
    (a = b) = (a.val = b.val) := propext (Slice.eq_iff a b)

/-- Every decision procedure for string equality agrees with the computable
byte-list decision, including the model's classical procedure. -/
@[cbv_eval] theorem str_decide (a b : Str) [Decidable (a = b)] :
    decide (a = b) = decide (a.val = b.val) := by
  by_cases h : a = b
  · subst b
    simp
  · have hn : a.val ≠ b.val := fun hv => h ((Slice.eq_iff a b).mpr hv)
    simp [h, hn]

open Lean Meta Sym Sym.Simp in
/-- Normalize equality decisions before the generic evaluator chooses a
classical decision procedure for the model's dependent string slices. -/
cbv_simproc ↓ stringDecision (@decide (@Eq _ _ _) _) := fun e => do
  let args := e.getAppArgs
  let eqArgs := args[0]!.getAppArgs
  unless ← Lean.Meta.isDefEq eqArgs[0]! (mkConst ``Str) do return .rfl
  let a := eqArgs[1]!
  let b := eqArgs[2]!
  let proof := mkAppN (mkConst ``str_decide) #[a, b, args[1]!]
  let rhs := (← Lean.Meta.Sym.inferType proof).getAppArgs[2]!
  return .step rhs proof

/-- Finite list equality reduces structurally even when the model selected
classical decidability for the enclosing proposition. -/
@[cbv_eval] theorem list_nil_cons_eq {α : Type _} (x : α) (xs : List α) :
    (([] : List α) = x :: xs) = False := by simp

@[cbv_eval] theorem list_cons_nil_eq {α : Type _} (x : α) (xs : List α) :
    (x :: xs = ([] : List α)) = False := by simp

@[cbv_eval] theorem list_cons_cons_eq {α : Type _} (x y : α) (xs ys : List α) :
    (x :: xs = y :: ys) = (x = y ∧ xs = ys) := by simp

@[cbv_eval] theorem list_nil_nil_eq {α : Type _} :
    (([] : List α) = []) = True := by simp

/-- The model's string comparison is decided by its finite byte sequence. -/
@[cbv_eval] theorem str_compare_eval (a b : Str) :
    Str.Insts.CoreCmpPartialEqStr.eq a b = ok (decide (a.val = b.val)) := by
  classical
  unfold Str.Insts.CoreCmpPartialEqStr.eq
  by_cases h : a = b
  · subst b
    simp
  · have hn : a.val ≠ b.val := fun hv => h ((Slice.eq_iff a b).mpr hv)
    simp [h, hn]

/-- Borrowed and owned JSON field names use the same finite byte comparison. -/
@[cbv_eval] theorem cow_compare_eval (c : alloc.borrow.Cow Str String) (bytes : Str) :
    alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq c bytes = (do
      let encoded ← match c with
        | .Borrowed b => ok b
        | .Owned s => StdModel.strOfString s
      ok (decide (encoded.val = bytes.val))) := by
  classical
  unfold alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq
  apply congrArg (fun f => Aeneas.Std.bind _ f)
  funext encoded
  exact congrArg Result.ok (str_decide encoded bytes)

@[cbv_eval] theorem scalar_beq {ty : UScalarTy} (a b : UScalar ty) :
    (a == b) = decide (a.val = b.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, UScalar.eq_equiv]

/-- Unsigned division reduces through natural-number values without unfolding
architecture-dependent bit-vector representations. -/
@[cbv_eval] theorem div_eval {ty : UScalarTy} (x y : UScalar ty) :
    UScalar.div x y = if _h : y.val ≠ 0 then
      ok (UScalar.ofNatCore (x.val / y.val)
        (lt_of_le_of_lt (Nat.div_le_self _ _) x.hBounds))
    else UScalar.div x y := by
  split
  · rename_i h
    obtain ⟨z, hz, hv⟩ := UScalar.div_spec x h
    change UScalar.div x y = ok z at hz
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    simpa only [UScalar.ofNatCore_val_eq] using hv
  · rfl

/-- Fixed scalar conversions use the common lower bound of supported widths. -/
@[cbv_eval] theorem tryFrom_eval {src : UScalarTy} (dest : UScalarTy) (x : UScalar src) :
    core.num.tryFromUScalar dest x = if _h : x.val ≤ UScalar.cMax dest then
      ok (.Ok (UScalar.cast dest x)) else core.num.tryFromUScalar dest x := by
  split
  · rename_i h
    have hb := UScalar.bound_suffices dest x.val h
    have hm : x.val ≤ UScalar.max dest := by
      simp only [UScalar.max]
      omega
    simp only [core.num.tryFromUScalar, hm, ↓reduceIte]
  · rfl

/-- Generated name-key equality agrees with its computable structural decision. -/
@[cbv_eval] theorem name_compare_eval (a b : env.NameKey) :
    env.NameKey.Insts.CoreCmpPartialEqNameKey.eq a b = ok (nameKeyEq a b) := by
  rw [show env.NameKey.Insts.CoreCmpPartialEqNameKey.eq a b =
    ok (@decide (a = b) (Classical.propDecidable _)) from Reader.name_key_eq_spec a b]
  apply congrArg Result.ok
  exact decide_eq_decide.mpr Iff.rfl

/-- Fixed display-map insertion uses the lawful reader equality and exposes
only checked finite contents, retaining the exact capacity choice. -/
@[cbv_eval] theorem display_insert_eval {V S A H : Type}
    (hash : core.hash.Hash Str) (build : core.hash.BuildHasher S H)
    (m : std.collections.hash.map.HashMap Str V S A) (key : Str) (value : V) :
    std.collections.hash.map.HashMap.insert
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      hash build m key value =
      if h : m.contents.entries.length + 1 ≤ 4294967295 then
        ok (m.contents.lookup key, putMap m key value (portable_bound h))
      else std.collections.hash.map.HashMap.insert
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        hash build m key value := by
  split
  · exact map_insert_eq Reader.display_eq_spec _ _ _ _
  · rfl

/-- A bounded range step has the exact checked scalar sum on every supported
pointer width. This rule keeps the parser's iterator bounds computable. -/
@[cbv_eval] theorem forward_checked_eval {ty : UScalarTy} (start : UScalar ty) (count : Usize) :
    core.iter.range.UScalarStep.forward_checked start count =
      if h : start.val + count.val ≤ UScalar.cMax ty then
        ok (some (UScalar.ofNatCore (start.val + count.val)
          (UScalar.bound_suffices _ _ h)))
      else core.iter.range.UScalarStep.forward_checked start count := by
  split
  · rename_i h
    have hb := UScalar.bound_suffices ty (start.val + count.val) h
    have hm : start.val + count.val ≤ UScalar.max ty := by
      simp only [UScalar.max]
      omega
    simp only [core.iter.range.UScalarStep.forward_checked, hm, ↓reduceDIte]
  · rfl

/-- Small fixed strings satisfy the allocation bound on both pointer widths. -/
@[cbv_eval] theorem string_capacity_eval (n : Usize) :
    alloc.string.String.with_capacity n =
      if n.val ≤ 2147483647 then ok "" else alloc.string.String.with_capacity n := by
  split
  · rename_i hn
    have hb : (2147483647 : Nat) ≤ Isize.max.toNat := by scalar_tac
    simp only [alloc.string.String.with_capacity, le_trans hn hb, ↓reduceIte]
  · rfl

end Kernel.Proof.Native.FixedEval
