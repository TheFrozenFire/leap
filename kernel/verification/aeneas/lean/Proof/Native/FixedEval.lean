import Kernel.FunsExternal
import Lean.Elab.Tactic.Cbv

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

noncomputable section

/-- The capacity chosen by the exact collection model, kept separate from the
computable contents of a fixed reference map. It retains every admitted Rust
allocation choice, including the choice to retain an existing capacity. -/
@[cbv_opaque] def capacity (m : std.collections.hash.map.HashMap K V S A)
    (c : Model.FiniteMap K V) (h : c.entries.length ≤ Usize.max) : Usize :=
  if c.entries.length ≤ m.capacityValue.val then m.capacityValue
  else Model.mapCapacity m m.capacityValue c.entries.length h

theorem capacity_bound (m : std.collections.hash.map.HashMap K V S A)
    (c : Model.FiniteMap K V) (h : c.entries.length ≤ Usize.max) :
    c.entries.length ≤ (capacity m c h).val := by
  unfold capacity
  split
  · assumption
  · exact (Model.mapCapacity_bound _ _ _ _).1

/-- A contents update with the original model's capacity choice. -/
def updated (m : std.collections.hash.map.HashMap K V S A)
    (c : Model.FiniteMap K V) (h : c.entries.length ≤ Usize.max) :
    std.collections.hash.map.HashMap K V S A :=
  ⟨c, capacity m c h, capacity_bound m c h⟩

theorem withContents_eq (m : std.collections.hash.map.HashMap K V S A)
    (c : Model.FiniteMap K V) (h : c.entries.length ≤ Usize.max) :
    Model.withContents m c = ok (updated m c h) := by
  unfold Model.withContents updated capacity
  split
  · rfl
  · rfl

/-- A portable finite bound sufficient for fixed reference maps. -/
theorem portable_bound {n : Nat} (h : n ≤ 4294967295) : n ≤ Usize.max := by
  scalar_tac

/-- Checked evaluation of small map updates exposes their contents while
retaining the opaque allocation choice in the capacity field. -/
@[cbv_eval] theorem withContents_eval (m : std.collections.hash.map.HashMap K V S A)
    (c : Model.FiniteMap K V) :
    Model.withContents m c =
      if h : c.entries.length ≤ 4294967295 then
        ok (updated m c (portable_bound h))
      else Model.withContents m c := by
  split
  · exact withContents_eq _ _ _
  · rfl

/-- Checked scalar construction uses the architecture-independent lower bound
on the scalar width. The general overflow behavior remains the scalar model's. -/
@[cbv_eval] theorem tryMk_eval (ty : UScalarTy) (n : Nat) :
    UScalar.tryMk ty n =
      if h : n ≤ UScalar.cMax ty then
        ok (UScalar.ofNatCore n (UScalar.bound_suffices ty n h))
      else UScalar.tryMk ty n := by
  split
  · rename_i h
    have hb := UScalar.bound_suffices ty n h
    simp [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, hb, Result.ofOption]
  · rfl

@[cbv_eval] theorem scalar_eq {ty : UScalarTy} (a b : UScalar ty) :
    (a = b) = (a.val = b.val) := propext (UScalar.eq_equiv a b)

@[cbv_eval] theorem scalar_mk_val {ty : UScalarTy} (bits : BitVec ty.numBits) :
    (UScalar.mk bits).val = bits.toNat := rfl

@[cbv_eval] theorem vec_from_slice {α : Type _} (xs : List α) (h : xs.length ≤ Usize.max) :
    (alloc.vec.Vec.from xs h).slice = Slice.from xs h := rfl

@[cbv_eval] theorem usizeMax_eq (n : Nat) :
    (n = Usize.max) = (if n < 4294967295 then False else n = Usize.max) := by
  split
  · apply propext
    have hmax := portable_bound (n := 4294967295) (by decide)
    simp only [iff_false]
    omega
  · rfl

@[cbv_eval] theorem usizeMax_lt (n : Nat) :
    (n < Usize.max) = (if n < 4294967295 then True else n < Usize.max) := by
  split
  · apply propext
    have hmax := portable_bound (n := 4294967295) (by decide)
    simp only [iff_true]
    omega
  · rfl

@[cbv_eval] theorem usizeMax_le (n : Nat) :
    (n ≤ Usize.max) = (if n ≤ 4294967295 then True else n ≤ Usize.max) := by
  split
  · apply propext
    exact iff_true_intro (portable_bound (by assumption))
  · rfl

@[cbv_eval] theorem cast_eval {source : UScalarTy} (dest : UScalarTy) (x : UScalar source) :
    UScalar.cast dest x = if h : x.val ≤ UScalar.cMax dest then
      UScalar.ofNatCore x.val (UScalar.bound_suffices dest x.val h)
    else UScalar.cast dest x := by
  split
  · apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.bound_suffices _ _ (by assumption))
  · rfl

@[cbv_eval] theorem sub_eval {ty : UScalarTy} (x y : UScalar ty) :
    UScalar.sub x y = if x.val < y.val then fail .integerOverflow
      else ok (UScalar.ofNatCore (x.val - y.val)
        (lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)) := by
  unfold UScalar.sub
  split
  · rfl
  · congr 1
    apply UScalar.eq_of_val_eq
    simp only [UScalar.ofNatCore_val_eq]
    change (x.val - y.val) % 2 ^ ty.numBits = x.val - y.val
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)

end

end Kernel.Proof.Native.FixedEval
