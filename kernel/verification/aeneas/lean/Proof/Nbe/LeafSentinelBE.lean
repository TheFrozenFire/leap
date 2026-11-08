import Proof.Nbe.TableBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- With ROOT's identity substitution, the largest source term handle packs to the table sentinel. -/
theorem leaf_key_sentinel : table.pack nbe.NONE core.num.U32.MAX = ok table.EMPTY := by
  unfold table.pack nbe.NONE table.EMPTY
  simp only [lift, core.convert.num.FromU64U32.from, bind_ok, HShiftLeft.hShiftLeft,
    UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    show (32#i32 : I32).toNat = 32 from rfl,
    show ((32#i32 : I32) : Int) = 32 from rfl, UScalarTy.numBits]
  simp only [show (32 : Int) ≥ 0 by decide, show 32 < 64 by decide, ite_true, bind_ok]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  decide

/-- Sentinel slots carry no evidence in the table invariant. -/
theorem empty_key_not_covered {T : Type} (t : table.Table T) (v : T) :
    ¬ TableHas t table.EMPTY v := fun h => h.2 rfl

/-- A lookup for the sentinel returns an empty slot's filler when that slot is reached. -/
theorem empty_slot_get {T : Type} (t : table.Table T) (mask i : Usize) (v : T)
    (hi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U64 × T)) t.slots i =
      ok (table.EMPTY, v)) :
    table.Table.get_loop t table.EMPTY mask i = ok (some v) := by
  rw [table.Table.get_loop]
  simp [hi]

end Kernel.Proof.Nbe
