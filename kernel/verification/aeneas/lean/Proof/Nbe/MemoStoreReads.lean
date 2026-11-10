import Proof.Nbe.Reads

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- The value-key equality dictionary implements equality of handles. -/
theorem value_eq_specBT : Kernel.Model.EqSpec nbe.V.Insts.CoreCmpEq := by
  intro a b
  simp [nbe.V.Insts.CoreCmpPartialEqV.eq]

/-- Updating only the type memo preserves every store reading. -/
theorem types_store_extendsBT (R : Rd)
    (types : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global) :
    StoreExtends R ⟨R.names, { R.s with types }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Updating only the checked-type memo preserves every store reading. -/
theorem checked_store_extendsBT (R : Rd)
    (checked : table.Table nbe.V) :
    StoreExtends R ⟨R.names, { R.s with checked }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Updating only the infer table preserves every store reading. -/
theorem inferStoreExtendsBT (R : Rd)
    (infer : table.Table (nbe.V × Std.U32)) :
    StoreExtends R ⟨R.names, { R.s with infer }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Appending slots preserves readings of every existing value. -/
theorem StoreExtends.appendVals (R : Rd) (vals : alloc.vec.Vec nbe.Slot)
    (hold : ∀ (i : Nat) slot, R.s.vals.val[i]? = some slot → vals.val[i]? = some slot) :
    StoreExtends R ⟨R.names, { R.s with vals := vals }, R.environment⟩ := by
  refine ⟨.refl _, .refl _, ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, .refl _⟩
  intro v x hv
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact Option.map_eq_some_iff.mpr ⟨slot, hold _ _ hs, rfl⟩

end Kernel.Proof.Nbe
