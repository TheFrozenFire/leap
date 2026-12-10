import Layered.Check.EnvNames

/-! # The routes a module view reads for a raw spelling key -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem visible_owned {views : parse.views.ModuleViews} {cur owner row n : U32}
    (hCurrent : views.current = some cur)
    (hOwner : storage.packed.OwnerMap.lookup_entry views.owners n = Result.ok (some (owner, row))) :
    parse.views.ModuleViews.visible views n = parse.views.ModuleViews.includes views cur owner := by
  unfold parse.views.ModuleViews.visible storage.packed.OwnerMap.owner
  simp [hCurrent, hOwner, core.option.Option.map,
    storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32.call_once]

private theorem includes_total {views : parse.views.ModuleViews} {cur owner : U32}
    {closure : alloc.vec.Vec U64}
    (hClosure : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
      (UScalar.cast .Usize cur) = Result.ok closure) :
    ∃ b, parse.views.ModuleViews.includes views cur owner = Result.ok b := by
  sorry

theorem visible_total {views : parse.views.ModuleViews} {n : U32}
    (ownerLookup : ∃ entry, storage.packed.OwnerMap.lookup_entry views.owners n = Result.ok entry)
    (hClosure : ∀ cur, views.current = some cur →
      ∃ closure, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
        (UScalar.cast .Usize cur) = Result.ok closure) :
    ∃ b, parse.views.ModuleViews.visible views n = Result.ok b := by
  sorry

/-- The unpacked local map supplies a returning route for any raw key,
including one whose declaration is still absent. -/
theorem visible_constant_total {inp : parse.Input} (hLocal : inp.views.local.flat = none) (n : U32) :
    ∃ dst, parse.views.Input.visible_constant inp n = Result.ok dst := by
  unfold parse.views.Input.visible_constant
  have hLen : ∃ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok len := by
    simp only [storage.Map.impl.len, hLocal, core.option.Option.is_none, Option.isNone,
      ↓reduceIte, std.collections.hash.map.HashMap.len]
    exact ⟨_, rfl⟩
  obtain ⟨_, hLen⟩ := hLen
  rw [hLen, bind_ok]
  split
  · exact ⟨n, rfl⟩
  · unfold storage.Map.get
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32 inp.views.local.local n, bind_ok]
    cases ((inp.views.local.local.contents.entries.find? fun p => decide (id p.1 = n)).map Prod.snd) with
    | none =>
      exact ⟨n, by simp [hLocal, core.option.Option.is_none, core.option.OptionShared0T.copied,
        core.option.Option.unwrap_or]⟩
    | some dst =>
      exact ⟨dst, by simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]⟩

end Layered.Check
