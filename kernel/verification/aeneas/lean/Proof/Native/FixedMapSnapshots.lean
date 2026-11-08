import Proof.Native.FixedKeys

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

/-- A fixed map's exact private contents, separated from its allocation
history. Enumeration equality supplies declaration readings as well as lookup
certificates; capacities retain the collection model's admitted choices. -/
structure MapSnapshot (K V S A : Type) (eq : K → K → Bool) where
  state : std.collections.hash.map.HashMap K V S A
  entries : List (K × V)
  enumeration : state.contents.entries = entries

/-- The generated map carried by a checked contents snapshot. -/
@[cbv_opaque] def exposeMap (s : MapSnapshot K V S A eq) :
    std.collections.hash.map.HashMap K V S A := s.state

namespace MapSnapshot

noncomputable section

/-- Exact insertion keeps the raw model's capacity choice and computes only
the finite logical binding list. Replaced bindings are removed in source order. -/
@[cbv_opaque] def insert (s : MapSnapshot K V S A eq) (key : K) (value : V)
    (heq : ∀ a b, eq a b = true ↔ a = b)
    (h : s.entries.length + 1 ≤ Usize.max) : MapSnapshot K V S A eq where
  state := putMap s.state key value (by simpa only [s.enumeration] using h)
  entries := (key, value) :: s.entries.filter (fun p => !eq p.1 key)
  enumeration := by
    change (s.state.contents.put key value).entries = _
    rw [put_entries_eq eq heq, s.enumeration]

/-- The snapshot exposes the complete insertion result's finite enumeration. -/
@[cbv_eval] theorem insert_entries (s : MapSnapshot K V S A eq) (key : K) (value : V)
    (heq : ∀ a b, eq a b = true ↔ a = b)
    (h : s.entries.length + 1 ≤ Usize.max) :
    (s.insert key value heq h).entries =
      (key, value) :: s.entries.filter (fun p => !eq p.1 key) := rfl

/-- The exposed private map has exactly the snapshot's checked enumeration. -/
theorem expose_entries (s : MapSnapshot K V S A eq) :
    (exposeMap s).contents.entries = s.entries := s.enumeration

/-- A checked map snapshot answers logical lookups without reducing its
allocation history or the retained raw map update expressions. -/
theorem lookup (s : MapSnapshot K V S A eq)
    (heq : ∀ a b, eq a b = true ↔ a = b) (key : K) :
    (exposeMap s).contents.lookup key =
      (s.entries.find? (fun p => eq p.1 key)).map Prod.snd := by
  rw [lookup_eq eq heq, expose_entries]

/-- Successful generated insertion is the exact snapshot update, including
the previous binding and the raw map's allocation choice. -/
theorem insert_eq {K V S A H : Type} {eq : K → K → Bool}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heqK : Model.EqSpec eqK)
    (heq : ∀ a b, eq a b = true ↔ a = b)
    (s : MapSnapshot K V S A eq) (key : K) (value : V)
    (h : s.entries.length + 1 ≤ Usize.max) :
    std.collections.hash.map.HashMap.insert eqK hashK build (exposeMap s) key value =
      ok ((s.entries.find? (fun p => eq p.1 key)).map Prod.snd,
        exposeMap (s.insert key value heq h)) := by
  rw [map_insert_eq heqK _ _ _ (by simpa only [exposeMap, s.enumeration] using h),
    s.lookup heq]
  rfl

/-- The generated borrowed lookup uses the checked finite enumeration. -/
theorem get_eq {K V S A H : Type} {eq : K → K → Bool}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heqK : Model.EqSpec eqK)
    (heq : ∀ a b, eq a b = true ↔ a = b)
    (s : MapSnapshot K V S A eq) (key : K) :
    std.collections.hash.map.HashMap.get eqK hashK build
      (core.borrow.Borrow.Blanket K) hashK eqK (exposeMap s) key =
      ok ((s.entries.find? (fun p => eq p.1 key)).map Prod.snd) := by
  rw [Terms.map_get_lookup heqK, s.lookup heq]

end
end MapSnapshot
end Kernel.Proof.Native.FixedEval

namespace Kernel.Proof.Native.FixedEval.MapSnapshot

/-- Empty private maps share the generated zero-capacity representation. -/
@[cbv_opaque] def empty (K V S A : Type) (eq : K → K → Bool) : MapSnapshot K V S A eq where
  state := ⟨Model.FiniteMap.empty, 0#usize, by simp [Model.FiniteMap.empty]⟩
  entries := []
  enumeration := rfl

@[cbv_eval] theorem empty_entries (K V S A : Type) (eq : K → K → Bool) :
    (empty K V S A eq).entries = [] := rfl

/-- The native loader's generated empty private map, with a checked finite
contents view and no normalization of future allocation history. -/
@[cbv_eval] theorem u32_default (V : Type) :
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      U32 V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault =
      ok (exposeMap (empty U32 V rustc_hash.FxBuildHasher alloc.alloc.Global u32KeyEq)) := by
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok, lift]
  rfl

noncomputable section

/-- Checked native private-map insertion operates on its finite contents;
its exposed generated state retains every admitted capacity choice. -/
@[cbv_eval] theorem u32_insert (V : Type)
    (s : MapSnapshot U32 V rustc_hash.FxBuildHasher alloc.alloc.Global u32KeyEq)
    (key : U32) (value : V) :
    std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (exposeMap s) key value =
      if h : s.entries.length + 1 ≤ 4294967295 then
        ok ((s.entries.find? (fun p => u32KeyEq p.1 key)).map Prod.snd,
          exposeMap (s.insert key value u32KeyEq_lawful (portable_bound h)))
      else std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (exposeMap s) key value := by
  split
  · exact s.insert_eq Terms.u32_eq_spec u32KeyEq_lawful key value _
  · rfl

/-- The loader and matcher retrieve exactly the snapshot's private bindings. -/
@[cbv_eval] theorem u32_lookup (V : Type)
    (s : MapSnapshot U32 V rustc_hash.FxBuildHasher alloc.alloc.Global u32KeyEq) (key : U32) :
    (exposeMap s).contents.lookup key =
      (s.entries.find? (fun p => u32KeyEq p.1 key)).map Prod.snd := s.lookup u32KeyEq_lawful key

end
end Kernel.Proof.Native.FixedEval.MapSnapshot
