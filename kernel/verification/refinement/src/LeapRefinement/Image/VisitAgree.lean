module

public import LeapRefinement.Image.WriterAgree

/-!
# The declaration visit is the map's lookups

Under `DeclRowsLookup`, the entries `try_for_each_sorted_uncached` visits have strictly ascending
keys and are the map's lookups, and a key it does not visit is looked up as absent
(`visit_agrees`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement Leap.Refinement.Models

theorem finite_lookup_mem {V : Type} {m : KernelModel.FiniteMap U32 V} {k : U32} {v : V}
    (h : m.lookup k = some v) : (k, v) ∈ m.entries := by
  unfold KernelModel.FiniteMap.lookup at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := List.find?_some hp
  have hm := List.mem_of_find?_eq_some hp
  simp only [decide_eq_true_eq] at hk
  obtain ⟨pk, pv⟩ := p
  simp only at hk; subst hk; exact hm

theorem finite_lookup_some {V : Type} (m : KernelModel.FiniteMap U32 V) (k : U32) (v : V) :
    m.lookup k = some v ↔ (k, v) ∈ m.entries := by
  refine ⟨finite_lookup_mem, fun h => ?_⟩
  cases hl : m.lookup k with
  | none =>
    unfold KernelModel.FiniteMap.lookup at hl
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hl
    have := hl (k, v) h
    simp at this
  | some v' =>
    have hm := finite_lookup_mem hl
    have := List.inj_on_of_nodup_map m.unique hm h rfl
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

theorem finite_lookup_none {V : Type} (m : KernelModel.FiniteMap U32 V) (k : U32) :
    m.lookup k = none ↔ ∀ v, (k, v) ∉ m.entries := by
  constructor
  · intro h v hv
    rw [(finite_lookup_some m k v).mpr hv] at h
    cases h
  · intro h
    cases hl : m.lookup k with
    | none => rfl
    | some v => exact absurd ((finite_lookup_some m k v).mp hl) (h v)

theorem lookup_local {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    {d : Kernel.env.Decl} (h : (k, d) ∈ m.«local».contents.entries) :
    lookupDeclInMap m k = Result.ok (some d) := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [ (finite_lookup_some _ k d).mpr h]
  simp [bind_tc_ok]

theorem lookup_removed {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    (hl : ∀ d, (k, d) ∉ m.«local».contents.entries) (hr : k ∈ m.removed.map.contents.entries.map Prod.fst) :
    lookupDeclInMap m k = Result.ok none := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [ (finite_lookup_none _ k).mpr hl]
  simp only [bind_tc_ok, Std.bind_ok]
  split
  · rfl
  · obtain ⟨⟨k', u⟩, hm, hk⟩ := List.mem_map.mp hr
    simp only at hk; subst hk
    have hs : (m.removed.map.contents.lookup k').isSome = true := by
      rw [(finite_lookup_some _ k' u).mpr hm]; rfl
    erw [hashSet_contains_spec _ _ _ eqSpec_u32]
    rw [hs]
    simp

theorem lookup_noflat {m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)} {k : U32}
    (hl : ∀ d, (k, d) ∉ m.«local».contents.entries) (hf : m.flat = none) :
    lookupDeclInMap m k = Result.ok none := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  erw [hashMap_get_spec _ _ _ eqSpec_u32]
  rw [ (finite_lookup_none _ k).mpr hl]
  simp [hf, core.option.Option.is_none]

end Leap.Image
