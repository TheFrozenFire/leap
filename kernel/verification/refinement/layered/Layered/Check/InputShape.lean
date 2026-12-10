import Layered.Check.MapSpec
import Layered.Check.InputPrefix

/-!
# Unpacked storage of an input

Which of an input's tables have no packed flat backing, insertion keeps a map unpacked, and the pure lookup of a fingerprint cache.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Check

theorem map_insert_flat {K V : Type} {P : storage.PageRecord (K × V)}
    {hH : core.hash.Hash K} {hE : core.cmp.Eq K} {hSH : storage.StableHash K}
    {hC : core.clone.Clone K} {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert hH hE hSH hC P m k v = Result.ok m') :
    m'.flat = m.flat := by
  unfold storage.Map.insert at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr m1 =>
    cases Result.ok_injective h
    cases h1 : core.option.Option.is_none m.flat <;>
      cases h2 : core.option.Option.is_none m.undo <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs
    · cases Result.ok_injective hs
    · cases Result.ok_injective hs
    · cases Result.ok_injective hs
    · obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      cases Sum.inr.inj (Result.ok_injective hs)
      rfl
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases u with
    | none => cases Result.ok_injective h; rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl
/-- Pure lookup in a `U32 → U128` `FxHashMap`. -/
def fxGetU32 (m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : U32) : Option U128 :=
  (m.contents.entries.find? (fun p => decide (p.1 = k))).map Prod.snd

/-- Inserting at a vacant entry keeps a map's flat table. -/
theorem map_entry_vacant_flat {K V : Type} {P : storage.PageRecord (K × V)} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {CV : core.clone.Clone V} {m : storage.Map K V} {k kk : K} {v : V}
    {ve ve1 ve2 : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = Result.ok ((kk, ve1), wkb))
    (hins : storage.VacantEntry.insert H E S C P ve1 v = Result.ok ve2) :
    (back (.Vacant (wkb ve2))).flat = m.flat := by
  sorry

/-- Returning an occupied entry keeps a map's flat table. -/
theorem map_entry_occupied_flat {K V : Type} {P : storage.PageRecord (K × V)} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {CV : core.clone.Clone V} {m : storage.Map K V}
    {k : K} {x : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Occupied x, back)) :
    (back (.Occupied x)).flat = m.flat := by
  sorry

end Layered.Check
