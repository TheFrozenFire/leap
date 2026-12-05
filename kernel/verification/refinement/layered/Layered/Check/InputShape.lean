import Layered.Check.MapSpec

/-!
# Unpacked storage of an input

Which of an input's tables have no packed flat backing, insertion keeps a map unpacked, and the pure lookup of a fingerprint cache.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Check

/-- Predicate stating that an input's trimmed arenas and maps have no packed flat backing
(`flat = none`), i.e., in-memory storage (where `trim_decoded_pages` is a literal no-op needing
zero `PagesTrimLaw`). -/
def InputUnpacked (inp : parse.Input) : Prop :=
  inp.t.scope.nodes.base.flat = none ∧
  inp.t.scope.meta.base.flat = none ∧
  inp.t.u.levels.base.flat = none ∧
  inp.t.u.map.base.flat = none ∧
  inp.env.names.base.flat = none ∧
  inp.env.name_keys.base.flat = none ∧
  inp.env.name_map.flat = none ∧
  inp.env.name_intern.flat = none ∧
  inp.env.decls.flat = none

theorem map_insert_flat {K V : Type}
    {hH : core.hash.Hash K} {hE : core.cmp.Eq K} {hSH : storage.StableHash K}
    {hC : core.clone.Clone K} {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert hH hE hSH hC m k v = Result.ok m') :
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
theorem map_entry_vacant_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {CV : core.clone.Clone V} {m : storage.Map K V} {k kk : K} {v : V}
    {ve ve1 ve2 : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = ok ((kk, ve1), wkb))
    (hins : storage.VacantEntry.insert H E S C ve1 v = ok ve2) :
    (back (.Vacant (wkb ve2))).flat = m.flat := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Vacant ve, back) →
      (back (.Vacant (wkb ve2))).flat = m.flat := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, -, hov⟩ := bind_eq_ok hov
    cases o with
    | some x =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      cases (Prod.mk.inj (Result.ok_injective hov)).1
    | none =>
      obtain ⟨hv, hb⟩ := Prod.mk.inj (Result.ok_injective hov)
      cases hv
      subst hb
      unfold storage.VacantEntry.with_key at hwk
      obtain ⟨t, _, hwk⟩ := bind_eq_ok hwk
      obtain ⟨hk1, hw1⟩ := Prod.mk.inj (Result.ok_injective hwk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
      subst hw1
      unfold storage.VacantEntry.insert at hins
      obtain ⟨map1, hmi, hins⟩ := bind_eq_ok hins
      cases Result.ok_injective hins
      exact map_insert_flat hmi
  unfold storage.Map.entry at he
  dsimp only at he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨e, eb⟩, _, he⟩ := bind_eq_ok he
      cases e with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        cases (Prod.mk.inj (Result.ok_injective he)).1
      | Vacant ent =>
        obtain ⟨_, hb⟩ := Prod.mk.inj (Result.ok_injective he)
        subst hb
        rfl
    · exact hover he
  · exact hover he

/-- Returning an occupied entry keeps a map's flat table. -/
theorem map_entry_occupied_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {CV : core.clone.Clone V} {m : storage.Map K V}
    {k : K} {x : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Occupied x, back)) :
    (back (.Occupied x)).flat = m.flat := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Occupied x, back) →
      (back (.Occupied x)).flat = m.flat := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, -, hov⟩ := bind_eq_ok hov
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective hov)).1
    | some y =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      obtain ⟨_, hb⟩ := Prod.mk.inj (Result.ok_injective hov)
      subst hb
      rfl
  unfold storage.Map.entry at he
  dsimp only at he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨e, eb⟩, _, he⟩ := bind_eq_ok he
      cases e with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, hb⟩ := Prod.mk.inj (Result.ok_injective he)
        subst hb
        rfl
      | Vacant ent => cases (Prod.mk.inj (Result.ok_injective he)).1
    · exact hover he
  · exact hover he

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

end Layered.Check
