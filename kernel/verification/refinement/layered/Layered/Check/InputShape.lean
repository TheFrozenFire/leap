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

end Layered.Check
