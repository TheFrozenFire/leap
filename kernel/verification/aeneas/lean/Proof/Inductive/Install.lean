import Proof.Spec.History
import Proof.Terms.OverlayMap

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Successful generated environment insertion installs the supplied declaration,
rejects an occupied name, and preserves every other lookup and both name arenas.
The contract is operational, so it includes immutable tables and transactions. -/
theorem environment_insert_spec {before after : env.Environment} {d : env.Decl}
    (h : env.Environment.insert before d = ok (.Ok (), after)) :
    lookupDecl before d.name = ok none ∧
    (∀ n, lookupDecl after n = if n = d.name then ok (some d) else lookupDecl before n) ∧
    after.name_keys = before.name_keys ∧ after.names = before.names := by
  unfold env.Environment.insert at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨present, hp, h⟩ := bind_eq_ok h
  unfold storage.Map.contains_key at hp
  obtain ⟨entry, lookup, hp⟩ := bind_eq_ok hp
  cases Result.ok_injective hp
  cases entry with
  | some old =>
    simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | none =>
    simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte,
      alloc.sync.Arc.new, lift, bind_ok] at h
    obtain ⟨⟨borrowed, back⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨contents, commit⟩ := Terms.copy_on_write_overlay
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      Terms.u32_eq_spec core.clone.CloneU32 (core.clone.CloneArc env.Decl)
      (by intro k; rfl) (by intro v; rfl) hc
    obtain ⟨updated, hi, h⟩ := bind_eq_ok h
    simp only [commit] at h
    cases Result.ok_injective h
    refine ⟨lookup, ?_, rfl, rfl⟩
    intro n
    unfold lookupDecl
    rw [Terms.overlay_insert_get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 Terms.u32_eq_spec hi n]
    rw [contents n]
    by_cases same : n = d.name <;> simp only [same, ↓reduceIte]

end Kernel.Proof.Inductive
