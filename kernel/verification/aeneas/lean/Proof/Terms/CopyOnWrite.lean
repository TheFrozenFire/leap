import Kernel.Funs
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Error Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Cloning entries with value-preserving dictionaries retains the complete entry list. -/
theorem clone_entries_identity {K V : Type} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v) (xs : List (K × V)) :
    Model.cloneEntries ck cv xs = ok xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [Model.cloneEntries, hk, hv, ih]

/-- Hash-map cloning preserves contents when key and value cloning preserve values. -/
theorem map_clone_contents {K V S A : Type} {ck : core.clone.Clone K} {cv : core.clone.Clone V}
    {cs : core.clone.Clone S} {ca : core.clone.Clone A}
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    {before after : std.collections.hash.map.HashMap K V S A}
    (h : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca before = ok after) :
    after.contents = before.contents := by
  unfold std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone at h
  rw [clone_entries_identity ck cv hk hv] at h
  simp only [bind_ok, Model.clonedContents, before.contents.unique, ↓reduceDIte] at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

/-- Copy-on-write exposes either the original value or its clone and commits replacements unchanged. -/
theorem copy_on_write_spec {T : Type} {clone : core.clone.Clone T} {shared value : T} {back : T → T}
    (h : env.copy_on_write clone shared = ok (value, back)) :
    (value = shared ∨ clone.clone shared = ok value) ∧ ∀ replacement, back replacement = replacement := by
  unfold env.copy_on_write at h
  obtain ⟨⟨borrowed, release⟩, hb, h⟩ := bind_eq_ok h
  have hs := LibraryModel.arc_get_mut_spec alloc.alloc.Global shared
  rw [hb, WP.spec_ok] at hs
  have step {next : T} (hn : next = shared ∨ clone.clone shared = ok next)
      (h : (do
        let (o, release) ← alloc.sync.Arc.get_mut alloc.alloc.Global next
        match o with
        | none => fail panic
        | some v => ok (v, fun x => release (some x))) = ok (value, back)) :
      (value = shared ∨ clone.clone shared = ok value) ∧ ∀ replacement, back replacement = replacement := by
    obtain ⟨⟨o, release⟩, hb, h⟩ := bind_eq_ok h
    have hs := LibraryModel.arc_get_mut_spec alloc.alloc.Global next
    rw [hb, WP.spec_ok] at hs
    cases o with
    | none => simp at h
    | some v =>
      obtain ⟨he, hr⟩ := hs.2.resolve_left (by simp)
      cases Option.some.inj he
      cases Result.ok_injective h
      exact ⟨hn, hr⟩
  cases borrowed with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [core.option.Option.is_none0Mut1T0] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only [Option.isNone] at h
    simp only [hs.1, alloc.sync.Arc.deref, lift, bind_ok, alloc.sync.Arc.new,
      Aeneas.Std.bind_assoc, ite_true] at h
    obtain ⟨next, hc, h⟩ := bind_eq_ok h
    exact step (.inr hc) h
  | some original =>
    obtain ⟨he, hr⟩ := hs.2.resolve_left (by simp)
    cases Option.some.inj he
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [core.option.Option.is_none0Mut1T0] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only [Option.isNone] at h
    simp only [hr, bind_ok, ite_false, Bool.false_eq_true] at h
    exact step (.inl rfl) h

/-- Copy-on-write map access retains every binding and commits the updated map unchanged. -/
theorem copy_on_write_map {K V S A : Type} {ck : core.clone.Clone K} {cv : core.clone.Clone V}
    {cs : core.clone.Clone S} {ca : core.clone.Clone A}
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    {before value : std.collections.hash.map.HashMap K V S A} {back}
    (h : env.copy_on_write
      { clone := std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca } before = ok (value, back)) :
    value.contents = before.contents ∧ ∀ replacement, back replacement = replacement := by
  obtain ⟨he | hc, hb⟩ := copy_on_write_spec h
  · exact ⟨congrArg (·.contents) he, hb⟩
  · exact ⟨map_clone_contents (cs := cs) (ca := ca) hk hv hc, hb⟩

end Kernel.Proof.Terms
