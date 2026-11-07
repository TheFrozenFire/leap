import Proof.Inductive.Install

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem clone_declaration_entries (entries : List (U32 × env.Decl)) :
    Model.cloneEntries core.clone.CloneU32 (core.clone.CloneArc env.Decl) entries = ok entries := by
  induction entries with
  | nil => rfl
  | cons pair entries ih =>
    rcases pair with ⟨key, value⟩
    have ih' := ih
    simp only [core.clone.CloneU32, core.clone.CloneArc, alloc.sync.Arc.clone] at ih'
    simp [Model.cloneEntries, core.clone.CloneU32, core.clone.CloneArc, alloc.sync.Arc.clone, ih']

/-- Saving the declaration map before nested auxiliary generation retains all logical bindings exactly, independently of physical hash capacity. -/
theorem declaration_map_clone_contents {before after}
    (h : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
      core.clone.CloneU32 (core.clone.CloneArc env.Decl)
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal before = ok after) :
    after.contents = before.contents := by
  unfold std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone at h
  rw [clone_declaration_entries] at h
  simp only [bind_ok, Model.clonedContents, before.contents.unique, ↓reduceDIte] at h
  split at h
  · cases Result.ok_injective h
    rfl
  · simp at h

/-- Restoring a saved declaration map discards every temporary auxiliary declaration and recovers exactly the saved lookup, while retaining the current name arenas. -/
theorem rollback_declaration_lookup {saved current : env.Environment} {cloned}
    (h : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
      core.clone.CloneU32 (core.clone.CloneArc env.Decl)
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal saved.decls = ok cloned) :
    ∀ id, lookupDecl {current with decls := cloned} id = lookupDecl saved id := by
  intro id
  simp only [lookupDecl_eq, declaration_map_clone_contents h]

end Kernel.Proof.Inductive
