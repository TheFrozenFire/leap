import Proof.Inductive.Install

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Saving the declaration map retains every operational lookup, including
immutable table entries and private replacements. -/
theorem declaration_map_clone_lookup {before after : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : storage.Map.Insts.CoreCloneClone.clone
      core.clone.CloneU32 (core.clone.CloneArc env.Decl) before = ok after) :
    ∀ id, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) after id =
      storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) before id := by
  obtain ⟨flat, privateMap, markers⟩ := Terms.overlay_clone_fields
    core.clone.CloneU32 (core.clone.CloneArc env.Decl) (by intro k; rfl) (by intro v; rfl) h
  exact Terms.overlay_get_frame U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash Terms.u32_eq_spec flat privateMap markers

/-- Restoring a saved declaration map discards every temporary auxiliary
binding and recovers the saved lookup while retaining the current name arenas. -/
theorem rollback_declaration_lookup {saved current : env.Environment} {cloned}
    (h : storage.Map.Insts.CoreCloneClone.clone
      core.clone.CloneU32 (core.clone.CloneArc env.Decl) saved.decls = ok cloned) :
    ∀ id, lookupDecl {current with decls := cloned} id = lookupDecl saved id := by
  exact declaration_map_clone_lookup h

end Kernel.Proof.Inductive
