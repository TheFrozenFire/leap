import Proof.Inductive.LocalRenamingExpr

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Transport of the primitive mathematical checking judgments through a change of explicit local levels. -/
structure CheckingRenaming (source target : Checking) (rename : Nat ≃ Nat) : Prop where
  typing : ∀ {context check expr type}, source.hasType context check expr type →
    target.hasType (context.map (Local.rename rename)) check (renameLocals rename expr) (renameLocals rename type)
  whnf : ∀ {context expr result}, source.whnf context expr result →
    target.whnf (context.map (Local.rename rename)) (renameLocals rename expr) (renameLocals rename result)
  defeq : ∀ {context left right}, source.defeq context left right →
    target.defeq (context.map (Local.rename rename)) (renameLocals rename left) (renameLocals rename right)
  isProp : ∀ {context expr verdict}, source.isProp context expr verdict →
    target.isProp (context.map (Local.rename rename)) (renameLocals rename expr) verdict

/-- Typed locals recover their exact levels and annotations after inverse renaming. -/
theorem Local.rename_inverse (rename : Nat ≃ Nat) (binder : Local) :
    (binder.rename rename).rename rename.symm = binder := by
  cases binder
  simp only [Local.rename, renameLocals_comp,
    show (rename.symm ∘ rename : Nat → Nat) = _root_.id by funext i; simp, renameLocals_id]
  simp

/-- Inverse renaming recovers the complete ordered telescope. -/
theorem rename_context_inverse (rename : Nat ≃ Nat) (context : List Local) :
    (context.map (Local.rename rename)).map (Local.rename rename.symm) = context := by
  simp only [List.map_map, Function.comp_def, Local.rename_inverse]
  exact List.map_id context

/-- Pulling mathematical judgments back along a local bijection gives their exact renamed checking relation. -/
def Checking.rename (source : Checking) (rename : Nat ≃ Nat) : Checking where
  hasType context check expr type := source.hasType (context.map (Local.rename rename.symm)) check
    (renameLocals rename.symm expr) (renameLocals rename.symm type)
  whnf context expr result := source.whnf (context.map (Local.rename rename.symm))
    (renameLocals rename.symm expr) (renameLocals rename.symm result)
  defeq context left right := source.defeq (context.map (Local.rename rename.symm))
    (renameLocals rename.symm left) (renameLocals rename.symm right)
  isProp context expr verdict := source.isProp (context.map (Local.rename rename.symm))
    (renameLocals rename.symm expr) verdict

/-- The pulled-back checking relation transports each primitive judgment without an additional evaluator hypothesis. -/
theorem Checking.rename_transport (source : Checking) (rename : Nat ≃ Nat) :
    CheckingRenaming source (source.rename rename) rename := by
  have inverse : ∀ expr, renameLocals rename.symm (renameLocals rename expr) = expr := by
    intro expr
    rw [renameLocals_comp, show (rename.symm ∘ rename : Nat → Nat) = _root_.id by funext i; simp, renameLocals_id]
  constructor <;> intros <;>
    simpa only [Checking.rename, rename_context_inverse, inverse] using ‹_›

/-- Fresh local levels remain fresh in the renamed telescope. -/
theorem rename_fresh (rename : Nat ≃ Nat) {context : List Local} {index : Nat}
    (fresh : index ∉ context.map Local.id) :
    rename index ∉ (context.map (Local.rename rename)).map Local.id := by
  intro member
  obtain ⟨binder, member, equal⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, same⟩ := List.mem_map.mp member
  subst binder
  have equal : original.id = index := rename.injective equal
  exact fresh (List.mem_map.mpr ⟨original, originalMember, equal⟩)

/-- Renaming commutes with reduced telescope opening, including dependent domain comparisons and freshness. -/
theorem Opens.rename {source target rename context expr binders rest}
    (transport : CheckingRenaming source target rename)
    (opened : Opens source context expr binders rest) :
    Opens target (context.map (Local.rename rename)) (renameLocals rename expr)
      (binders.map (Local.rename rename)) (renameLocals rename rest) := by
  induction opened with
  | nil => exact .nil
  | @cons context expr a b binder binders rest reduced domain fresh tail ih =>
    refine .cons (transport.whnf reduced) (transport.defeq domain) (rename_fresh rename fresh) ?_
    simpa only [List.map_append, List.map_singleton, rename_instantiate, Local.rename_expr] using ih

/-- Renaming a fully exposed telescope preserves both its opening and its non-Π residual. -/
theorem FullTelescope.rename {source target rename context expr binders rest}
    (transport : CheckingRenaming source target rename)
    (opened : FullTelescope source context expr binders rest) :
    FullTelescope target (context.map (Local.rename rename)) (renameLocals rename expr)
      (binders.map (Local.rename rename)) (renameLocals rename rest) := by
  obtain ⟨tail, prefixRead, reduced, exposed⟩ := opened
  refine ⟨renameLocals rename tail, prefixRead.rename transport, ?_, ?_⟩
  · simpa only [List.map_append] using transport.whnf reduced
  · cases rest with
    | forallE a b => exact (exposed a b rfl).elim
    | _ => intro a b impossible; cases impossible

/-- A renamed family application has the same member, universes, arity and occurrence guards. -/
theorem FamilyApp.rename {names arity levels params expr member indices}
    (reading : FamilyApp names arity levels params expr member indices) (rename : Nat → Nat) :
    FamilyApp names arity levels (params.map (renameLocals rename)) (renameLocals rename expr) member
      (indices.map (renameLocals rename)) := by
  obtain ⟨memberIn, count, shape, absent⟩ := reading
  refine ⟨memberIn, by simpa only [List.length_map] using count, ?_, ?_⟩
  · rw [shape, rename_apps, List.map_append]
    rfl
  · intro index mem
    obtain ⟨original, old, rfl⟩ := List.mem_map.mp mem
    rw [occurs_rename]
    exact absent original old

/-- Strict positivity transports through local renaming, retaining all family-application and negative-occurrence tests. -/
theorem StrictPositive.rename {source target rename names arity levels params context expr}
    (transport : CheckingRenaming source target rename)
    (positive : StrictPositive source names arity levels params context expr) :
    StrictPositive target names arity levels (params.map (renameLocals rename))
      (context.map (Local.rename rename)) (renameLocals rename expr) := by
  induction positive with
  | absent reduced absent => exact .absent (transport.whnf reduced) (by simpa only [occurs_rename] using absent)
  | @function context expr a b binder reduced absent type fresh body ih =>
    refine .function (x := binder.rename rename) (transport.whnf reduced) (by simpa only [occurs_rename] using absent)
      (congrArg (renameLocals rename) type) (rename_fresh rename fresh) ?_
    simpa only [List.map_append, List.map_singleton, rename_instantiate, Local.rename_expr] using ih
  | family reduced reading => exact .family (transport.whnf reduced) (reading.rename rename)

end Kernel.Proof.Inductive
