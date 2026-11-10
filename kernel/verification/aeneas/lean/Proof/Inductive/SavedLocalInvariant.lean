import Proof.Inductive.AppendLocalInvariant
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Replacing the raw local vector by an extension preserves the lazy evaluated-local table. All restored declarations must occupy source syntax and be scoped to their preceding raw declarations. -/
theorem inv_restore_raw_locals {W G Δ names before}
    (invariant : Inv W G Δ names before)
    (locals : alloc.vec.Vec (U32 × Option U32))
    (earlier : before.locals.val <+: locals.val)
    (scoping : ∀ (i : Nat) ty value, locals.val[i]? = some (ty, value) →
      TermScoped W i ty ∧ ∀ term, value = some term → TermScoped W i term)
    (roots : ∀ (i : Nat) ty value, locals.val[i]? = some (ty, value) →
      (W.node ty).isSome ∧ ∀ term, value = some term → (W.node term).isSome) :
    Inv W G {Δ with termLocals := locals.val} names {before with locals := locals} := by
  have frameExtension : FrameExtends Δ {Δ with termLocals := locals.val} := ⟨rfl, fun _ _ h => h⟩
  have count : Δ.termLocals.length ≤ locals.val.length := by
    rw [invariant.frame.termLocals]
    exact earlier.length_le
  have retained : ∀ (i : Nat) entry, before.locals.val[i]? = some entry → locals.val[i]? = some entry := by
    intro i entry stored
    obtain ⟨suffix, equality⟩ := earlier
    rw [← equality, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1]
    exact stored
  refine ⟨?_, invariant.current, invariant.scope, ?_, invariant.store, invariant.cache,
    invariant.handles, ?_, invariant.prefixes, invariant.termStore, ?_, invariant.clearable,
    invariant.memoPrefixes, invariant.localFresh⟩
  · refine ⟨invariant.frame.depth, invariant.frame.scope, invariant.frame.params,
      invariant.frame.context, ?_, invariant.frame.rigidFree, invariant.frame.created, rfl, ?_⟩
    · intro i declaration present
      obtain ⟨info, term, raw, stored, index, value, reading, evaluated⟩ := invariant.frame.locals i declaration present
      exact ⟨info, term, retained i _ raw, stored, index, value, reading,
        evaluated.locals_mono frameExtension⟩
    · intro i declaration present
      obtain ⟨ty, handle, raw, cached⟩ := invariant.frame.recorded i declaration present
      exact ⟨ty, handle, retained i.val _ raw, cached⟩
  · refine { invariant.world with terms := ?_ }
    intro view term node viewed stored
    cases Result.ok_injective viewed
    exact invariant.world.terms _ term node rfl stored
  · refine ⟨scoping, ?_, ?_⟩
    · intro handle value stored usable
      have old := invariant.termScopes.closures handle value stored (by
        cases origin : G.handles.val handle <;>
          simpa only [Ghost.UsableVal, origin, LocalOrigin.Allows] using usable)
      cases value <;> try trivial
      all_goals first
        | exact ⟨old.1.mono count, old.2.mono count⟩
        | exact old.mono count
    · intro handle lid spine stored usable
      obtain ⟨info, present, bound⟩ := invariant.termScopes.localHeads handle lid spine stored (by
        cases origin : G.handles.val handle <;>
          simpa only [Ghost.UsableVal, origin, LocalOrigin.Allows] using usable)
      exact ⟨info, present, Nat.lt_of_lt_of_le bound count⟩
  · exact ⟨invariant.termRoots.slots, invariant.termRoots.locals, roots⟩

/-- A newly created checker's saved raw telescope can be restored without evaluating it or changing its ghost locals. -/
theorem checker_restore_saved_locals_inv {W G Δ names terms environment store params checker}
    (created : check.Checker.new terms environment store params = Result.ok checker)
    (invariant : Inv W G Δ names checker.en)
    (saved : alloc.vec.Vec (U32 × Option U32))
    (scoping : ∀ (i : Nat) ty value, saved.val[i]? = some (ty, value) →
      TermScoped W i ty ∧ ∀ term, value = some term → TermScoped W i term)
    (roots : ∀ (i : Nat) ty value, saved.val[i]? = some (ty, value) →
      (W.node ty).isSome ∧ ∀ term, value = some term → (W.node term).isSome) :
    Inv W G {Δ with termLocals := saved.val} names {checker.en with locals := saved} := by
  apply inv_restore_raw_locals invariant saved _ scoping roots
  rw [(checker_new_shape created).2.2.2.1]
  exact List.nil_prefix

/-- The saved telescope's earlier invariant supplies all restored roots and scope bounds after append-only installation. No local-evaluation or semantic-readiness premise is needed for restoring the raw declarations. -/
theorem checker_restore_saved_frame_inv
    {source target sourceGhost targetGhost sourceFrame targetFrame sourceNames targetNames sourceEngine
      terms environment store params checker}
    (sourceInvariant : Inv source sourceGhost sourceFrame sourceNames sourceEngine)
    (targetInvariant : Inv target targetGhost targetFrame targetNames checker.en)
    (extension : WorldExtends source target)
    (created : check.Checker.new terms environment store params = Result.ok checker)
    (saved : alloc.vec.Vec (U32 × Option U32))
    (savedEntries : saved.val = sourceEngine.locals.val) :
    Inv target targetGhost {targetFrame with termLocals := saved.val} targetNames
      {checker.en with locals := saved} := by
  apply checker_restore_saved_locals_inv created targetInvariant saved
  · intro index ty value raw
    have old : sourceFrame.termLocals[index]? = some (ty, value) := by
      simpa only [sourceInvariant.frame.termLocals, ← savedEntries] using raw
    obtain ⟨typeScope, valueScope⟩ := sourceInvariant.termScopes.declarations index ty value old
    obtain ⟨typeRoot, valueRoot⟩ := sourceInvariant.termRoots.declarations index ty value old
    exact ⟨typeScope.replay extension (inv_closed sourceInvariant) typeRoot,
      fun term defined => (valueScope term defined).replay extension (inv_closed sourceInvariant) (valueRoot term defined)⟩
  · intro index ty value raw
    have old : sourceFrame.termLocals[index]? = some (ty, value) := by
      simpa only [sourceInvariant.frame.termLocals, ← savedEntries] using raw
    obtain ⟨typeRoot, valueRoot⟩ := sourceInvariant.termRoots.declarations index ty value old
    have retain : ∀ term, (source.node term).isSome → (target.node term).isSome := by
      intro term occupied
      obtain ⟨node, stored⟩ := Option.isSome_iff_exists.mp occupied
      rw [extension.node term node stored]
      rfl
    exact ⟨retain ty typeRoot, fun term defined => retain term (valueRoot term defined)⟩

end Kernel.Proof.Inductive
