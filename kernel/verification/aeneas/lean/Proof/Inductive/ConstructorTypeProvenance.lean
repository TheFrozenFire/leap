import Proof.Inductive.VerifiedInstallationMetadata
import Proof.Inductive.StoredSyntax
import Proof.Inductive.ConstructorTelescopeRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- An accepted ordinary constructor check supplies its exact full signature certificate from the initial sort check, before telescope opening and subsequent recursor installation. -/
theorem check_ctor_type_certificate {names}
    (core : ∀ world, Needs.EvaluatorCore world names) (gate : Needs.NativeTermsFrame)
    {before after ctor inds params levels result sourceNames reflexive W G Δ parameters expression}
    (invariant : Inv W G Δ names before.en)
    (reading : ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (universes : Δ.params = parameters)
    (accepted : inductive.check_ctor before ctor inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ checked level world,
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, checked) ∧
      TermsWorldExtends W world before.en.t checked.en.t before.en.env ∧
      Nonempty (CheckedConstructorType world parameters ctor.d.ty) := by
  obtain ⟨first, checked, level, opened, recursiveClosure, reflexiveClosure, values, tail, head, checking, opening, count⟩ :=
    check_ctor_opened_fields accepted
  obtain ⟨assignment, wellformed, _⟩ := invariant.termStore
  have scopeInput : Needs.TermScoping W Δ ctor.d.ty :=
    Needs.TermScoping.of_read (fun _ _ stored => invariant.worldNode stored)
      (by intro index type impossible; cases impossible) reading
  obtain ⟨world, extension, environment, locals, nodes, levelsGrowth, carry, wf,
    ghost, frame, hg, hf, valid, store, code, sourceLevel, typing, sorted, levelReading⟩ :=
    checker_infer_sort_spec core gate checking invariant (inv_closed invariant) wellformed
      invariant.store.rootEnv (by trivial) scopeInput level rfl
  have growth : ReadingExtends before.en.t checked.en.t before.en.env checked.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levelsGrowth, by rw [environment]; exact .refl _⟩
  exact ⟨checked, level, world, checking, extension,
    ⟨checkedConstructorType_of_inv valid (reading.mono growth)
      ⟨frame, code, hf.extends_.params.trans universes, typing⟩⟩⟩

/-- Replacing declarations whose original bindings are not metadata targets retains every constructor declaration exactly. -/
theorem Overrides.retains_constructor {before after declarations handle declaration parent params fields}
    (trace : Overrides before after declarations)
    (safe : ∀ replacement ∈ declarations, ∃ previous,
      lookupDecl before replacement.name = ok (some previous) ∧ ¬ MetadataTarget previous)
    (found : lookupDecl before handle = ok (some declaration))
    (kind : declaration.kind = .Constructor parent params fields) :
    lookupDecl after handle = ok (some declaration) := by
  have disjoint : ∀ replacement ∈ declarations, replacement.name ≠ handle := by
    intro replacement member equal
    obtain ⟨previous, present, nonTarget⟩ := safe replacement member
    rw [equal] at present
    have same := Option.some.inj (Result.ok_injective (present.symm.trans found))
    subst previous
    exact nonTarget (by simp [MetadataTarget, kind])
  have absent : declarations.reverse.find? (fun d => decide (d.name = handle)) = none := by
    apply List.find?_eq_none.mpr
    intro replacement member
    simp [disjoint replacement (by simpa using member)]
  rw [lookupDecl_eq, trace.lookup handle, absent]
  simpa only [lookupDecl_eq] using found

/-- Successful supplied-recursors verification replaces only recursors and retains every installed constructor's exact signature and metadata. -/
theorem verify_recs_retains_constructor {before after recs generated names handle declaration parent params fields}
    (metadata : MetadataInvariant before.env)
    (recursors : RecursorDeclarations generated.val)
    (present : ∀ raw ∈ generated.val, lookupDecl before.env raw.name = ok (some raw))
    (accepted : inductive.verify_recs before recs generated names = ok (.Ok (), after))
    (found : lookupDecl before.env handle = ok (some declaration))
    (kind : declaration.kind = .Constructor parent params fields) :
    lookupDecl after.env handle = ok (some declaration) := by
  obtain ⟨checked, declarations, environment, verified, selected, frame, _⟩ := verify_recs_spec accepted
  obtain ⟨declarations', selected', replacements⟩ := verify_recs_installation accepted
  have same := Option.some.inj (selected.symm.trans selected')
  subst declarations'
  have certificates := supplied_declarations_metadata metadata present verified.metadata
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using selected)
  exact replacements.retains_target present recursors
    (fun replacement member => (certificates replacement member).2) found (by simp [MetadataTarget, kind])

end Kernel.Proof.Inductive
