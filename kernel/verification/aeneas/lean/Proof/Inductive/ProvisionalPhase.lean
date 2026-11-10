import Proof.Inductive.SuppliedCheckingFrame
import Proof.Inductive.GenerateInstallation
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Every supplied-recursor verification call runs in the original generation environment. Even earlier supplied recursors in the sequence have not replaced their generated declarations. -/
theorem SuppliedVerifications.call_environments {generated names before after recs}
    (verified : SuppliedVerifications generated names before recs after) :
    ∀ actual ∈ recs, ∃ start finish,
      inductive.verify_rec start actual generated names = ok (.Ok (), finish) ∧
      start.env = before.env ∧ finish.env = before.env := by
  induction verified with
  | nil => simp
  | @cons before middle after actual rest call tail ih =>
    have middleEnv := congrArg parse.Input.env (verify_rec_frame call)
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨before, middle, call, rfl, middleEnv⟩
    · obtain ⟨start, finish, call, startEnv, finishEnv⟩ := ih item member
      exact ⟨start, finish, call, startEnv.trans middleEnv, finishEnv.trans middleEnv⟩

/-- An installed generated declaration is the binding observed before and after every supplied verification call. This statement concerns the actual generated declaration, including its rules, rather than only its name. -/
theorem SuppliedVerifications.generated_bindings {generated names before after recs}
    (verified : SuppliedVerifications generated names before recs after)
    (installed : ∀ declaration ∈ generated.val,
      lookupDecl before.env declaration.name = ok (some declaration)) :
    ∀ actual ∈ recs, ∃ start finish,
      inductive.verify_rec start actual generated names = ok (.Ok (), finish) ∧
      ∀ declaration ∈ generated.val,
        lookupDecl start.env declaration.name = ok (some declaration) ∧
        lookupDecl finish.env declaration.name = ok (some declaration) := by
  intro actual member
  obtain ⟨start, finish, call, startEnv, finishEnv⟩ := verified.call_environments actual member
  refine ⟨start, finish, call, fun declaration member => ?_⟩
  rw [startEnv, finishEnv]
  exact ⟨installed declaration member, installed declaration member⟩

/-- Public verification exposes a phase containing all actual supplied checks and unchanged generated bindings; the source replacements are installed only after that phase. -/
theorem verify_recs_generated_phase {before after supplied generated names}
    (accepted : inductive.verify_recs before supplied generated names = ok (.Ok (), after))
    (installed : ∀ declaration ∈ generated.val,
      lookupDecl before.env declaration.name = ok (some declaration)) :
    ∀ actual ∈ supplied.val, ∃ start finish,
      inductive.verify_rec start actual generated names = ok (.Ok (), finish) ∧
      ∀ declaration ∈ generated.val,
        lookupDecl start.env declaration.name = ok (some declaration) ∧
        lookupDecl finish.env declaration.name = ok (some declaration) := by
  obtain ⟨checked, ds, environment, verification, _⟩ := verify_recs_spec accepted
  exact verification.generated_bindings installed

/-- Ordinary generation supplies the exact bindings used throughout subsequent supplied-rule verification. No supplied replacement is visible at any verification-call boundary. -/
theorem generate_verify_recs_generated_phase
    {before generatedState after inds ctors recnames generated recursive reflexive supplied names}
    (generation : inductive.generate before inds ctors recnames =
      ok (.Ok (generated, recursive, reflexive), generatedState))
    (verification : inductive.verify_recs generatedState supplied generated.deref names = ok (.Ok (), after)) :
    ∀ actual ∈ supplied.val, ∃ start finish,
      inductive.verify_rec start actual generated.deref names = ok (.Ok (), finish) ∧
      ∀ declaration ∈ generated.val,
        lookupDecl start.env declaration.name = ok (some declaration) ∧
        lookupDecl finish.env declaration.name = ok (some declaration) := by
  have installed := generate_recursors_installed generation
  have installedSlice : ∀ declaration ∈ generated.deref.val,
      lookupDecl generatedState.env declaration.name = ok (some declaration) := by
    simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using installed
  simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using
    verify_recs_generated_phase verification installedSlice

/-- Nested generation supplies restored generated bindings, rather than supplied replacements, throughout the subsequent verification phase. -/
theorem generate_nested_verify_recs_generated_phase
    {before generatedState after inds ctors recnames generated recursive reflexive supplied names nestedCount records}
    (generation : inductive.generate_nested before inds ctors recnames records =
      ok (.Ok (generated, recursive, reflexive, nestedCount), generatedState))
    (verification : inductive.verify_recs generatedState supplied generated.deref names = ok (.Ok (), after)) :
    ∀ actual ∈ supplied.val, ∃ start finish,
      inductive.verify_rec start actual generated.deref names = ok (.Ok (), finish) ∧
      ∀ declaration ∈ generated.val,
        lookupDecl start.env declaration.name = ok (some declaration) ∧
        lookupDecl finish.env declaration.name = ok (some declaration) := by
  have installed := generate_nested_recursors_installed generation
  have installedSlice : ∀ declaration ∈ generated.deref.val,
      lookupDecl generatedState.env declaration.name = ok (some declaration) := by
    simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using installed
  simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using
    verify_recs_generated_phase verification installedSlice

/-- In a checker over a generated-phase environment, the evaluator world's declaration kind is the exact generated kind, including its rule vector. Thus iota at that handle selects generated rules even when the source term being checked is supplied. -/
theorem generated_kind_in_checking_world {W names environment declaration} {checker : check.Checker}
    (world : Nbe.StructuralWorldMatches W names checker.en)
    (phase : checker.en.env = environment)
    (installed : lookupDecl environment declaration.name = ok (some declaration)) :
    ∃ info, W.decl declaration.name = some info ∧ info.kind = declaration.kind := by
  rcases world.decls declaration.name with ⟨raw, info, lookup, found, reading⟩ | ⟨lookup, _⟩
  · rw [phase, installed] at lookup
    cases Result.ok_injective lookup
    exact ⟨info, found, reading.kind⟩
  · rw [phase, installed] at lookup
    cases Result.ok_injective lookup

end Kernel.Proof.Inductive
