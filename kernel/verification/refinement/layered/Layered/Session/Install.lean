import Layered.Session.Declare

/-!
# The physical core across installing a flagged declaration

An unsafe or partial declaration is installed without a checker job: its expressions pass the uninterpreted-expression checks, an opaque body may be fingerprinted, the context is captured, its validation leaves the terms as they are, and its row is inserted. Every returned outcome keeps the physical core, with the row function updated when the row is inserted.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

set_option maxHeartbeats 1000000 in
-- Unwinding a branch of `install` takes more than the default budget: the extracted body has many nested binds.
/-- Installing an unsafe declaration keeps the core. -/
theorem InputCore.install_unsafe {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hpart : d.«partial» = true → plainKind d.kind) (hU : d.unsafe_ = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  unfold parse.Input.install at h
  simp only [hU, bind_ok, ↓reduceIte] at h
  unwind h using [check_dependencies_coreStep, check_dependencies_for_coreStep, check_uninterpreted_expr_coreStep,
    check_universe_scope_coreStep, fingerprint_of_coreStep, input_context_coreStep, validate_flaggedTerms,
    insert_coreInsertFact, insert_arc_coreInsertFact]
  all_goals first
    | (simp at h; done)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       core_chain
       core_finish)

set_option maxHeartbeats 1000000 in
-- Unwinding a branch of `install` takes more than the default budget: the extracted body has many nested binds.
/-- Installing a safe partial declaration keeps the core. -/
theorem InputCore.install_partial {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hpart : d.«partial» = true → plainKind d.kind) (hU : d.unsafe_ = false)
    (hP : d.«partial» = true) (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) :
    ∃ rows', InputCore out rows' k := by
  unfold parse.Input.install at h
  simp only [hU, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  rw [hP] at h
  simp only [↓reduceIte] at h
  unwind h using [check_dependencies_coreStep, check_dependencies_for_coreStep, check_uninterpreted_expr_coreStep,
    check_universe_scope_coreStep, fingerprint_of_coreStep, input_context_coreStep, validate_flaggedTerms,
    insert_coreInsertFact, insert_arc_coreInsertFact]
  all_goals first
    | (simp at h; done)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       core_chain
       core_finish)

end Layered.Session
