import Layered.Session.Declare

/-!
# The physical core across installing a flagged declaration

An unsafe or partial declaration is installed without a checker job: its expressions pass the uninterpreted-expression checks, an opaque body may be fingerprinted, the context is captured, its validation leaves the terms as they are, and its row is inserted. A safe total declaration passes the dependency and universe-scope checks, is inserted, and queues a checker job, which a full batch submits. Every returned outcome keeps the physical core, with the row function updated when the row is inserted.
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

/-- The host laws a submission runs under: exclusive `Arc` borrows and the two equations of the settlement's
`map_err` specialization (an `Ok` verdict keeps the terms, an `Err` verdict imports its diagnostic). -/
structure SubmitLaws : Prop where
  arc : ArcGetMutLaw
  onOk : ∀ (x : Unit) (t : term.Terms),
    core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 (.Ok x) t = Result.ok (.Ok x, t)
  onErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
    core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 (T0 := Unit) (.Err e) t = (do
      let (e', t') ← error.ErrorDiagnostic.import e t
      Result.ok (.Err e', t'))

set_option hygiene false in
/-- The safe branch of `install` after its dependency-recording test is decided by `hR`: unwind the call, chain the
recorded steps from `hc` and close each returned input. -/
macro "install_safe_close" : tactic => `(tactic| (
  have submit_step : ∀ {a b : parse.Input} {sb : Usize}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)},
      parse.Input.submit a sb = Result.ok (r, b) → CoreStep b a :=
    fun h => ⟨fun _ _ hc => hc.submit hL.arc hL.onOk hL.onErr h⟩
  unfold parse.Input.install at h
  simp only [hU, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  rw [hP] at h
  simp only [hR, Bool.false_eq_true, ↓reduceIte] at h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.clone, bind_ok] at h
  unwind h using [check_dependencies_coreStep, check_dependencies_for_coreStep, check_uninterpreted_expr_coreStep,
    check_universe_scope_coreStep, fingerprint_of_coreStep, input_context_coreStep, validate_flaggedTerms,
    insert_coreInsertFact, insert_arc_coreInsertFact, submit_step]
  all_goals first
    | (simp at h; done)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       core_chain
       core_insert
       core_chain
       core_finish)))

set_option maxHeartbeats 4000000 in
-- Unwinding the safe branch of `install` takes more than the default budget: the extracted body has many nested binds.
private theorem install_safe_plain (hL : SubmitLaws) {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hU : d.unsafe_ = false) (hP : d.«partial» = false)
    (hR : inp.recording_deps = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  install_safe_close

set_option maxHeartbeats 8000000 in
-- Unwinding the safe branch of `install` takes more than the default budget: the extracted body has many nested binds.
private theorem install_safe_recording (hL : SubmitLaws) {inp out : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hU : d.unsafe_ = false) (hP : d.«partial» = false)
    (hR : inp.recording_deps = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  install_safe_close

/-- Installing a safe total declaration keeps the core, under the laws its batch submission runs under. -/
theorem InputCore.install_safe (hL : SubmitLaws) {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm fp : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hU : d.unsafe_ = false) (hP : d.«partial» = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (r, out)) : ∃ rows', InputCore out rows' k := by
  cases hR : inp.recording_deps
  · exact install_safe_plain hL hc hU hP hR h
  · exact install_safe_recording hL hc hU hP hR h

/-- `a` reaches an output `b` that keeps the core, possibly with more rows. -/
def CoreReach (b a : parse.Input) : Prop := ∀ rows k, InputCore a rows k → ∃ rows', InputCore b rows' k

theorem CoreReach.apply {a b : parse.Input} {k : Nat} (hr : CoreReach b a) :
    (∃ rows, InputCore a rows k) → ∃ rows', InputCore b rows' k := fun ⟨rows, hc⟩ => hr rows k hc

end Layered.Session
