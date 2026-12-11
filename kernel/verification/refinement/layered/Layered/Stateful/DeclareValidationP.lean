import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Terms.Store
import Layered.Check.Unwind

/-! Source replay for signature validation that leaves the term store unchanged. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Check

private abbrev ValidationResult := core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms

private theorem builtins.validate_plain_src {ev : env.Environment} {t : term.Terms} {ctx : synthetic.Context} {d : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : ValidationResult}
    (plain : (d.unsafe_ = true ∨ d.partial = true) ∨
      (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque)
    (wf : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx d).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx d).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx d = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨names, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = names := Result.ok_injective getNames
  subst names
  rw [getNames, bind_ok]
  obtain ⟨index, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨_, mid, inspect, run⟩ := body_bind_ok run
  erw [arena_index_transfer .ArcStr wf.base legal inspect, bind_ok]
  obtain ⟨_, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨_, quotRun, run⟩ := body_bind_lift_ok run
  rw [quotRun, bind_ok]
  obtain ⟨_, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr _ => exact (body_lift_ok run).1
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : d.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      exact (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : d.partial = true
    · rw [ite_eq_left partialFlag]
      exact (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none => exact (body_lift_ok run).1
    | some shape =>
      obtain ⟨arity, kind⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (d.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        exact (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, midStep, before, run⟩ := body_bind_ok run
      have ordinary : (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque := by
        rcases plain with flags | ordinary
        · exact (flags.elim unsafeFlag partialFlag).elim
        · exact ordinary
      rcases ordinary with ⟨_, _, kindEq⟩ | kindEq
      all_goals rw [kindEq] at before ⊢
      all_goals cases kind <;> dsimp only at before ⊢
      all_goals rw [(body_lift_ok before).1, bind_ok]
      all_goals cases step
      all_goals try exact (body_lift_ok run).1
      all_goals
        have impossible := (body_lift_ok before).1
        unwind impossible
        all_goals cases Result.ok_injective impossible

set_option maxHeartbeats 3000000 in
private theorem builtins.validate_plain_terms {ev : env.Environment}
    {t : term.Terms} {ctx : synthetic.Context} {d : env.Decl} {out : ValidationResult}
    (plain : (d.unsafe_ = true ∨ d.partial = true) ∨
      (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque)
    (call : builtins.validate t ev ctx d = Result.ok out) :
    out.2 = t := by
  unfold builtins.validate at call
  rcases plain with flags | ⟨_, _, kind⟩ | kind
  · simp only [env.Environment.impl.names, lift, bind_ok] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    simp only [alloc.sync.Arc.as_ref] at call
    obtain ⟨quot, _, call⟩ := bind_eq_ok call
    obtain ⟨shape, _, call⟩ := bind_eq_ok call
    obtain ⟨route, fromShape, call⟩ := bind_eq_ok call
    cases route with
    | inr out' =>
      have same : out' = out := Result.ok_injective call
      subst out'
      cases quot <;> cases shape <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at fromShape
      all_goals
        first
        | exact (Prod.mk.inj (Sum.inr.inj (Result.ok_injective fromShape))).2.symm
        | cases Result.ok_injective fromShape
    | inl shape =>
      dsimp only at call
      rcases flags with unsafeFlag | partialFlag
      · simp only [unsafeFlag, ↓reduceIte] at call
        unwind call
        all_goals exact (congrArg Prod.snd (Result.ok_injective call)).symm
      · simp only [partialFlag, ↓reduceIte] at call
        unwind call
        all_goals exact (congrArg Prod.snd (Result.ok_injective call)).symm
  all_goals rw [kind] at call
  all_goals unwind call
  all_goals first
    | exact (congrArg Prod.snd (Result.ok_injective call)).symm
    | contradiction

/-- Replay signature validation when the declaration kind or flags skip the expected-type check. -/
theorem parse.validate_signature_noncomputing_src
    {ev : env.Environment} {t : term.Terms} {ctx : synthetic.Context} {d : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : ValidationResult}
    (plain : (d.unsafe_ = true ∨ d.partial = true) ∨
      (∃ value hints, d.kind = .Definition value hints) ∨ d.kind = .Opaque)
    (wf : ArenaWF ev.names) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.validate_signature t ev ctx d).eval
      (Twin.Body.Kernel.parse.validate_signature t ev ctx d).entry q = Result.ok (out, rest)) :
    parse.validate_signature t ev ctx d = Result.ok out := by
  rw [Twin.Body.Kernel.parse.validate_signature.eq_body] at run
  rw [parse.validate_signature.eq_def]
  obtain ⟨cp, checkpoint, run⟩ := body_bind_lift_ok run
  rw [checkpoint, bind_ok]
  obtain ⟨⟨verdict, checked⟩, mid, validate, run⟩ := body_bind_ok run
  have source := builtins.validate_plain_src plain wf legal validate
  have same : checked = t := builtins.validate_plain_terms plain source
  subst checked
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, checkpoint, bind_ok]
  obtain ⟨cp', checkpointChecked, run⟩ := body_bind_lift_ok run
  have sameCheckpoint : cp = cp' := Result.ok_injective (checkpoint.symm.trans checkpointChecked)
  subst cp'
  obtain ⟨changed, compare, run⟩ := body_bind_lift_ok run
  have sameCheck :
      core.cmp.PartialEq.ne.trait_default term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint cp cp =
        Result.ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq,
      scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq, bind_ok]
  have unchanged : false = changed := Result.ok_injective (sameCheck.symm.trans compare)
  subst changed
  rw [sameCheck, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
  exact (body_lift_ok run).1

end Leap.Host.Transfer
