import Proof.Native.BuiltinValidation
import Proof.Reader.DeclarationCapture
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A successful validation tail retains the successful signature check and
its exact final term store. -/
theorem builtin_signature_tail {first spelling u ty after}
    (accepted : (do
      let (verdict, last) ← builtins.check_signature first spelling u ty
      let (terms, _) ← check.Checker.into_parts last
      ok (verdict, terms)) = ok (.Ok (), after)) :
    ∃ last, builtins.check_signature first spelling u ty = ok (.Ok (), last) ∧ last.en.t = after := by
  obtain ⟨⟨verdict, last⟩, checked, accepted⟩ := bind_eq_ok accepted
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at accepted
  have equal := Result.ok_injective accepted
  have status : verdict = .Ok () := congrArg Prod.fst equal
  have terms : last.en.t = after := congrArg Prod.snd equal
  exact ⟨last, by simpa only [status] using checked, terms⟩

/-- A successful ordinary reserved-name validation contains an actual
syntactic signature check. Quotient declarations use the separate quotient
installer and its conversion checks. The gate excludes unchecked axioms. -/
theorem builtin_validate_signature_site {before after : term.Terms} {environment declaration spelling arity shape}
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = ok spelling)
    (gate : declaration.kind ≠ .Axiom)
    (q : spelling ≠ toStr "Quot") (mk : spelling ≠ toStr "Quot.mk")
    (lift : spelling ≠ toStr "Quot.lift") (ind : spelling ≠ toStr "Quot.ind")
    (reserved : builtins.reserved_shape spelling = ok (some (arity, shape)))
    (accepted : builtins.validate before environment declaration = ok (.Ok (), after)) :
    ∃ first last u, builtins.check_signature first spelling u declaration.ty = ok (.Ok (), last) ∧
      first.en.env = environment ∧ last.en.t = after ∧ declaration.params.val.length = arity.val := by
  unfold builtins.validate at accepted
  simp only [Aeneas.Std.lift, bind_ok, display, alloc.sync.Arc.as_ref] at accepted
  cases kind : declaration.kind
  case Axiom => exact False.elim (gate kind)
  all_goals
    simp only [kind, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq, q, mk, lift, ind,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, reserved] at accepted
  all_goals
    repeat' first
    | (guard_cursor_call accepted builtins.check_signature
       obtain ⟨last, checked, terms⟩ := builtin_signature_tail accepted
       refine ⟨_, last, _, checked, createdFrame.2.1, terms, ?_⟩
       scalar_tac)
    | (guard_cursor_call accepted check.Checker.new
       obtain ⟨checker, createdRun, accepted⟩ := bind_eq_ok accepted
       have createdFrame := Inductive.checker_new_shape createdRun)
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at accepted; done)
    | (fail_if_no_progress dsimp! (config := {zeta := true, iota := true, proj := true}) only at accepted)
    | (fail_if_no_progress simp only [Aeneas.Std.lift, bind_ok, Aeneas.Std.bind_assoc] at accepted)
    | split at accepted
    | (guard_cursor_bind accepted
       obtain ⟨value, hr, accepted⟩ := bind_eq_ok accepted)
  all_goals first
  | contradiction
  | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at accepted)

/-- A successful monomorphic validation starts signature comparison in the
supplied term store and environment. Allocator and checking-scope choices do
not change either input. -/
theorem builtin_validate_monomorphic_site {before after : term.Terms} {environment declaration spelling shape}
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = ok spelling)
    (gate : declaration.kind ≠ .Axiom)
    (q : spelling ≠ toStr "Quot") (mk : spelling ≠ toStr "Quot.mk")
    (lift : spelling ≠ toStr "Quot.lift") (ind : spelling ≠ toStr "Quot.ind")
    (reserved : builtins.reserved_shape spelling = ok (some (0#usize, shape)))
    (accepted : builtins.validate before environment declaration = ok (.Ok (), after)) :
    ∃ first last, builtins.check_signature first spelling 0#u32 declaration.ty = ok (.Ok (), last) ∧
      first.en.t = before ∧ first.en.env = environment ∧ last.en.t = after := by
  unfold builtins.validate at accepted
  simp only [Aeneas.Std.lift, bind_ok, display, alloc.sync.Arc.as_ref] at accepted
  cases kind : declaration.kind
  case Axiom => exact False.elim (gate kind)
  all_goals
    simp only [kind, bind_ok, Str.Insts.CoreCmpPartialEqStr.eq, q, mk, lift, ind,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, reserved] at accepted
  all_goals
    repeat' first
    | (guard_cursor_call accepted builtins.check_signature
       obtain ⟨last, checked, terms⟩ := builtin_signature_tail accepted
       exact ⟨_, last, checked, createdFrame.1, createdFrame.2.1, terms⟩)
    | (guard_cursor_call accepted core.mem.take
       obtain ⟨⟨taken, replacement⟩, takenRun, accepted⟩ := bind_eq_ok accepted
       have original := Inductive.mem_take_original takenRun
       dsimp only at original
       subst taken)
    | (guard_cursor_call accepted check.Checker.new
       obtain ⟨checker, createdRun, accepted⟩ := bind_eq_ok accepted
       have createdFrame := Inductive.checker_new_shape createdRun)
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at accepted; done)
    | (fail_if_no_progress dsimp! (config := {zeta := true, iota := true, proj := true}) only at accepted)
    | (fail_if_no_progress simp only [Aeneas.Std.lift, bind_ok, Aeneas.Std.bind_assoc] at accepted)
    | split at accepted
    | (guard_cursor_bind accepted
       obtain ⟨value, hr, accepted⟩ := bind_eq_ok accepted)
  all_goals first
  | contradiction
  | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at accepted)

/-- Every successfully checked ordinary reserved declaration has the validated
universe arity and a positive syntactic comparison to the validator's exact
canonical representative, constructed in the supplied environment. -/
theorem builtin_validated_comparison {before after : term.Terms}
    {environment declaration spelling arity shape}
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = ok spelling)
    (gate : declaration.kind ≠ .Axiom)
    (q : spelling ≠ toStr "Quot") (mk : spelling ≠ toStr "Quot.mk")
    (lift : spelling ≠ toStr "Quot.lift") (ind : spelling ≠ toStr "Quot.ind")
    (reserved : builtins.reserved_shape spelling = ok (some (arity, shape)))
    (accepted : builtins.validate before environment declaration = ok (.Ok (), after)) :
    declaration.params.val.length = arity.val ∧ ∃ first last u expected,
      first.en.env = environment ∧
      builtins.expected_type first spelling u = ok (.Ok expected, last) ∧
      term.Terms.same_structure last.en.t declaration.ty expected = ok true ∧ last.en.t = after := by
  obtain ⟨first, last, u, checked, frame, terms, universeArity⟩ :=
    builtin_validate_signature_site display gate q mk lift ind reserved accepted
  obtain ⟨expected, generated, compared⟩ := builtin_signature_compared checked
  exact ⟨universeArity, first, last, u, expected, frame, generated, compared, terms⟩

end Kernel.Proof.Native
