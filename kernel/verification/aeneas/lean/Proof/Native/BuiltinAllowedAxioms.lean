import Proof.Native.BuiltinInstallation
import Proof.Native.FixedComparisonReduction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
namespace Kernel.Proof.Native

/-- The axiom declarations that undergo reserved-signature validation. -/
inductive ValidatedAxiom
  | propext | choice | quotSound

def ValidatedAxiom.spelling : ValidatedAxiom → String
  | .propext => "propext" | .choice => "Classical.choice" | .quotSound => "Quot.sound"

def ValidatedAxiom.arity : ValidatedAxiom → Usize
  | .propext => 0#usize | .choice | .quotSound => 1#usize

private theorem axiom_cmp0 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "propext") =
      ok (decide (a.spelling = "propext")) := by cases a <;> cbv

private theorem axiom_cmp1 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Classical.choice") =
      ok (decide (a.spelling = "Classical.choice")) := by cases a <;> cbv

private theorem axiom_cmp2 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Quot.sound") =
      ok (decide (a.spelling = "Quot.sound")) := by cases a <;> cbv

private theorem axiom_cmp3 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Quot") =
      ok (decide (a.spelling = "Quot")) := by cases a <;> cbv

private theorem axiom_cmp4 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Quot.mk") =
      ok (decide (a.spelling = "Quot.mk")) := by cases a <;> cbv

private theorem axiom_cmp5 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Quot.lift") =
      ok (decide (a.spelling = "Quot.lift")) := by cases a <;> cbv

private theorem axiom_cmp6 (a : ValidatedAxiom) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Quot.ind") =
      ok (decide (a.spelling = "Quot.ind")) := by cases a <;> cbv

private theorem axiom_reserved (a : ValidatedAxiom) :
    builtins.reserved_shape (toStr a.spelling) = ok (some (a.arity, .Axiom)) := by
  cases a <;> cbv

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Each permitted axiom reaches its own canonical reserved-signature comparison.
The result is syntactic `same_structure`, with the exact generated representative
at the declaration's checked universe arity. Other axioms have no such claim. -/
theorem builtin_validated_axiom_comparison {before after : term.Terms} {environment declaration}
    (axiomName : ValidatedAxiom)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = ok (toStr axiomName.spelling))
    (kind : declaration.kind = .Axiom)
    (accepted : builtins.validate before environment declaration = ok (.Ok (), after)) :
    declaration.params.val.length = axiomName.arity.val ∧ ∃ first last u expected,
      first.en.env = environment ∧
      builtins.expected_type first (toStr axiomName.spelling) u = ok (.Ok expected, last) ∧
      term.Terms.same_structure last.en.t declaration.ty expected = ok true ∧ last.en.t = after := by
  unfold builtins.validate at accepted
  simp only [Aeneas.Std.lift, bind_ok, display, alloc.sync.Arc.as_ref, kind,
    axiom_cmp0, axiom_cmp1, axiom_cmp2, axiom_cmp3, axiom_cmp4, axiom_cmp5, axiom_cmp6,
    axiom_reserved] at accepted
  cases axiomName <;> simp [ValidatedAxiom.spelling, bind_ok, lift] at accepted
  all_goals split at accepted
  all_goals
    repeat' first
    | (guard_cursor_call accepted builtins.check_signature
       obtain ⟨last, checked, terms⟩ := builtin_signature_tail accepted
       obtain ⟨expected, generated, compared⟩ := builtin_signature_compared checked
       exact ⟨by assumption, _, last, _, expected, createdFrame.2.1, generated, compared, terms⟩)
    | (guard_cursor_call accepted check.Checker.new
       obtain ⟨checker, createdRun, accepted⟩ := bind_eq_ok accepted
       have createdFrame := Inductive.checker_new_shape createdRun)
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at accepted; done)
    | (fail_if_no_progress dsimp! (config := {zeta := true, iota := true, proj := true}) only at accepted)
    | (fail_if_no_progress simp only [Aeneas.Std.lift, bind_ok, Aeneas.Std.bind_assoc] at accepted)
    | split at accepted
    | (guard_cursor_bind accepted
       obtain ⟨value, hr, accepted⟩ := bind_eq_ok accepted)

end Kernel.Proof.Native
