import Proof.Terms.SameStructure
import Proof.Terms.LocalAssignment

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Native

/-- A successful reserved-signature check retains the generated canonical
representative and the actual positive syntactic comparison. Conversion is
not used by this validator. -/
theorem builtin_signature_compared {before after : check.Checker} {spelling : Str} {u ty : U32}
    (accepted : builtins.check_signature before spelling u ty = ok (.Ok (), after)) :
    ∃ expected, builtins.expected_type before spelling u = ok (.Ok expected, after) ∧
      term.Terms.same_structure after.en.t ty expected = ok true := by
  unfold builtins.check_signature at accepted
  obtain ⟨⟨result, built⟩, generated, accepted⟩ := bind_eq_ok accepted
  cases result with
  | Err error => cases Result.ok_injective accepted
  | Ok expected =>
    obtain ⟨matched, compared, accepted⟩ := bind_eq_ok accepted
    cases matched with
    | true =>
      cases Result.ok_injective accepted
      exact ⟨expected, generated, compared⟩
    | false =>
      dsimp only at accepted
      obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
      obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
      obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
      obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
      obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted
      cases Result.ok_injective accepted

/-- The installed signature has exactly the source syntax of the canonical
representative built by a successful reserved-signature check. -/
theorem builtin_signature_reads {before after : check.Checker} {spelling : Str} {u ty : U32}
    {environment locals expression}
    (storage : ArenaWF after.en.t.scope.nodes)
    (accepted : builtins.check_signature before spelling u ty = ok (.Ok (), after))
    (canonical : ∀ expected, builtins.expected_type before spelling u = ok (.Ok expected, after) →
      ExprReads after.en.t environment locals expected expression) :
    ExprReads after.en.t environment locals ty expression := by
  obtain ⟨expected, generated, compared⟩ := builtin_signature_compared accepted
  exact Terms.same_structure_reads storage (canonical expected generated) compared

/-- Appending syntax and names preserves an established reserved signature.
Declaration installation and replacement must retain this certificate for
whichever declaration the current world holds. -/
theorem builtin_signature_reads_mono {t t' environment environment' locals ty expression}
    (signature : ExprReads t environment locals ty expression)
    (growth : ReadingExtends t t' environment environment') :
    ExprReads t' environment' locals ty expression := signature.mono growth

/-- A checked closed declaration signature restricts to its committed source
reading. Only the committed type's reading is transported into the checking
store; temporary canonical syntax need not survive a later scratch rewind. -/
theorem builtin_closed_signature_restrict {committed checking : term.Terms}
    {environment environment' locals ty actual expected}
    (stored : ExprReads committed environment noLocals ty actual)
    (growth : ReadingExtends committed checking environment environment')
    (validated : ExprReads checking environment' locals ty expected) :
    ExprReads committed environment noLocals ty expected := by
  have reassigned : ExprReads committed environment locals ty actual :=
    Terms.exprReads_locals_mono stored (by intro i type impossible; cases impossible)
  have equality := validated.functional (reassigned.mono growth)
  exact equality ▸ stored

end Kernel.Proof.Native
