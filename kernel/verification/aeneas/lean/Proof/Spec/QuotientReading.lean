import Proof.Spec.QuotientModel
import Proof.Inductive.CheckerDefeq
import Proof.Nbe.QuotSignatures

open Aeneas Aeneas.Std Result
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

/-- The generated quotient checker compares the supplied declaration type
with its constructed expected type, then checks the supplied type's sort.
The expected term belongs to the prepared checker, not necessarily its input
arena. Successful comparison does not assert syntactic equality. -/
theorem quotient_check_calls {before after declaration kind quot mk eq u v}
    (accepted : quotient.check_quotient_type before declaration kind quot mk eq u v =
      ok (.Ok (), after)) :
    ∃ prepared expected compared level,
      check.Checker.defeq prepared declaration.ty expected = ok (.Ok true, compared) ∧
      check.Checker.infer_sort compared declaration.ty true = ok (.Ok level, after) := by
  unfold quotient.check_quotient_type at accepted
  obtain ⟨⟨su, t⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨prop, t1⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨alpha, ck1⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨a, ck2⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨b, ck3⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨s, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨rt, ck4⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨rel, ck5⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨s1, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨q, t2⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨s2, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨q1, t3⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨isType, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨prepared, expected⟩, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  obtain ⟨⟨verdict, compared⟩, comparison, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
  cases verdict with
  | Err error => simp at accepted
  | Ok result =>
    cases result with
    | false =>
      obtain ⟨_, _, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
      cases Result.ok_injective accepted
    | true =>
      obtain ⟨⟨sortResult, sorted⟩, sorting, accepted⟩ := Proof.Fixpoint.bind_eq_ok accepted
      cases sortResult with
      | Err error => simp at accepted
      | Ok level =>
        cases Result.ok_injective accepted
        exact ⟨prepared, expected, compared, level, comparison, sorting⟩

universe w
variable {V : Type w} [SetTheory V]

/-- Domain evidence obtained by interpreting the accepted comparison with
`Quot.lift`'s expected signature. It retains each binder's domain, including
the major premise, rather than only the full Pi type's denotation. -/
structure QuotLiftDomains (u v : Nat) (A R B f h q : V) : Prop where
  type : A ∈ˢ (univ u : V)
  relation : R ∈ˢ relSpace V A
  result : B ∈ˢ (univ v : V)
  function : f ∈ˢ piV A fun _ => B
  respects : h ∈ˢ quotInvSpace V A R f
  major : q ∈ˢ quotSet u A R

/-- Domain evidence from `Quot.ind`'s accepted comparison. The motive is
proposition-valued at each fitting major premise. -/
structure QuotIndDomains (u : Nat) (A R B h q : V) : Prop where
  type : A ∈ˢ (univ u : V)
  relation : R ∈ˢ relSpace V A
  motive : ∀ x, x ∈ˢ quotSet u A R → app B x ∈ˢ (univZero : V)
  minor : h ∈ˢ piV A fun x => app B (quotClass u A R x)
  major : q ∈ˢ quotSet u A R

/-- Reading a fitting lift telescope and its canonical heads yields positive
computation even with unrelated constructor universes and parameters. -/
theorem quotient_lift_of_domains {u v w : Nat} (hu : 0 < u) {A R B f h X S a : V}
    (domains : QuotLiftDomains u v A R B f h (Nbe.appN (quotMkV V w) [X, S, a])) :
    a ∈ˢ A ∧ Nbe.appN (quotLiftV V u v)
      [A, R, B, f, h, Nbe.appN (quotMkV V w) [X, S, a]] = app f a :=
  quotient_lift_positive (Nat.ne_of_gt hu) domains.type domains.relation domains.result
    domains.function domains.respects domains.major

/-- Reading a fitting induction telescope yields its positive computation
law without a constructor telescope or parameter-equality premise. -/
theorem quotient_induction_of_domains {u w : Nat} (hu : 0 < u) {A R B h X S a : V}
    (domains : QuotIndDomains u A R B h (Nbe.appN (quotMkV V w) [X, S, a])) :
    a ∈ˢ A ∧ Nbe.appN (pt : V)
      [A, R, B, h, Nbe.appN (quotMkV V w) [X, S, a]] = app h a :=
  quotient_induction_positive (Nat.ne_of_gt hu) domains.motive domains.minor domains.major

end Kernel.Proof.ModelConstruction
