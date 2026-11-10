import Proof.Spec.ExecutionAgreement

open Aeneas Aeneas.Std ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- A neutral value carries its head and every elimination, including the
arguments hidden behind an unreduced constant. -/
theorem supported_neutral {head : CHead} {spine : List CElim}
    (headSupport : Supported R allowed (.head head))
    (spineSupport : ∀ elimination ∈ spine, Supported R allowed (.elim elimination)) :
    Supported R allowed (.value (.neutral head spine)) := by
  apply supported_value
  intro child member
  simp only [subjectChildren, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨elimination, member, rfl⟩
  · exact headSupport
  · exact spineSupport elimination member

/-- Each elimination of a supported neutral retains its complete support. -/
theorem Supported.neutral_elim {head : CHead} {spine : List CElim}
    (support : Supported R allowed (.value (.neutral head spine)))
    {elimination} (member : elimination ∈ spine) :
    Supported R allowed (.elim elimination) :=
  support.child (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨elimination, member, rfl⟩))

/-- The argument of an application elimination retains its own support. -/
theorem Supported.elim_argument {value : CVal}
    (support : Supported R allowed (.elim (.app value))) :
    Supported R allowed (.value value) :=
  support.child (by simp [subjectChildren])

/-- A selected constructor field is already supported by its neutral spine. -/
theorem Supported.constructor_field {head : CHead} {spine : List CElim}
    (support : Supported R allowed (.value (.neutral head spine)))
    {index : Nat} {value : CVal} (field : spine[index]? = some (.app value)) :
    Supported R allowed (.value value) :=
  (support.neutral_elim (List.mem_of_getElem? field)).elim_argument

/-- Neutral application retains the support of both operands. -/
theorem Supported.neutral_app {head : CHead} {spine : List CElim} {value : CVal}
    (functionSupport : Supported R allowed (.value (.neutral head spine)))
    (argumentSupport : Supported R allowed (.value value)) :
    Supported R allowed (.value (.neutral head (spine ++ [.app value]))) := by
  apply supported_neutral
  · exact functionSupport.child (by simp [subjectChildren])
  · intro elimination member
    rcases List.mem_append.mp member with old | fresh
    · exact functionSupport.neutral_elim old
    · simp only [List.mem_singleton] at fresh
      subst elimination
      intro n use
      cases use with
      | child member use =>
        simp only [subjectChildren, List.mem_singleton] at member
        subst_vars
        exact argumentSupport n use

/-- A delayed binder keeps its domain, complete capture and suspended body. -/
theorem supported_lam {domain body : U32} {capture : CEnv}
    (domainSupport : Supported R allowed (.term domain))
    (captureSupport : Supported R allowed (.capture capture))
    (bodySupport : Supported R allowed (.term body)) :
    Supported R allowed (.value (.lam domain capture body)) := by
  apply supported_value
  intro child member
  simp only [subjectChildren, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> assumption

/-- A lambda's stored body is a supported source for beta reduction. -/
theorem Supported.lam_parts {domain body : U32} {capture : CEnv}
    (support : Supported R allowed (.value (.lam domain capture body))) :
    Supported R allowed (.term domain) ∧ Supported R allowed (.capture capture) ∧
      Supported R allowed (.term body) :=
  ⟨support.child (by simp [subjectChildren]), support.child (by simp [subjectChildren]),
    support.child (by simp [subjectChildren])⟩

/-- Application support includes both operands, even when beta discards one. -/
theorem supported_apply {function argument result : CVal}
    (functionSupport : Supported R allowed (.value function))
    (argumentSupport : Supported R allowed (.value argument))
    (resultSupport : Supported R allowed (.value result)) :
    Supported R allowed (.form (.apply function argument result)) := by
  apply supported_form
  intro child member
  simp only [formSubjects, List.mem_append, List.mem_singleton] at member
  rcases member with (rfl | rfl) | rfl <;> assumption

/-- Successful beta evaluation supplies the complete dependency-scoped
application derivation without replacing its result witness. -/
theorem scoped_beta {W : World} {frame domain body capture argument result}
    (functionSupport : Supported R allowed (.value (.lam domain capture body)))
    (argumentSupport : Supported R allowed (.value argument))
    (bodyCheck : ScopedDerives W R allowed frame
      (.eval (capture.push argument) body result)) :
    ScopedDerives W R allowed frame (.apply (.lam domain capture body) argument result) :=
  .beta bodyCheck bodyCheck.frameSupport
    (supported_apply functionSupport argumentSupport (supported_eval_parts bodyCheck.formSupport).2.2)

/-- The constructor expansion of a successor uses its named head and the
complete expansion of its predecessor. -/
theorem supported_nat_successor {k : Nat}
    (successor : allowed natSuccName)
    (predecessor : Supported R allowed (.value (.nat k))) :
    Supported R allowed (.value (.nat (k + 1))) := by
  apply supported_value
  intro child member
  simp only [subjectChildren, List.mem_singleton] at member
  subst child
  intro n use
  cases use with
  | expr occurrence =>
    cases occurrence with
    | nat expanded =>
      change Spec.ExprUses (.app (.const natSuccName []) (.lit (.natVal k))) n at expanded
      cases expanded with
      | appLeft head => cases head; exact successor
      | appRight tail =>
        exact predecessor n (.child (by simp [subjectChildren]) (.expr tail))
  | child member _ => cases member

/-- The two successful neutral-application rules preserve support. The
successor shortcut retains the literal's recursive constructor dependencies. -/
theorem scoped_neutral_apply {W : World} (matching : ReadingMatches W R)
    {frame head spine argument result}
    (derived : Derives W frame (.apply (.neutral head spine) argument result))
    (frameSupport : Supported R allowed (.frame frame))
    (functionSupport : Supported R allowed (.value (.neutral head spine)))
    (argumentSupport : Supported R allowed (.value argument)) :
    ScopedDerives W R allowed frame (.apply (.neutral head spine) argument result) := by
  cases derived with
  | succLit known =>
    rename_i n us k
    have named := matching.known (W.known.nat_succ, natSuccName)
      (by simp [knownNames]) _ known
    have headSupport : Supported R allowed (.head (.const n us .Constructor)) :=
      functionSupport.child (by simp [subjectChildren])
    have nameSupport : Supported R allowed (.name n) :=
      headSupport.child (by simp [subjectChildren])
    have successor := nameSupport _ (.name named)
    exact .succLit known frameSupport
      (supported_apply functionSupport argumentSupport (supported_nat_successor successor argumentSupport))
  | neutralApp stuck =>
    exact .neutralApp stuck frameSupport
      (supported_apply functionSupport argumentSupport (functionSupport.neutral_app argumentSupport))

/-- Projection support retains the structure owner as well as the projected
value and result. -/
theorem supported_project {source result : CVal} {owner : U32} {index : Nat}
    (sourceSupport : Supported R allowed (.value source))
    (ownerSupport : Supported R allowed (.name owner))
    (resultSupport : Supported R allowed (.value result)) :
    Supported R allowed (.form (.project source owner index result)) := by
  apply supported_form
  intro child member
  simp only [formSubjects, List.mem_append, List.mem_singleton] at member
  rcases member with (rfl | rfl) | rfl <;> assumption

/-- A stuck projection appends exactly its supported owner name to the
original neutral's spine. -/
theorem Supported.neutral_proj {head : CHead} {spine : List CElim} {owner : U32} {index : Nat}
    (sourceSupport : Supported R allowed (.value (.neutral head spine)))
    (ownerSupport : Supported R allowed (.name owner)) :
    Supported R allowed (.value (.neutral head (spine ++ [.proj owner index]))) := by
  apply supported_neutral
  · exact sourceSupport.child (by simp [subjectChildren])
  · intro elimination member
    rcases List.mem_append.mp member with old | fresh
    · exact sourceSupport.neutral_elim old
    · simp only [List.mem_singleton] at fresh
      subst elimination
      intro n use
      cases use with
      | child member use =>
        simp only [subjectChildren, List.mem_singleton] at member
        subst_vars
        exact ownerSupport n use

/-- A constructor projection returns an already supported field from the
original neutral, rather than choosing an existential replacement value. -/
theorem scoped_ctor_projection {W : World} {frame constructor levels spine owner index declaration
    parameters fields result}
    (lookup : W.decl constructor = some declaration)
    (kind : declaration.kind = .Constructor owner parameters fields)
    (plain : NoProj spine) (selected : spine[parameters.val + index]? = some (.app result))
    (frameSupport : Supported R allowed (.frame frame))
    (sourceSupport : Supported R allowed (.value (.neutral (.const constructor levels .Constructor) spine)))
    (ownerSupport : Supported R allowed (.name owner)) :
    ScopedDerives W R allowed frame
      (.project (.neutral (.const constructor levels .Constructor) spine) owner index result) := by
  apply ScopedDerives.ctorProj lookup kind plain selected frameSupport
  apply supported_form
  intro child member
  simp only [formSubjects, List.mem_append, List.mem_singleton] at member
  rcases member with (rfl | rfl) | rfl
  · exact sourceSupport
  · exact ownerSupport
  · exact sourceSupport.constructor_field selected

/-- Constructor and stuck projections obtain their scoped derivation from
the returned raw projection evidence, with no new result choice. -/
theorem scoped_neutral_project {W : World} {frame head spine owner index result}
    (derived : Derives W frame (.project (.neutral head spine) owner index result))
    (frameSupport : Supported R allowed (.frame frame))
    (sourceSupport : Supported R allowed (.value (.neutral head spine)))
    (ownerSupport : Supported R allowed (.name owner)) :
    ScopedDerives W R allowed frame (.project (.neutral head spine) owner index result) := by
  cases derived with
  | ctorProj lookup kind plain selected =>
    exact scoped_ctor_projection lookup kind plain selected frameSupport sourceSupport ownerSupport
  | neutralProj stuck =>
    exact .neutralProj stuck frameSupport
      (supported_project sourceSupport ownerSupport (sourceSupport.neutral_proj ownerSupport))

end Kernel.Proof.ModelConstruction
