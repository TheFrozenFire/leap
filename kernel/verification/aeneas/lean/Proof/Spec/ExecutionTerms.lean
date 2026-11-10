import Proof.Spec.ExecutionCodes

open Aeneas Aeneas.Std ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- Well-formed source storage gives a reading for each occupied world node.
The arena invariant supplies totality independently of constant support. -/
theorem world_term_reading {W : World} (matching : ReadingMatches W R)
    (termsWF : Terms.TermsWF R.t R.env R.locals) {handle node}
    (stored : W.node handle = some node) :
    ∃ expression, Spec.ExprReads R.t R.env R.locals handle expression := by
  apply termsWF.reads handle node
  rw [← matching.nodes]
  exact stored

/-- Every stored child of a supported readable expression is supported.
This covers discarded let annotations and the source of a projection as well
as the children that a particular evaluator branch visits. -/
theorem supported_node_child {W : World} (matching : ReadingMatches W R)
    (termsWF : Terms.TermsWF R.t R.env R.locals) {handle node child}
    (stored : W.node handle = some node) (member : child ∈ nodeChildren node)
    (support : Supported R allowed (.term handle)) :
    Supported R allowed (.term child) := by
  obtain ⟨expression, reading⟩ := world_term_reading matching termsWF stored
  rw [matching.nodes] at stored
  cases reading with
  | app indexed fn arg =>
    cases stored.symm.trans indexed
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact supported_term_of_reading fn fun n use => support n (.term (.app indexed fn arg) (.appLeft use))
    · exact supported_term_of_reading arg fun n use => support n (.term (.app indexed fn arg) (.appRight use))
  | lam indexed domain body =>
    cases stored.symm.trans indexed
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact supported_term_of_reading domain fun n use => support n (.term (.lam indexed domain body) (.lamType use))
    · exact supported_term_of_reading body fun n use => support n (.term (.lam indexed domain body) (.lamBody use))
  | pi indexed domain body =>
    cases stored.symm.trans indexed
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact supported_term_of_reading domain fun n use => support n (.term (.pi indexed domain body) (.piType use))
    · exact supported_term_of_reading body fun n use => support n (.term (.pi indexed domain body) (.piBody use))
  | letE indexed type value body =>
    cases stored.symm.trans indexed
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact supported_term_of_reading type fun n use => support n (.term (.letE indexed type value body) (.letType use))
    · exact supported_term_of_reading value fun n use => support n (.term (.letE indexed type value body) (.letValue use))
    · exact supported_term_of_reading body fun n use => support n (.term (.letE indexed type value body) (.letBody use))
  | proj indexed named arg =>
    cases stored.symm.trans indexed
    simp only [nodeChildren, List.mem_singleton] at member
    subst child
    exact supported_term_of_reading arg fun n use => support n (.term (.proj indexed named arg) (.projArg use))
  | bound indexed => cases stored.symm.trans indexed; cases member
  | free indexed _ => cases stored.symm.trans indexed; cases member
  | sort indexed _ => cases stored.symm.trans indexed; cases member
  | const indexed _ _ => cases stored.symm.trans indexed; cases member
  | nat indexed _ => cases stored.symm.trans indexed; cases member
  | str indexed => cases stored.symm.trans indexed; cases member

/-- A readable projection's owner name is part of its source support, even
when projecting a neutral does not inspect the declaration's type. -/
theorem supported_projection_owner {W : World} (matching : ReadingMatches W R)
    (termsWF : Terms.TermsWF R.t R.env R.locals) {handle owner index argument}
    (stored : W.node handle = some (.Proj owner index argument))
    (support : Supported R allowed (.term handle)) :
    Supported R allowed (.name owner) := by
  obtain ⟨expression, reading⟩ := world_term_reading matching termsWF stored
  rw [matching.nodes] at stored
  cases reading with
  | proj indexed named arg =>
    cases stored.symm.trans indexed
    intro n use
    cases use with
    | «name» other =>
      have canonical : Spec.CNameReads R.env owner _ := ⟨_, named, rfl⟩
      cases other.functional canonical
      exact support _ (.term (.proj indexed named arg) .projName)
    | child member _ => cases member
  | _ => simp_all

/-- The actual recursive application witnesses compose into scoped
evaluation with the same intermediate values and final result. -/
theorem scoped_eval_application {W : World} {frame capture term function argument fn arg result}
    (stored : W.node term = some (.App function argument))
    (captureSupport : Supported R allowed (.capture capture))
    (sourceSupport : Supported R allowed (.term term))
    (functionCheck : ScopedDerives W R allowed frame (.eval capture function fn))
    (argumentCheck : ScopedDerives W R allowed frame (.eval capture argument arg))
    (applied : ScopedDerives W R allowed frame (.apply fn arg result)) :
    ScopedDerives W R allowed frame (.eval capture term result) :=
  .app stored functionCheck argumentCheck applied applied.frameSupport
    (supported_eval captureSupport sourceSupport
      (applied.formSupport.child (by simp [subjectChildren, formSubjects])))

/-- Let evaluation retains its annotation in the root support while the
recursive checks use the actual bound value and pushed environment. -/
theorem scoped_eval_let {W : World} {frame capture term type value body bound result}
    (stored : W.node term = some (.Let type value body))
    (captureSupport : Supported R allowed (.capture capture))
    (sourceSupport : Supported R allowed (.term term))
    (valueCheck : ScopedDerives W R allowed frame (.eval capture value bound))
    (bodyCheck : ScopedDerives W R allowed frame (.eval (capture.push bound) body result)) :
    ScopedDerives W R allowed frame (.eval capture term result) :=
  .letE stored valueCheck bodyCheck bodyCheck.frameSupport
    (supported_eval captureSupport sourceSupport (supported_eval_parts bodyCheck.formSupport).2.2)

/-- Projection evaluation retains the actual structure and field witnesses. -/
theorem scoped_eval_projection {W : World} {frame capture term owner index argument recordValue result}
    (stored : W.node term = some (.Proj owner index argument))
    (captureSupport : Supported R allowed (.capture capture))
    (sourceSupport : Supported R allowed (.term term))
    (structureCheck : ScopedDerives W R allowed frame (.eval capture argument recordValue))
    (projected : ScopedDerives W R allowed frame (.project recordValue owner index.val result)) :
    ScopedDerives W R allowed frame (.eval capture term result) :=
  .proj stored structureCheck projected projected.frameSupport
    (supported_eval captureSupport sourceSupport
      (projected.formSupport.child (by simp [subjectChildren, formSubjects])))

end Kernel.Proof.ModelConstruction
