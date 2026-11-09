import Proof.Nbe.CaptureSubstitution

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The syntax fragment built from scalar occurrences, applications, projections and lets. Values of this fragment retain no handle for a rewritten binder or string occurrence. -/
def ApplicativeExpr : ConLeche.Expr → Prop
  | .app function argument => ApplicativeExpr function ∧ ApplicativeExpr argument
  | .proj _ _ subject => ApplicativeExpr subject
  | .letE type value body => ApplicativeExpr type ∧ ApplicativeExpr value ∧ ApplicativeExpr body
  | expression => ScalarExpr expression

private theorem eval_app {W frame captured term function argument result}
    (node : W.node term = some (.App function argument))
    (evaluated : EvalD W frame captured term result) :
    ∃ functionValue argumentValue,
      EvalD W frame captured function functionValue ∧
      EvalD W frame captured argument argumentValue ∧
      Derives W frame (.apply functionValue argumentValue result) := by
  cases evaluated <;> simp_all
  exact ⟨_, by assumption, _, by assumption, by assumption⟩

private theorem eval_let {W frame captured term type value body result}
    (node : W.node term = some (.Let type value body))
    (evaluated : EvalD W frame captured term result) :
    ∃ valueCode, EvalD W frame captured value valueCode ∧
      EvalD W frame (captured.push valueCode) body result := by
  cases evaluated <;> simp_all
  exact ⟨_, by assumption, by assumption⟩

private theorem eval_proj {W frame captured term handle index subject result}
    (node : W.node term = some (.Proj handle index subject))
    (evaluated : EvalD W frame captured term result) :
    ∃ subjectValue, EvalD W frame captured subject subjectValue ∧
      Derives W frame (.project subjectValue handle index.val result) := by
  cases evaluated <;> simp_all
  exact ⟨_, by assumption, by assumption⟩

/-- Evaluating an applicative body commutes exactly with substitution of a bound-variable-closed scalar argument, including beneath arbitrary let captures. -/
theorem EvalD.substitute_applicative
    {W G frame names engine assignment sourceEnv targetEnv depth body argument substituted
      bodyExpr argumentExpr value result}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (source : ExprReads W.terms W.environment assignment body bodyExpr)
    (argumentRead : ExprReads W.terms W.environment assignment argument argumentExpr)
    (target : ExprReads W.terms W.environment assignment substituted
      (bodyExpr.instantiate1 argumentExpr depth))
    (bodyFragment : ApplicativeExpr bodyExpr) (argumentScalar : ScalarExpr argumentExpr)
    (argumentClosed : argumentExpr.bvarBound = 0)
    (insertion : CaptureInsertion value depth sourceEnv targetEnv)
    (evaluatedArgument : EvalD W frame targetEnv argument value)
    (evaluated : EvalD W frame sourceEnv body result) :
    EvalD W frame targetEnv substituted result := by
  dsimp only [World.SyntaxStored] at nodes
  induction bodyExpr generalizing sourceEnv targetEnv depth body substituted result with
  | bvar | fvar | sort | const | lit =>
    exact EvalD.substitute_scalar invariant nodes source argumentRead target
      bodyFragment argumentScalar insertion evaluatedArgument evaluated
  | app function argument ihf iha =>
    obtain ⟨functionFragment, argumentFragment⟩ := bodyFragment
    cases source with
    | app sourceNode functionRead argumentRead' =>
      cases target with
      | app targetNode targetFunction targetArgument =>
        obtain ⟨functionValue, argumentValue, functionEval, argumentEval, applied⟩ :=
          eval_app (by simpa only [nodes] using sourceNode) evaluated
        exact .app (by simpa only [nodes] using targetNode)
          (ihf functionRead targetFunction functionFragment insertion evaluatedArgument functionEval)
          (iha argumentRead' targetArgument argumentFragment insertion evaluatedArgument argumentEval) applied
  | letE annotation definition body iht ihv ihb =>
    obtain ⟨_, valueFragment, bodyFragment⟩ := bodyFragment
    cases source with
    | letE sourceNode annotationRead definitionRead bodyRead =>
      cases target with
      | letE targetNode _ targetDefinition targetBody =>
        obtain ⟨valueCode, definitionEval, bodyEval⟩ :=
          eval_let (by simpa only [nodes] using sourceNode) evaluated
        have innerArgument := evaluatedArgument.closed_argument (σ' := targetEnv.push valueCode)
          nodes argumentRead argumentClosed rfl
        exact .letE (by simpa only [nodes] using targetNode)
          (ihv definitionRead targetDefinition valueFragment insertion evaluatedArgument definitionEval)
          (ihb bodyRead targetBody bodyFragment (insertion.push valueCode) innerArgument bodyEval)
  | proj handle index subject ih =>
    obtain ⟨sourceName, sourceIndex, sourceSubject, sourceNode, sourceNameRead, sourceIndexEq, subjectRead⟩ :=
      source.projection_node nodes
    obtain ⟨targetName, targetIndex, targetSubject, targetNode, targetNameRead, targetIndexEq, targetSubjectRead⟩ :=
      target.projection_node nodes
    cases invariant.world.name_unique sourceNameRead targetNameRead
    have sameIndex : sourceIndex = targetIndex := UScalar.eq_of_val_eq (sourceIndexEq.trans targetIndexEq.symm)
    cases sameIndex
    obtain ⟨subjectValue, subjectEval, projected⟩ := eval_proj sourceNode evaluated
    exact .proj targetNode
      (ih subjectRead targetSubjectRead bodyFragment insertion evaluatedArgument subjectEval) projected
  | lam | forallE => cases bodyFragment

/-- Full inference of an applicative body commutes exactly with substitution of a bound-variable-closed scalar argument. Every recursive check and comparison is retained at its actual type. -/
theorem InferD.substitute_applicative
    {W G frame names engine assignment sourceEnv targetEnv depth body argument substituted
      bodyExpr argumentExpr value type}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (source : ExprReads W.terms W.environment assignment body bodyExpr)
    (argumentRead : ExprReads W.terms W.environment assignment argument argumentExpr)
    (target : ExprReads W.terms W.environment assignment substituted
      (bodyExpr.instantiate1 argumentExpr depth))
    (bodyFragment : ApplicativeExpr bodyExpr) (argumentScalar : ScalarExpr argumentExpr)
    (argumentClosed : argumentExpr.bvarBound = 0)
    (insertion : CaptureInsertion value depth sourceEnv targetEnv)
    (evaluatedArgument : EvalD W frame targetEnv argument value)
    (checked : InferD W frame .full sourceEnv body type) :
    InferD W frame .full targetEnv substituted type := by
  dsimp only [World.SyntaxStored] at nodes
  induction bodyExpr generalizing sourceEnv targetEnv depth body substituted type with
  | bvar | fvar | sort | const | lit =>
    exact checked.substitute_scalar invariant nodes source argumentRead target
      bodyFragment argumentScalar insertion evaluatedArgument
  | app function argument ihf iha =>
    obtain ⟨functionFragment, argumentFragment⟩ := bodyFragment
    cases source with
    | app sourceNode functionRead argumentRead' =>
      cases target with
      | app targetNode targetFunction targetArgument =>
        have node := (nodes _).trans sourceNode
        cases checked with
        | appFullUses stored functionCheck reduced pi domain argumentCheck comparison comparison' uses argumentEval instantiated =>
          rw [node] at stored
          cases stored
          exact .appFullUses (by simpa only [nodes] using targetNode)
            (ihf functionRead targetFunction functionFragment insertion evaluatedArgument functionCheck)
            reduced pi domain
            (iha argumentRead' targetArgument argumentFragment insertion evaluatedArgument argumentCheck)
            comparison comparison' uses
            (EvalD.substitute_applicative invariant nodes argumentRead' argumentRead targetArgument
              argumentFragment argumentScalar argumentClosed insertion evaluatedArgument argumentEval) instantiated
        | appFullAvoids stored functionCheck reduced pi domain argumentCheck comparison comparison' avoids instantiated =>
          rw [node] at stored
          cases stored
          exact .appFullAvoids (by simpa only [nodes] using targetNode)
            (ihf functionRead targetFunction functionFragment insertion evaluatedArgument functionCheck)
            reduced pi domain
            (iha argumentRead' targetArgument argumentFragment insertion evaluatedArgument argumentCheck)
            comparison comparison' avoids instantiated
        | _ => simp_all
  | letE annotation definition body iht ihv ihb =>
    obtain ⟨annotationFragment, valueFragment, bodyFragment⟩ := bodyFragment
    cases source with
    | letE sourceNode annotationRead definitionRead bodyRead =>
      cases target with
      | letE targetNode targetAnnotation targetDefinition targetBody =>
        have node := (nodes _).trans sourceNode
        cases checked with
        | letFull stored annotationCheck sort valueCheck annotationEval comparison comparison' valueEval bodyCheck =>
          rw [node] at stored
          cases stored
          rename_i annotationType annotationLevel valueType annotationCode _ boundValue
          have innerArgument := evaluatedArgument.closed_argument (σ' := targetEnv.push boundValue)
            nodes argumentRead argumentClosed rfl
          exact .letFull (by simpa only [nodes] using targetNode)
            (iht annotationRead targetAnnotation annotationFragment insertion evaluatedArgument annotationCheck) sort
            (ihv definitionRead targetDefinition valueFragment insertion evaluatedArgument valueCheck)
            (EvalD.substitute_applicative invariant nodes annotationRead argumentRead targetAnnotation
              annotationFragment argumentScalar argumentClosed insertion evaluatedArgument annotationEval) comparison comparison'
            (EvalD.substitute_applicative invariant nodes definitionRead argumentRead targetDefinition
              valueFragment argumentScalar argumentClosed insertion evaluatedArgument valueEval)
            (ihb bodyRead targetBody bodyFragment (insertion.push boundValue) innerArgument bodyCheck)
        | _ => simp_all
  | proj handle index subject ih =>
    obtain ⟨sourceName, sourceIndex, sourceSubject, sourceNode, sourceNameRead, sourceIndexEq, subjectRead⟩ :=
      source.projection_node nodes
    obtain ⟨targetName, targetIndex, targetSubject, targetNode, targetNameRead, targetIndexEq, targetSubjectRead⟩ :=
      target.projection_node nodes
    cases invariant.world.name_unique sourceNameRead targetNameRead
    have sameIndex : sourceIndex = targetIndex := UScalar.eq_of_val_eq (sourceIndexEq.trans targetIndexEq.symm)
    cases sameIndex
    cases checked with
    | inferProj stored subjectCheck subjectEval projected =>
      rw [sourceNode] at stored
      cases stored
      exact .inferProj targetNode
        (ih subjectRead targetSubjectRead bodyFragment insertion evaluatedArgument subjectCheck)
        (EvalD.substitute_applicative invariant nodes subjectRead argumentRead targetSubjectRead
          bodyFragment argumentScalar argumentClosed insertion evaluatedArgument subjectEval) projected
    | _ => simp_all
  | lam | forallE => cases bodyFragment

/-- The innermost-capture instance used by typed term substitution, for applicative bodies and closed scalar arguments. -/
theorem InferD.substitute_applicative_root
    {W G frame names engine assignment captured body argument substituted
      bodyExpr argumentExpr value type}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (source : ExprReads W.terms W.environment assignment body bodyExpr)
    (argumentRead : ExprReads W.terms W.environment assignment argument argumentExpr)
    (target : ExprReads W.terms W.environment assignment substituted
      (bodyExpr.instantiate1 argumentExpr))
    (bodyFragment : ApplicativeExpr bodyExpr) (argumentScalar : ScalarExpr argumentExpr)
    (argumentClosed : argumentExpr.bvarBound = 0)
    (evaluatedArgument : EvalD W frame captured argument value)
    (checked : InferD W frame .full (captured.push value) body type) :
    InferD W frame .full captured substituted type :=
  checked.substitute_applicative invariant nodes source argumentRead target
    bodyFragment argumentScalar argumentClosed (CaptureInsertion.zero captured value) evaluatedArgument

end Kernel.Proof.Nbe
