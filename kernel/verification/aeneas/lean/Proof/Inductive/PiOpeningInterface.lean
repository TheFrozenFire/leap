import Proof.Inductive.TemplateInterfaces

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- The actual source Π check and explicit local declaration justify the recorded opening operation. Its codomain check remains under the source check's fresh rigid; the target reading records substitution by the chosen local without asserting inference of the opened syntax. -/
structure PiOpenedTemplate (source target : World) (frame : Ctx)
    (assignment : U32 → Option ConLeche.Expr)
    (signature domain body argument opened index : U32) (declaration : LocalCode)
    (signatureType : CVal) (bodyExpr argumentExpr : ConLeche.Expr) : Prop where
  syntaxStored : source.SyntaxStored
  closedWorld : source.Closed
  worldExtension : WorldExtends source target
  readingExtension : ReadingExtends source.terms target.terms source.environment target.environment
  signatureNode : source.node signature = some (.Pi domain body)
  signatureChecked : InferD source frame .full (.mk id []) signature signatureType
  localDeclaration : frame.locals index.val = some declaration
  explicit : declaration.value = none
  domainEvaluated : EvalD source frame (.mk id []) domain declaration.ty
  argumentNode : source.node argument = some (.Free index)
  argumentChecked : InferD source frame .full (.mk id []) argument declaration.ty
  argumentEvaluated : EvalD source frame (.mk id []) argument (declaration.code index.val)
  bodyReading : ExprReads source.terms source.environment assignment body bodyExpr
  argumentReading : ExprReads source.terms source.environment assignment argument argumentExpr
  closedArgument : argumentExpr.bvarBound = 0
  openedReading : ExprReads target.terms target.environment assignment opened
    (bodyExpr.instantiate1 argumentExpr)

/-- Opening provenance exposes the actual source codomain check at the rigid introduced by its Π inference. -/
theorem PiOpenedTemplate.source_codomain
    {source target frame assignment signature domain body argument opened index declaration signatureType bodyExpr argumentExpr}
    (certificate : PiOpenedTemplate source target frame assignment signature domain body argument opened index
      declaration signatureType bodyExpr argumentExpr) :
    ∃ domainValue fresh bodyType level,
      EvalD source frame (.mk id []) domain domainValue ∧
      (CEnv.mk id []).Below fresh ∧ domainValue.Below fresh ∧
      InferD source frame .full ((CEnv.mk id []).push (.rigidVar fresh domainValue)) body bodyType ∧
      WhnfD source frame bodyType (.sort level) := by
  have checked := certificate.signatureChecked
  have node := certificate.signatureNode
  cases checked <;> simp_all
  exact ⟨_, by assumption, _, by assumption, by assumption, _, by assumption, _, by assumption⟩

namespace Needs

/-- Π opening retains the full source signature check, its explicit local and exact source/target syntax readings. -/
def TypedPiLocalOpening (source target : World) : Prop :=
  ∀ Δ G names engine assignment signature domain body argument opened index declaration
      signatureType bodyExpr argumentExpr,
    Inv source G Δ names engine → WorldExtends source target →
    ReadingExtends source.terms target.terms source.environment target.environment →
    source.node signature = some (.Pi domain body) →
    InferD source Δ .full (.mk id []) signature signatureType →
    Δ.locals index.val = some declaration → declaration.value = none →
    EvalD source Δ (.mk id []) domain declaration.ty →
    source.node argument = some (.Free index) →
    ExprReads source.terms source.environment assignment body bodyExpr →
    ExprReads source.terms source.environment assignment argument argumentExpr →
    argumentExpr.bvarBound = 0 →
    ExprReads target.terms target.environment assignment opened (bodyExpr.instantiate1 argumentExpr) →
    PiOpenedTemplate source target Δ assignment signature domain body argument opened index declaration
      signatureType bodyExpr argumentExpr

end Needs

/-- The source invariant supplies stored syntax and closure; the executed opening supplies its exact substitution reading. -/
theorem typedPiLocalOpening (source target : World) : Needs.TypedPiLocalOpening source target := by
  intro Δ G names engine assignment signature domain body argument opened index declaration
    signatureType bodyExpr argumentExpr invariant extension growth node checked localDeclaration explicit
    domainEvaluated argumentNode sourceRead inputRead closedArgument targetRead
  exact ⟨invariant.syntaxStored, inv_closed invariant, extension, growth, node, checked,
    localDeclaration, explicit, domainEvaluated, argumentNode,
    .inferFree argumentNode localDeclaration (.vNeutral .headLoc .spineNil),
    .free argumentNode localDeclaration, sourceRead, inputRead, closedArgument, targetRead⟩

end Kernel.Proof.Inductive
