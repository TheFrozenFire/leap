import Proof.Nbe.StoredSyntax

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Syntactic provenance of a stored closed-argument substitution. The body and argument checks belong to the source world, and the target stores their exact substitution. Semantic use must justify instantiation from these recorded checks; this certificate asserts no inference run on the substituted term. -/
structure InstantiatedTemplate (source target : World) (frame : Ctx)
    (assignment : U32 → Option ConLeche.Expr) (captured : CEnv)
    (body argument substituted : U32) (bodyExpr argumentExpr : ConLeche.Expr)
    (argumentType value bodyType : CVal) : Prop where
  syntaxStored : source.SyntaxStored
  closedWorld : source.Closed
  worldExtension : WorldExtends source target
  readingExtension : ReadingExtends source.terms target.terms source.environment target.environment
  bodyReading : ExprReads source.terms source.environment assignment body bodyExpr
  argumentReading : ExprReads source.terms source.environment assignment argument argumentExpr
  substitutedReading : ExprReads target.terms target.environment assignment substituted
    (bodyExpr.instantiate1 argumentExpr)
  closedArgument : argumentExpr.bvarBound = 0
  argumentChecked : InferD source frame .full captured argument argumentType
  argumentEvaluated : EvalD source frame captured argument value
  bodyChecked : InferD source frame .full (captured.push value) body bodyType

end Kernel.Proof.Nbe
