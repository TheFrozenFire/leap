import Proof.Inductive.TemplateInterfaces
import Proof.Nbe.RecursorRuleTyping

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

namespace Needs

/-- SP interface for opening a fully checked Π with a recorded explicit local of its domain type. The full Π check supplies the codomain check under a fresh rigid; the conclusion instantiates that check with the local and retains its sort witness. The stored result uses the closed free-local argument, so ordinary `instantiate1` is capture-safe. -/
def TypedPiLocalOpening (W : World) : Prop :=
  W.SyntaxStored → WorldComplete W → ConstructorTypesChecked W → DefinitionBodiesChecked W →
  NatSuccSignature W → RecursorRulesTyped W → NativeStepsTyped W → QuotSignatures W →
  ∀ Δ G names engine assignment signature domain body argument opened index declaration
      signatureType bodyExpr argumentExpr,
    Inv W G Δ names engine →
    W.node signature = some (.Pi domain body) →
    InferD W Δ .full (.mk id []) signature signatureType →
    Δ.locals index.val = some declaration → declaration.value = none →
    EvalD W Δ (.mk id []) domain declaration.ty →
    W.node argument = some (.Free index) →
    ExprReads W.terms W.environment assignment body bodyExpr →
    ExprReads W.terms W.environment assignment argument argumentExpr →
    argumentExpr.bvarBound = 0 →
    ExprReads W.terms W.environment assignment opened (bodyExpr.instantiate1 argumentExpr) →
    ∃ type level, InferD W Δ .full (.mk id []) opened type ∧ WhnfD W Δ type (.sort level)

end Needs
end Kernel.Proof.Inductive
