import Proof.Nbe.CheckedRuleCertificates

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Subject reduction at the formal constructor application. Application typing is expressed by value spines, so the certificate requires no temporary application nodes in the installed world. The left spine starts at the recursor's declared type; the right spine starts at the fully checked stored RHS. -/
structure RuleApplicationCheck (W : World) (handle : U32) (declaration : DeclInfo)
    (rule : env.Rule) where
  frame : Ctx
  parameters : frame.params = declaration.params
  nparams : Usize
  nindices : Usize
  nmotives : Usize
  nminors : Usize
  rules : alloc.vec.Vec env.Rule
  k : Bool
  parent : U32
  kind : declaration.kind = .Recursor nparams nindices nmotives nminors rules k parent
  member : rule ∈ rules.val
  leading : List CVal
  fields : List CVal
  indices : List CVal
  leadingCount : leading.length = nparams.val + nmotives.val + nminors.val
  fieldCount : fields.length = rule.nfields.val
  indexCount : indices.length = nindices.val
  formal : ∃ identifiers : List Nat, identifiers.Nodup ∧
    List.Forall₂ (fun argument index => ∃ entry,
      frame.locals index = some entry ∧ entry.value = none ∧ argument = entry.code index)
      (leading ++ fields) identifiers
  constructorDeclaration : DeclInfo
  constructorDeclared : W.decl rule.ctor = some constructorDeclaration
  constructorKind : constructorDeclaration.kind = .Constructor parent nparams rule.nfields
  constructorLevels : List Lvl
  constructorType : CVal
  constructorResult : CVal
  constructorHeadChecked : Derives W frame (.headTy .full
    (.const rule.ctor constructorLevels .Constructor) constructorType)
  constructorApplied : Derives W frame (.spine .full
    (.neutral (.const rule.ctor constructorLevels .Constructor) []) constructorType
    ((leading.take nparams.val ++ fields).map CElim.app) constructorResult)
  recursorType : CVal
  expected : CVal
  rhsType : CVal
  rhsValue : CVal
  inferred : CVal
  leftHeadChecked : Derives W frame (.headTy .full
    (.const handle (paramLevels declaration.params) .Recursor) recursorType)
  leftChecked : Derives W frame (.spine .full
    (.neutral (.const handle (paramLevels declaration.params) .Recursor) []) recursorType
    ((leading ++ indices ++ [CVal.neutral (.const rule.ctor constructorLevels .Constructor)
      ((leading.take nparams.val ++ fields).map CElim.app)]).map CElim.app) expected)
  rightChecked : InferD W frame .full (.mk id []) rule.rhs rhsType
  rightEvaluated : EvalD W frame (.mk id []) rule.rhs rhsValue
  rightApplied : Derives W frame (.spine .full rhsValue rhsType
    ((leading ++ fields).map CElim.app) inferred)
  agreement : ConvD W frame inferred expected ∨ ConvD W frame expected inferred

/-- Subject reduction retains the full check of the stored RHS at its declaration's formal universe parameters. -/
theorem RuleApplicationCheck.template {W handle declaration rule}
    (checked : RuleApplicationCheck W handle declaration rule) :
    FullCheckTemplate W declaration.params rule.rhs :=
  ⟨checked.frame, checked.rhsType, checked.parameters, checked.rightChecked⟩

/-- Appended declarations transport the declared left result, RHS inference, value spines and recorded comparison together. -/
def RuleApplicationCheck.transport {source target handle declaration rule}
    (checked : RuleApplicationCheck source handle declaration rule)
    (extension : WorldExtends source target) (closed : source.Closed) :
    RuleApplicationCheck target handle declaration rule :=
  { checked with
    constructorDeclared := extension.decl _ _ checked.constructorDeclared
    constructorHeadChecked := extension.derives closed checked.constructorHeadChecked
    constructorApplied := extension.derives closed checked.constructorApplied
    leftHeadChecked := extension.derives closed checked.leftHeadChecked
    leftChecked := extension.derives closed checked.leftChecked
    rightChecked := extension.derives closed checked.rightChecked
    rightEvaluated := extension.derives closed checked.rightEvaluated
    rightApplied := extension.derives closed checked.rightApplied
    agreement := checked.agreement.imp (extension.derives closed) (extension.derives closed) }

/-- An installed rule retains its original checking source, generic subject-reduction check and `RuleLink`, together with its subject-reduction check in the current world. Supplied representatives keep their original source rather than requiring the replacement world to extend that source. -/
structure CheckedRuleTyping (W : World) (handle : U32) (declaration : DeclInfo) (rule : env.Rule)
    extends CheckedRule W handle declaration rule where
  sourceApplication : RuleApplicationCheck source handle sourceDeclaration original
  currentApplication : RuleApplicationCheck W handle declaration rule

/-- Appending syntax and declarations preserves the original rule source and link while transporting its current-world subject-reduction evidence. -/
def CheckedRuleTyping.mono {source target handle declaration rule}
    (certificate : CheckedRuleTyping source handle declaration rule)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (extension : WorldExtends source target) (closed : source.Closed) :
    CheckedRuleTyping target handle declaration rule :=
  { certificate.toCheckedRule.mono growth with
    sourceApplication := certificate.sourceApplication
    currentApplication := certificate.currentApplication.transport extension closed }

/-- Every installed recursor rule has generic subject-reduction evidence in the current world and retains its original checking source and replacement comparison. This is the named recursor-typing hypothesis used by generated-rule and final-package assembly. -/
def RecursorRulesTyped (W : World) : Prop :=
  ∀ handle declaration np ni nm minors rules k parent rule,
    W.decl handle = some declaration → declaration.kind = .Recursor np ni nm minors rules k parent →
    rule ∈ rules.val → Nonempty (CheckedRuleTyping W handle declaration rule)

/-- The named current-world hypothesis supplies each installed rule's full RHS template. -/
theorem RecursorRulesTyped.template {W} (typed : RecursorRulesTyped W)
    {handle declaration np ni nm minors rules k parent rule}
    (declared : W.decl handle = some declaration)
    (kind : declaration.kind = .Recursor np ni nm minors rules k parent) (member : rule ∈ rules.val) :
    FullCheckTemplate W declaration.params rule.rhs := by
  obtain ⟨certificate⟩ := typed handle declaration np ni nm minors rules k parent rule declared kind member
  exact certificate.currentApplication.template

end Kernel.Proof.Nbe
