import Proof.Nbe.StoredSyntax
import Proof.Nbe.ConstructorFieldLevels
import Proof.Nbe.Contracts
import Proof.Nbe.Sized
import Proof.Terms.LevelEquiv
import ConLeche.Verify.InstLevels

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The installed body and its checked representative have the same syntax after the installed universe parameters are instantiated at the source check's formal parameters. Universe normalization is accounted for by equality at every valuation. Renamed parameters retain support of the installed syntax in its own formal parameters. This is a local syntax certificate, independent of agreement between declaration worlds. -/
def SourceBody (target : World) (parameters : List ConLeche.Name) (term : U32)
    (source : World) (sourceParameters : List ConLeche.Name) (representative : U32) : Prop :=
  parameters.length = sourceParameters.length ∧ ∃ expression,
    ExprReads target.terms target.environment noLocals term expression ∧
    Terms.EvalExprReads source.terms source.environment noLocals representative
      (expression.instantiateLevelParams parameters (sourceParameters.map .param)) ∧
    (parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression)

/-- A body is its own representative under its own formal universe parameters. -/
theorem SourceBody.refl {W parameters term expression}
    (reading : ExprReads W.terms W.environment noLocals term expression) :
    SourceBody W parameters term W parameters term := by
  refine ⟨rfl, expression, reading, ?_, .inl rfl⟩
  rw [ConLeche.Expr.instantiateLevelParams_self]
  exact .of_reads reading

/-- Appended target syntax preserves a source body's exact checked representative; its source world and source check are retained. -/
theorem SourceBody.mono {W W' parameters term source sourceParameters representative}
    (body : SourceBody W parameters term source sourceParameters representative)
    (growth : ReadingExtends W.terms W'.terms W.environment W'.environment) :
    SourceBody W' parameters term source sourceParameters representative := by
  obtain ⟨arity, expression, target, checked, hygiene⟩ := body
  exact ⟨arity, expression, target.mono growth, checked, hygiene⟩

/-- Appended source syntax retains the universe-instance reading of a representative. Checking derivations and declaration changes are separate from this syntax-only fact. -/
theorem SourceBody.source_mono {target parameters term source source' sourceParameters representative}
    (body : SourceBody target parameters term source sourceParameters representative)
    (growth : ReadingExtends source.terms source'.terms source.environment source'.environment) :
    SourceBody target parameters term source' sourceParameters representative := by
  obtain ⟨arity, expression, targetRead, representativeRead, hygiene⟩ := body
  exact ⟨arity, expression, targetRead, representativeRead.mono growth, hygiene⟩

/-- A rule replacement's recorded agreement in its checking world. Identical representatives use the same occurrence. A changed representative retains both actual evaluations and the positive conversion, with their exact combined derivation size. The comparison retains its actual cache orientation. No comparison is asserted in the replacement world. -/
inductive RuleLink (source : World) (frame : Ctx) (generated supplied : U32) : Nat → Prop
  | same : supplied = generated → RuleLink source frame generated supplied 0
  | compared {generatedCode suppliedCode generatedSize suppliedSize comparisonSize} :
      DerivesS source frame (.eval (.mk id []) generated generatedCode) generatedSize →
      DerivesS source frame (.eval (.mk id []) supplied suppliedCode) suppliedSize →
      (DerivesS source frame (.conv suppliedCode generatedCode) comparisonSize ∨
        DerivesS source frame (.conv generatedCode suppliedCode) comparisonSize) →
      RuleLink source frame generated supplied (generatedSize + suppliedSize + comparisonSize)

/-- Full checking evidence retains its own world and canonical universe instance, rather than replaying across declaration replacement. -/
structure CheckedBody (target : World) (parameters : List ConLeche.Name) (term : U32) where
  source : World
  sourceMatching : ∃ names engine, StructuralWorldMatches source names engine
  sourceNodes : source.SyntaxStored
  sourceParameters : List ConLeche.Name
  representative : U32
  reading : SourceBody target parameters term source sourceParameters representative
  checked : FullCheckTemplate source sourceParameters representative

/-- Every final rule retains its generated source rule, both full source checks, and the bounded identity or actual conversion linking that rule to the final body's representative. Constructor and field metadata are unchanged. -/
structure CheckedRule (target : World) (handle : U32) (declaration : DeclInfo) (rule : env.Rule) where
  source : World
  sourceMatching : ∃ names engine, StructuralWorldMatches source names engine
  sourceNodes : source.SyntaxStored
  sourceDeclaration : DeclInfo
  original : env.Rule
  representative : U32
  frame : Ctx
  bound : Nat
  declared : source.decl handle = some sourceDeclaration
  recursor : ∃ np ni nm minors rules k parent,
    sourceDeclaration.kind = .Recursor np ni nm minors rules k parent ∧ original ∈ rules.val
  constructor : original.ctor = rule.ctor
  fields : original.nfields = rule.nfields
  parameters : frame.params = sourceDeclaration.params
  reading : SourceBody target declaration.params rule.rhs source sourceDeclaration.params representative
  generatedCheck : FullCheckTemplate source sourceDeclaration.params original.rhs
  suppliedCheck : FullCheckTemplate source sourceDeclaration.params representative
  agreement : RuleLink source frame original.rhs representative bound

/-- A rule certificate includes the final body's full check at its recorded source world and universe instance. -/
def CheckedRule.body {target handle declaration rule}
    (certificate : CheckedRule target handle declaration rule) :
    CheckedBody target declaration.params rule.rhs :=
  ⟨certificate.source, certificate.sourceMatching, certificate.sourceNodes, certificate.sourceDeclaration.params, certificate.representative,
    certificate.reading, certificate.suppliedCheck⟩

/-- Target syntax growth retains the checked source snapshot and its full derivation. -/
def CheckedBody.mono {target target' parameters term}
    (certificate : CheckedBody target parameters term)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment) :
    CheckedBody target' parameters term :=
  { certificate with reading := certificate.reading.mono growth }

/-- Constructor signatures retain an exact check of the same handle and formal parameters in a closed source world extended by the current world. Rule replacements use the separate source-world body certificate. -/
structure CheckedConstructorType (target : World) (parameters : List ConLeche.Name) (term : U32)
    extends CheckedBody target parameters term where
  sourceClosed : source.Closed
  sourceExtends : WorldExtends source target
  parametersEq : sourceParameters = parameters
  representativeEq : representative = term

/-- The recorded constructor source check transports to the current world. -/
theorem CheckedConstructorType.template {target parameters term}
    (certificate : CheckedConstructorType target parameters term) : FullCheckTemplate target parameters term := by
  have checked := certificate.checked.replay certificate.sourceExtends certificate.sourceClosed
  simpa only [certificate.parametersEq, certificate.representativeEq] using checked

/-- Declaration replacement retains a constructor certificate when its original checking world still extends to the target. The intervening declaration world need not extend. -/
def CheckedConstructorType.retarget {target target' parameters term}
    (certificate : CheckedConstructorType target parameters term)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment)
    (sourceExtends : WorldExtends certificate.source target') : CheckedConstructorType target' parameters term :=
  { certificate.toCheckedBody.mono growth with
    sourceClosed := certificate.sourceClosed
    sourceExtends := sourceExtends
    parametersEq := certificate.parametersEq
    representativeEq := certificate.representativeEq }

/-- Appending a target world preserves the original constructor checking world and its exact signature check. -/
def CheckedConstructorType.mono {target target' parameters term}
    (certificate : CheckedConstructorType target parameters term)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment)
    (extension : WorldExtends target target') : CheckedConstructorType target' parameters term :=
  certificate.retarget growth
    ⟨fun _ _ h => extension.node _ _ (certificate.sourceExtends.node _ _ h),
      fun _ _ h => extension.level _ _ (certificate.sourceExtends.level _ _ h),
      fun _ _ h => extension.decl _ _ (certificate.sourceExtends.decl _ _ h),
      extension.known.trans certificate.sourceExtends.known,
      fun n h => (extension.natOp n (certificate.sourceExtends.classIs h)).trans (certificate.sourceExtends.natOp n h),
      fun _ h => extension.authorized _ (certificate.sourceExtends.authorized _ h)⟩

/-- A definition value is fully inferred and its inferred type converts, in either cache orientation, to the evaluation of its declared type in the same frame. -/
def DefinitionValueCheck (W : World) (parameters : List ConLeche.Name) (value declaredType : U32) : Prop :=
  ∃ frame inferred declared, frame.params = parameters ∧
    InferD W frame .full (.mk id []) value inferred ∧
    EvalD W frame (.mk id []) declaredType declared ∧
    (ConvD W frame inferred declared ∨ ConvD W frame declared inferred)

/-- The recorded inference in a typed definition certificate supplies its full-check template. -/
theorem DefinitionValueCheck.template {W parameters value declaredType}
    (checked : DefinitionValueCheck W parameters value declaredType) : FullCheckTemplate W parameters value := by
  obtain ⟨frame, inferred, declared, params, inference, evaluation, agreement⟩ := checked
  exact ⟨frame, inferred, params, inference⟩

/-- World extension transports a definition's inference, declared-type evaluation and recorded conversion together. -/
theorem DefinitionValueCheck.transport {source target parameters value declaredType}
    (checked : DefinitionValueCheck source parameters value declaredType)
    (extension : WorldExtends source target) (closed : source.Closed) :
    DefinitionValueCheck target parameters value declaredType := by
  obtain ⟨frame, inferred, declared, params, inference, evaluation, agreement⟩ := checked
  exact ⟨frame, inferred, declared, params, extension.derives closed inference,
    extension.derives closed evaluation, agreement.imp (extension.derives closed) (extension.derives closed)⟩

/-- A definition value retains its exact original inference, declared-type evaluation and positive conversion, with a direct extension from the checking source to the current world. -/
structure CheckedDefinitionValue (target : World) (parameters : List ConLeche.Name) (term declaredType : U32)
    extends CheckedBody target parameters term where
  sourceClosed : source.Closed
  sourceExtends : WorldExtends source target
  parametersEq : sourceParameters = parameters
  representativeEq : representative = term
  typing : DefinitionValueCheck source sourceParameters representative declaredType

/-- An installed definition's full inference and recorded agreement with its declared type hold in the current world. -/
theorem CheckedDefinitionValue.valueCheck {target parameters term declaredType}
    (certificate : CheckedDefinitionValue target parameters term declaredType) :
    DefinitionValueCheck target parameters term declaredType := by
  have checked := certificate.typing.transport certificate.sourceExtends certificate.sourceClosed
  simpa only [certificate.parametersEq, certificate.representativeEq] using checked

/-- An installed definition value has its exact full-check template in the current world. -/
theorem CheckedDefinitionValue.template {target parameters term declaredType}
    (certificate : CheckedDefinitionValue target parameters term declaredType) : FullCheckTemplate target parameters term :=
  certificate.valueCheck.template

/-- Retargeting a persistent definition value keeps its original checking source and the entire recorded type comparison, including across replacement of freshly generated recursors. -/
def CheckedDefinitionValue.retarget {target target' parameters term declaredType}
    (certificate : CheckedDefinitionValue target parameters term declaredType)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment)
    (sourceExtends : WorldExtends certificate.source target') : CheckedDefinitionValue target' parameters term declaredType :=
  { certificate.toCheckedBody.mono growth with
    sourceClosed := certificate.sourceClosed
    sourceExtends := sourceExtends
    parametersEq := certificate.parametersEq
    representativeEq := certificate.representativeEq
    typing := certificate.typing }

/-- Appended declarations and syntax preserve a definition value's exact source inference and type comparison. -/
def CheckedDefinitionValue.mono {target target' parameters term declaredType}
    (certificate : CheckedDefinitionValue target parameters term declaredType)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment)
    (extension : WorldExtends target target') : CheckedDefinitionValue target' parameters term declaredType :=
  certificate.retarget growth
    ⟨fun _ _ h => extension.node _ _ (certificate.sourceExtends.node _ _ h),
      fun _ _ h => extension.level _ _ (certificate.sourceExtends.level _ _ h),
      fun _ _ h => extension.decl _ _ (certificate.sourceExtends.decl _ _ h),
      extension.known.trans certificate.sourceExtends.known,
      fun n h => (extension.natOp n (certificate.sourceExtends.classIs h)).trans (certificate.sourceExtends.natOp n h),
      fun _ h => extension.authorized _ (certificate.sourceExtends.authorized _ h)⟩

/-- Every installed safe definition's full inference and recorded conversion to its declared type hold in the current world at its formal universe parameters. -/
def DefinitionBodiesChecked (W : World) : Prop :=
  ∀ handle declaration value hints,
    W.decl handle = some declaration → declaration.kind = .Definition value hints → declaration.Safe →
    DefinitionValueCheck W declaration.params value declaration.ty

/-- Every installed constructor signature has a full check in the current declaration world. -/
def ConstructorTypesChecked (W : World) : Prop :=
  ∀ handle declaration parent params fields,
    W.decl handle = some declaration → declaration.kind = .Constructor parent params fields →
    FullCheckTemplate W declaration.params declaration.ty

/-- Target syntax growth retains the original rule, source checks and sized comparison. -/
def CheckedRule.mono {target target' handle declaration rule}
    (certificate : CheckedRule target handle declaration rule)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment) :
    CheckedRule target' handle declaration rule :=
  { certificate with reading := certificate.reading.mono growth }

/-- Final declaration checking certificates, retaining source worlds and explicit bounded rule links across supplied-rule installation, and source extensions for exact constructor-signature checks and typed definition values. -/
structure CheckedDeclarations (W : World) : Prop where
  types : ∀ handle declaration, W.decl handle = some declaration →
    Nonempty (CheckedBody W declaration.params declaration.ty)
  definitions : ∀ handle declaration value hints,
    W.decl handle = some declaration → declaration.kind = .Definition value hints →
    Nonempty (CheckedDefinitionValue W declaration.params value declaration.ty)
  rules : ∀ handle declaration np ni nm minors rules k parent rule,
    W.decl handle = some declaration → declaration.kind = .Recursor np ni nm minors rules k parent →
    rule ∈ rules.val → Nonempty (CheckedRule W handle declaration rule)
  constructorTypes : ∀ handle declaration parent params fields,
    W.decl handle = some declaration → declaration.kind = .Constructor parent params fields →
    Nonempty (CheckedConstructorType W declaration.params declaration.ty)

/-- Constructor-specific provenance in the declaration certificates supplies the current-world check required by typed substitution. -/
theorem CheckedDeclarations.constructorTypesChecked {W} (checked : CheckedDeclarations W) :
    ConstructorTypesChecked W := by
  intro handle declaration parent params fields declared kind
  obtain ⟨certificate⟩ := checked.constructorTypes handle declaration parent params fields declared kind
  exact certificate.template

/-- Definition-specific source extensions supply the current-world checks used by delta unfolding. -/
theorem CheckedDeclarations.definitionBodiesChecked {W} (checked : CheckedDeclarations W) :
    DefinitionBodiesChecked W := by
  intro handle declaration value hints declared kind safe
  obtain ⟨certificate⟩ := checked.definitions handle declaration value hints declared kind
  exact certificate.valueCheck

/-- Appending target syntax with declarations fixed retains all source snapshots and explicit replacement comparisons. -/
theorem CheckedDeclarations.replay {W W'} (checked : CheckedDeclarations W)
    (growth : ReadingExtends W.terms W'.terms W.environment W'.environment)
    (declarations : W'.decl = W.decl) (extension : WorldExtends W W') : CheckedDeclarations W' where
  types handle declaration found := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.types handle declaration found
    exact ⟨certificate.mono growth⟩
  definitions handle declaration value hints found kind := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.definitions handle declaration value hints found kind
    exact ⟨certificate.mono growth extension⟩
  rules handle declaration np ni nm minors rules k parent rule found kind member := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.rules handle declaration np ni nm minors rules k parent rule found kind member
    exact ⟨certificate.mono growth⟩
  constructorTypes handle declaration parent params fields found kind := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.constructorTypes handle declaration parent params fields found kind
    exact ⟨certificate.mono growth extension⟩

/-- An empty declaration world needs no definition or rule source certificates. -/
theorem CheckedDeclarations.empty {W} (empty : ∀ handle, W.decl handle = none) :
    CheckedDeclarations W where
  types handle _ found := by rw [empty] at found; cases found
  definitions handle _ _ _ found _ := by rw [empty] at found; cases found
  rules handle _ _ _ _ _ _ _ _ _ found _ _ := by rw [empty] at found; cases found
  constructorTypes handle _ _ _ _ found _ := by rw [empty] at found; cases found

/-- The final semantic declaration world combines structural agreement with the full-check templates of every installed executable declaration. Provisional generation and restoration use `StructuralWorldMatches` while their generated certificates are established independently of subsequent rule checks. -/
structure WorldMatches (W : World) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop extends StructuralWorldMatches W names en where
  checkedDeclarations : CheckedDeclarations W
  syntaxStored : W.SyntaxStored
  constructorFieldLevels : ConstructorFieldLevels W

/-- A fully matching installed world supplies SP's current-world constructor-signature hypothesis. -/
theorem WorldMatches.constructorTypesChecked {W names engine} (matching : WorldMatches W names engine) :
    ConstructorTypesChecked W := matching.checkedDeclarations.constructorTypesChecked

/-- A fully matching installed world supplies current-world full checks of safe definition bodies and the recorded agreement with each declared type. -/
theorem WorldMatches.definitionBodiesChecked {W names engine} (matching : WorldMatches W names engine) :
    DefinitionBodiesChecked W := matching.checkedDeclarations.definitionBodiesChecked

end Kernel.Proof.Nbe
