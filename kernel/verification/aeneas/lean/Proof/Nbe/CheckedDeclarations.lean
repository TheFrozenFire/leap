import Proof.Nbe.StoredSyntax
import Proof.Nbe.Contracts
import Proof.Nbe.Sized
import Proof.Terms.LevelEquiv
import ConLeche.Verify.InstLevels

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The installed body and its checked representative have the same syntax after the installed universe parameters are instantiated at the source check's formal parameters. Universe normalization is accounted for by equality at every valuation. This is a local syntax certificate, independent of agreement between declaration worlds. -/
def SourceBody (target : World) (parameters : List ConLeche.Name) (term : U32)
    (source : World) (sourceParameters : List ConLeche.Name) (representative : U32) : Prop :=
  parameters.length = sourceParameters.length ∧ ∃ expression,
    ExprReads target.terms target.environment noLocals term expression ∧
    Terms.EvalExprReads source.terms source.environment noLocals representative
      (expression.instantiateLevelParams parameters (sourceParameters.map .param))

/-- A body is its own representative under its own formal universe parameters. -/
theorem SourceBody.refl {W parameters term expression}
    (reading : ExprReads W.terms W.environment noLocals term expression) :
    SourceBody W parameters term W parameters term := by
  refine ⟨rfl, expression, reading, ?_⟩
  rw [ConLeche.Expr.instantiateLevelParams_self]
  exact .of_reads reading

/-- Appended target syntax preserves a source body's exact checked representative; its source world and source check are retained. -/
theorem SourceBody.mono {W W' parameters term source sourceParameters representative}
    (body : SourceBody W parameters term source sourceParameters representative)
    (growth : ReadingExtends W.terms W'.terms W.environment W'.environment) :
    SourceBody W' parameters term source sourceParameters representative := by
  obtain ⟨arity, expression, target, checked⟩ := body
  exact ⟨arity, expression, target.mono growth, checked⟩

/-- Appended source syntax retains the universe-instance reading of a representative. Checking derivations and declaration changes are separate from this syntax-only fact. -/
theorem SourceBody.source_mono {target parameters term source source' sourceParameters representative}
    (body : SourceBody target parameters term source sourceParameters representative)
    (growth : ReadingExtends source.terms source'.terms source.environment source'.environment) :
    SourceBody target parameters term source' sourceParameters representative := by
  obtain ⟨arity, expression, targetRead, representativeRead⟩ := body
  exact ⟨arity, expression, targetRead, representativeRead.mono growth⟩

/-- A rule replacement's recorded agreement in its checking world. Identical representatives use the same occurrence. A changed representative retains both actual evaluations and the positive conversion, with their exact combined derivation size. Conversion is oriented as in `check_supplied_rules`: supplied code against generated code. No comparison is asserted in the replacement world. -/
inductive RuleLink (source : World) (frame : Ctx) (generated supplied : U32) : Nat → Prop
  | same : supplied = generated → RuleLink source frame generated supplied 0
  | compared {generatedCode suppliedCode generatedSize suppliedSize comparisonSize} :
      DerivesS source frame (.eval (.mk id []) generated generatedCode) generatedSize →
      DerivesS source frame (.eval (.mk id []) supplied suppliedCode) suppliedSize →
      DerivesS source frame (.conv suppliedCode generatedCode) comparisonSize →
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

/-- Target syntax growth retains the original rule, source checks and sized comparison. -/
def CheckedRule.mono {target target' handle declaration rule}
    (certificate : CheckedRule target handle declaration rule)
    (growth : ReadingExtends target.terms target'.terms target.environment target'.environment) :
    CheckedRule target' handle declaration rule :=
  { certificate with reading := certificate.reading.mono growth }

/-- Final declaration checking certificates, retaining source worlds and explicit bounded rule links across supplied-rule installation. -/
structure CheckedDeclarations (W : World) : Prop where
  types : ∀ handle declaration, W.decl handle = some declaration →
    Nonempty (CheckedBody W declaration.params declaration.ty)
  definitions : ∀ handle declaration value hints,
    W.decl handle = some declaration → declaration.kind = .Definition value hints →
    Nonempty (CheckedBody W declaration.params value)
  rules : ∀ handle declaration np ni nm minors rules k parent rule,
    W.decl handle = some declaration → declaration.kind = .Recursor np ni nm minors rules k parent →
    rule ∈ rules.val → Nonempty (CheckedRule W handle declaration rule)

/-- Appending target syntax with declarations fixed retains all source snapshots and explicit replacement comparisons. -/
theorem CheckedDeclarations.replay {W W'} (checked : CheckedDeclarations W)
    (growth : ReadingExtends W.terms W'.terms W.environment W'.environment)
    (declarations : W'.decl = W.decl) : CheckedDeclarations W' where
  types handle declaration found := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.types handle declaration found
    exact ⟨certificate.mono growth⟩
  definitions handle declaration value hints found kind := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.definitions handle declaration value hints found kind
    exact ⟨certificate.mono growth⟩
  rules handle declaration np ni nm minors rules k parent rule found kind member := by
    rw [declarations] at found
    obtain ⟨certificate⟩ := checked.rules handle declaration np ni nm minors rules k parent rule found kind member
    exact ⟨certificate.mono growth⟩

/-- An empty declaration world needs no definition or rule source certificates. -/
theorem CheckedDeclarations.empty {W} (empty : ∀ handle, W.decl handle = none) :
    CheckedDeclarations W where
  types handle _ found := by rw [empty] at found; cases found
  definitions handle _ _ _ found _ := by rw [empty] at found; cases found
  rules handle _ _ _ _ _ _ _ _ _ found _ _ := by rw [empty] at found; cases found

/-- The final semantic declaration world combines structural agreement with the full-check templates of every installed executable declaration. Provisional generation and restoration use `StructuralWorldMatches` while their generated certificates are established independently of subsequent rule checks. -/
structure WorldMatches (W : World) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop extends StructuralWorldMatches W names en where
  checkedDeclarations : CheckedDeclarations W
  syntaxStored : W.SyntaxStored

end Kernel.Proof.Nbe
