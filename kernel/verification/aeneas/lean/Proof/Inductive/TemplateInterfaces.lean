import Proof.Inductive.CheckingInterpretation
import Proof.Inductive.StoredSyntax
import Proof.Nbe.SemanticInst
import Proof.Nbe.SourceInstantiation
import Proof.Inductive.WorldClosure
import Proof.Nbe.RecursorRuleTyping

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A local used by binder closure retains the full sort check of its annotation and the evaluation identifying the frame's recorded type. -/
structure CheckedTemplateBinder (W : World) (Δ : Ctx)
    (assignment : U32 → Option ConLeche.Expr) (binder : Local) : Prop where
  declared : ∃ declaration, Δ.locals binder.id = some declaration ∧ declaration.value = none ∧
    ∃ annotation type level,
      ExprReads W.terms W.environment assignment annotation binder.type ∧
      InferD W Δ .full (.mk id []) annotation type ∧ WhnfD W Δ type (.sort level) ∧
      EvalD W Δ (.mk id []) annotation declaration.ty

/-- Ambient locals precede every local being abstracted. The evaluator invariant scopes each ambient type and definition to its earlier raw declarations, excluding dependencies on the abstracted suffix. -/
def TemplateAmbientPrefix (ambient : List Nat) (binders : List Local) : Prop :=
  ∀ index ∈ ambient, ∀ binder ∈ binders, index < binder.id

/-- Ordered ambient declarations keep their types and definitions scoped before every abstracted binder. -/
theorem template_ambient_declarations_scoped {W G Δ names engine ambient binders}
    (invariant : Inv W G Δ names engine) (ordered : TemplateAmbientPrefix ambient binders) :
    ∀ index ∈ ambient, ∀ type value, Δ.termLocals[index]? = some (type, value) →
      ∀ binder ∈ binders, TermScoped W binder.id type ∧
        ∀ expression, value = some expression → TermScoped W binder.id expression := by
  intro index member type value present binder abstracted
  obtain ⟨typeScoped, valueScoped⟩ := invariant.termScopes.declarations index type value present
  have bound := Nat.le_of_lt (ordered index member binder abstracted)
  exact ⟨typeScoped.mono bound, fun expression defined => (valueScoped expression defined).mono bound⟩

/-- Provenance of an exact stored lambda abstraction. Annotation and body checks remain in their source world; ordered support and the ambient prefix record the dependencies being closed. The target reading is the mathematical abstraction, with no asserted inference run on it. -/
structure AbstractedTemplate (source target : World) (frame : Ctx)
    (assignment : U32 → Option ConLeche.Expr) (ambient : List Nat) (binders : List Local)
    (body closed : U32) (expression : ConLeche.Expr) (bodyType : CVal) : Prop where
  syntaxStored : source.SyntaxStored
  closedWorld : source.Closed
  worldExtension : WorldExtends source target
  readingExtension : ReadingExtends source.terms target.terms source.environment target.environment
  distinct : (ambient ++ binders.map Local.id).Nodup
  ambientPrefix : TemplateAmbientPrefix ambient binders
  ambientDeclarations : ∀ index ∈ ambient, ∀ type value, frame.termLocals[index]? = some (type, value) →
    ∀ binder ∈ binders, TermScoped source binder.id type ∧
      ∀ expression, value = some expression → TermScoped source binder.id expression
  ordered : ∀ index binder, binders[index]? = some binder →
    LocalSupport (ambient ++ (binders.take index).map Local.id) binder.type
  annotations : ∀ binder ∈ binders, CheckedTemplateBinder source frame assignment binder
  supported : LocalSupport (ambient ++ binders.map Local.id) expression
  bodyReading : ExprReads source.terms source.environment assignment body expression
  abstractedReading : ExprReads target.terms target.environment assignment closed (bindLambda binders expression)
  bodyChecked : InferD source frame .full (.mk id []) body bodyType

/-- The local arguments used by generation contain no loose term indices, so they satisfy the closed-argument substitution interface. -/
theorem template_arguments_closed (binders : List Local) :
    ∀ argument ∈ arguments binders, argument.bvarBound = 0 := by
  intro argument member
  obtain ⟨binder, _, rfl⟩ := List.mem_map.mp member
  rfl

namespace Needs

/-- Substitution retains the actual source checks, argument evaluation and exact stored syntax as an instantiation certificate. Its source world precedes the target syntax extension; no successful inference on the substituted term is asserted. -/
def TypedTermSubstitution (W : World) : Prop :=
  W.SyntaxStored → W.Closed →
  ∀ target Δ assignment captured body argument substituted bodyExpr argumentExpr argumentType value bodyType,
    WorldExtends W target →
    ReadingExtends W.terms target.terms W.environment target.environment →
    ExprReads W.terms W.environment assignment body bodyExpr →
    ExprReads W.terms W.environment assignment argument argumentExpr →
    ExprReads target.terms target.environment assignment substituted (bodyExpr.instantiate1 argumentExpr) →
    argumentExpr.bvarBound = 0 →
    InferD W Δ .full captured argument argumentType → EvalD W Δ captured argument value →
    InferD W Δ .full (captured.push value) body bodyType →
    InstantiatedTemplate W target Δ assignment captured body argument substituted
      bodyExpr argumentExpr argumentType value bodyType

/-- Local abstraction retains exact source checks and the stored closure reading, together with the ambient-prefix and telescope support evidence. It produces provenance rather than algorithmic inference of the closure. -/
def TypedLocalAbstraction (W : World) : Prop :=
  ∀ target Δ G names engine assignment ambient binders body closed expression bodyType,
    Inv W G Δ names engine →
    WorldExtends W target →
    ReadingExtends W.terms target.terms W.environment target.environment →
    (ambient ++ binders.map Local.id).Nodup →
    TemplateAmbientPrefix ambient binders →
    (∀ index binder, binders[index]? = some binder →
      LocalSupport (ambient ++ (binders.take index).map Local.id) binder.type) →
    (∀ binder ∈ binders, CheckedTemplateBinder W Δ assignment binder) →
    LocalSupport (ambient ++ binders.map Local.id) expression →
    ExprReads W.terms W.environment assignment body expression →
    ExprReads target.terms target.environment assignment closed (bindLambda binders expression) →
    InferD W Δ .full (.mk id []) body bodyType →
    AbstractedTemplate W target Δ assignment ambient binders body closed expression bodyType

universe v

/-- SEM3 interface: evaluating an actually fully checked type gives the local-type readiness clause (`ReadyLocalType`), under the source instantiation the evaluation supplies: the checks of the definition bodies it unfolds, the typings of the recursor rules it applies, and the λ body checks the type's own full inference records. Both capture relations are explicit; installer roots have no captured cells, and captured cells mention no rigid variable. -/
def CheckedTypeEvaluationReady {V : Type v} [ConLeche.SetTheory V]
    (W : World) (R : Reading V) : Prop :=
  DefinitionBodiesChecked W → RecursorRulesTyped W →
  ∀ {history : Spec.DeclHistory} Δ θ captured term type level value values origins,
    SemWorld history W R → FrameSat W R Δ θ →
    EnvSat W R Δ θ (Mentions W term) captured values origins → TypedCaptures W R Δ θ captured term values →
    (∀ i a, captured.cell i = some a → a.Below 0) →
    InferD W Δ .full captured term type → WhnfD W Δ type (.sort level) →
    EvalD W Δ captured term value → ReadyLocalType W R Δ θ value

end Needs

/-- Exact substitution readings package the original checks without replaying algorithmic inference. -/
theorem typedTermSubstitution (W : World) : Needs.TypedTermSubstitution W := by
  intro nodes closed target Δ assignment captured body argument substituted bodyExpr argumentExpr
    argumentType value bodyType worldGrowth readingGrowth bodyRead argumentRead targetRead
    closedArgument argumentChecked argumentEvaluated bodyChecked
  exact {
    syntaxStored := nodes, closedWorld := closed, worldExtension := worldGrowth,
    readingExtension := readingGrowth, bodyReading := bodyRead, argumentReading := argumentRead,
    substitutedReading := targetRead, closedArgument := closedArgument,
    argumentChecked := argumentChecked, argumentEvaluated := argumentEvaluated, bodyChecked := bodyChecked }

/-- Full realization and evaluation soundness discharge the local-type readiness interface at the actual sort witness. -/
theorem checkedTypeEvaluationReady_of_semantics {V : Type v} [ConLeche.SetTheory V]
    {W : World} {R : Reading V} (realization : RealizeFull W R) (evaluation : EvalSound W R) :
    Needs.CheckedTypeEvaluationReady W R := by
  intro _ _ _ Δ θ captured term type level value values origins semWorld frame captures typed rigidFree checked sort
    evaluated
  obtain ⟨_, denotation, denotes⟩ := realization Δ θ captured term type values origins semWorld frame captures checked
  have ready : ReadyTerm W Δ captured term type [] :=
    ⟨captured, Δ.params, Δ.scope, .nil, checked, envInst_self⟩
  obtain ⟨_, ⟨entries, _, satisfied, bounded, readyValue⟩, _⟩ :=
    evaluation Δ θ captured term type [] value values denotation semWorld frame typed ready denotes evaluated
  have rigidFreeEntries := bounded 0 fun i a _ cell => rigidFree i a cell
  refine ⟨level, entries ++ [], ⟨.conv (readyValue .atom 0 (.atom (whnf_sort_not_lamType sort))) rfl
    (.inl (whnf_conv sort)) (.atom (by simp [CVal.IsLamType])), fun entry member => ?_⟩, fun entry member => ?_⟩
  · rw [List.append_nil] at member; exact satisfied entry member
  · rw [List.append_nil] at member; exact rigidFreeEntries entry member

/-- Exact abstraction readings retain the original checks and the independence of the earlier ambient declarations. -/
theorem typedLocalAbstraction (W : World) : Needs.TypedLocalAbstraction W := by
  intro target Δ G names engine assignment ambient binders body closed expression bodyType
    invariant worldGrowth readingGrowth distinct independent ordered annotations supported source targetRead checked
  exact {
    syntaxStored := invariant.syntaxStored, closedWorld := inv_closed invariant,
    worldExtension := worldGrowth, readingExtension := readingGrowth,
    distinct := distinct, ambientPrefix := independent,
    ambientDeclarations := template_ambient_declarations_scoped invariant independent,
    ordered := ordered, annotations := annotations, supported := supported,
    bodyReading := source, abstractedReading := targetRead, bodyChecked := checked }

end Kernel.Proof.Inductive
