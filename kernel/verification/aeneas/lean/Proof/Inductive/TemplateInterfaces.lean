import Proof.Inductive.CheckingInterpretation
import Proof.Nbe.StoredSyntax
import Proof.Nbe.SemanticInst
import Proof.Nbe.SourceInstantiation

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

/-- SP interface: full checks of an ordered local telescope's annotations and body supply the full check of its stored lambda closure. Every annotation uses only the preceding telescope; the body may also use an earlier ambient prefix whose types and definitions are independent of the abstracted suffix. -/
def TypedLocalAbstraction (W : World) : Prop :=
  W.SyntaxStored → WorldComplete W →
  ∀ Δ G names engine assignment ambient binders body closed expression bodyType,
    Inv W G Δ names engine →
    (ambient ++ binders.map Local.id).Nodup →
    TemplateAmbientPrefix ambient binders →
    (∀ index binder, binders[index]? = some binder →
      LocalSupport (ambient ++ (binders.take index).map Local.id) binder.type) →
    (∀ binder ∈ binders, CheckedTemplateBinder W Δ assignment binder) →
    LocalSupport (ambient ++ binders.map Local.id) expression →
    ExprReads W.terms W.environment assignment body expression →
    ExprReads W.terms W.environment assignment closed (bindLambda binders expression) →
    InferD W Δ .full (.mk id []) body bodyType →
    ∃ closedType, InferD W Δ .full (.mk id []) closed closedType

universe v

/-- SEM3 interface: evaluating an actually fully checked type gives the local-type readiness clause, with no source-variable instantiation. Both capture relations are explicit; installer roots have no captured cells. -/
def CheckedTypeEvaluationReady {V : Type v} [ConLeche.SetTheory V]
    (W : World) (R : Reading V) : Prop :=
  ∀ Δ θ captured term type level value values,
    SemWorld W R → FrameSat W R Δ θ →
    CapturesSat W R Δ θ .full captured term values → TypedCaptures W R Δ θ captured term values →
    InferD W Δ .full captured term type → WhnfD W Δ type (.sort level) →
    EvalD W Δ captured term value → ReadyVal W Δ value ⟨.code (.sort level) .atom, []⟩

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
  intro Δ θ captured term type level value values semWorld frame captures typed checked sort evaluated
  obtain ⟨_, denotation, denotes⟩ := realization Δ θ captured term type values semWorld frame captures checked
  have ready : ReadyTerm W Δ captured term type [] :=
    ⟨captured, Δ.params, Δ.scope, .nil, checked, envInst_self⟩
  have result := evaluation Δ θ captured term type [] value values denotation semWorld frame typed ready denotes evaluated
  have readyValue := result.2.1 .atom 0 (.atom (whnf_sort_not_lamType sort))
  exact .conv readyValue rfl (whnf_conv sort) (.atom (by simp [CVal.IsLamType]))

/-- The abstraction interface supplies the exact stored term's full-check template at the checking frame's formal parameters. -/
theorem fullCheckTemplate_of_typedLocalAbstraction {W G Δ names engine assignment ambient binders body closed expression bodyType parameters}
    (abstraction : Needs.TypedLocalAbstraction W)
    (nodes : W.SyntaxStored) (complete : WorldComplete W)
    (invariant : Inv W G Δ names engine)
    (distinct : (ambient ++ binders.map Local.id).Nodup)
    (independent : TemplateAmbientPrefix ambient binders)
    (ordered : ∀ index binder, binders[index]? = some binder →
      LocalSupport (ambient ++ (binders.take index).map Local.id) binder.type)
    (annotations : ∀ binder ∈ binders, CheckedTemplateBinder W Δ assignment binder)
    (supported : LocalSupport (ambient ++ binders.map Local.id) expression)
    (source : ExprReads W.terms W.environment assignment body expression)
    (target : ExprReads W.terms W.environment assignment closed (bindLambda binders expression))
    (checked : InferD W Δ .full (.mk id []) body bodyType)
    (params : Δ.params = parameters) : FullCheckTemplate W parameters closed := by
  obtain ⟨type, inference⟩ := abstraction nodes complete Δ G names engine assignment ambient binders body closed expression bodyType
    invariant distinct independent ordered annotations supported source target checked
  exact ⟨Δ, type, params, inference⟩

end Kernel.Proof.Inductive
