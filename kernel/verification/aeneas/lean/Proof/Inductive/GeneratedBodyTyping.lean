import Proof.Inductive.GeneratedTemplateIntegration
import Proof.Inductive.RuleApplications
import Proof.Nbe.InferAppsBT

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- The Π exposure, argument-domain comparison and codomain instantiation for an application, independent of the inference proofs of its function and argument. -/
inductive CheckedApplication (W : World) (Δ : Ctx) (captured : CEnv)
    (functionType argumentType : CVal) (argument : U32) (resultType : CVal) : Prop
  | uses {pi domain value} : WhnfD W Δ functionType pi → IsPi pi →
      Derives W Δ (.dom pi domain) → (ConvD W Δ domain argumentType ∨ ConvD W Δ argumentType domain) → PiUses W pi →
      EvalD W Δ captured argument value → InstD W Δ pi value resultType →
      CheckedApplication W Δ captured functionType argumentType argument resultType
  | avoids {pi domain} : WhnfD W Δ functionType pi → IsPi pi →
      Derives W Δ (.dom pi domain) → (ConvD W Δ domain argumentType ∨ ConvD W Δ argumentType domain) → PiAvoids W pi →
      InstD W Δ pi .unused resultType →
      CheckedApplication W Δ captured functionType argumentType argument resultType

/-- Full function and argument checks combine with the recorded application compatibility. -/
theorem CheckedApplication.infer {W Δ captured functionType argumentType function argument result resultType}
    (application : CheckedApplication W Δ captured functionType argumentType argument resultType)
    (node : W.node result = some (.App function argument))
    (functionChecked : InferD W Δ .full captured function functionType)
    (argumentChecked : InferD W Δ .full captured argument argumentType) :
    InferD W Δ .full captured result resultType := by
  cases application with
  | uses weakHead pi domain comparison uses evaluated instantiated =>
    obtain ⟨_, forward, backward⟩ := ConvD.oriented comparison
    exact .appFullUses node functionChecked weakHead pi domain argumentChecked forward backward uses evaluated
      instantiated
  | avoids weakHead pi domain comparison avoids instantiated =>
    obtain ⟨_, forward, backward⟩ := ConvD.oriented comparison
    exact .appFullAvoids node functionChecked weakHead pi domain argumentChecked forward backward avoids
      instantiated

/-- A stored application spine has the evaluator's forward application path. -/
theorem _root_.Kernel.Proof.Nbe.AppliedTerms.appPath {W head arguments result}
    (stored : AppliedTerms W head arguments result) : AppPathBT W head arguments result := by
  have append : ∀ {first middle last leading trailing},
      AppPathBT W first leading middle → AppPathBT W middle trailing last →
      AppPathBT W first (leading ++ trailing) last := by
    intro first middle last leading trailing path tail
    induction path with
    | done => exact tail
    | step node rest ih => exact .step node (ih tail)
  induction stored with
  | nil => exact .done
  | snoc previous node ih => exact append ih (.step node .done)

/-- Full argument traversal checks the exact stored application, including all argument-domain comparisons. -/
theorem _root_.Kernel.Proof.Nbe.AppliedTerms.infer_full {W Δ captured head arguments result headType resultType}
    (stored : AppliedTerms W head arguments result)
    (headChecked : InferD W Δ .full captured head headType)
    (argumentsChecked : InferAppsBT W Δ .full captured (.value headType) arguments resultType) :
    InferD W Δ .full captured result resultType := by
  apply stored.appPath.infer argumentsChecked
  intro type materialized
  cases materialized
  exact headChecked

/-- The two executable application calls constructing a minor body preserve its full typing. No full check of the resulting scratch term is assumed. -/
theorem rule_body_full {W G Δ names engine terms middle after minor fields hypotheses first body headType bodyType}
    (storage : ArenaWF terms.scope.nodes)
    (firstCall : term.Terms.apps terms minor fields = ok (first, middle))
    (secondCall : term.Terms.apps middle first hypotheses = ok (body, after))
    (growth : ArenaExtends after.scope.nodes engine.t.scope.nodes)
    (invariant : Inv W G Δ names engine)
    (headChecked : InferD W Δ .full (.mk id []) minor headType)
    (argumentsChecked : InferAppsBT W Δ .full (.mk id []) (.value headType)
      (fields.val ++ hypotheses.val) bodyType) :
    InferD W Δ .full (.mk id []) body bodyType :=
  (((rule_apps_shape storage firstCall secondCall).mono growth).in_world invariant).infer_full
    headChecked argumentsChecked

/-- An executable recursive-call body applies the selected recursor to parameters, motives, minors, indices and the field applied to its own telescope. -/
theorem recursive_call_body_full
    {W G Δ names engine} {generator : inductive.Recursors}
    {terms t1 t2 t3 t4 t5 t6 field xs indices
      head parameterized motivated minored indexed fieldApplied body recursorType fieldType indexedType fieldResult resultType}
    (storage : ArenaWF terms.scope.nodes)
    (parameterCall : term.Terms.apps terms head generator.params = ok (parameterized, t1))
    (motiveCall : term.Terms.apps t1 parameterized generator.motives = ok (motivated, t2))
    (minorCall : term.Terms.apps t2 motivated generator.minors = ok (minored, t3))
    (indexCall : term.Terms.apps t3 minored indices = ok (indexed, t4))
    (fieldCall : term.Terms.apps t4 field xs = ok (fieldApplied, t5))
    (bodyCall : term.Terms.app t5 indexed fieldApplied = ok (body, t6))
    (growth : ArenaExtends t6.scope.nodes engine.t.scope.nodes)
    (invariant : Inv W G Δ names engine)
    (headChecked : InferD W Δ .full (.mk id []) head recursorType)
    (fieldChecked : InferD W Δ .full (.mk id []) field fieldType)
    (fieldArguments : InferAppsBT W Δ .full (.mk id []) (.value fieldType) xs.val fieldResult)
    (prefixChecked : InferAppsBT W Δ .full (.mk id []) (.value recursorType)
      (((generator.params.val ++ generator.motives.val) ++ generator.minors.val) ++ indices.val) indexedType)
    (major : CheckedApplication W Δ (.mk id []) indexedType fieldResult fieldApplied resultType) :
    InferD W Δ .full (.mk id []) fieldApplied fieldResult ∧
      InferD W Δ .full (.mk id []) body resultType := by
  have storage1 := apps_arena_wf storage parameterCall
  have storage2 := apps_arena_wf storage1 motiveCall
  have storage3 := apps_arena_wf storage2 minorCall
  have storage4 := apps_arena_wf storage3 indexCall
  have storage5 := apps_arena_wf storage4 fieldCall
  obtain ⟨_, parameters⟩ := apps_shape_extend storage (.nil : StoredApplications terms head [] head) parameterCall
  obtain ⟨_, motives⟩ := apps_shape_extend storage1 parameters motiveCall
  obtain ⟨_, minors⟩ := apps_shape_extend storage2 motives minorCall
  obtain ⟨_, indexedSpine⟩ := apps_shape_extend storage3 minors indexCall
  obtain ⟨fieldGrowth, fieldSpine⟩ := apps_shape_extend storage4 (.nil : StoredApplications t4 field [] field) fieldCall
  obtain ⟨bodyGrowth, bodyNode⟩ := app_shape storage5 bodyCall
  have finalGrowth : ArenaExtends t5.scope.nodes engine.t.scope.nodes :=
    fun handle node stored => growth _ _ (bodyGrowth _ _ stored)
  have fieldInference := ((fieldSpine.mono finalGrowth).in_world invariant).infer_full fieldChecked fieldArguments
  have recursorInference := (((indexedSpine.mono fieldGrowth).mono finalGrowth).in_world invariant).infer_full
    headChecked prefixChecked
  exact ⟨fieldInference, major.infer (invariant.worldNode (growth _ _ bodyNode)) recursorInference fieldInference⟩

/-- The domain annotation of a fully checked Π has its own full sort check. -/
theorem checked_pi_annotation {W Δ captured signature annotation body signatureType}
    (node : W.node signature = some (.Pi annotation body))
    (checked : InferD W Δ .full captured signature signatureType) :
    ∃ type level, InferD W Δ .full captured annotation type ∧ WhnfD W Δ type (.sort level) := by
  cases checked <;> simp_all
  exact ⟨_, by assumption, _, by assumption⟩

/-- A recorded local whose annotation is the domain of a fully checked Π has the binder certificate needed for lambda closure. -/
theorem checkedTemplateBinder_of_checked_pi {W G Δ names engine assignment binder signature annotation body signatureType}
    (invariant : Inv W G Δ names engine)
    (raw : engine.locals.val[binder.id]? = some (annotation, none))
    (recorded : (Δ.locals binder.id).isSome)
    (reading : ExprReads W.terms W.environment assignment annotation binder.type)
    (node : W.node signature = some (.Pi annotation body))
    (checked : InferD W Δ .full (.mk id []) signature signatureType) :
    CheckedTemplateBinder W Δ assignment binder := by
  obtain ⟨type, level, annotationChecked, sorted⟩ := checked_pi_annotation node checked
  exact checkedTemplateBinder_of_recorded invariant raw recorded reading annotationChecked sorted

/-- Executed binder closure receives its body check from full traversal of the stored applications. The remaining annotation and telescope premises are the local certificates consumed by SP's abstraction interface. -/
theorem LambdaClosing.source_abstraction_of_applications
    {W target G Δ names before after body closed groups binders assignment expression bodyType ambient head arguments headType}
    (trace : LambdaClosing before body groups closed after)
    (invariant : Inv W G Δ names before.en)
    (extension : WorldExtends W target)
    (storage : target.terms = after.en.t)
    (environment : target.environment = before.en.env)
    (sourceNames : Levels.NamesInjective before.en.env.name_keys)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body expression)
    (bounded : ∀ vars ∈ groups, vars.val.length ≤ U32.max)
    (readings : List.Forall₂
      (fun vars bs => List.Forall₂ (BinderReading before.en.t before.en.env assignment before.en.locals) vars.val bs)
      groups binders)
    (distinct : (ambient ++ (closingBinders binders).map Local.id).Nodup)
    (independent : TemplateAmbientPrefix ambient (closingBinders binders))
    (ordered : ∀ index binder, (closingBinders binders)[index]? = some binder →
      LocalSupport (ambient ++ ((closingBinders binders).take index).map Local.id) binder.type)
    (annotations : ∀ binder ∈ closingBinders binders, CheckedTemplateBinder W Δ assignment binder)
    (supported : LocalSupport (ambient ++ (closingBinders binders).map Local.id) expression)
    (applications : StoredApplications before.en.t head arguments body)
    (headChecked : InferD W Δ .full (.mk id []) head headType)
    (argumentsChecked : InferAppsBT W Δ .full (.mk id []) (.value headType) arguments bodyType) :
    Terms.StoreInvariant after.en.t before.en.env assignment ∧
    ExprReads target.terms target.environment assignment closed (bindLambda (closingBinders binders) expression) ∧
    AbstractedTemplate W target Δ assignment ambient (closingBinders binders) body closed expression bodyType := by
  have checked := (applications.in_world invariant).infer_full headChecked argumentsChecked
  exact trace.source_abstraction invariant extension storage environment sourceNames store source bounded
    readings distinct independent ordered annotations supported checked

end Kernel.Proof.Inductive
