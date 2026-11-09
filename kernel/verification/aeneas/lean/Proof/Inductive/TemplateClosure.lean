import Proof.Inductive.StoredSyntax
import Proof.Inductive.CheckerBinding
import Proof.Inductive.TemplateInterfaces

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- The actual lambda-closing call retains its source checks and exact abstraction reading. World extension and target storage agreement identify the checking source and the stored closure without requiring a new closure inference. -/
theorem checker_bind_source_abstraction
    {before after vars body closed assignment expression binders ambient bodyType W target G Δ names}
    (invariant : Inv W G Δ names before.en)
    (extension : WorldExtends W target)
    (storage : target.terms = after.en.t)
    (environment : target.environment = before.en.env)
    (sourceNames : Levels.NamesInjective before.en.env.name_keys)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body expression)
    (types : Nat → ConLeche.Expr)
    (bounded : vars.val.length ≤ U32.max)
    (readings : List.Forall₂ (BinderReading before.en.t before.en.env assignment before.en.locals) vars.val binders)
    (agreement : ∀ binder ∈ binders, types binder.id = binder.type)
    (distinct : (ambient ++ binders.map Local.id).Nodup)
    (independent : TemplateAmbientPrefix ambient binders)
    (ordered : ∀ index binder, binders[index]? = some binder →
      LocalSupport (ambient ++ (binders.take index).map Local.id) binder.type)
    (annotations : ∀ binder ∈ binders, CheckedTemplateBinder W Δ assignment binder)
    (supported : LocalSupport (ambient ++ binders.map Local.id) expression)
    (checked : InferD W Δ .full (.mk id []) body bodyType)
    (call : check.Checker.bind before vars body true = ok (closed, after)) :
    Terms.StoreInvariant after.en.t before.en.env assignment ∧
    ExprReads target.terms target.environment assignment closed (bindLambda binders expression) ∧
    AbstractedTemplate W target Δ assignment ambient binders body closed expression bodyType := by
  obtain ⟨_, preserved, growth, targetRead⟩ := checker_bind_spec types sourceNames
    store source bounded readings agreement call
  have readingGrowth : ReadingExtends W.terms target.terms W.environment target.environment := by
    simpa only [invariant.world.storage, invariant.world.environment, storage, environment] using growth
  have sourceWorld : ExprReads W.terms W.environment assignment body expression := by
    simpa only [invariant.world.storage, invariant.world.environment] using source
  have targetWorld : ExprReads target.terms target.environment assignment closed (bindLambda binders expression) := by
    simpa only [storage, environment, ↓reduceIte] using targetRead
  exact ⟨preserved, targetWorld, typedLocalAbstraction W target Δ G names before.en assignment ambient
    binders body closed expression bodyType invariant extension readingGrowth distinct independent
    ordered annotations supported sourceWorld targetWorld checked⟩

end Kernel.Proof.Inductive
