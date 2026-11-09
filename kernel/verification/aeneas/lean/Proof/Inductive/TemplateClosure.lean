import Proof.Inductive.StoredSyntax
import Proof.Inductive.CheckerBinding
import Proof.Inductive.TemplateInterfaces

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- The actual lambda-closing call used by recursor generation supplies a full-check template through the independent-ambient abstraction interface. The returned source reading is derived from both executable binder-closing paths. -/
theorem checker_bind_rule_template
    {before after vars body closed assignment expression binders ambient bodyType parameters W G Δ names}
    (abstraction : Needs.TypedLocalAbstraction W) (complete : WorldComplete W)
    (invariant : Inv W G Δ names after.en)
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
    (universes : Δ.params = parameters)
    (call : check.Checker.bind before vars body true = ok (closed, after)) :
    Terms.StoreInvariant after.en.t before.en.env assignment ∧ FullCheckTemplate W parameters closed := by
  obtain ⟨shape, preserved, growth, target⟩ := checker_bind_spec types sourceNames
    store source bounded readings agreement call
  have environment : after.en.env = before.en.env := by
    have equal := congrArg (fun checker : check.Checker => checker.en.env) shape
    exact equal
  have sourceWorld : ExprReads W.terms W.environment assignment body expression := by
    simpa only [← environment, invariant.world.storage, invariant.world.environment] using source.mono growth
  have targetWorld : ExprReads W.terms W.environment assignment closed (bindLambda binders expression) := by
    simpa only [↓reduceIte, ← environment, invariant.world.storage, invariant.world.environment] using target
  exact ⟨preserved, fullCheckTemplate_of_typedLocalAbstraction abstraction invariant.syntaxStored complete invariant
    distinct independent ordered annotations supported sourceWorld targetWorld checked universes⟩

end Kernel.Proof.Inductive
