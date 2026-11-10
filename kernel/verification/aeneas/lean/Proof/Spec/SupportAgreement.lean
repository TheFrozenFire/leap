import Proof.Spec.CheckedPrefix
import Proof.Spec.FixedSupport

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- Agreement at dependency names after each side's own positional universe
instantiation. Declaration parameter names may differ. Projection entries
need only retain their field position, since expression denotation reads
neither their erased bodies nor their metadata. -/
structure PositionalSupportAgreement (source actual : Env) (allowed : Name → Prop)
    (sourceVal actualVal : Name → (Name → Nat) → V) : Prop where
  constants : ∀ n, allowed n → ∀ ci, source.find? n = some ci →
    ∃ actualCi, actual.find? n = some actualCi ∧
      ci.toConstantVal.levelParams.length = actualCi.toConstantVal.levelParams.length ∧
      ∀ us φ, us.length = ci.toConstantVal.levelParams.length →
        sourceVal n (Level.substFn φ ci.toConstantVal.levelParams us) =
          actualVal n (Level.substFn φ actualCi.toConstantVal.levelParams us)
  projections : ∀ n, allowed n → ∀ i entry, source.findProj? n i = some entry →
    ∃ actualEntry, actual.findProj? n i = some actualEntry

/-- Positional leaf agreement transports meanings of supported dependency
syntax, including recursive literal expansions and projection positions. -/
theorem PositionalSupportAgreement.denotes {source actual allowed}
    {sourceVal actualVal : Name → (Name → Nat) → V}
    (agreement : PositionalSupportAgreement source actual allowed sourceVal actualVal)
    {φ ρ e x} (meaning : Denotes sourceVal source φ ρ e x)
    (support : ExprSupported allowed e) : Denotes actualVal actual φ ρ e x := by
  induction meaning with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci found arity =>
    obtain ⟨actualCi, actualFound, params, values⟩ := agreement.constants n (support n .const) ci found
    rw [values us φ arity]
    exact .const actualFound (arity.trans params)
  | app _ _ ihf iha =>
    exact .app (ihf fun n use => support n (.appLeft use)) (iha fun n use => support n (.appRight use))
  | lam _ _ ihA ihB =>
    exact .lam (ihA fun n use => support n (.lamType use))
      (fun x hx => ihB x hx fun n use => support n (.lamBody use))
  | pi _ _ ihA ihB =>
    exact .pi (ihA fun n use => support n (.piType use))
      (fun x hx => ihB x hx fun n use => support n (.piBody use))
  | letE _ _ ihv ihb =>
    exact .letE (ihv fun n use => support n (.letValue use)) (ihb fun n use => support n (.letBody use))
  | proj_table found _ ih =>
    obtain ⟨_, actualFound⟩ := agreement.projections _ (support _ .projName) _ _ found
    exact .proj_table actualFound (ih fun n use => support n (.projArg use))
  | natLit _ ih => exact .natLit (ih fun n use => support n (.nat use))
  | strLit _ ih => exact .strLit (ih fun n use => support n (.str use))

omit [SetTheory V] in
/-- A closed matched package supplies positional support agreement once the
construction establishes its retained values. Constructor closure supplies
its projection positions independently of the valuation. -/
theorem positionalSupportAgreement_of_kept {actual source members}
    {actualVal sourceVal : Name → (Name → Nat) → V}
    (package : Native.PackageReading actual source members)
    (kept : KeptSupportAgreement actual source members actualVal sourceVal) :
    PositionalSupportAgreement source actual (fun n => n ∈ members) sourceVal actualVal where
  constants n member ci found := by
    obtain ⟨a, b, actualFound, sourceFound, same⟩ := package.member member
    obtain rfl := Option.some.inj (sourceFound.symm.trans found)
    exact ⟨a, actualFound, same.1.symm, fun us φ arity =>
      kept n member a b actualFound sourceFound us φ arity⟩
  projections := fun n hn i entry found => retainedSupportProjections_of_package package hn found

/-- A retained definition gets its fixed-source value when its value is
chosen as the denotation of its closed body. Only its dependencies need
agreement first; the new definition's value is the conclusion. Each side's
formal universe names are instantiated independently by position. -/
theorem definitionValue_fixedSupport {actual source : Nbe.Reading V}
    (actualLocality : ∀ n ci, actual.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → actual.cval n φ = actual.cval n ψ)
    (sourceLocality : ∀ n ci, source.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → source.cval n φ = source.cval n ψ)
    {a b : ConstantVal} {body sourceBody : Expr} {hint sourceHint : ReducibilityHint}
    (same : Native.BoundReadingEq (.defnInfo a body hint) (.defnInfo b sourceBody sourceHint))
    (closed : body.bvarBound = 0) (us : List Level)
    (arity : us.length = b.levelParams.length) (φ : Name → Nat)
    {allowed : Name → Prop}
    (dependencies : ExprSupported allowed (sourceBody.instantiateLevelParams b.levelParams us))
    (agreement : PositionalSupportAgreement source.image actual.image allowed source.cval actual.cval)
    (sourceMeaning : Denotes source.cval source.image (Level.substFn φ b.levelParams us)
      (fun _ => pt) sourceBody (source.cval b.name (Level.substFn φ b.levelParams us))) :
    definitionValue actual.image actual.cval body (Level.substFn φ a.levelParams us) =
      source.cval b.name (Level.substFn φ b.levelParams us) := by
  have sourceInstantiated := Native.denotes_instantiateLevelParams sourceLocality φ _ us sourceMeaning
  have actualInstantiated := agreement.denotes sourceInstantiated dependencies
  have actualArity : us.length = a.levelParams.length := arity.trans same.1.symm
  rw [← same.definition_bodies us actualArity] at actualInstantiated
  have actualMeaning := Native.denotes_of_instantiateLevelParams actualLocality φ _ us actualInstantiated
  exact definitionValue_eq closed actualMeaning

end Kernel.Proof.ModelConstruction
