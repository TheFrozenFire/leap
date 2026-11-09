import Proof.Nbe.Compat

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Soundness of callable compatibility

Compatibility is read at exposed Π-like codes: `CompatPi W Δ v P` holds when
`P` is the closure's own type, or is joined to it by recorded comparisons of
Π-like codes (`PiLinked`). The kernel's recorded conversions produce such links
(`Derives.piReach`).

Soundness (`CompatPi.domain_eq`): every evaluation of the domain of a
compatible Π-like code denotes the closure's own domain. It takes as explicit
hypotheses:
- conversion soundness on domains (`DomainConvSound`);
- determinacy of a Π-like code's domain (`DomainDeterminacy`, the domain form
  of head-normal-form determinacy);
- agreement of a domain's evaluations under environments agreeing on what the
  domain mentions (`DomainAgree`);
- evaluation soundness of the closure's own domain term (`OwnDomainEval`).

The advisor's counterexample (`λ h : False, h` used at `True → True`) is
excluded by `CompatPi.excludes`. A checked application establishes
compatibility of its argument with the function's domain (`established_lam`,
`established_var`). A closure returned through a converted type keeps
compatibility when the instantiated codomain is syntactically a Π
(`return_syntactic`); the reduced-codomain case is the named premise
`ReducedCodomainExposure`. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Compatibility at an exposed Π-like code**: the closure's own type, and
Π-like codes linked to it by recorded comparisons. -/
inductive CompatPi (W : World) (Δ : Ctx) : CVal → CVal → Prop
  | own {d σ σ' b D} : σ.subst = σ'.subst → (∀ i, ClosureMentions W d b i → σ.cell i = σ'.cell i) →
      EvalD W Δ σ' d D → CompatPi W Δ (.lam d σ b) (.lamType D σ' b)
  | link {v P P'} : CompatPi W Δ v P → (PiLinked W Δ P P' ∨ PiLinked W Δ P' P) → CompatPi W Δ v P'

/-- Conversion soundness on certified domain codes (`certD`: domains of
certified Π-like codes, with the typing, valuation and goodness facts that
make them types): converted domains have equal denotations. -/
def DomainConvSound (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (certD : CVal → Prop) :
    Prop :=
  ∀ dx dy X Y, certD dx → certD dy → ConvD W Δ dx dy → ValDenotes W R Δ θ dx X →
    ValDenotes W R Δ θ dy Y → X = Y

/-- **Head-normal-form determinacy, domain form**: two evaluations of the
domain of one code (a Π-like code or closure, the codes with domains) denote
the same set. -/
def DomainDeterminacy (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : Prop :=
  ∀ P D₁ D₂ X₁ X₂, Derives W Δ (.dom P D₁) → Derives W Δ (.dom P D₂) →
    ValDenotes W R Δ θ D₁ X₁ → ValDenotes W R Δ θ D₂ X₂ → X₁ = X₂

/-- Two closures of one domain term under environments agreeing on what they
mention have the same domain evaluations. -/
def DomainAgree (W : World) (Δ : Ctx) : Prop :=
  ∀ P P' D, SameClosure W P P' → Derives W Δ (.dom P D) → Derives W Δ (.dom P' D)

/-- The own domain of `lam d σ b` denotes `S`: every reading of its domain term
under its cells is `S`. -/
def OwnDomainIs (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (d : Std.U32) (σ : CEnv)
    (b : Std.U32) (S : V) : Prop :=
  ∀ ρ D, (∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) →
    TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → D = S

/-- **Evaluation soundness of the closure's own domain**: an evaluation of its
domain term under an environment agreeing with its own denotes its own domain. -/
def OwnDomainEval (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (d : Std.U32) (σ : CEnv)
    (b : Std.U32) (S : V) : Prop :=
  ∀ σ' D X, σ.subst = σ'.subst → (∀ i, ClosureMentions W d b i → σ.cell i = σ'.cell i) →
    EvalD W Δ σ' d D → ValDenotes W R Δ θ D X → X = S

/-- The domain set of a Π-like code: every evaluation of its domain denotes `S`. -/
def DomainIs (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (P : CVal) (S : V) : Prop :=
  ∀ D X, Derives W Δ (.dom P D) → ValDenotes W R Δ θ D X → X = S

theorem dom_lamType_inv {W : World} {Δ D σ b D'} (h : Derives W Δ (.dom (.lamType D σ b) D')) :
    D' = D := by
  cases h; rfl

/-- Every evaluation of a certified Π-like code's domain denotes some set; the
joint induction's goodness of codes supplies it. (Uncertified codes need not:
`dom (lamType unused σ b) unused` holds and `.unused` denotes nothing.) -/
def DomainsDenote (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (cert : CVal → Prop) :
    Prop :=
  ∀ P D, cert P → Derives W Δ (.dom P D) → ∃ X, ValDenotes W R Δ θ D X

omit [SetTheory V] in
theorem SameClosure.symm {W : World} {x y} (h : SameClosure W x y) : SameClosure W y x := by
  obtain ⟨d, b, σ, σ', hxy, hd, hb, hs, h1, h2⟩ := h
  refine ⟨d, b, σ', σ, ?_, hd, hb, hs.symm, fun i hi => (h1 i hi).symm, fun i hi => (h2 i hi).symm⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Soundness**: a Π-like code compatible with a closure has the closure's
own domain as its domain set. -/
theorem CompatPi.domain_eq {W : World} {R : Reading V} {Δ θ}
    {cert certD : CVal → Prop} (hconv : DomainConvSound W R Δ θ certD)
    (hdet : DomainDeterminacy W R Δ θ) (hagree : DomainAgree W Δ) (hden : DomainsDenote W R Δ θ cert)
    {d σ b S} (hown : OwnDomainEval W R Δ θ d σ b S) {v P}
    (hcert : ∀ P, CompatPi W Δ v P → cert P) (hcertD : ∀ P D, cert P → Derives W Δ (.dom P D) → certD D)
    (h : CompatPi W Δ v P) (hv : v = .lam d σ b) : DomainIs W R Δ θ P S := by
  induction h with
  | own hs hc hev =>
    cases hv
    intro D X hD hX
    rw [dom_lamType_inv hD] at hX
    exact hown _ _ X hs hc hev hX
  | @link v P P' hP hl ih =>
    have ih := ih hcert hv
    have cP := hcert P hP
    have cP' := hcert P' (.link hP hl)
    intro D X hD hX
    rcases hl with (rfl | hsc | ⟨dx, dy, hdx, hdy, hc⟩) | (rfl | hsc | ⟨dx, dy, hdx, hdy, hc⟩)
    · exact ih D X hD hX
    · exact ih D X (hagree _ _ D hsc.symm hD) hX
    · obtain ⟨Y, hY⟩ := hden _ _ cP' hdy
      obtain ⟨Z, hZ⟩ := hden _ _ cP hdx
      have eq : Z = Y := by
        rcases hc with hc | hc
        · exact hconv _ _ _ _ (hcertD _ _ cP hdx) (hcertD _ _ cP' hdy) hc hZ hY
        · exact (hconv _ _ _ _ (hcertD _ _ cP' hdy) (hcertD _ _ cP hdx) hc hY hZ).symm
      rw [hdet _ _ _ _ _ hD hdy hX hY, ← eq]
      exact ih dx Z hdx hZ
    · exact ih D X hD hX
    · exact ih D X (hagree _ _ D hsc hD) hX
    · obtain ⟨Y, hY⟩ := hden _ _ cP hdy
      obtain ⟨Z, hZ⟩ := hden _ _ cP' hdx
      have eq : Z = Y := by
        rcases hc with hc | hc
        · exact hconv _ _ _ _ (hcertD _ _ cP' hdx) (hcertD _ _ cP hdy) hc hZ hY
        · exact (hconv _ _ _ _ (hcertD _ _ cP hdy) (hcertD _ _ cP' hdx) hc hY hZ).symm
      rw [hdet _ _ _ _ _ hD hdx hX hZ, eq]
      exact ih dy Y hdy hY

/-- **The advisor's counterexample is excluded.** A closure whose own domain
denotes `S₀` is compatible with no Π-like code whose domain denotes a set with
a member outside `S₀`: `λ h : False, h` (own domain empty) with `True → True`
(domain containing the proof point). Denotation-equal types do not help:
compatibility is read off the recorded domain comparisons. -/
theorem CompatPi.excludes {W : World} {R : Reading V} {Δ θ}
    {cert certD : CVal → Prop} (hconv : DomainConvSound W R Δ θ certD)
    (hdet : DomainDeterminacy W R Δ θ) (hagree : DomainAgree W Δ) (hden : DomainsDenote W R Δ θ cert)
    {d σ b S₀} (hown : OwnDomainEval W R Δ θ d σ b S₀)
    (hcert : ∀ P, CompatPi W Δ (.lam d σ b) P → cert P)
    (hcertD : ∀ P D, cert P → Derives W Δ (.dom P D) → certD D) {P D S z}
    (hD : Derives W Δ (.dom P D)) (hS : ValDenotes W R Δ θ D S) (hz : z ∈ˢ S) (hz₀ : ¬ z ∈ˢ S₀) :
    ¬ CompatPi W Δ (.lam d σ b) P := fun h => by
  rw [h.domain_eq hconv hdet hagree hden hown hcert hcertD rfl D S hD hS] at hz
  exact hz₀ hz

/-! ## Established at a checked application -/

/-- **A λ argument**: the argument term is a λ, its value the closure `A` and
its inferred type the closure's own type `ta`; the kernel recorded the domain
`D` of the function's type against `ta`, in either orientation. Then a Π-like
weak head reduct of `D` is compatible with `A`. -/
theorem established_lam {W : World} {Δ A ta D} (hA : CompatPi W Δ A ta) (hta : IsPi ta)
    (hc : ConvD W Δ D ta ∨ ConvD W Δ ta D) :
    ∃ D', WhnfD W Δ D D' ∧ IsPi D' ∧ CompatPi W Δ A D' := by
  rcases hc with hc | hc
  · obtain ⟨D', hw, hp, hl⟩ := (hc.piReach).2 hta
    exact ⟨D', hw, hp, .link hA (Or.inr hl)⟩
  · obtain ⟨D', hw, hp, hl⟩ := (hc.piReach).1 hta
    exact ⟨D', hw, hp, .link hA (Or.inl hl)⟩

/-- Conversion carries a domain set between two converted codes' Π-like
reducts: the conversion-generalized form of head-normal-form determinacy,
which the joint induction owes. -/
def ConvDomain (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : Prop :=
  ∀ x y S, (ConvD W Δ x y ∨ ConvD W Δ y x) →
    (∀ P, WhnfD W Δ y P → IsPi P → DomainIs W R Δ θ P S) →
    ∀ P', WhnfD W Δ x P' → IsPi P' → DomainIs W R Δ θ P' S

/-- **A variable argument**: the argument is a variable whose cell is
compatible with its slot type `T` at domain set `S` (every Π-like reduct of `T`
has domain set `S`), and the kernel recorded the function's domain `D` against
`T`. Then every Π-like reduct of `D` has domain set `S`. -/
theorem established_var {W : World} {R : Reading V} {Δ θ T D S} (hcd : ConvDomain W R Δ θ)
    (hT : ∀ P, WhnfD W Δ T P → IsPi P → DomainIs W R Δ θ P S)
    (hc : ConvD W Δ D T ∨ ConvD W Δ T D) :
    ∀ P', WhnfD W Δ D P' → IsPi P' → DomainIs W R Δ θ P' S :=
  hcd D T S hc hT

/-! ## Return through a converted type -/

/-- A code that is not neutral does not reduce. -/
theorem WhnfD.of_not_neutral {W : World} {Δ v r} (h : WhnfD W Δ v r) (hv : ¬ v.IsNeutral) : r = v := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs _ => exact absurd hs.step_neutral hv

/-- **The reduced-codomain obligation**: every Π-like weak head reduct of the
instantiated codomain `τ` has domain set `S`. It holds outright when `τ` is
itself Π-like (`reducedCodomain_of_pi`); otherwise the generic and actual
instantiations reach their Π types by reduction, and the provenance-preserving
simulation must supply it. -/
def ReducedCodomainExposure (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (τ : CVal)
    (S : V) : Prop :=
  ∀ P, WhnfD W Δ τ P → IsPi P → DomainIs W R Δ θ P S

theorem reducedCodomain_of_pi {W : World} {R : Reading V} {Δ θ τ S} (hτ : IsPi τ)
    (h : DomainIs W R Δ θ τ S) : ReducedCodomainExposure W R Δ θ τ S := by
  intro P hw _
  rw [hw.of_not_neutral (by cases τ <;> simp_all [IsPi, CVal.IsNeutral])]
  exact h

/-- **Return through a converted type, syntactic codomain.** A closure `G`
was used at a Π type whose codomain the kernel compared with `G`'s own
codomain only at a fresh rigid variable `k`. That recorded comparison links
the domain `Eg` of `G`'s generic returned type with the domain `Sg` of the
slot's generic codomain (`Derives.piReach` on the recorded codomain
conversion). At the actual argument `a`, at the valuation `θk` binding `k` to
`a`'s denotation:
- the returned closure's own domain set `S` is `Eg`'s denotation;
- the instantiated slot codomain `τ`'s domain evaluations denote what `Sg`
  denotes.

Both are evaluation soundness of checked domain terms under cells of equal
denotations. Then `τ`'s domain set is `S`, and so is every Π-like reduct's when
`τ` is Π-like. -/
theorem return_syntactic {W : World} {R : Reading V} {Δ θ θk : _} {Eg Sg τ : CVal} {S : V}
    {certD : CVal → Prop} (hconvk : DomainConvSound W R Δ θk certD) (hcEg : certD Eg) (hcSg : certD Sg)
    (hlink : ConvD W Δ Eg Sg ∨ ConvD W Δ Sg Eg)
    (hEg : ∃ X, ValDenotes W R Δ θk Eg X) (hSg : ∃ X, ValDenotes W R Δ θk Sg X)
    (hown : ∀ X, ValDenotes W R Δ θk Eg X → X = S)
    (hτ : ∀ D Y X, Derives W Δ (.dom τ D) → ValDenotes W R Δ θ D Y →
      ValDenotes W R Δ θk Sg X → Y = X) (hpi : IsPi τ) :
    ReducedCodomainExposure W R Δ θ τ S := by
  refine reducedCodomain_of_pi hpi fun D Y hD hY => ?_
  obtain ⟨X, hX⟩ := hSg
  obtain ⟨Z, hZ⟩ := hEg
  have hZX : Z = X := by
    rcases hlink with h | h
    · exact hconvk _ _ _ _ hcEg hcSg h hZ hX
    · exact (hconvk _ _ _ _ hcSg hcEg h hX hZ).symm
  rw [hτ D Y X hD hY hX, ← hZX]
  exact hown Z hZ

end Kernel.Proof.Nbe
