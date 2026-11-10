module

public import Proof.Native.CertificateReading
public import Proof.Native.PinnedReading
public import ConLeche.Model.NatWf
public import Proof.Native.InductiveCoverage

@[expose] public section

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Kernel.Proof.ModelConstruction

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- The interpreted source leaves used by con-leche's certificates. The
source carrier fixes these leaves; they are not free choices for operations. -/
noncomputable def certificateVal {image : Env} (m : Model.EnvModel V image) (ρ : Nat → V) :
    Name → (Name → Nat) → V := fun n φ => Semantics.interp V ρ (m.acval n φ)

/-- A fixed certificate source for one embedded release. Its checked metadata
may enrich the loader's denotation image, but all declaration syntax erases
to that same fixed image. Neither field takes the actual input as an argument. -/
structure VersionCertificateSource {version : ReferenceVersion} (pins : VersionReading version) where
  image : Env
  enrichment : CertificateEnrichment pins.image image

/-- The placement of fixed same-version support beside an actual image.
Matched package names keep their identities; all other support names receive
an injective fresh suffix, including when the input occupies their names. -/
noncomputable def versionSupportPlacement (actual : Env) (members : List Name) : Name → Name :=
  supportPlacement (actual.consts.map ConstantInfo.name) members

/-- The proof-only conservative extension by a copy of one fixed reference
image. Actual declarations and projection entries take precedence on clashes.
Support outside the matched package is freshly named before it is appended. -/
noncomputable def versionSupportExtension {version : ReferenceVersion}
    (pins : VersionReading version) (actual : Env) (members : List Name) : Env :=
  supportExtension actual (renameSupportEnv (versionSupportPlacement actual members) pins.image)

/-- Every actual lookup is retained by the concrete version extension, even
when a fixed support template originally uses the same name. -/
theorem versionSupportExtension_actual {version : ReferenceVersion}
    (pins : VersionReading version) (actual : Env) (members : List Name) {n ci}
    (hf : actual.find? n = some ci) :
    (versionSupportExtension pins actual members).find? n = some ci :=
  supportExtension_find hf

/-- Fixed support outside the matched package remains available under its
fresh name. In particular an incompatible actual declaration at the template's
original name neither gets replaced nor hides the auxiliary copy. -/
theorem versionSupportExtension_fresh {version : ReferenceVersion}
    (pins : VersionReading version) (actual : Env) (members : List Name) {n ci}
    (hf : pins.image.find? n = some ci) (hn : n ∉ members) :
    (versionSupportExtension pins actual members).find? (versionSupportPlacement actual members n) =
      some (renameSupportDecl (versionSupportPlacement actual members) ci) := by
  have hnone : actual.find? (versionSupportPlacement actual members n) = none := by
    have hnot := supportPlacement_fresh (actual.consts.map ConstantInfo.name) members hn
    cases ha : actual.find? (versionSupportPlacement actual members n) with
    | none => rfl
    | some decl =>
      exact False.elim (hnot (List.mem_map.mpr
        ⟨decl, Env.find?_mem ha, Env.find?_name ha⟩))
  apply supportExtension_find_missing hnone
  exact (renameSupportEnv_find (versionSupportPlacement actual members)
    (supportPlacement_injective _ members) pins.image n).trans (by rw [hf]; rfl)

/-- Properties of the interpretation supplied by the accepted-history model
construction, for one fixed source and matched package. These are semantic
model properties, independent of the evaluator's `CoreObligations`. -/
structure ModelConstructionHypothesis
    (sources : ∀ version, (pins : VersionReading version) → VersionCertificateSource pins)
    (actual : Env) (cval : Name → (Name → Nat) → V) (clean : Name → Prop) : Prop where
  /-- Every clean installed inductive has declaration-keyed block laws over
  the constructed valuation. The carrier preserves the actual declaration
  skeleton and uses explicit closed leaves; it makes no unconditional
  reserved-name shape claim and carries no whole-image `EnvModel`.
  Model construction establishes and preserves coverage at installation;
  clean semantic derivations supply the clean-name premise at each use. -/
  inductiveCoverage : Nonempty (InstalledInductiveModel actual clean cval)
  /-- The constructed constant valuation depends only on the declaration's
  universe parameters, as con-leche's `EnvModel.acval_params` guarantees for
  interpreted source leaves. This permits semantic transport at the positional
  assignment of universe binders; an arbitrary `Reading.cval` need not satisfy it. -/
  cvalParameterLocality : ∀ n ci, actual.find? n = some ci → ∀ φ ψ : Name → Nat,
    (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → cval n φ = cval n ψ
  /-- The model construction interprets the actual environment extended by
  freshly placed fixed support, replays the checked source certificates, and
  proves positional agreement of its interpreted leaves with a package-specific
  auxiliary valuation. That valuation agrees with `Reading.cval` on every
  actual declaration, including excluded constants. Auxiliary names from
  different packages need no simultaneous global interpretation.
  Clean actual types resolve in the actual image, so the auxiliary valuation
  restricts without changing actual meanings or memberships. Actual lookups
  win name clashes; conflicting support outside the matched package receives
  fresh names. This field contains no native equation of the actual model. -/
  conservativeSupportConstruction : ∀ version (pins : VersionReading version) members,
      PackageReading actual pins.image members →
      (∀ c ∈ actual.consts, clean c.name → Resolved actual c.toConstantVal.type) ∧
      ∃ (auxiliary : Name → (Name → Nat) → V),
        ActualValuationAgreement actual auxiliary cval ∧
        RelevantValuation (versionSupportExtension pins actual members) clean auxiliary ∧
        ∃ (model : Model.EnvModelM V .verified (sources version pins).image) (ρ : Nat → V),
          SupportInterpretation pins.image (versionSupportExtension pins actual members)
            (versionSupportPlacement actual members) (certificateVal model.base2 ρ) auxiliary

/-- The conservative-support obligation produces a model of the actual image
at exactly the same valuation, preserving every clean constant's membership.
The theorem uses no native law and does not require support names to be absent
from the input before fresh placement. -/
theorem ModelConstructionHypothesis.restrict {version : ReferenceVersion}
    {sources : ∀ version, (pins : VersionReading version) → VersionCertificateSource pins}
    {actual : Env} {cval : Name → (Name → Nat) → V} {clean : Name → Prop} {members : List Name}
    (hc : ModelConstructionHypothesis sources actual cval clean) (pins : VersionReading version)
    (hp : PackageReading actual pins.image members) : RelevantValuation actual clean cval := by
  obtain ⟨ht, auxiliary, agreement, hm, _⟩ := hc.conservativeSupportConstruction version pins members hp
  exact ((supportExtension_restriction actual _ clean ht).restrict_valuation hm).congr agreement

end Kernel.Proof.Native
