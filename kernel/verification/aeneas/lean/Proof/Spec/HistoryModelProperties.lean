import Proof.Spec.HistoryModel
import Proof.Spec.SupportAgreement

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- The actual valuation chosen by the history construction, completed only
at excluded constants. All additional construction fields refer to this
valuation, rather than to an arbitrary supplied interpretation. -/
noncomputable def historyValuation {history : Spec.DeclHistory}
    (inputs : HistoryModelInputs (V := V) history) : Name → (Name → Nat) → V :=
  completeValuation (historyModel inputs.values history).image (Spec.Clean history)
    (historyModel inputs.values history).cval

/-- Verified replay of one fixed certificate source. NAT supplies this
fixed-source model independently of the accepted actual history. -/
structure FixedSourceModel {version : Native.ReferenceVersion}
    {pins : Native.VersionReading version} (source : Native.VersionCertificateSource pins) where
  verified : Model.EnvModelM V .verified source.image
  frame : Nat → V

/-- The model fields beyond clean membership, for the history construction's
chosen valuation. MC/SEM3 own parameter locality, MC/MCB own the closed leaf
representation and installed-block coverage, NAT owns fixed-source replay,
and MC owns kept-value agreement and placed projection availability. -/
structure HistoryConstructionFields (history : Spec.DeclHistory) (image : Env)
    (inputs : HistoryModelInputs (V := V) history)
    (pins : ∀ version, Native.VersionReading version)
    (sources : ∀ version, Native.VersionCertificateSource (pins version)) where
  parameterLocality : ∀ n ci, image.find? n = some ci → ∀ φ ψ : Name → Nat,
    (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) →
      historyValuation inputs n φ = historyValuation inputs n ψ
  inductiveCoverage : InstalledInductiveModel image (Spec.Clean history) (historyValuation inputs)
  fixedSources : ∀ version, FixedSourceModel (V := V) (sources version)
  keptAgreement : ∀ version members, Native.PackageReading image (pins version).image members →
    KeptSupportAgreement image (pins version).image members (historyValuation inputs)
      (Native.certificateVal (fixedSources version).verified.base2 (fixedSources version).frame)
  placedProjections : ∀ version members, Native.PackageReading image (pins version).image members →
    PlacedSupportProjections image (pins version).image
      (Native.versionSupportExtension (pins version) image members) members

/-- The package-specific conservative-support result consumed by native
semantics: its auxiliary valuation agrees at every actual installed name.
Fresh support values need no coherence across different packages. -/
def PackageSupportModel (image : Env) (clean : Name → Prop)
    (cval : Name → (Name → Nat) → V) {version : Native.ReferenceVersion}
    (pins : Native.VersionReading version) (source : Native.VersionCertificateSource pins)
    (members : List Name) : Prop :=
  ∃ auxiliary : Name → (Name → Nat) → V,
    (∀ n ci, image.find? n = some ci → ∀ φ, auxiliary n φ = cval n φ) ∧
    Native.RelevantValuation (Native.versionSupportExtension pins image members) clean auxiliary ∧
    ∃ (model : Model.EnvModelM V .verified source.image) (ρ : Nat → V),
      Native.SupportInterpretation pins.image (Native.versionSupportExtension pins image members)
        (Native.versionSupportPlacement image members) (Native.certificateVal model.base2 ρ) auxiliary

/-- The clean model and named construction properties at one actual image.
The valuation is shared by membership, locality and all installed blocks;
each native package uses a conservative auxiliary valuation. -/
structure ConstructedHistoryModel (history : Spec.DeclHistory) (image : Env)
    (pins : ∀ version, Native.VersionReading version)
    (sources : ∀ version, Native.VersionCertificateSource (pins version)) where
  cval : Name → (Name → Nat) → V
  relevant : Native.RelevantValuation image (Spec.Clean history) cval
  parameterLocality : ∀ n ci, image.find? n = some ci → ∀ φ ψ : Name → Nat,
    (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → cval n φ = cval n ψ
  inductiveCoverage : InstalledInductiveModel image (Spec.Clean history) cval
  conservativeSupport : ∀ version members, Native.PackageReading image (pins version).image members →
    PackageSupportModel image (Spec.Clean history) cval (pins version) (sources version) members

/-- Local history semantics and the explicitly owned additional fields
construct all public model data at the actual final reading. The support
model is constructed here from the retained agreement fields, with no final
relevant model or simultaneous fresh-support coherence premise. -/
noncomputable def construct_history_model {history finalState image}
    (installed : Spec.HistoryInstalled history finalState)
    (reading : Spec.EnvironmentReads finalState.t finalState.env image)
    (coherent : Spec.LookupCoherent finalState.t finalState.env image)
    (inputs : HistoryModelInputs (V := V) history)
    (pins : ∀ version, Native.VersionReading version)
    (sources : ∀ version, Native.VersionCertificateSource (pins version))
    (fields : HistoryConstructionFields history image inputs pins sources) :
    ConstructedHistoryModel (V := V) history image pins sources := by
  have built := construct_history_prefix history _ inputs.values inputs.packages
  have members := history_image_members installed reading inputs.values
  have agreement := history_image_agreement installed reading coherent inputs.values (historyValuation inputs)
  have model : Native.RelevantValuation image (Spec.Clean history) (historyValuation inputs) :=
    relevantValuation_image members agreement
      (complete_prefix_model built (history_clean_types installed inputs.values built) inputs.reserved)
  have types : ∀ ci ∈ image.consts, Spec.Clean history ci.name →
      ExprSupported (fun n => (image.find? n).isSome) ci.toConstantVal.type := by
    intro ci member hc n use
    rw [← agreement.constants n trivial]
    exact built.typeSupport ci ((members ci).mpr member) hc n use
  have snapshot : Spec.HistorySnapshot history finalState.t finalState.env :=
    ⟨installed.reading, fun id raw found =>
      ⟨coherent.keys id raw found, installed.coverage id raw found⟩⟩
  have cleanInstalled : ∀ n, Spec.Clean history n → (image.find? n).isSome :=
    fun n clean => prefixNames_of_snapshot snapshot reading coherent n clean.1
  refine ⟨historyValuation inputs, model, fields.parameterLocality, fields.inductiveCoverage, ?_⟩
  intro version kept package
  let fixed := fields.fixedSources version
  let sourceVal := Native.certificateVal fixed.verified.base2 fixed.frame
  obtain ⟨supportModel, supportInterpretation⟩ := fixedSupport_model (pins version) image kept
    (historyValuation inputs) sourceVal (Spec.Clean history) model types cleanInstalled package
    (fields.keptAgreement version kept package) (fields.placedProjections version kept package)
  exact ⟨supportValuation image (pins version).image (Native.versionSupportPlacement image kept)
    (historyValuation inputs) sourceVal,
    fun _ _ found φ => supportValuation_actual found φ, supportModel,
    fixed.verified, fixed.frame, supportInterpretation⟩

end Kernel.Proof.ModelConstruction
