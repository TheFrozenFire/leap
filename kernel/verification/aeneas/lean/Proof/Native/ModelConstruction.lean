import Proof.Native.CertificateReading
import Proof.Native.SupportCertificates
import Proof.Native.PinnedReading

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe

universe v
variable {V : Type v} [SetTheory V]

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

/-- The model-construction package's conservative-support obligation for the
reading it constructs, for this fixed version and matched member set. It
replays the checked source's certificates, interprets the actual environment
extended by freshly placed fixed support, and proves positional agreement
of the interpreted source leaves with its chosen `Reading.cval`. Clean actual
types must resolve in the actual image. This obligation is not asserted of an
arbitrary valuation, and contains no native equation of the actual model.
Clashing actual names are preserved; conflicting support outside the matched
package uses the fresh placement, while matched names must agree through the
whole-package reading. -/
def ConservativeSupportConstruction {version : ReferenceVersion}
    (pins : VersionReading version) (source : VersionCertificateSource pins)
    (R : Reading V) (clean : Name → Prop) (members : List Name) : Prop :=
  PackageReading R.image pins.image members →
    (∀ c ∈ R.image.consts, clean c.name → Resolved R.image c.toConstantVal.type) ∧
    RelevantValuation (versionSupportExtension pins R.image members) clean R.cval ∧
    ∃ (model : Model.EnvModelM V .verified source.image) (ρ : Nat → V),
      SupportInterpretation pins.image (versionSupportExtension pins R.image members)
        (versionSupportPlacement R.image members) (certificateVal model.base2 ρ) R.cval

/-- The conservative-support obligation produces a model of the actual image
at exactly the same valuation, preserving every clean constant's membership.
The theorem uses no native law and does not require support names to be absent
from the input before fresh placement. -/
theorem ConservativeSupportConstruction.restrict {version : ReferenceVersion}
    {pins : VersionReading version} {source : VersionCertificateSource pins}
    {R : Reading V} {clean : Name → Prop} {members : List Name}
    (hc : ConservativeSupportConstruction pins source R clean members)
    (hp : PackageReading R.image pins.image members) : RelevantValuation R.image clean R.cval := by
  obtain ⟨ht, hm, _⟩ := hc hp
  exact (supportExtension_restriction R.image _ clean ht).restrict_valuation hm

/-- The denotation layout of the fourteen dispatched operations and their
constructor results in a fixed complete reference reading. This is a property
of the loader's fixed data, separate from model construction and arithmetic
semantics. -/
structure NativeReferenceLayout (image : Env) : Prop where
  zero : ∃ ci, image.find? natZeroName = some ci ∧ ci.toConstantVal.levelParams = []
  succ : ∃ ci, image.find? natSuccName = some ci ∧ ci.toConstantVal.levelParams = []
  bools : ∀ n ∈ [boolTrueName, boolFalseName],
    ∃ ci, image.find? n = some ci ∧ ci.toConstantVal.levelParams = []
  operations : ∀ op : nbe.NatOp, ∃ cv body hint,
    image.find? (operationName op) = some (.defnInfo cv body hint) ∧ cv.levelParams = []

/-- For any of the three releases, conservative support transports the checked
source's certificates into the actual operation meaning. Parameter names are
bound by position; the reference layout and matched package are syntax
premises, while `ConservativeSupportConstruction` is the named obligation of
the package constructing this reading's interpretation. -/
theorem binaryMeaning_of_conservative_support {version : ReferenceVersion}
    {pins : VersionReading version} {source : VersionCertificateSource pins}
    {W : World} {R : Reading V} {clean : Name → Prop} {members : List Name}
    (hR : ReadingMatches W R) (hl : NativeReferenceLayout pins.image)
    (hc : ConservativeSupportConstruction pins source R clean members)
    (hp : PackageReading R.image pins.image members)
    (hz : natZeroName ∈ members) (hs : natSuccName ∈ members) (op : nbe.NatOp)
    (hop : operationName op ∈ members)
    (hb : op = .Beq ∨ op = .Ble → ∀ n ∈ [boolTrueName, boolFalseName], n ∈ members)
    {n us φ C} (hn : Spec.CNameReads R.env n (operationName op))
    (hC : R.ConstDen n us φ C) : BinaryMeaning W R φ C op := by
  obtain ⟨_, _, model, ρ, hi⟩ := hc hp
  have hie := hi.of_enrichment source.enrichment
  have hext : LookupExtension R.image (versionSupportExtension pins R.image members) :=
    supportExtension_lookups _ _
  obtain ⟨zero, hfz, hpz⟩ := hl.zero
  obtain ⟨succ, hfs, hps⟩ := hl.succ
  obtain ⟨checkedZero, hcz, hsz⟩ := source.enrichment.symm.signature hfz
  obtain ⟨checkedSucc, hcs, hss⟩ := source.enrichment.symm.signature hfs
  obtain ⟨cv, body, hint, hf, hparams⟩ := hl.operations op
  obtain ⟨checkedHint, hchecked⟩ := source.enrichment.definition hf
  apply binaryMeaning_of_support model ρ hR hie hext
    (supportPlacement_kept _ members hz) (supportPlacement_kept _ members hs)
    hcz (by rw [hsz]; exact hpz) hcs (by rw [hss]; exact hps) op
    ?_ hchecked hparams (supportPlacement_kept _ members hop) hn hC
  intro hbool nm hname
  obtain ⟨ci, hf, hps⟩ := hl.bools nm hname
  obtain ⟨checked, hchecked, hsig⟩ := source.enrichment.symm.signature hf
  exact ⟨supportPlacement_kept _ members (hb hbool nm hname), checked, hchecked,
    by rw [hsig]; exact hps⟩

end Kernel.Proof.Native
