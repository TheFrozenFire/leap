import Proof.Native.ModelProperties
import Proof.Native.ParameterLocality
import Proof.Native.Versions
import Proof.Native.SupportCertificates
import Proof.Native.PinnedReading

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe

universe v
variable {V : Type v} [SetTheory V]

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
premises, while `ModelConstructionHypothesis` is the named obligation of
the package constructing this reading's interpretation. -/
theorem binaryMeaning_of_conservative_support {version : ReferenceVersion}
    {pins : VersionReading version}
    {sources : ∀ version, (pins : VersionReading version) → VersionCertificateSource pins}
    {W : World} {R : Reading V} {clean : Name → Prop} {members : List Name}
    (hR : ReadingMatches W R) (hl : NativeReferenceLayout pins.image)
    (hc : ModelConstructionHypothesis sources R.image R.cval clean)
    (hp : PackageReading R.image pins.image members)
    (hz : natZeroName ∈ members) (hs : natSuccName ∈ members) (op : nbe.NatOp)
    (hop : operationName op ∈ members)
    (hb : op = .Beq ∨ op = .Ble → ∀ n ∈ [boolTrueName, boolFalseName], n ∈ members)
    {n us φ C} (hn : Spec.CNameReads R.env n (operationName op))
    (hC : R.ConstDen n us φ C) : BinaryMeaning W R φ C op := by
  let source := sources version pins
  obtain ⟨_, auxiliary, agreement, _, model, ρ, hi⟩ := hc.conservativeSupportConstruction version pins members hp
  have hie := hi.of_enrichment source.enrichment
  have hext : LookupExtension R.image (versionSupportExtension pins R.image members) :=
    supportExtension_lookups _ _
  obtain ⟨zero, hfz, hpz⟩ := hl.zero
  obtain ⟨succ, hfs, hps⟩ := hl.succ
  obtain ⟨checkedZero, hcz, hsz⟩ := source.enrichment.symm.signature hfz
  obtain ⟨checkedSucc, hcs, hss⟩ := source.enrichment.symm.signature hfs
  obtain ⟨cv, body, hint, hf, hparams⟩ := hl.operations op
  obtain ⟨checkedHint, hchecked⟩ := source.enrichment.definition hf
  apply binaryMeaning_of_support model ρ hR hie hext agreement
    (supportPlacement_kept _ members hz) (supportPlacement_kept _ members hs)
    hcz (by rw [hsz]; exact hpz) hcs (by rw [hss]; exact hps) op
    ?_ hchecked hparams (supportPlacement_kept _ members hop) hn hC
  intro hbool nm hname
  obtain ⟨ci, hf, hps⟩ := hl.bools nm hname
  obtain ⟨checked, hchecked, hsig⟩ := source.enrichment.symm.signature hf
  exact ⟨supportPlacement_kept _ members (hb hbool nm hname), checked, hchecked,
    by rw [hsig]; exact hps⟩

end Kernel.Proof.Native
