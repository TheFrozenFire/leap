import Proof.Native.Observations

open Aeneas Aeneas.Std Result ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- The Nat declarations and their interpretation licensed by one matched
native package. These are conclusions of conditional fixed-source transport,
with no pin or interpretation claim about unrelated actual declarations. -/
structure NativeNatBasis (image : Env) (cval : Name → (Name → Nat) → V) : Prop where
  zero : image.find? natZeroName = some natZeroA
  succ : image.find? natSuccName = some natSuccA
  nat : image.find? natName = some (nativeResultInductive natName [natZeroName, natSuccName])
  zeroValue : ∀ φ, cval natZeroName φ = natzero
  succValue : ∀ φ, cval natSuccName φ = natSuccV V
  natValue : ∀ φ, cval natName φ = (omega : V)

/-- A parameter-free source leaf fixed by support placement has exactly its
source interpretation at the unchanged universe assignment. -/
theorem support_cval_head {source extended : Env} {place : Name → Name}
    {targetVal : Name → (Name → Nat) → V}
    (model : Model.EnvModel V source) (ρ : Nat → V)
    (hi : SupportInterpretation source extended place (certificateVal model ρ) targetVal)
    {n ci} (lookup : source.find? n = some ci)
    (params : ci.toConstantVal.levelParams = []) (kept : place n = n) (φ : Name → Nat) :
    targetVal n φ = Semantics.interp V ρ (model.acval n φ) := by
  obtain ⟨copied, _, length, value⟩ := hi.constants n ci lookup
  have empty : copied.toConstantVal.levelParams = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [params, List.length_nil] using length
  have equation := value [] φ (by simp [params])
  simpa only [params, empty, Level.substFn, certificateVal, kept] using equation.symm

/-- Conditional source replay supplies the Nat basis only for a matched
package containing the complete pinned Nat block. Model construction supplies
source semantics and positional support agreement; matching supplies syntax. -/
theorem nativeNatBasis_of_conservative_support {version : ReferenceVersion}
    {pins : VersionReading version}
    {sources : ∀ version, (pins : VersionReading version) → VersionCertificateSource pins}
    {actual : Env} {cval : Name → (Name → Nat) → V} {clean : Name → Prop} {members : List Name}
    (hc : ModelConstructionHypothesis sources actual cval clean)
    (hp : PackageReading actual pins.image members)
    (layout : NativeReferenceLayout pins.image)
    (natLayout : pins.image.find? natName =
      some (nativeResultInductive natName [natZeroName, natSuccName]))
    (hn : natName ∈ members) (hz : natZeroName ∈ members) (hs : natSuccName ∈ members) :
    NativeNatBasis actual cval := by
  let source := sources version pins
  obtain ⟨_, auxiliary, agreement, _, model, ρ, hi⟩ := hc.conservativeSupportConstruction version pins members hp
  have interpreted := hi.of_enrichment source.enrichment
  obtain ⟨zero, zeroLookup, _⟩ := layout.zero
  obtain ⟨succ, succLookup, _⟩ := layout.succ
  obtain ⟨checkedZero, checkedZeroLookup, _⟩ := source.enrichment.symm.signature zeroLookup
  obtain ⟨checkedSucc, checkedSuccLookup, _⟩ := source.enrichment.symm.signature succLookup
  have zeroPin := (model.base2.basis_pinned natZeroName checkedZero checkedZeroLookup (by decide +kernel)).1
  have succPin := (model.base2.basis_pinned natSuccName checkedSucc checkedSuccLookup (by decide +kernel)).1
  rw [zeroPin] at checkedZeroLookup
  rw [succPin] at checkedSuccLookup
  have rawZero := source.enrichment.symm.constructor checkedZeroLookup
  have rawSucc := source.enrichment.symm.constructor checkedSuccLookup
  obtain ⟨actualZero, expectedZero, actualZeroLookup, expectedZeroLookup, zeroEq⟩ := hp.declarations natZeroName hz
  obtain ⟨actualSucc, expectedSucc, actualSuccLookup, expectedSuccLookup, succEq⟩ := hp.declarations natSuccName hs
  obtain ⟨actualNat, expectedNat, actualNatLookup, expectedNatLookup, natEq⟩ := hp.declarations natName hn
  rw [rawZero] at expectedZeroLookup
  rw [rawSucc] at expectedSuccLookup
  rw [natLayout] at expectedNatLookup
  cases Option.some.inj expectedZeroLookup
  cases Option.some.inj expectedSuccLookup
  cases Option.some.inj expectedNatLookup
  have zeroExact : actualZero = natZeroA := by
    have equation := zeroEq.parameter_free rfl
    cases actualZero <;> simpa [ReadingEq, eraseHint, natZeroA] using equation
  have succExact : actualSucc = natSuccA := by
    have equation := succEq.parameter_free rfl
    cases actualSucc <;> simpa [ReadingEq, eraseHint, natSuccA] using equation
  have natExact : actualNat = nativeResultInductive natName [natZeroName, natSuccName] := by
    have equation := natEq.parameter_free rfl
    cases actualNat <;> simpa [ReadingEq, eraseHint, nativeResultInductive] using equation
  have keepZero := supportPlacement_kept (actual.consts.map ConstantInfo.name) members hz
  have keepSucc := supportPlacement_kept (actual.consts.map ConstantInfo.name) members hs
  have keepNat := supportPlacement_kept (actual.consts.map ConstantInfo.name) members hn
  refine ⟨zeroExact ▸ actualZeroLookup, succExact ▸ actualSuccLookup,
    natExact ▸ actualNatLookup, ?_, ?_, ?_⟩
  · intro φ
    rw [← agreement _ _ (zeroExact ▸ actualZeroLookup) φ]
    rw [support_cval_head model.base2 ρ interpreted checkedZeroLookup rfl keepZero φ,
      model.base2.acval_pinned checkedZeroLookup (by decide +kernel) (by rfl)]
    rfl
  · intro φ
    rw [← agreement _ _ (succExact ▸ actualSuccLookup) φ]
    rw [support_cval_head model.base2 ρ interpreted checkedSuccLookup rfl keepSucc φ,
      model.base2.acval_pinned checkedSuccLookup (by decide +kernel) (by rfl)]
    rfl
  · intro φ
    rw [← agreement _ _ (natExact ▸ actualNatLookup) φ]
    obtain ⟨checkedNat, checkedNatLookup, signature⟩ := source.enrichment.symm.signature natLayout
    have params : checkedNat.toConstantVal.levelParams = [] := by rw [signature]; rfl
    rw [support_cval_head model.base2 ρ interpreted checkedNatLookup params keepNat φ,
      model.base2.acval_pinned checkedNatLookup (by decide +kernel) (by rfl)]
    rfl

/-- In a conditionally transported Nat basis, numerals denote exactly finite
ordinals. The proof does not assume any arithmetic equation of the actual model. -/
theorem natDen_iff_vnat {R : Reading V} (basis : NativeNatBasis R.image R.cval) (φ : Name → Nat) :
    ∀ k X, R.NatDen φ k X ↔ X = vnat k := by
  have zeroDen : ∀ ρ, Denotes R.cval R.image φ ρ (.const natZeroName []) (natzero : V) := by
    intro ρ
    have h := Denotes.const (cval := R.cval) (φ := φ) (ρ := ρ) basis.zero (us := []) rfl
    simpa only [natZeroA, ConstantInfo.toConstantVal, Level.substFn, basis.zeroValue] using h
  have succDen : ∀ ρ, Denotes R.cval R.image φ ρ (.const natSuccName []) (natSuccV V) := by
    intro ρ
    have h := Denotes.const (cval := R.cval) (φ := φ) (ρ := ρ) basis.succ (us := []) rfl
    simpa only [natSuccA, ConstantInfo.toConstantVal, Level.substFn, basis.succValue] using h
  have denotes : ∀ k, R.NatDen φ k (vnat k) := by
    intro k
    induction k with
    | zero => simpa only [Reading.NatDen, natLitToConstructor, natzero, vnat] using zeroDen (fun _ => pt)
    | succ k ih =>
      have appDen := Denotes.app (succDen (fun _ => pt)) (Denotes.natLit ih)
      simpa only [Reading.NatDen, natLitToConstructor, natSuccV_app V (vnat_mem_omega k), natsucc, vnat] using appDen
  intro k X
  exact ⟨fun h => Denotes_functional h (denotes k), fun h => h ▸ denotes k⟩

end Kernel.Proof.Native
