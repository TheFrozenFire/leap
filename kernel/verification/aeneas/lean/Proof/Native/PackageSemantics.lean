import Proof.Native.ModelConstruction

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The whole-package syntax statement needed by the native semantic adapter.
Every authorized operation has its pinned name and a bound-equivalent defining
package from one of the three embedded releases. Natural constructor names,
and Boolean result names when needed, belong to that matched package. This
is the target of the generated matcher and loader refinement, not a semantic
model-construction hypothesis. -/
def NativePackagesRead (W : World) (R : Reading V)
    (pins : ∀ version, VersionReading version) : Prop :=
  ∀ n op, W.authorized n → W.natOp n = some op →
    Spec.CNameReads R.env n (operationName op) ∧
    ∃ version members,
      PackageReading R.image (pins version).image members ∧
      operationName op ∈ members ∧ natZeroName ∈ members ∧ natSuccName ∈ members ∧
      (op = .Beq ∨ op = .Ble → ∀ nm ∈ [boolTrueName, boolFalseName], nm ∈ members)

/-- Whole-package reading and the named conservative-support construction
supply the exact native clause of `SemWorld`, uniformly over all three
embedded versions. Con-leche's installed certificates establish the arithmetic;
this theorem assumes no native equation of the actual reading. The syntax
premise `NativePackagesRead` must be supplied by matcher/loader correctness. -/
theorem native_of_conservative_support {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, VersionReading version)
    (sources : ∀ version, VersionCertificateSource (pins version))
    (hl : ∀ version, NativeReferenceLayout (pins version).image)
    (clean : Name → Prop)
    (hc : ∀ version members,
      ConservativeSupportConstruction (pins version) (sources version) R clean members)
    (hp : NativePackagesRead W R pins) :
    ∀ n d op a b r (us : List Lvl), W.authorized n → W.natOp n = some op →
      W.decl n = some d → d.params.length = us.length → NativeResult W op a b r →
      ∀ Δ θ C A B x, R.ConstDen n us θ.φ C → R.NatDen θ.φ a A → R.NatDen θ.φ b B →
        ValDenotes W R Δ θ r x → appN C [A, B] = x := by
  apply native_of_binaryMeaning
  intro n d op us φ C ha ho _ _ hC
  obtain ⟨hn, version, members, hread, hop, hz, hs, hb⟩ := hp n op ha ho
  exact binaryMeaning_of_conservative_support hR (hl version) (hc version members)
    hread hz hs op hop hb hn hC

end Kernel.Proof.Native
