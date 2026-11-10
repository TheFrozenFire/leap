import Proof.Native.ConLeche
import Proof.Native.ModelProperties

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- Transport of a parameter-free source head to its placed auxiliary name.
The source and copied declaration may bind different universe names. -/
theorem support_head_denotes {source extended : Env} {place : Name → Name}
    {targetVal : Name → (Name → Nat) → V}
    (m : Model.EnvModel V source) (ρ : Nat → V)
    (hi : SupportInterpretation source extended place (certificateVal m ρ) targetVal)
    {n ci} (hf : source.find? n = some ci) (hp : ci.toConstantVal.levelParams = [])
    (φ : Assign) (bound : Nat → V) :
    Denotes targetVal extended φ bound (.const (place n) [])
      (Semantics.interp V ρ (m.acval n φ)) := by
  obtain ⟨copied, hc, hlen, hv⟩ := hi.constants n ci hf
  have hcopied : copied.toConstantVal.levelParams = [] :=
    List.length_eq_zero_iff.mp (by simpa only [hp, List.length_nil] using hlen)
  have hvalue := hv [] φ (by simp [hp])
  simp only [hp, hcopied, Level.substFn, certificateVal] at hvalue
  rw [hvalue]
  simpa only [hcopied, Level.substFn] using
    (Denotes.const (cval := targetVal) (φ := φ) (ρ := bound) (us := []) hc (by simp [hcopied]))

/-- A source head fixed by placement agrees with the actual constant reading.
Its use is necessarily at zero universe arguments. Actual lookups win every
clash, and the auxiliary model must agree with that preserved lookup. -/
theorem constDen_eq_support_head {source extended : Env} {place : Name → Name}
    {R : Reading V} {auxiliary : Name → (Name → Nat) → V} (m : Model.EnvModel V source) (ρ : Nat → V)
    (hi : SupportInterpretation source extended place (certificateVal m ρ) auxiliary)
    (hext : LookupExtension R.image extended)
    (agreement : ActualValuationAgreement R.image auxiliary R.cval)
    {n nm ci us φ C} (hn : Spec.CNameReads R.env n nm)
    (hf : source.find? nm = some ci) (hp : ci.toConstantVal.levelParams = [])
    (hplace : place nm = nm) (hC : R.ConstDen n us φ C) :
    C = Semantics.interp V ρ (m.acval nm φ) := by
  obtain ⟨nm', actual, hn', ha, hu, rfl⟩ := hC
  obtain rfl := hn.functional hn'
  obtain ⟨copied, hc, hlen, hv⟩ := hi.constants nm ci hf
  rw [hplace] at hc
  have he := hext.constants nm actual ha
  have heq : actual = copied := Option.some.inj (he.symm.trans hc)
  subst copied
  have hactual : actual.toConstantVal.levelParams = [] :=
    List.length_eq_zero_iff.mp (by simpa only [hp, List.length_nil] using hlen)
  have hus : us = [] := List.length_eq_zero_iff.mp (by simpa only [hactual, List.length_nil] using hu)
  subst us
  have hvalue := hv [] φ (by simp [hp])
  have value : auxiliary nm φ = Semantics.interp V ρ (m.acval nm φ) := by
    simpa only [certificateVal, hp, hactual, Level.substFn, hplace] using hvalue.symm
  simpa only [hactual, substOf_nil, Level.substFn] using (agreement nm actual ha φ).symm.trans value

/-- Constructor agreement follows from the auxiliary interpretation and lookup
conservation. Arithmetic can use freshly named Boolean support; Boolean
operations retain the actual named result constructors. -/
theorem conLecheAgreement_of_support {source extended : Env} {place : Name → Name}
    {R : Reading V} {auxiliary : Name → (Name → Nat) → V} (m : Model.EnvModel V source) (ρ : Nat → V)
    (hi : SupportInterpretation source extended place (certificateVal m ρ) auxiliary)
    (hext : LookupExtension R.image extended)
    (agreement : ActualValuationAgreement R.image auxiliary R.cval)
    (hz : place natZeroName = natZeroName) (hs : place natSuccName = natSuccName)
    {zero succ : ConstantInfo}
    (hfz : source.find? natZeroName = some zero) (hpz : zero.toConstantVal.levelParams = [])
    (hfs : source.find? natSuccName = some succ) (hps : succ.toConstantVal.levelParams = [])
    (op : nbe.NatOp)
    (hb : op = .Beq ∨ op = .Ble → ∀ n ∈ [boolTrueName, boolFalseName],
      place n = n ∧ ∃ ci, source.find? n = some ci ∧ ci.toConstantVal.levelParams = [])
    (φ : Assign) : ConLecheAgreement R φ m φ ρ op := by
  have hzero := support_head_denotes m ρ hi hfz hpz φ (fun _ => pt)
  have hsucc := support_head_denotes m ρ hi hfs hps φ (fun _ => pt)
  rw [hz] at hzero
  rw [hs] at hsucc
  constructor
  · intro k
    induction k with
    | zero =>
      intro x hx
      exact Denotes_functional (hext.denotes (agreement.symm.denotes hx)) hzero
    | succ k ih =>
      intro x hx
      cases hx with
      | app hf ha =>
        cases ha with
        | natLit hk =>
          rw [Denotes_functional (hext.denotes (agreement.symm.denotes hf)) hsucc, ih _ hk]
          rfl
  · intro hop x hx
    obtain ⟨hplace, ci, hf, hp⟩ := hb hop boolTrueName (by simp)
    have hd := support_head_denotes m ρ hi hf hp φ (fun _ => pt)
    rw [hplace] at hd
    exact Denotes_functional (hext.denotes (agreement.symm.denotes hx)) hd
  · intro hop x hx
    obtain ⟨hplace, ci, hf, hp⟩ := hb hop boolFalseName (by simp)
    have hd := support_head_denotes m ρ hi hf hp φ (fun _ => pt)
    rw [hplace] at hd
    exact Denotes_functional (hext.denotes (agreement.symm.denotes hx)) hd

/-- Con-leche's installed certificates yield all fourteen operation meanings
in the restricted actual reading. The model-construction package supplies
the certificate carrier and its interpretation in the conservative auxiliary
model through `hi`. The source carrier has the checked evaluator metadata
that `Spec.DeclReads` does not assert. This transport does not assume any
native equation of the actual model. -/
theorem binaryMeaning_of_support {source : Env} {μ : CheckMode}
    (model : Model.EnvModelM V μ source) (ρ : Nat → V)
    {extended : Env} {place : Name → Name}
    {auxiliary : Name → (Name → Nat) → V} {W : World} {R : Reading V}
    (hR : ReadingMatches W R)
    (hi : SupportInterpretation source extended place (certificateVal model.base2 ρ) auxiliary)
    (hext : LookupExtension R.image extended)
    (agreement : ActualValuationAgreement R.image auxiliary R.cval)
    (hz : place natZeroName = natZeroName) (hs : place natSuccName = natSuccName)
    {zero succ : ConstantInfo}
    (hfz : source.find? natZeroName = some zero) (hpz : zero.toConstantVal.levelParams = [])
    (hfs : source.find? natSuccName = some succ) (hps : succ.toConstantVal.levelParams = [])
    (op : nbe.NatOp)
    (hb : op = .Beq ∨ op = .Ble → ∀ n ∈ [boolTrueName, boolFalseName],
      place n = n ∧ ∃ ci, source.find? n = some ci ∧ ci.toConstantVal.levelParams = [])
    {cv body hint} (hf : source.find? (operationName op) = some (.defnInfo cv body hint))
    (hp : cv.levelParams = []) (hplace : place (operationName op) = operationName op)
    {n us φ C} (hn : Spec.CNameReads R.env n (operationName op))
    (hC : R.ConstDen n us φ C) : BinaryMeaning W R φ C op := by
  rw [constDen_eq_support_head model.base2 ρ hi hext agreement hn hf hp hplace hC]
  exact binaryMeaning_of_conLeche hR model.base2 φ ρ (model.nat_ops φ) (model.nat_heads φ)
    (model.div_mod φ) op
    (conLecheAgreement_of_support model.base2 ρ hi hext agreement hz hs hfz hpz hfs hps op hb φ) hf

end Kernel.Proof.Native
