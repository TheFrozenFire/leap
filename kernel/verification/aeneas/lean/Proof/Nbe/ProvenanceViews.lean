import Proof.Nbe.ProvenanceLift
import Proof.Nbe.SemanticView

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Certified endpoints of comparisons and links

The interpretations relate codes through certificates (`Interp`): the atom
certificate means a code's denotation, a Π certificate its selected view.
Only λ types need Π certificates: an ordinary Π closure denotes through its
source terms, and evaluation and reduction never produce λ types. An endpoint
is certified by a recorded certificate fitting it (`ViewCert.OK`): the atom
certificate unless it is a λ type, a recorded view, or an instantiation of a
certified Π-like code. The comparisons and links of the
interpretations carry their endpoints' certificates, whose sizes count in
the measure (`ConvV`, `LinkV`, `CorrV`, `PiJoinV`), so every witness an
interpretation reads is recorded and bounded: coherence is between recorded
views, never across the realizations a raw denotation admits. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A conversion with certified endpoints, of size `s`: the conversion's and
the certificates'. -/
def ConvV (W : World) (Δ : Ctx) (x y : CVal) (κx κy : ViewCert) (s : Nat) : Prop :=
  ∃ sc wx wy, DerivesS W Δ (.conv x y) sc ∧ ViewCert.OK W Δ κx x wx ∧ ViewCert.OK W Δ κy y wy ∧ s = sc + wx + wy

/-- A link with certified endpoints, of rank `n`: the link's and the
certificates'. -/
def LinkV (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (x y : CVal) (κx κy : ViewCert)
    (n : Nat) : Prop :=
  ∃ m wx wy, Prov W Δ arg x y m ∧ ViewCert.OK W Δ κx x wx ∧ ViewCert.OK W Δ κy y wy ∧ n = m + wx + wy

/-- A Π correspondence with certified endpoints, within `B`. -/
def CorrV (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (P P' : CVal) (κ κ' : ViewCert)
    (B : Nat) : Prop :=
  ∃ m w w', PiCorrB W Δ arg P P' m ∧ ViewCert.OK W Δ κ P w ∧ ViewCert.OK W Δ κ' P' w' ∧ B = m + w + w'

/-- **Joins with certified endpoints**, within evidence `B`, between certified
codes: Π correspondences, conversions and reductions, and chains of these,
a chain's midpoint certified once. -/
inductive PiJoinV (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) :
    CVal → CVal → ViewCert → ViewCert → Nat → Prop
  | corr {P P' κ κ' n B} : cert P → cert P' → CorrV W Δ arg P P' κ κ' n → n ≤ B →
      PiJoinV W Δ arg cert P P' κ κ' B
  | conv {x y κx κy s B} : cert x → cert y → ConvV W Δ x y κx κy s → s ≤ B →
      PiJoinV W Δ arg cert x y κx κy B
  | red {x y κx κy s wx wy B} : cert x → cert y → DerivesS W Δ (.whnf x y) s → ViewCert.OK W Δ κx x wx →
      ViewCert.OK W Δ κy y wy → s + wx + wy ≤ B → PiJoinV W Δ arg cert x y κx κy B
  | symm {x y κx κy B} : PiJoinV W Δ arg cert x y κx κy B → PiJoinV W Δ arg cert y x κy κx B
  | trans {x y z κx κy κz B} : PiJoinV W Δ arg cert x y κx κy B → PiJoinV W Δ arg cert y z κy κz B →
      PiJoinV W Δ arg cert x z κx κz B

theorem PiJoinV.mono {W : World} {Δ arg cert x y κx κy B B'} (h : PiJoinV W Δ arg cert x y κx κy B)
    (hB : B ≤ B') : PiJoinV W Δ arg cert x y κx κy B' := by
  induction h with
  | corr hc hc' h hn => exact .corr hc hc' h (Nat.le_trans hn hB)
  | conv hc hc' h hs => exact .conv hc hc' h (Nat.le_trans hs hB)
  | red hc hc' h hx hy hs => exact .red hc hc' h hx hy (Nat.le_trans hs hB)
  | symm _ ih => exact .symm (ih hB)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hB) (ih₂ hB)

theorem PiJoinV.certified {W : World} {Δ arg cert x y κx κy B} (h : PiJoinV W Δ arg cert x y κx κy B) :
    cert x ∧ cert y := by
  induction h with
  | corr hc hc' => exact ⟨hc, hc'⟩
  | conv hc hc' => exact ⟨hc, hc'⟩
  | red hc hc' => exact ⟨hc, hc'⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- **The source and actual valuations of a designation map, in scope `M`**:
they agree on universe assignments, locals and every rigid variable below `M`
without a designation, and each designated rigid variable is bound to a
denotation of its argument under the actual valuation. The scope is the depth
of what the compared codes mention: applied to an actual check, `M` is the
depth of the checked declaration's context, `0` for a closed declaration, and
every variable a fibre comparison binds lies at or above it. -/
def Binds (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (M : Nat)
    (θs θ : Valuation V) : Prop :=
  θs.φ = θ.φ ∧ θs.loc = θ.loc ∧ (∀ k D, k < M → arg k D = none → θs.rigid k D = θ.rigid k D) ∧
    ∀ k D a, arg k D = some a → ValDenotes W R Δ θ a (θs.rigid k D)

/-- **The provenance interpretation across two valuations below measure
`N`**: under valuations binding the designations, linked and corresponding
certified codes mean equally through their certificates, run A's at the
source valuation and run B's at the actual one. -/
def ProvInterpV (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (cert : CVal → Prop) (θs θ : Valuation V) (N : Nat) : Prop :=
  ∀ M, Binds W R Δ arg M θs θ →
    (∀ x y κx κy n X Y, cert x → cert y → LinkV W Δ arg x y κx κy n → n < N →
      Interp W R Δ κx θs x X → Interp W R Δ κy θ y Y → X = Y) ∧
    (∀ P P' κ κ' B X Y, cert P → cert P' → CorrV W Δ arg P P' κ κ' B → B < N →
      Interp W R Δ κ θs P X → Interp W R Δ κ' θ P' Y → X = Y)

/-- **Conversion soundness at a valuation below measure `N`**, on certified
codes: a conversion below `N` relates codes meaning equally through their
certificates. -/
def ConvInterpV (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (cert : CVal → Prop) (N : Nat) :
    Prop :=
  ∀ x y κx κy s X Y, cert x → cert y → ConvV W Δ x y κx κy s → s < N →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y

/-- **Soundness of a join's edges below measure `N`**, at a valuation:
correspondences, conversions and reductions between certified endpoints mean
equally through their certificates, and certified codes have a meaning
through every certificate fitting them. -/
structure JoinSoundV (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V)
    (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) (N : Nat) : Prop where
  corr : ∀ P P' κ κ' B X Y, cert P → cert P' → CorrV W Δ arg P P' κ κ' B → B < N →
    Interp W R Δ κ θ P X → Interp W R Δ κ' θ P' Y → X = Y
  conv : ∀ x y κx κy s X Y, cert x → cert y → ConvV W Δ x y κx κy s → s < N →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y
  red : ∀ x y κx κy s wx wy X Y, cert x → cert y → DerivesS W Δ (.whnf x y) s → ViewCert.OK W Δ κx x wx →
    ViewCert.OK W Δ κy y wy → s + wx + wy < N → Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y
  means : ∀ x κ w, cert x → ViewCert.OK W Δ κ x w → ∃ X, Interp W R Δ κ θ x X

/-- A join's endpoints are certified by their certificates. -/
theorem PiJoinV.fits {W : World} {Δ arg cert x y κx κy B} (h : PiJoinV W Δ arg cert x y κx κy B) :
    (∃ w, ViewCert.OK W Δ κx x w) ∧ ∃ w, ViewCert.OK W Δ κy y w := by
  induction h with
  | corr _ _ h => obtain ⟨_, w, w', -, hw, hw', -⟩ := h; exact ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
  | conv _ _ h => obtain ⟨_, w, w', -, hw, hw', -⟩ := h; exact ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
  | red _ _ _ hx hy => exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- **Joined codes mean equally** through their certificates. -/
theorem PiJoinV.den_eq {W : World} {R : Reading V} {Δ θ arg cert N} (hs : JoinSoundV W R Δ θ arg cert N)
    {x y κx κy B} (h : PiJoinV W Δ arg cert x y κx κy B) (hB : B < N) :
    ∀ X Y, Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y := by
  induction h with
  | corr hc hc' h hn => exact fun X Y hX hY => hs.corr _ _ _ _ _ _ _ hc hc' h (by omega) hX hY
  | conv hc hc' h hle => exact fun X Y hX hY => hs.conv _ _ _ _ _ _ _ hc hc' h (by omega) hX hY
  | red hc hc' h hx hy hle => exact fun X Y hX hY => hs.red _ _ _ _ _ _ _ _ _ hc hc' h hx hy (by omega) hX hY
  | symm _ ih => exact fun X Y hX hY => (ih hB Y X hY hX).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro X Z hX hZ
    obtain ⟨wy, hwy⟩ := h₁.fits.2
    obtain ⟨Y, hY⟩ := hs.means _ _ _ h₁.certified.2 hwy
    exact (ih₁ hB X Y hX hY).trans (ih₂ hB Y Z hY hZ)

end Kernel.Proof.Nbe
