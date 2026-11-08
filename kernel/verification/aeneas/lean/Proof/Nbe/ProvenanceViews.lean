import Proof.Nbe.Provenance
import Proof.Nbe.SemanticView

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Comparisons and links with their endpoints' certificates

The interpretations relate codes through certificates (`Interp`): an atom
certificate means the code's denotation, a Π certificate its selected view.
Only λ types need Π certificates: an ordinary Π closure denotes through its
source terms, and evaluation and reduction never produce λ types. Each
comparison and link supplies its endpoints' certificates from its own
recorded witnesses, so coherence is stated only between the views it
compares:
- `ConvV`: a conversion between codes that are not λ types (atom
  certificates); reflexivity, at one certificate of the code; a `convPi`
  comparison, at its own instantiations of both sides at one rigid variable,
  the codomain comparison supplying the body certificates; and a reduction
  step on either side;
- `LinkV`: a link between codes that are not λ types; reflexivity at one
  certificate; a Π-closure correspondence; and a λ-type correspondence (one
  body term, linked domains and captures) with both bodies instantiated at
  one rigid variable and linked;
- `PiJoinV`: joins whose edges carry certificates, a chain's midpoint sharing
  one certificate.
Each relation's size counts its recorded witnesses, certificates included,
so the interpretations below are invoked below measures that bound them. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A λ type code. -/
def CVal.IsLamType : CVal → Prop
  | .lamType .. => True
  | _ => False

/-- **Conversions with their endpoints' certificates**, of size `s`. -/
inductive ConvV (W : World) (Δ : Ctx) : CVal → CVal → ViewCert → ViewCert → Nat → Prop
  | plain {x y s} : ¬ x.IsLamType → ¬ y.IsLamType → DerivesS W Δ (.conv x y) s →
      ConvV W Δ x y .atom .atom s
  | refl {x κ w} : ViewCert.OK W Δ κ x w → ConvV W Δ x x κ κ (w + 1)
  | pi {x y dx dy k bx by' κx κy s1 s2 s3 s4 s5 s6} : IsPi x → IsPi y →
      DerivesS W Δ (.dom x dx) s1 → DerivesS W Δ (.dom y dy) s2 → DerivesS W Δ (.conv dx dy) s3 →
      x.Fresh k → y.Fresh k → dx.Fresh k → dy.Fresh k →
      DerivesS W Δ (.inst x (.rigidVar k dx) bx) s4 → DerivesS W Δ (.inst y (.rigidVar k dx) by') s5 →
      ConvV W Δ bx by' κx κy s6 →
      ConvV W Δ x y (.pi dx k dx bx .atom κx) (.pi dy k dx by' .atom κy) (s1 + s2 + s3 + s4 + s5 + s6 + 1)
  | stepL {x x' y κ s1 s2} : DerivesS W Δ (.step x x') s1 → ConvV W Δ x' y .atom κ s2 →
      ConvV W Δ x y .atom κ (s1 + s2 + 1)
  | stepR {x y y' κ s1 s2} : DerivesS W Δ (.step y y') s1 → ConvV W Δ x y' κ .atom s2 →
      ConvV W Δ x y κ .atom (s1 + s2 + 1)

/-- **Links with their endpoints' certificates**, of rank `n`. -/
inductive LinkV (W : World) (Δ : Ctx) : (Nat → CVal → Option CVal) → CVal → CVal → ViewCert → ViewCert →
    Nat → Prop
  | plain {arg x y n} : ¬ x.IsLamType → ¬ y.IsLamType → Prov W Δ arg x y n →
      LinkV W Δ arg x y .atom .atom n
  | refl {arg c κ w} : DesigFresh arg c → ViewCert.OK W Δ κ c w → LinkV W Δ arg c c κ κ w
  | piCorr {arg d σ σ' b B} : CellsLinked W Δ arg (ClosureMentions W d b) σ σ' B →
      LinkV W Δ arg (.pi d σ b) (.pi d σ' b) .atom .atom B
  | lamCorr {arg D D' σ σ' b k A β β' κ κ' kD B m sβ sβ'} : Prov W Δ arg D D' kD → kD ≤ B →
      CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σ σ' B →
      D.Fresh k → D'.Fresh k → σ.Fresh k → σ'.Fresh k → A.Fresh k → DesigFresh arg (.rigidVar k A) →
      DerivesS W Δ (.inst (.lamType D σ b) (.rigidVar k A) β) sβ →
      DerivesS W Δ (.inst (.lamType D' σ' b) (.rigidVar k A) β') sβ' →
      LinkV W Δ arg β β' κ κ' m →
      LinkV W Δ arg (.lamType D σ b) (.lamType D' σ' b) (.pi D k A β .atom κ) (.pi D' k A β' .atom κ')
        (B + sβ + sβ' + m + 1)

/-- **Joins with their endpoints' certificates**, within evidence `B`, between
certified codes. -/
inductive PiJoinV (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) :
    CVal → CVal → ViewCert → ViewCert → Nat → Prop
  | link {x y κx κy n B} : cert x → cert y → LinkV W Δ arg x y κx κy n → n ≤ B →
      PiJoinV W Δ arg cert x y κx κy B
  | conv {x y κx κy s B} : cert x → cert y → ConvV W Δ x y κx κy s → s ≤ B →
      PiJoinV W Δ arg cert x y κx κy B
  | red {x y s B} : cert x → cert y → ¬ x.IsLamType → ¬ y.IsLamType → DerivesS W Δ (.whnf x y) s → s ≤ B →
      PiJoinV W Δ arg cert x y .atom .atom B
  | symm {x y κx κy B} : PiJoinV W Δ arg cert x y κx κy B → PiJoinV W Δ arg cert y x κy κx B
  | trans {x y z κx κy κz B} : PiJoinV W Δ arg cert x y κx κy B → PiJoinV W Δ arg cert y z κy κz B →
      PiJoinV W Δ arg cert x z κx κz B

theorem PiJoinV.mono {W : World} {Δ arg cert x y κx κy B B'} (h : PiJoinV W Δ arg cert x y κx κy B)
    (hB : B ≤ B') : PiJoinV W Δ arg cert x y κx κy B' := by
  induction h with
  | link hc hc' h hn => exact .link hc hc' h (Nat.le_trans hn hB)
  | conv hc hc' h hs => exact .conv hc hc' h (Nat.le_trans hs hB)
  | red hc hc' hx hy h hs => exact .red hc hc' hx hy h (Nat.le_trans hs hB)
  | symm _ ih => exact .symm (ih hB)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hB) (ih₂ hB)

theorem PiJoinV.certified {W : World} {Δ arg cert x y κx κy B} (h : PiJoinV W Δ arg cert x y κx κy B) :
    cert x ∧ cert y := by
  induction h with
  | link hc hc' => exact ⟨hc, hc'⟩
  | conv hc hc' => exact ⟨hc, hc'⟩
  | red hc hc' => exact ⟨hc, hc'⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- **The source and actual valuations of a designation map**: they agree on
universe assignments, locals and every rigid variable without a designation,
and each designated rigid variable is bound to a denotation of its argument
under the actual valuation. -/
def Binds (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (θs θ : Valuation V) :
    Prop :=
  θs.φ = θ.φ ∧ θs.loc = θ.loc ∧ (∀ k D, arg k D = none → θs.rigid k D = θ.rigid k D) ∧
    ∀ k D a, arg k D = some a → ValDenotes W R Δ θ a (θs.rigid k D)

/-- **The provenance interpretation across two valuations below measure
`N`**: under valuations binding the designations, linked certified codes
mean equally through the certificates the link supplies, run A's at the
source valuation and run B's at the actual one. -/
def ProvInterpV (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (cert : CVal → Prop) (θs θ : Valuation V) (N : Nat) : Prop :=
  Binds W R Δ arg θs θ →
    ∀ x y κx κy n X Y, cert x → cert y → LinkV W Δ arg x y κx κy n → n < N →
      Interp W R Δ κx θs x X → Interp W R Δ κy θ y Y → X = Y

/-- **Conversion soundness at a valuation below measure `N`**, on certified
codes: a conversion below `N` relates codes meaning equally through the
certificates it supplies. -/
def ConvInterpV (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (cert : CVal → Prop) (N : Nat) :
    Prop :=
  ∀ x y κx κy s X Y, cert x → cert y → ConvV W Δ x y κx κy s → s < N →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y

/-- **Soundness of a join's edges below measure `N`**, at a valuation: links
and conversions through the certificates they supply, reductions between
codes that are not λ types through their denotations, and the meaning of
certified codes through any certificate a join gives them. -/
structure JoinSoundV (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V)
    (arg : Nat → CVal → Option CVal) (cert : CVal → Prop) (N : Nat) : Prop where
  link : ∀ x y κx κy n X Y, cert x → cert y → LinkV W Δ arg x y κx κy n → n < N →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y
  conv : ∀ x y κx κy s X Y, cert x → cert y → ConvV W Δ x y κx κy s → s < N →
    Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y
  red : ∀ x y s X Y, cert x → cert y → DerivesS W Δ (.whnf x y) s → s < N →
    ValDenotes W R Δ θ x X → ValDenotes W R Δ θ y Y → X = Y
  means : ∀ x κ, cert x → ∃ X, Interp W R Δ κ θ x X

/-- **Joined codes mean equally** through their certificates. -/
theorem PiJoinV.den_eq {W : World} {R : Reading V} {Δ θ arg cert N} (hs : JoinSoundV W R Δ θ arg cert N)
    {x y κx κy B} (h : PiJoinV W Δ arg cert x y κx κy B) (hB : B < N) :
    ∀ X Y, Interp W R Δ κx θ x X → Interp W R Δ κy θ y Y → X = Y := by
  induction h with
  | link hc hc' h hn => exact fun X Y hX hY => hs.link _ _ _ _ _ _ _ hc hc' h (by omega) hX hY
  | conv hc hc' h hle => exact fun X Y hX hY => hs.conv _ _ _ _ _ _ _ hc hc' h (by omega) hX hY
  | red hc hc' _ _ h hle =>
    exact fun X Y hX hY => hs.red _ _ _ _ _ hc hc' h (by omega) (Interp.atom_iff.mp hX)
      (Interp.atom_iff.mp hY)
  | symm _ ih => exact fun X Y hX hY => (ih hB Y X hY hX).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro X Z hX hZ
    obtain ⟨Y, hY⟩ := hs.means _ _ h₁.certified.2
    exact (ih₁ hB X Y hX hY).trans (ih₂ hB Y Z hY hZ)

end Kernel.Proof.Nbe
