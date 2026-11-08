import Proof.Nbe.ProvenanceNative
import Proof.Nbe.ProvenanceSlot

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Checked instantiations and numeral observations: their interpretation

The restricted links `rigidInst`, `redLit` and `natSucc` are interpreted from
smaller obligations, never from their own soundness:
- `rigidInst` links a designated rigid variable to its argument, which `Binds`
  makes denote equally. The designation's typing (the argument lies in the
  variable's type at the source valuation, `DesigTyped`) follows from the
  cross-valuation typing of the checked occurrence (`InstArgSound`, below the
  link's rank) and the recorded conversion (`ConvInterpV`, at its size):
  `desig_typed_of_inst`.
- `redLit` follows from soundness of run A's reduction at the source valuation
  (`RunSound`, at its size) and the sub-link: `redLit_interp`.
- `natSucc` follows from the sub-link, soundness of run B's reduction (at its
  size) and the numeral observation (`NatObservation`): `natSucc_interp`.

`Prov.rigidInst_of_links` builds the designation from per-cell links. -/

universe v

variable {V : Type v} [SetTheory V]

open Classical in
/-- A `rigidInst` designation from per-cell links bounded by `n`. -/
theorem Prov.rigidInst_of_links {W : World} {Δ arg k D a} {σg σa : CEnv} {e ta si sc se n}
    (harg : arg k D = some a) (hi : DerivesS W Δ (.infer .full σg e ta) si)
    (hc : ConvEither W Δ D ta sc) (he : DerivesS W Δ (.eval σa e a) se)
    (hs : σg.subst = σa.subst) (hsupp : ∀ i, Mentions W e i → ((σg.cell i).isSome ↔ (σa.cell i).isSome))
    (hl : ∀ i c₀ c₀', Mentions W e i → σg.cell i = some c₀ → σa.cell i = some c₀' →
      ∃ k', k' ≤ n ∧ Prov W Δ arg c₀ c₀' k') :
    Prov W Δ arg (.rigidVar k D) a (n + si + sc + se) := by
  let P : Nat → Nat → Prop := fun i k' => k' ≤ n ∧ ∀ c₀ c₀', Mentions W e i → σg.cell i = some c₀ →
    σa.cell i = some c₀' → Prov W Δ arg c₀ c₀' k'
  let sz : Nat → Nat := fun i => if h : ∃ k', P i k' then choose h else 0
  have hP : ∀ i, (∃ k', P i k') → P i (sz i) := fun i h => by
    simp only [sz, dif_pos h]; exact choose_spec h
  refine .rigidInst (sz := sz) harg hi hc he hs hsupp (fun i c₀ c₀' hm h₀ h₀' => ?_) (fun i => ?_)
  · obtain ⟨k', hk, hp⟩ := hl i c₀ c₀' hm h₀ h₀'
    have hex : ∃ k', P i k' := ⟨k', hk, fun a' a'' _ ha ha' => by
      rw [h₀] at ha; rw [h₀'] at ha'; cases ha; cases ha'; exact hp⟩
    exact (hP i hex).2 c₀ c₀' hm h₀ h₀'
  · by_cases h : ∃ k', P i k'
    · exact (hP i h).1
    · simp only [sz, dif_neg h]; exact Nat.zero_le _

/-- The source valuation types each designation: the bound value lies in the
variable's type there, through every certificate fitting it. -/
def DesigTyped (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (θs : Valuation V) :
    Prop :=
  ∀ k D a κ w X, arg k D = some a → ViewCert.OK W Δ κ D w → Interp W R Δ κ θs D X → θs.rigid k D ∈ˢ X

/-- **Cross-valuation typing of a checked occurrence below measure `N`**: a
generic full inference of an occurrence under captures linked within `n` to
those of its actual evaluation types the actual value at the inferred type at
the source valuation, through a certificate fitting it, all below `N`. -/
def InstArgSound (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (θs θ : Valuation V) (N : Nat) : Prop :=
  ∀ (σg σa : CEnv) e ta a n si se κ w T Y, CellsLinked W Δ arg (Mentions W e) σg σa n →
    DerivesS W Δ (.infer .full σg e ta) si → DerivesS W Δ (.eval σa e a) se → ViewCert.OK W Δ κ ta w →
    n + si + se + w < N → Interp W R Δ κ θs ta T → ValDenotes W R Δ θ a Y → Y ∈ˢ T

/-- **A checked instantiation types its designation**, from the occurrence's
cross-valuation typing and the recorded conversion, both below the link's
rank `n + si + sc + se` plus the certificates' sizes. -/
theorem desig_typed_of_inst {W : World} {R : Reading V} {Δ arg θs θ cert} {k D a} {σg σa : CEnv}
    {e ta si sc se n X T κD κta wD wta}
    (hI : InstArgSound W R Δ arg θs θ (n + si + sc + se + wD + wta + 1))
    (hC : ConvInterpV W R Δ θs cert (n + si + sc + se + wD + wta + 1)) (hbind : Binds W R Δ arg θs θ)
    (harg : arg k D = some a) (hcells : CellsLinked W Δ arg (Mentions W e) σg σa n)
    (hi : DerivesS W Δ (.infer .full σg e ta) si) (hc : ConvEither W Δ D ta sc)
    (he : DerivesS W Δ (.eval σa e a) se) (hcD : cert D) (hcta : cert ta)
    (hfD : ViewCert.OK W Δ κD D wD) (hfta : ViewCert.OK W Δ κta ta wta)
    (hX : Interp W R Δ κD θs D X) (hT : Interp W R Δ κta θs ta T) : θs.rigid k D ∈ˢ X := by
  have hmem := hI _ _ _ _ _ _ _ _ _ _ _ _ hcells hi he hfta (by omega) hT (hbind.2.2.2 k D a harg)
  rcases hc with hc | hc
  · rw [hC _ _ _ _ _ _ _ hcD hcta ⟨_, _, _, hc, hfD, hfta, rfl⟩ (by omega) hX hT]; exact hmem
  · rw [← hC _ _ _ _ _ _ _ hcta hcD ⟨_, _, _, hc, hfta, hfD, rfl⟩ (by omega) hT hX]; exact hmem

/-- **The numeral run A's reduction gives is interpreted** by soundness of the
reduction at the source valuation and the sub-link. -/
theorem redLit_interp {W : World} {R : Reading V} {Δ θs θ N} {c c' v s}
    (hrun : RunSound W R Δ θs N) (hs : DerivesS W Δ (.whnf c (.nat v)) s) (hN : s < N)
    (hgood : Good W R Δ θs c) {Z} (hc : ValDenotes W R Δ θs c Z) (hpt : Z ≠ pt)
    (hlink : ∀ X Y, ValDenotes W R Δ θs c X → ValDenotes W R Δ θ c' Y → X = Y) :
    ∀ X Y, ValDenotes W R Δ θs (.nat v) X → ValDenotes W R Δ θ c' Y → X = Y := by
  intro X Y hX hY
  have hv := hrun _ _ _ _ hs hN hgood hc hpt
  rw [Denotes_functional hX.nat_inv hv.nat_inv]
  exact hlink Z Y hc hY

/-- The predecessor link has a selected field interpretation. Soundness of
run B below `N` and its typed constructor exposure provide a denotation of the
field that agrees with the source predecessor numeral. Other interpretations
of the field code are not constrained. -/
theorem natSucc_interp {W : World} {R : Reading V} {Δ θs θ N} (hobs : NatObservation W R)
    {n op} (ha : W.authorized n) (hop : W.natOp n = some op)
    (hbind : θs.φ = θ.φ) {j c' x sw sc us'} (hrun : RunSound W R Δ θ N)
    (hsw : DerivesS W Δ (.whnf c' (.neutral (.const sc us' .Constructor) [.app x])) sw) (hN : sw < N)
    (hnat : IsNatCtor W sc)
    (harity : DeclaredCtorArity W sc [.app x])
    (graded : ValGraded W R Δ θ (.neutral (.const sc us' .Constructor) [.app x]))
    {Z} (typed : CtorExposureDenotes W R Δ θ sc us' [.app x] Z)
    (hgood : Good W R Δ θ c') (hc' : ValDenotes W R Δ θ c' Z) (hpt : Z ≠ pt)
    (hlink : ∀ X Y, ValDenotes W R Δ θs (.nat (j + 1)) X →
      ValDenotes W R Δ θ c' Y → X = Y)
    (hden : ∃ X, ValDenotes W R Δ θs (.nat (j + 1)) X) :
    ∃ Y, NatRep W R Δ θ x Y j ∧
      ∀ X, ValDenotes W R Δ θs (.nat j) X → X = Y := by
  obtain ⟨X₁, hX₁⟩ := hden
  have hZ : R.NatDen θ.φ (j + 1) Z := by
    rw [← hlink _ _ hX₁ hc', ← hbind]; exact hX₁.nat_inv
  rcases hobs.ctor n op ha hop Δ θ (j + 1) sc us' _ Z hnat harity graded typed
      (hrun _ _ _ _ hsw hN hgood hc' hpt) hZ with
    ⟨h, -⟩ | ⟨j', x', Y, hj, -, hes, hx⟩
  · omega
  · cases hes
    obtain rfl : j' = j := by omega
    refine ⟨Y, hx, fun X hX => ?_⟩
    have hXj := hX.nat_inv
    rw [hbind] at hXj
    exact Denotes_functional hXj hx.2

end Kernel.Proof.Nbe
