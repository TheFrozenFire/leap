import Proof.Nbe.ProvenanceAlign

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Designations through compatibility chains, and paired designations

`rigidVia` designates an argument for a rigid variable `k : D` through a finite
chain: a link from `D` to a domain `D'` (from Π alignment, `pi_align`), the
recorded conversions from `D'` to a type `ta` (`ConvChain`), and the
argument's checked typing at `ta`. Each edge is interpreted at its own
valuation: the link by the provenance interpretation, each conversion by
conversion soundness, the typing by checked-typing soundness, all below the
designation's rank (`desig_typed_of_via`).

A **paired designation** designates, for a rigid variable `k' : dx`, another
rigid variable `kc : DG`. Its evidence is `kc`'s value type `DG` and the
recorded conversion of `dx` with `DG` (`Prov.rigidPair`). It is interpreted
by `Binds`: each rigid under its own binding, both bound to the denotation
of linked arguments. A `sameInfer` link through it consumes the recorded
domain compatibility as the designation's evidence. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Checked-typing soundness below measure `N`**: a supplied checked typing
types the value at its type, through a certificate fitting the type, both
below `N`. -/
def CheckedSound (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (N : Nat) : Prop :=
  ∀ a ta s κ w T Y, CheckedTyping W Δ a ta s → ViewCert.OK W Δ κ ta w → s + w < N → Interp W R Δ κ θ ta T →
    ValDenotes W R Δ θ a Y → Y ∈ˢ T

theorem ConvChain.head_mem {W : World} {Δ x y zs n} (h : ConvChain W Δ x y zs n) : x ∈ zs := by
  cases h <;> simp

theorem ConvChain.last_mem {W : World} {Δ x y zs n} (h : ConvChain W Δ x y zs n) : y ∈ zs := by
  induction h with
  | refl => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- **A chain of recorded conversions between certified codes relates equal
meanings**, by conversion soundness at each edge, the chain's codes
certified by `κ` within `w`. -/
theorem ConvChain.den_eq {W : World} {R : Reading V} {Δ θ cert N} {κ : CVal → ViewCert} {wof : CVal → Nat}
    {w : Nat} (hC : ConvInterpV W R Δ θ cert N) :
    ∀ {x y zs n}, ConvChain W Δ x y zs n → n + 2 * w + 1 < N → (∀ z ∈ zs, cert z) →
      (∀ z ∈ zs, ViewCert.OK W Δ (κ z) z (wof z) ∧ wof z ≤ w) → (∀ z ∈ zs, ∃ X, Interp W R Δ (κ z) θ z X) →
      ∀ X Y, Interp W R Δ (κ x) θ x X → Interp W R Δ (κ y) θ y Y → X = Y
  | x, _, _, _, .refl, hN, hc, hf, _, X, Y, hX, hY => by
    obtain ⟨hfx, hwx⟩ := hf x (by simp)
    exact hC _ _ _ _ _ _ _ (hc _ (by simp)) (hc _ (by simp)) ⟨_, _, _, .convRefl, hfx, hfx, rfl⟩ (by omega) hX hY
  | x, _, _, _, .step (y := y) h rest, hN, hc, hf, hden, X, Y, hX, hY => by
    have hy := List.mem_cons_of_mem x rest.head_mem
    have hcy := hc y hy
    obtain ⟨Z, hZ⟩ := hden y hy
    obtain ⟨hfx, hwx⟩ := hf x (by simp)
    obtain ⟨hfy, hwy⟩ := hf y hy
    have hrest := ConvChain.den_eq hC rest (by omega) (fun z hz => hc z (List.mem_cons_of_mem _ hz))
      (fun z hz => hf z (List.mem_cons_of_mem _ hz)) (fun z hz => hden z (List.mem_cons_of_mem _ hz)) Z Y hZ hY
    rcases h with h | h
    · exact (hC _ _ _ _ _ _ _ (hc x (by simp)) hcy ⟨_, _, _, h, hfx, hfy, rfl⟩ (by omega) hX hZ).trans hrest
    · exact (hC _ _ _ _ _ _ _ hcy (hc x (by simp)) ⟨_, _, _, h, hfy, hfx, rfl⟩ (by omega) hZ hX).symm.trans hrest

/-- **A designation through a compatibility chain is typed**: the variable's
type at the source valuation means the chain's start at the actual valuation
(the link), the chain relates it to the argument's checked type (conversion
soundness at each edge), and the argument lies in that type (checked-typing
soundness), every code through its certificate. Every edge is interpreted
below the designation's rank plus the certificates' sizes. -/
theorem desig_typed_of_via {W : World} {R : Reading V} {Δ arg θs θ cert} {k D a D' ta zs m n s₁ X}
    {κ : CVal → ViewCert} {wof : CVal → Nat} {w κD wD}
    (hI : ProvInterpV W R Δ arg cert θs θ (m + n + s₁ + wD + 2 * w + 2))
    (hC : ConvInterpV W R Δ θ cert (m + n + s₁ + wD + 2 * w + 2))
    (hS : CheckedSound W R Δ θ (m + n + s₁ + wD + 2 * w + 2)) (hbind : Binds W R Δ arg M θs θ)
    (harg : arg k D = some a) (hlink : Prov W Δ arg D D' m) (hch : ConvChain W Δ D' ta zs n)
    (hcD : cert D) (hcz : ∀ z ∈ zs, cert z) (hfD : ViewCert.OK W Δ κD D wD)
    (hf : ∀ z ∈ zs, ViewCert.OK W Δ (κ z) z (wof z) ∧ wof z ≤ w) (hden : ∀ z ∈ zs, ∃ X, Interp W R Δ (κ z) θ z X)
    (hty : CheckedTyping W Δ a ta s₁) (hX : Interp W R Δ κD θs D X) : θs.rigid k D ∈ˢ X := by
  obtain ⟨X', hX'⟩ := hden D' hch.head_mem
  obtain ⟨T, hT⟩ := hden ta hch.last_mem
  obtain ⟨hfD', hwD'⟩ := hf D' hch.head_mem
  obtain ⟨hfta, hwta⟩ := hf ta hch.last_mem
  have h₁ := (hI _ hbind).1 _ _ _ _ _ _ _ hcD (hcz D' hch.head_mem) ⟨_, _, _, hlink, hfD, hfD', rfl⟩ (by omega)
    hX hX'
  have h₂ := ConvChain.den_eq hC hch (by omega) hcz hf hden X' T hX' hT
  rw [h₁, h₂]
  exact hS _ _ _ _ _ _ _ hty hfta (by omega) hT (hbind.2.2.2 k D a harg)

/-- **The paired designation**: a rigid variable `k' : dx` designated another
rigid variable `kc : DG`, with `kc`'s value type and the recorded conversion
of `dx` with `DG`, in either orientation, as its evidence. -/
theorem Prov.rigidPair {W : World} {Δ arg k' dx kc DG s} (harg : arg k' dx = some (.rigidVar kc DG))
    (hc : ConvEither W Δ dx DG s) : Prov W Δ arg (.rigidVar k' dx) (.rigidVar kc DG) (3 + s) :=
  .rigidArg harg ⟨DG, 3, s, Or.inl (.vNeutral .headRigid .spineNil), hc, rfl⟩

end Kernel.Proof.Nbe
