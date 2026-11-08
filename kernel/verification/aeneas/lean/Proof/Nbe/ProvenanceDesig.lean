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
below `N` types the value at its type. -/
def CheckedSound (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (N : Nat) : Prop :=
  ∀ a ta s T Y, CheckedTyping W Δ a ta s → s < N → ValDenotes W R Δ θ ta T → ValDenotes W R Δ θ a Y →
    Y ∈ˢ T

theorem ConvChain.head_mem {W : World} {Δ x y zs n} (h : ConvChain W Δ x y zs n) : x ∈ zs := by
  cases h <;> simp

theorem ConvChain.last_mem {W : World} {Δ x y zs n} (h : ConvChain W Δ x y zs n) : y ∈ zs := by
  induction h with
  | refl => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- **A chain of recorded conversions between certified codes relates equal
denotations**, by conversion soundness at each edge. -/
theorem ConvChain.den_eq {W : World} {R : Reading V} {Δ θ cert N} (hC : ConvInterp W R Δ θ cert N)
    (hden : ∀ x, cert x → ∃ X, ValDenotes W R Δ θ x X) :
    ∀ {x y zs n}, ConvChain W Δ x y zs n → n + 1 < N → (∀ z ∈ zs, cert z) →
      ∀ X Y, ValDenotes W R Δ θ x X → ValDenotes W R Δ θ y Y → X = Y
  | _, _, _, _, .refl, hN, hc, X, Y, hX, hY =>
    hC _ _ _ _ _ (hc _ (by simp)) (hc _ (by simp)) .convRefl (by omega) hX hY
  | x, _, _, _, .step (y := y) h rest, hN, hc, X, Y, hX, hY => by
    have hcy := hc y (List.mem_cons_of_mem _ rest.head_mem)
    obtain ⟨Z, hZ⟩ := hden y hcy
    have hrest := ConvChain.den_eq hC hden rest (by omega) (fun z hz => hc z (List.mem_cons_of_mem _ hz))
      Z Y hZ hY
    rcases h with h | h
    · exact (hC _ _ _ _ _ (hc x (by simp)) hcy h (by omega) hX hZ).trans hrest
    · exact (hC _ _ _ _ _ hcy (hc x (by simp)) h (by omega) hZ hX).symm.trans hrest

/-- **A designation through a compatibility chain is typed**: the variable's
type at the source valuation is the chain's start at the actual valuation (the
link), the chain relates it to the argument's checked type (conversion
soundness at each edge), and the argument lies in that type (checked-typing
soundness). Every edge is interpreted below the designation's rank plus one. -/
theorem desig_typed_of_via {W : World} {R : Reading V} {Δ arg θs θ cert} {k D a D' ta zs m n s₁ X}
    (hI : ProvInterp W R Δ arg cert θs θ (m + n + s₁ + 1)) (hC : ConvInterp W R Δ θ cert (m + n + s₁ + 2))
    (hS : CheckedSound W R Δ θ (m + n + s₁ + 1)) (hbind : Binds W R Δ arg θs θ)
    (hden : ∀ x, cert x → ∃ X, ValDenotes W R Δ θ x X)
    (harg : arg k D = some a) (hlink : Prov W Δ arg D D' m) (hch : ConvChain W Δ D' ta zs n)
    (hcD : cert D) (hcz : ∀ z ∈ zs, cert z) (hty : CheckedTyping W Δ a ta s₁) (hX : ValDenotes W R Δ θs D X) :
    θs.rigid k D ∈ˢ X := by
  obtain ⟨X', hX'⟩ := hden D' (hcz D' hch.head_mem)
  have hta : cert ta := hcz ta hch.last_mem
  obtain ⟨T, hT⟩ := hden ta hta
  have h₁ := (hI hbind).1 _ _ _ _ _ hcD (hcz D' hch.head_mem) hlink (by omega) hX hX'
  have h₂ := ConvChain.den_eq hC hden hch (by omega) hcz X' T hX' hT
  rw [h₁, h₂]
  exact hS _ _ _ _ _ hty (by omega) hT (hbind.2.2.2 k D a harg)

/-- **The paired designation**: a rigid variable `k' : dx` designated another
rigid variable `kc : DG`, with `kc`'s value type and the recorded conversion
of `dx` with `DG`, in either orientation, as its evidence. -/
theorem Prov.rigidPair {W : World} {Δ arg k' dx kc DG s} (harg : arg k' dx = some (.rigidVar kc DG))
    (hc : ConvEither W Δ dx DG s) : Prov W Δ arg (.rigidVar k' dx) (.rigidVar kc DG) (3 + s) :=
  .rigidArg harg ⟨DG, 3, s, Or.inl (.vNeutral .headRigid .spineNil), hc, rfl⟩

end Kernel.Proof.Nbe
