import Proof.Nbe.ProvenanceClosure
import Proof.Nbe.SemanticLemmas

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # A closure in a slot of another Π type

A closure `λ d. b` with captures `σ` is stored in a slot of Π-like type `P`
that differs from its own type `L := lamType DL σL b`. The kernel recorded the
comparison of `P` with `L` (`convPi`): at a fresh rigid variable `k : dx` of
the slot's domain, the two instantiations `bP` (generic right) and `bL`
(generic left), and the comparison `conv bP bL`. Later the slot is applied to
an actual argument `a`, checked against `dx` and designated for `k`: the
actual instantiation is `ta` (actual right), and β runs the closure's body,
here a λ, to a closure whose observed infer-only type is `τ` (actual left).

The edge `⟦τ⟧ = ⟦ta⟧` across the actual valuation is derived
(`slot_result_coherent`) from three steps, each interpreted below the
observation's explicit measure:
- generic left ↔ actual left: `bL` corresponds to `τ`
  (`lam_result_corr_core`, at the source valuation for `bL`);
- generic left = generic right: the recorded comparison, by conversion
  soundness at the source valuation (`ConvInterpV`);
- generic right ↔ actual right: `bP` is linked to `ta` (`inst_link` on the
  slot type's own correspondence).
The two generic instantiations denote at the source valuation by
instantiation soundness at their own sizes (`InstDenotes`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- A Π-like code fresh for every designated variable corresponds to itself
without evidence. -/
theorem PiCorrB.refl {W : World} {Δ arg P} (hP : IsPi P) (hf : DesigFresh arg P) :
    PiCorrB W Δ arg P P 0 := by
  cases P with
  | pi d σ b =>
    exact Or.inl ⟨d, σ, σ, b, rfl, rfl, CellsLinked.of_eq σ fun i c hc k D a ha =>
      CEnv.Fresh.cell (by simpa [CVal.Fresh] using hf k D a ha) hc⟩
  | lamType D σ b =>
    exact Or.inr ⟨D, D, σ, σ, b, 0, rfl, rfl, le_refl _,
      .refl fun k D' a ha => (by simpa [CVal.Fresh] using hf k D' a ha : D.Fresh k ∧ _).1,
      CellsLinked.of_eq σ fun i c hc k D' a ha =>
        CEnv.Fresh.cell (by simpa [CVal.Fresh] using hf k D' a ha : D.Fresh k ∧ σ.Fresh k).2 hc⟩
  | _ => exact hP.elim

/-- **Instantiation soundness, meaning part, below measure `N`**, at a
valuation: a supplied instantiation of a Π-like code that means something,
at an argument that denotes, gives a code meaning something through every
certificate fitting it, the instantiation and the certificates below `N`. -/
def InstDenotes (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (N : Nat) : Prop :=
  ∀ P x τ s κP wP κ w, DerivesS W Δ (.inst P x τ) s → ViewCert.OK W Δ κP P wP → ViewCert.OK W Δ κ τ w →
    s + wP + w < N → (∃ X, Interp W R Δ κP θ P X) → (∃ X, ValDenotes W R Δ θ x X) →
    ∃ Y, Interp W R Δ κ θ τ Y

/-- **A closure's β result observed through a slot of another Π type.** The
recorded comparison of the slot type `P` with the closure's own type
`lamType DL σL b` instantiated both at the fresh rigid `k : dx` (`bP`, `bL`)
and compared them (`conv bP bL`). At an argument `a` designated for `k`, with
its checking evidence, the actual instantiation `ta` of the slot type and the
observed type `τ` of the closure β returns mean equally through their
certificates. Every interpretation is invoked below the observation's
measure plus the certificates' sizes. -/
theorem slot_result_coherent {W : World} {R : Reading V} {Δ arg θs θ cert}
    {P DL σL d σ b k dx bP bL sP sL sc C a nk ta sta d₂ b₂ r τ sr sv κP κL κbP κbL κτ κta wP wL wbP wbL wτ wta}
    (hI : ProvInterpV W R Δ arg cert θs θ
      (C + nk + sP + sL + sc + sta + sv + wP + wL + wbP + wbL + wτ + wta + 2))
    (hconv : ConvInterpV W R Δ θs cert (C + nk + sP + sL + sc + sta + sv + wP + wL + wbP + wbL + wτ + wta + 2))
    (hinst : InstDenotes W R Δ θs (C + nk + sP + sL + sc + sta + sv + wP + wL + wbP + wbL + wτ + wta + 2))
    (hbind : Binds W R Δ arg M θs θ)
    (hP : IsPi P) (hPf : DesigFresh arg P) (hfP : ViewCert.OK W Δ κP P wP) (hPden : ∃ X, Interp W R Δ κP θs P X)
    (hfL : ViewCert.OK W Δ κL (.lamType DL σL b) wL) (hLden : ∃ X, Interp W R Δ κL θs (.lamType DL σL b) X)
    (hbP : DerivesS W Δ (.inst P (.rigidVar k dx) bP) sP)
    (hbL : DerivesS W Δ (.inst (.lamType DL σL b) (.rigidVar k dx) bL) sL)
    (hcmp : DerivesS W Δ (.conv bP bL) sc) (hcP : cert bP) (hcL : cert bL) (hcτ : cert τ)
    (hcta : cert ta) (hfbP : ViewCert.OK W Δ κbP bP wbP) (hfbL : ViewCert.OK W Δ κbL bL wbL)
    (hfτ : ViewCert.OK W Δ κτ τ wτ) (hfta : ViewCert.OK W Δ κta ta wta)
    (hc : CellsLinked W Δ arg (ClosureMentions W d b) σL σ C)
    (harg : arg k dx = some a) (hchk : ArgChecked W Δ dx a nk)
    (hta : DerivesS W Δ (.inst P a ta) sta)
    (hn : W.node b = some (.Lam d₂ b₂))
    (hβ : DerivesS W Δ (.eval (σ.push a) b r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv) :
    ∀ X Y, Interp W R Δ κτ θ τ X → Interp W R Δ κta θ ta Y → X = Y := by
  intro X Y hX hY
  obtain ⟨hlink, hcorr⟩ := hI _ hbind
  have hk : ∃ Z, ValDenotes W R Δ θs (.rigidVar k dx) Z := ⟨_, .rigid⟩
  obtain ⟨GP, hGP⟩ := hinst _ _ _ _ _ _ _ _ hbP hfP hfbP (by omega) hPden hk
  obtain ⟨GL, hGL⟩ := hinst _ _ _ _ _ _ _ _ hbL hfL hfbL (by omega) hLden hk
  -- Generic left ↔ actual left.
  have hsL := hbL
  cases hsL with
  | instLamType hi =>
    obtain ⟨ps, sc', D₂, σg', e₁, he₁, hlt, hag, rfl⟩ := infer_io_lam hn hi
    have hL := lam_result_corr_core hc harg hchk hn he₁ hag hβ hv
    have h₁ := hcorr _ _ _ _ _ _ _ hcL hcτ ⟨_, _, _, hL, hfbL, hfτ, rfl⟩ (by omega) hGL hX
    -- Generic left = generic right, at the source valuation.
    have h₂ := hconv _ _ _ _ _ _ _ hcP hcL ⟨_, _, _, hcmp, hfbP, hfbL, rfl⟩ (by omega) hGP hGL
    -- Generic right ↔ actual right.
    obtain ⟨n, hn', hR⟩ := inst_link (PiCorrB.refl (W := W) (Δ := Δ) (arg := arg) hP hPf) harg hchk hbP hta
    have h₃ := hlink _ _ _ _ _ _ _ hcP hcta ⟨_, _, _, hR, hfbP, hfta, rfl⟩ (by omega) hGP hY
    rw [← h₁, ← h₂, h₃]

end Kernel.Proof.Nbe
