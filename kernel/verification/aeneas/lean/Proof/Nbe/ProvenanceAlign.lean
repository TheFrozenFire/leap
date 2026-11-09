import Proof.Nbe.ProvenanceInst

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Π alignment through a recorded comparison

A designated rigid variable `k₀ : D₀` stands for a closure `G` of own type
`tG := lamType DG σG bG`, with the recorded comparison `conv D₀ tG` among its
checking evidence. Run A exposes `D₀` as a Π-like code `P` (its supplied
reduction). The comparison compares codomains only at a fresh rigid variable
of its own Π-like reduct of `D₀`. Alignment relates the two exposures from
supplied evidence alone:
- `conv_lamType_exposure`: the comparison of `D₀` with a λ type reduces `D₀`
  inside itself to `D'` (a supplied reduction, regrouped from its steps) and
  then either reaches `tG` or compares `D'` with `tG` by `convPi`. Its
  domains are compared, and its instantiations at the fresh rigid `k' : dx`
  are compared. No other rule compares a code with a λ type.
- `PiAlignSim`: two supplied exposures of one code fresh for every
  designation correspond, below a measure; the simulation's reflexive
  instance, a smaller obligation.
- `PiCorrB.dom_link` and `inst_link_gen`: corresponding Π-like codes have
  linked domains, and linked instantiations at linked arguments.

`pi_align` assembles them on the cell-application case: the comparison's
exposure `D'` corresponds to run A's `P`; `D'`'s domain `dx` is linked to
`P`'s domain `D` (domain compatibility); and the comparison's generic
instantiation `inst D' (k' : dx)` is linked to run A's instantiation of `P` at
its argument, given a link from `k' : dx` to that argument (compatibility of
the supplied instantiations). The comparison's codomain comparison at `k'` is
then available at the argument; no Π-injectivity and no missing intermediate
exposure is used. -/

private theorem sized_comparison {W Δ x y} {dir : Bool} {s t : Nat}
    (forward : dir = true → DerivesS W Δ (.conv x y) s)
    (reverse : dir = false → DerivesS W Δ (.conv y x) t) :
    ∃ size, size ≤ s + t ∧
      (DerivesS W Δ (.conv x y) size ∨ DerivesS W Δ (.conv y x) size) := by
  cases dir with
  | false => exact ⟨t, by omega, Or.inr (reverse rfl)⟩
  | true => exact ⟨s, by omega, Or.inl (forward rfl)⟩

/-- **A recorded comparison with a λ type exposes the other side.** It reduces
the other side inside itself, then reaches the λ type, or compares the
reduct with it by `convPi`. -/
theorem conv_lamType_exposure {W : World} {Δ DG σG bG} : ∀ s {x},
    DerivesS W Δ (.conv x (.lamType DG σG bG)) s →
    ∃ D' sw, DerivesS W Δ (.whnf x D') sw ∧
      ((D' = .lamType DG σG bG ∧ sw ≤ s) ∨
       ∃ dx dy k' b1 b2 s₁ s₂ s₃ s₄ s₅ s₆, IsPi D' ∧ DerivesS W Δ (.dom D' dx) s₁ ∧
        DerivesS W Δ (.dom (.lamType DG σG bG) dy) s₂ ∧ (DerivesS W Δ (.conv dx dy) s₃ ∨ DerivesS W Δ (.conv dy dx) s₃) ∧
        D'.Below k' ∧ (CVal.lamType DG σG bG).Below k' ∧ dx.Below k' ∧ dy.Below k' ∧
        DerivesS W Δ (.inst D' (.rigidVar k' dx) b1) s₄ ∧
        DerivesS W Δ (.inst (.lamType DG σG bG) (.rigidVar k' dx) b2) s₅ ∧
        (DerivesS W Δ (.conv b1 b2) s₆ ∨ DerivesS W Δ (.conv b2 b1) s₆) ∧ sw + s₁ + s₂ + s₃ + s₄ + s₅ + s₆ ≤ s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x h
  -- A comparison of `x` with the λ type, possibly through congruence.
  have hcong : ∀ s', s' < s → ∀ {x}, DerivesS W Δ (.cong x (.lamType DG σG bG)) s' →
      ∃ D' sw, DerivesS W Δ (.whnf x D') sw ∧
        ((D' = .lamType DG σG bG ∧ sw < s) ∨
         ∃ dx dy k' b1 b2 s₁ s₂ s₃ s₄ s₅ s₆, IsPi D' ∧ DerivesS W Δ (.dom D' dx) s₁ ∧
          DerivesS W Δ (.dom (.lamType DG σG bG) dy) s₂ ∧ (DerivesS W Δ (.conv dx dy) s₃ ∨ DerivesS W Δ (.conv dy dx) s₃) ∧
          D'.Below k' ∧ (CVal.lamType DG σG bG).Below k' ∧ dx.Below k' ∧ dy.Below k' ∧
          DerivesS W Δ (.inst D' (.rigidVar k' dx) b1) s₄ ∧
          DerivesS W Δ (.inst (.lamType DG σG bG) (.rigidVar k' dx) b2) s₅ ∧
          (DerivesS W Δ (.conv b1 b2) s₆ ∨ DerivesS W Δ (.conv b2 b1) s₆) ∧ sw + s₁ + s₂ + s₃ + s₄ + s₅ + s₆ < s) := by
    intro s' hs' x hc
    cases hc with
    | congConv hc' =>
      obtain ⟨D', sw, hw, hr⟩ := ih _ (by omega) hc'
      refine ⟨D', sw, hw, ?_⟩
      rcases hr with ⟨h₁, h₂⟩ | ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
        h₈, h₉, h₁₀, h₁₁, hle⟩
      · exact Or.inl ⟨h₁, by omega⟩
      · exact Or.inr ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
          h₁₀, h₁₁, by omega⟩
    | congClosure hs =>
      obtain ⟨_, _, _, _, h, -⟩ := hs
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  cases h with
  | convRefl => exact ⟨_, 1, .whnfRefl, Or.inl ⟨rfl, le_refl _⟩⟩
  | convClosure hs =>
    obtain ⟨_, _, _, _, h, -⟩ := hs
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  | convPi hx _ h₁ h₂ h₃ h₃' h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₀' =>
    obtain ⟨sD, hDle, hD⟩ := sized_comparison h₃ h₃'
    obtain ⟨sB, hBle, hB⟩ := sized_comparison h₁₀ h₁₀'
    exact ⟨x, 1, .whnfRefl, Or.inr ⟨_, _, _, _, _, _, _, sD, _, _, sB, hx, h₁, h₂, hD, h₄, h₅, h₆, h₇,
      h₈, h₉, hB, by omega⟩⟩
  | convStepL hst hc =>
    obtain ⟨D', sw, hw, hr⟩ := ih _ (by omega) hc
    refine ⟨D', _, .whnfStep hst hw, ?_⟩
    rcases hr with ⟨h₁, h₂⟩ | ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      h₈, h₉, h₁₀, h₁₁, hle⟩
    · exact Or.inl ⟨h₁, by omega⟩
    · exact Or.inr ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
        h₁₀, h₁₁, by omega⟩
  | convStepR hst => cases hst
  | convCong hc =>
    obtain ⟨D', sw, hw, hr⟩ := hcong _ (by omega) hc
    refine ⟨D', sw, hw, ?_⟩
    rcases hr with ⟨h₁, h₂⟩ | ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      h₈, h₉, h₁₀, h₁₁, hle⟩
    · exact Or.inl ⟨h₁, by omega⟩
    · exact Or.inr ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
        h₁₀, h₁₁, by omega⟩
  | convProof _ hy => exact absurd trivial hy
  | convNatSucc _ hp => simp [natPred] at hp
  | convNatZero _ hz => exact hz.elim
  | convStructEta he => cases he
  | convStructEtaR he => cases he with | etaConv hx => exact absurd trivial hx
  | convUnit _ hy => exact absurd trivial hy

/-- **Two exposures of one designation-free code correspond, below measure
`N`**: the simulation's reflexive instance. -/
def PiAlignSim (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (N : Nat) : Prop :=
  ∀ c P P' s s', DesigFresh arg c → DerivesS W Δ (.whnf c P) s → DerivesS W Δ (.whnf c P') s' →
    IsPi P → IsPi P' → s + s' < N → PiCorrB W Δ arg P P' (s + s')

/-- **Corresponding Π-like codes have linked domains**: one domain term
evaluated under linked captures, or linked recorded domains. -/
theorem PiCorrB.dom_link {W : World} {Δ arg P P' B D D' s s'} (h : PiCorrB W Δ arg P P' B)
    (hd : DerivesS W Δ (.dom P D) s) (hd' : DerivesS W Δ (.dom P' D') s') :
    ∃ k, k ≤ B + s + s' ∧ Prov W Δ arg D D' k := by
  rcases h with ⟨d, σ, σ', b, rfl, rfl, hc⟩ | ⟨D₁, D₂, σ, σ', b, k, rfl, rfl, hk, hD, -⟩
  · cases hd with
    | domPi he =>
      cases hd' with
      | domPi he' =>
        exact ⟨_, by omega, Prov.sameOcc_of_links (n := B) hc.1 (fun i hm => hc.2.1 i (Or.inl hm))
          (fun i c₀ c₀' hm h₀ h₀' => hc.2.2 i c₀ c₀' (Or.inl hm) h₀ h₀') he he'⟩
  · cases hd
    cases hd'
    exact ⟨k, by omega, hD⟩

/-- **Corresponding Π-like codes instantiated at linked arguments give linked
codes**, within the correspondence and argument bounds and both
instantiations. -/
theorem inst_link_gen {W : World} {Δ arg P P' x x' τ τ' B kx s s'} (hcorr : PiCorrB W Δ arg P P' B)
    (hx : Prov W Δ arg x x' kx) (h₁ : DerivesS W Δ (.inst P x τ) s) (h₂ : DerivesS W Δ (.inst P' x' τ') s') :
    ∃ n', n' ≤ max B kx + s + s' ∧ Prov W Δ arg τ τ' n' := by
  have cell : ∀ (σ σ' : CEnv) (m : Nat → Prop), CellsLinked W Δ arg m σ σ' B →
      ∀ i c₀ c₀', (∀ j, i = j + 1 → m j) → (σ.push x).cell i = some c₀ → (σ'.push x').cell i = some c₀' →
        ∃ k', k' ≤ max B kx ∧ Prov W Δ arg c₀ c₀' k' := by
    intro σ σ' m hc i c₀ c₀' hm h₀ h₀'
    cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at h₀ h₀'
      subst h₀ h₀'
      exact ⟨kx, Nat.le_max_right _ _, hx⟩
    | succ i =>
      simp only [CEnv.cell_push_succ] at h₀ h₀'
      obtain ⟨k', hk', hp⟩ := hc.2.2 i c₀ c₀' (hm i rfl) h₀ h₀'
      exact ⟨k', Nat.le_trans hk' (Nat.le_max_left _ _), hp⟩
  rcases hcorr with ⟨d, σ, σ', b, rfl, rfl, hc⟩ | ⟨D₁, D₂, σ, σ', b, _, rfl, rfl, _, _, hc⟩
  · cases h₁ with
    | instPi he₁ =>
      cases h₂ with
      | instPi he₂ =>
        refine ⟨max B kx + _ + _, by omega, Prov.sameOcc_of_links (n := max B kx) (by simpa using hc.1)
          (fun i hm => ?_) (fun i c₀ c₀' hm h₀ h₀' => cell σ σ' _ hc i c₀ c₀'
            (fun j hj => by subst hj; exact Or.inr hm) h₀ h₀') he₁ he₂⟩
        cases i with
        | zero => simp
        | succ i => simpa using hc.2.1 i (Or.inr hm)
  · cases h₁ with
    | instLamType he₁ =>
      cases h₂ with
      | instLamType he₂ =>
        refine ⟨max B kx + _ + _, by omega, Prov.sameInfer_of_links (n := max B kx) (by simpa using hc.1)
          (fun i hm => ?_) (fun i c₀ c₀' hm h₀ h₀' => cell σ σ' _ hc i c₀ c₀'
            (fun j hj => by subst hj; exact hm) h₀ h₀') he₁ he₂⟩
        cases i with
        | zero => simp
        | succ i => simpa using hc.2.1 i hm

/-- **Π alignment on the cell-application case.** Run A exposes the
designated variable's type `D₀` as `P`, with domain `D`; the recorded
comparison of `D₀` with the closure's own type `tG` compares, at a fresh rigid
`k' : dx` of its exposure `D'`, the instantiations `b1` of `D'` and `b2` of
`tG`. The exposures correspond, `dx` is linked to `D`, and given a link from
`k' : dx` to run A's argument `X` of size `kx`, `b1` is linked to run A's
instantiation `bt` of `P` at `X`. Every bound is explicit; the reflexive
simulation is invoked below `sA + sc + 1`. -/
theorem pi_align {W : World} {Δ arg} {D₀ P D DG σG bG sA sc sD} (hal : PiAlignSim W Δ arg (sA + sc + 1))
    (hfresh : DesigFresh arg D₀) (hA : DerivesS W Δ (.whnf D₀ P) sA) (hP : IsPi P)
    (hDP : DerivesS W Δ (.dom P D) sD) (hcmp : DerivesS W Δ (.conv D₀ (.lamType DG σG bG)) sc) :
    ∃ D' sw, DerivesS W Δ (.whnf D₀ D') sw ∧ sw ≤ sc ∧
      ((D' = .lamType DG σG bG ∧ PiCorrB W Δ arg D' P (sw + sA)) ∨
       ∃ dx dy k' b1 b2 s₁ s₂ s₃ s₄ s₅ s₆, PiCorrB W Δ arg D' P (sw + sA) ∧
        DerivesS W Δ (.dom D' dx) s₁ ∧ DerivesS W Δ (.dom (.lamType DG σG bG) dy) s₂ ∧
        (DerivesS W Δ (.conv dx dy) s₃ ∨ DerivesS W Δ (.conv dy dx) s₃) ∧ D'.Below k' ∧ (CVal.lamType DG σG bG).Below k' ∧ dx.Below k' ∧
        dy.Below k' ∧ DerivesS W Δ (.inst D' (.rigidVar k' dx) b1) s₄ ∧
        DerivesS W Δ (.inst (.lamType DG σG bG) (.rigidVar k' dx) b2) s₅ ∧
        (DerivesS W Δ (.conv b1 b2) s₆ ∨ DerivesS W Δ (.conv b2 b1) s₆) ∧ sw + s₁ + s₂ + s₃ + s₄ + s₅ + s₆ ≤ sc ∧
        (∃ k, k ≤ sw + sA + s₁ + sD ∧ Prov W Δ arg dx D k) ∧
        ∀ X bt kx sP, Prov W Δ arg (.rigidVar k' dx) X kx → DerivesS W Δ (.inst P X bt) sP →
          ∃ n', n' ≤ max (sw + sA) kx + s₄ + sP ∧ Prov W Δ arg b1 bt n') := by
  obtain ⟨D', sw, hw, hr⟩ := conv_lamType_exposure sc hcmp
  rcases hr with ⟨rfl, hle⟩ | ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, hpi, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈, h₉, h₁₀, hle⟩
  · exact ⟨_, sw, hw, hle, Or.inl ⟨rfl, hal _ _ _ _ _ hfresh hw hA trivial hP (by omega)⟩⟩
  · have hcorr := hal _ _ _ _ _ hfresh hw hA hpi hP (by omega)
    obtain ⟨k, hk, hdl⟩ := hcorr.dom_link h₁ hDP
    refine ⟨D', sw, hw, by omega, Or.inr ⟨dx, dy, k', b1, b2, s₁, s₂, s₃, s₄, s₅, s₆, hcorr, h₁, h₂, h₃,
      h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hle, ⟨k, hk, hdl⟩, fun X bt kx sP hX hbt => ?_⟩⟩
    exact inst_link_gen hcorr hX h₈ hbt

end Kernel.Proof.Nbe
