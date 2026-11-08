import Proof.Nbe.LogicalLemmas

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Acceptance cases of the logical relation

The universe identity: `Π X : Type, X` is a type pair whose mathematical fibre
is the identity and whose computational fibre at a related universe element is
that element's own pair of codes. Instantiated at an opaque type and at a Π
type of equal carriers it selects two different candidates with one carrier,
which a fibre indexed by denotations alone cannot do
(`SEM3-design-question-2.md` §1). -/

universe v

variable {V : Type v} [SetTheory V]

omit [SetTheory V] in
/-- The domain of a Π whose domain term is a sort is that sort, at cost two. -/
theorem Side.exec_dom_pi_sort {s : Side V} {d σ b j u D c} (hd : s.W.node d = some (.Sort j))
    (hu : s.W.level j = some u) (h : s.Exec (.dom (.pi d σ b) D) c) :
    D = .sort (u.under σ) ∧ c = 2 := by
  cases h with
  | domPi h' => cases h' <;> simp_all

omit [SetTheory V] in
theorem Side.exec_dom_pi_sort_mk {s : Side V} {d σ b j u} (hd : s.W.node d = some (.Sort j))
    (hu : s.W.level j = some u) : s.Exec (.dom (.pi d σ b) (.sort (u.under σ))) 2 :=
  .domPi (.sort hd hu rfl)

omit [SetTheory V] in
/-- Instantiating a Π whose body is the bound variable returns the argument, at cost two. -/
theorem Side.exec_inst_pi_bound {s : Side V} {d σ b i a B c} (hb : s.W.node b = some (.Bound i))
    (hi : i.val = 0) (h : s.Exec (.inst (.pi d σ b) a B) c) : B = a ∧ c = 2 := by
  cases h with
  | instPi h' =>
    cases h' <;> simp_all

/-- **The universe identity type** `Π X : Type, X` is a type pair: its
mathematical fibre is the identity, and its computational fibre at each pair of
universe elements is a type pair of the element's carrier. -/
theorem universe_identity {K : Twin V} {d σ b j i u X}
    (hd₀ : K.l.W.node d = some (.Sort j)) (hd₁ : K.r.W.node d = some (.Sort j))
    (hu₀ : K.l.W.level j = some u) (hu₁ : K.r.W.level j = some u)
    (hb₀ : K.l.W.node b = some (.Bound i)) (hb₁ : K.r.W.node b = some (.Bound i))
    (hi : i.val = 0) (hφ : K.l.θ.φ = K.r.θ.φ)
    (hX : X = piV (univ ((u.under σ) K.l.θ.φ)) id)
    (hB₀ : K.l.Base (.pi d σ b) X) (hB₁ : K.r.Base (.pi d σ b) X) :
    ∀ n, TyOK n K (.pi d σ b) (.pi d σ b) X
  | 0 => TyOK.zero.mpr ⟨hB₀, hB₁⟩
  | n + 1 => by
    have hnr : ¬ (CVal.pi d σ b).RigidHeaded := by rintro ⟨_, _, _, h⟩; cases h
    rw [TyOK]
    refine ⟨hB₀, hB₁, Twin.covers_pi, Twin.covers_pi,
      fun _ _ hr => absurd hr (Twin.not_readL_of_not_rigid hnr),
      fun _ _ hr => absurd hr (Twin.not_readR_of_not_rigid hnr), fun _ _ => ?_⟩
    refine ⟨?_, Or.inr (Or.inl ⟨trivial, trivial⟩), ?_, ?_, ?_, ?_⟩
    · rw [hX]; exact IsTy_piV
    · intro _ _ h; cases h
    · intro _ _
      refine ⟨_, id, hX, ?_, ?_⟩
      · intro D₀ D₁ c₀ c₁ h₀ h₁ _
        obtain ⟨rfl, rfl⟩ := K.l.exec_dom_pi_sort hd₀ hu₀ h₀
        obtain ⟨rfl, rfl⟩ := K.r.exec_dom_pi_sort hd₁ hu₁ h₁
        have hl : (u.under σ) K.l.θ.φ = (u.under σ) K.r.θ.φ := by rw [hφ]
        exact tyOK_sort hl _
      · intro K' hK m _ a₀ a₁ y hdom B₀ B₁ c₀ c₁ h₀ h₁ hc
        obtain ⟨rfl, rfl⟩ := K'.l.exec_inst_pi_bound (hK.wl.node _ _ hb₀) hi h₀
        obtain ⟨rfl, rfl⟩ := K'.r.exec_inst_pi_bound (hK.wr.node _ _ hb₁) hi h₁
        exact El.sort_tyOK _ (hdom _ _ 2 2 (K'.l.exec_dom_pi_sort_mk (hK.wl.node _ _ hd₀)
          (hK.wl.level _ _ hu₀)) (K'.r.exec_dom_pi_sort_mk (hK.wr.node _ _ hd₁)
          (hK.wr.level _ _ hu₁)) hc)
    · intro h; rcases h with h | h <;> simp [CVal.IsNeutral] at h
    · intro h; simp [CVal.IsNeutral] at h

/-- **The computational fibre of `Π X : Type, X`** at a related pair of
universe elements is that pair itself, a type pair of the element's carrier,
which is the mathematical fibre's value there. At an opaque pair `(T, T)` and a
Π pair `(P, P)` with `⟦T⟧ = ⟦P⟧` the fibres are `(T, T)` and `(P, P)`: two
candidates of one carrier. -/
theorem universe_identity_fibre {K : Twin V} {d σ b j i u a₀ a₁ y B₀ B₁ c₀ c₁ m}
    (hd₀ : K.l.W.node d = some (.Sort j)) (hd₁ : K.r.W.node d = some (.Sort j))
    (hu₀ : K.l.W.level j = some u) (hu₁ : K.r.W.level j = some u)
    (hb₀ : K.l.W.node b = some (.Bound i)) (hb₁ : K.r.W.node b = some (.Bound i))
    (hi : i.val = 0)
    (ha : ∀ D₀ D₁ e₀ e₁, K.l.Exec (.dom (.pi d σ b) D₀) e₀ → K.r.Exec (.dom (.pi d σ b) D₁) e₁ →
      e₀ + e₁ ≤ m → El (m - (e₀ + e₁)) K D₀ D₁ a₀ a₁ y)
    (h₀ : K.l.Exec (.inst (.pi d σ b) a₀ B₀) c₀) (h₁ : K.r.Exec (.inst (.pi d σ b) a₁ B₁) c₁)
    (hc : c₀ + c₁ ≤ m) :
    B₀ = a₀ ∧ B₁ = a₁ ∧ TyOK (m - (c₀ + c₁)) K B₀ B₁ (id y) := by
  obtain ⟨rfl, rfl⟩ := K.l.exec_inst_pi_bound hb₀ hi h₀
  obtain ⟨rfl, rfl⟩ := K.r.exec_inst_pi_bound hb₁ hi h₁
  exact ⟨rfl, rfl, El.sort_tyOK _ (ha _ _ 2 2 (K.l.exec_dom_pi_sort_mk hd₀ hu₀)
    (K.r.exec_dom_pi_sort_mk hd₁ hu₁) hc)⟩

end Kernel.Proof.Nbe
