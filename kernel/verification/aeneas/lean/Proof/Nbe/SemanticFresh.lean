import Proof.Nbe.Cache

namespace Kernel.Proof.Nbe

/-! # Fresh levels

Every code has finitely many rigid variables, so finitely many codes and
environments have a level fresh for all of them. -/

mutual

theorem CVal.Below.mono {k k' : Nat} (hk : k ≤ k') : ∀ {a : CVal}, a.Below k → a.Below k'
  | .neutral _ _, ⟨hh, hs⟩ => ⟨CHead.Below.mono hk hh, CElim.BelowAll.mono hk hs⟩
  | .lam _ _ _, h => CEnv.Below.mono hk h
  | .pi _ _ _, h => CEnv.Below.mono hk h
  | .lamType _ _ _, ⟨hd, hσ⟩ => ⟨CVal.Below.mono hk hd, CEnv.Below.mono hk hσ⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => trivial

theorem CHead.Below.mono {k k' : Nat} (hk : k ≤ k') : ∀ {h : CHead}, h.Below k → h.Below k'
  | .rigid _ _, ⟨hl, hty⟩ => ⟨by omega, CVal.Below.mono hk hty⟩
  | .loc _ _ _ _, h => CVal.Below.mono hk h
  | .const .., _ => trivial

theorem CElim.BelowAll.mono {k k' : Nat} (hk : k ≤ k') : ∀ {es : List CElim},
    CElim.BelowAll k es → CElim.BelowAll k' es
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.mono hk ha, CElim.BelowAll.mono hk hs⟩
  | .proj .. :: es, h => CElim.BelowAll.mono (es := es) hk h

theorem CEnv.Below.mono {k k' : Nat} (hk : k ≤ k') : ∀ {σ : CEnv}, σ.Below k → σ.Below k'
  | .mk _ _, h => CEnv.BelowCells.mono hk h

theorem CEnv.BelowCells.mono {k k' : Nat} (hk : k ≤ k') : ∀ {cs : List (Option CVal)},
    CEnv.BelowCells k cs → CEnv.BelowCells k' cs
  | [], _ => trivial
  | none :: cs, h => CEnv.BelowCells.mono (cs := cs) hk h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.mono hk ha, CEnv.BelowCells.mono hk hs⟩

end

mutual

/-- Every code's rigid variables lie below some level. -/
theorem CVal.exists_below : ∀ a : CVal, ∃ k, a.Below k
  | .neutral h es => by
    obtain ⟨k₁, h₁⟩ := CHead.exists_below h
    obtain ⟨k₂, h₂⟩ := CElim.exists_belowAll es
    exact ⟨max k₁ k₂, CHead.Below.mono (Nat.le_max_left _ _) h₁,
      CElim.BelowAll.mono (Nat.le_max_right _ _) h₂⟩
  | .lam _ σ _ | .pi _ σ _ => CEnv.exists_below σ
  | .lamType d σ _ => by
    obtain ⟨k₁, h₁⟩ := CVal.exists_below d
    obtain ⟨k₂, h₂⟩ := CEnv.exists_below σ
    exact ⟨max k₁ k₂, CVal.Below.mono (Nat.le_max_left _ _) h₁,
      CEnv.Below.mono (Nat.le_max_right _ _) h₂⟩
  | .sort _ | .nat _ | .str _ | .unused => ⟨0, trivial⟩

theorem CHead.exists_below : ∀ h : CHead, ∃ k, h.Below k
  | .rigid l ty => by
    obtain ⟨k, hk⟩ := CVal.exists_below ty
    exact ⟨max (l + 1) k, by omega, CVal.Below.mono (Nat.le_max_right _ _) hk⟩
  | .loc _ _ ty _ => CVal.exists_below ty
  | .const .. => ⟨0, trivial⟩

theorem CElim.exists_belowAll : ∀ es : List CElim, ∃ k, CElim.BelowAll k es
  | [] => ⟨0, trivial⟩
  | .app a :: es => by
    obtain ⟨k₁, h₁⟩ := CVal.exists_below a
    obtain ⟨k₂, h₂⟩ := CElim.exists_belowAll es
    exact ⟨max k₁ k₂, CVal.Below.mono (Nat.le_max_left _ _) h₁,
      CElim.BelowAll.mono (Nat.le_max_right _ _) h₂⟩
  | .proj .. :: es => CElim.exists_belowAll es

theorem CEnv.exists_below : ∀ σ : CEnv, ∃ k, σ.Below k
  | .mk _ cs => CEnv.exists_belowCells cs

theorem CEnv.exists_belowCells : ∀ cs : List (Option CVal), ∃ k, CEnv.BelowCells k cs
  | [] => ⟨0, trivial⟩
  | none :: cs => CEnv.exists_belowCells cs
  | some a :: cs => by
    obtain ⟨k₁, h₁⟩ := CVal.exists_below a
    obtain ⟨k₂, h₂⟩ := CEnv.exists_belowCells cs
    exact ⟨max k₁ k₂, CVal.Below.mono (Nat.le_max_left _ _) h₁,
      CEnv.BelowCells.mono (Nat.le_max_right _ _) h₂⟩

end

/-- **Fresh levels exist**: finitely many codes and environments have a common
fresh level, above any given bound. -/
theorem exists_fresh (cs : List CVal) (σs : List CEnv) (n : Nat) :
    ∃ k, n ≤ k ∧ (∀ a ∈ cs, a.Fresh k) ∧ ∀ σ ∈ σs, σ.Fresh k := by
  have ha : ∃ k, ∀ a ∈ cs, a.Below k := by
    induction cs with
    | nil => exact ⟨0, by simp⟩
    | cons a cs ih =>
      obtain ⟨k₁, h₁⟩ := CVal.exists_below a
      obtain ⟨k₂, h₂⟩ := ih
      refine ⟨max k₁ k₂, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h₁.mono (Nat.le_max_left _ _), fun b hb => (h₂ b hb).mono (Nat.le_max_right _ _)⟩
  have hσ : ∃ k, ∀ σ ∈ σs, σ.Below k := by
    induction σs with
    | nil => exact ⟨0, by simp⟩
    | cons σ σs ih =>
      obtain ⟨k₁, h₁⟩ := CEnv.exists_below σ
      obtain ⟨k₂, h₂⟩ := ih
      refine ⟨max k₁ k₂, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h₁.mono (Nat.le_max_left _ _), fun τ hτ => (h₂ τ hτ).mono (Nat.le_max_right _ _)⟩
  obtain ⟨k₁, h₁⟩ := ha
  obtain ⟨k₂, h₂⟩ := hσ
  refine ⟨max n (max k₁ k₂), Nat.le_max_left _ _, fun a ha => (h₁ a ha).fresh ?_,
    fun σ hσ => (h₂ σ hσ).fresh ?_⟩ <;> omega

end Kernel.Proof.Nbe
