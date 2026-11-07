import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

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


theorem CEnv.BelowCells.get {k : Nat} : ∀ {cs : List (Option CVal)} {i : Nat} {a : CVal},
    CEnv.BelowCells k cs → cs[i]? = some (some a) → a.Below k
  | [], _, _, _, h => by simp at h
  | none :: _, 0, _, _, h => by simp at h
  | none :: cs, i + 1, _, h, h' => CEnv.BelowCells.get (cs := cs) h (by simpa using h')
  | some _ :: _, 0, _, ⟨hb, _⟩, h => by simp at h; subst h; exact hb
  | some _ :: cs, i + 1, _, ⟨_, hs⟩, h' => CEnv.BelowCells.get (cs := cs) hs (by simpa using h')

/-- A captured cell is scoped like its environment. -/
theorem CEnv.Below.cell {k : Nat} {σ : CEnv} {i : Nat} {a : CVal} (h : σ.Below k)
    (hc : σ.cell i = some a) : a.Below k := by
  obtain ⟨s, cs⟩ := σ
  exact CEnv.BelowCells.get h (Option.join_eq_some_iff.mp hc)

theorem CEnv.Below.push {k : Nat} {σ : CEnv} {a : CVal} (h : σ.Below k) (ha : a.Below k) :
    (σ.push a).Below k := by
  obtain ⟨s, cs⟩ := σ
  exact ⟨ha, h⟩

end Kernel.Proof.Nbe
