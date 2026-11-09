import Proof.Nbe.Traced

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The fragment's runs in a ghost trace

The nodes the fragment's cycle steps count, read off recorded derivations: a
β application's node depends on the body's evaluation
(`DerivesT.apply_lam_inv`), and an application's evaluation node on its
argument's evaluation and the apply node (`DerivesT.app_inv`). With a closure
in function position, these are the node facts `beta_decreases` and
`appFromCell_decreases` take. -/

variable {W : World} {tr : Trace}

/-- A β application's node depends on the body's evaluation. -/
theorem DerivesT.apply_lam_inv {Δ d σ b a r t} (h : DerivesT W tr Δ (.apply (.lam d σ b) a r) t) :
    ∃ rb, rb ∈ tr.deps t ∧ DerivesT W tr Δ (.eval (σ.push a) b r) rb := by
  cases h with
  | beta h hd => exact ⟨_, by simp [hd], h⟩

/-- An application's evaluation node depends on its function's and argument's
evaluations and on the apply node. -/
theorem DerivesT.app_inv {Δ σ e f a R re} (hn : W.node e = some (.App f a))
    (h : DerivesT W tr Δ (.eval σ e R) re) :
    ∃ F A rf rx ra, rf ∈ tr.deps re ∧ rx ∈ tr.deps re ∧ ra ∈ tr.deps re ∧
      DerivesT W tr Δ (.eval σ f F) rf ∧ DerivesT W tr Δ (.eval σ a A) rx ∧
      DerivesT W tr Δ (.apply F A R) ra := by
  cases h with
  | app hn' h₁ h₂ h₃ hd =>
    rw [hn] at hn'
    cases hn'
    exact ⟨_, _, _, _, _, by simp [hd], by simp [hd], by simp [hd], h₁, h₂, h₃⟩
  | _ => simp_all

/-- A bound variable's full inference types its cell, at the one dependency. -/
theorem DerivesT.inferBound_inv {Δ σ e i τ n} (hn : W.node e = some (.Bound i))
    (h : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ a m, σ.cell i.val = some a ∧ m ∈ tr.deps n ∧ DerivesT W tr Δ (.vtype .full a τ) m := by
  cases h with
  | inferBound hn' hc hv hd => rw [hn] at hn'; cases hn'; exact ⟨_, _, hc, by simp [hd], hv⟩
  | _ => simp_all

/-- A bound variable evaluates to its cell. -/
theorem DerivesT.evalBound_inv {Δ σ e i v n} (hn : W.node e = some (.Bound i))
    (h : DerivesT W tr Δ (.eval σ e v) n) : σ.cell i.val = some v := by
  cases h with
  | bound hn' hc _ => rw [hn] at hn'; cases hn'; exact hc
  | _ => simp_all

end Kernel.Proof.Nbe
