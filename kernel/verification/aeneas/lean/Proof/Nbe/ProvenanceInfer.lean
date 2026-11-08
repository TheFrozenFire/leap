import Proof.Nbe.ProvenanceCodomain

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The bound-variable case of `sameInfer`

Infer-only inference of a bound variable reads its cell's value type. In run
A the cell holds a rigid variable `k : D`, whose type is `D`
(`infer_rigid`); in run B it holds the designated argument `a`, whose value
type `τB` B computes (`infer_value`). `rigidArg` records how `a` was checked:
a checked type `ta` of `a` and the recorded conversion of `D` with `ta`. The
two Π exposures are joined through that evidence: the conversion carries A's
exposure of `D` to an exposure of `ta` (`ConvReach`), and the checked type and
B's value type of `a` are joined (`TypeJoin`). Both calls are below the
parent measure, which `omega` checks. -/

/-- The value type of a rigid variable, at either grade, is its type. -/
theorem vtype_rigidVar {W : World} {Δ g k D τ s} (h : DerivesS W Δ (.vtype g (.rigidVar k D) τ) s) :
    τ = D := by
  cases h with
  | vNeutral hh hs => cases hh; cases hs; rfl
  | vPiIO hpi => exact hpi.elim

/-- The full inference of a bound variable whose cell is a rigid variable is
the variable's type. -/
theorem infer_rigid_full {W : World} {Δ σ e i k D τ s} (hn : W.node e = some (.Bound i))
    (hc : σ.cell i.val = some (.rigidVar k D)) (h : DerivesS W Δ (.infer .full σ e τ) s) : τ = D := by
  cases h with
  | inferBound hn' hc' hv =>
    rw [hn] at hn'; cases hn'
    rw [hc] at hc'; cases hc'
    exact vtype_rigidVar hv
  | _ => simp_all

/-- The infer-only inference of a bound variable whose cell is a rigid variable
is the variable's type. -/
theorem infer_rigid {W : World} {Δ σ e i k D τ s} (hn : W.node e = some (.Bound i))
    (hc : σ.cell i.val = some (.rigidVar k D)) (h : DerivesS W Δ (.infer .io σ e τ) s) : τ = D := by
  cases h with
  | inferBound hn' hc' hv =>
    rw [hn] at hn'; cases hn'
    rw [hc] at hc'; cases hc'
    exact vtype_rigidVar hv
  | ioOfFull hf => exact infer_rigid_full hn hc hf
  | _ => simp_all

/-- The infer-only inference of a bound variable is a value type of its cell,
derived within it. -/
theorem infer_value {W : World} {Δ σ e i a τ s} (hn : W.node e = some (.Bound i))
    (hc : σ.cell i.val = some a) (h : DerivesS W Δ (.infer .io σ e τ) s) :
    ∃ Δ' g sv, DerivesS W Δ' (.vtype g a τ) sv ∧ sv < s := by
  cases h with
  | inferBound hn' hc' hv =>
    rw [hn] at hn'; cases hn'
    rw [hc] at hc'; cases hc'
    exact ⟨_, _, _, hv, by omega⟩
  | ioOfFull hf =>
    cases hf with
    | inferBound hn' hc' hv =>
      rw [hn] at hn'; cases hn'
      rw [hc] at hc'; cases hc'
      exact ⟨_, _, _, hv, by omega⟩
    | _ => simp_all
  | _ => simp_all

/-- **The bound-variable case of `sameInfer`.** Run A infers `Bound i` under a
cell holding the rigid variable `k : D`, run B under a cell holding its
designated argument `a` with checking evidence `nk` within the link's cell
bound `n`; both reduce the inferred types to Π-like codes. The exposures are
joined within the link's evidence and both runs. -/
theorem pi_sameInfer_bound {W : World} {Δ arg} {σ σ' : CEnv} {e i k D a nk n τA τB sA sB P P' s s'}
    (hconv : ConvReach W Δ arg (n + sA + sB + s + s'))
    (htype : TypeJoin W Δ arg (n + sA + sB + s + s'))
    (hn : W.node e = some (.Bound i)) (hcA : σ.cell i.val = some (.rigidVar k D))
    (hcB : σ'.cell i.val = some a) (hchk : ArgChecked W Δ D a nk) (hnk : nk ≤ n)
    (hA : DerivesS W Δ (.infer .io σ e τA) sA) (hB : DerivesS W Δ (.infer .io σ' e τB) sB)
    (hwA : DerivesS W Δ (.whnf τA P) s) (hwB : DerivesS W Δ (.whnf τB P') s')
    (hP : IsPi P) (hP' : IsPi P') :
    PiJoinB W Δ arg P P' (n + sA + sB + s + s') := by
  cases infer_rigid hn hcA hA
  obtain ⟨Δ', g, sv, hv, hsv⟩ := infer_value hn hcB hB
  obtain ⟨ta, s₁, s₂, hty, hc, rfl⟩ := hchk
  have := hA.pos
  obtain ⟨y, sy, hy, hpy, hsy, hJ₁⟩ := hconv _ _ _ _ _ hc hwA hP (by omega)
  have hJ₂ := htype _ _ _ _ _ _ _ _ _ _ _ hty hv hy hwB hpy hP' (by omega)
  exact .trans (hJ₁.mono (by omega)) (hJ₂.mono (by omega))

end Kernel.Proof.Nbe
