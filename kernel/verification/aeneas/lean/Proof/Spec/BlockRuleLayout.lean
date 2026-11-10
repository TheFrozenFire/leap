import Proof.Spec.BlockRuleRhs

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local renameLocals mentionsLocal)

/-! ## Reading at a layout with inserted levels -/

/-- An expression with every local's type annotation erased. -/
def eraseTypes : ConLeche.Expr → ConLeche.Expr
  | .fvar i _ => .fvar i (.sort .zero)
  | .app f a => .app (eraseTypes f) (eraseTypes a)
  | .lam a b => .lam (eraseTypes a) (eraseTypes b)
  | .forallE a b => .forallE (eraseTypes a) (eraseTypes b)
  | .letE a v b => .letE (eraseTypes a) (eraseTypes v) (eraseTypes b)
  | .proj s i e => .proj s i (eraseTypes e)
  | e => e

theorem erasedEq_eraseTypes : ∀ e : ConLeche.Expr, ConLeche.Expr.ErasedEq e (eraseTypes e)
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => ⟨rfl, rfl⟩
  | .lit _ => rfl
  | .app f a => ⟨erasedEq_eraseTypes f, erasedEq_eraseTypes a⟩
  | .lam a b => ⟨erasedEq_eraseTypes a, erasedEq_eraseTypes b⟩
  | .forallE a b => ⟨erasedEq_eraseTypes a, erasedEq_eraseTypes b⟩
  | .letE a v b => ⟨erasedEq_eraseTypes a, erasedEq_eraseTypes v, erasedEq_eraseTypes b⟩
  | .proj _ _ e => ⟨rfl, rfl, erasedEq_eraseTypes e⟩

theorem wscoped_eraseTypes {d : Nat} : ∀ e : ConLeche.Expr, e.fvarsBelow d → Expr.WScoped d (eraseTypes e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [eraseTypes, Expr.WScoped]
  | .fvar i _, h => by
    simp only [eraseTypes, Expr.WScoped]
    exact ⟨by simpa [Expr.fvarsBelow] using h, by simp⟩
  | .app f a, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [eraseTypes, Expr.WScoped]
    exact ⟨wscoped_eraseTypes f h.1, wscoped_eraseTypes a h.2⟩
  | .lam a b, h | .forallE a b, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [eraseTypes, Expr.WScoped]
    exact ⟨wscoped_eraseTypes a h.1, wscoped_eraseTypes b h.2⟩
  | .letE a v b, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [eraseTypes, Expr.WScoped]
    exact ⟨wscoped_eraseTypes a h.1, wscoped_eraseTypes v h.2.1, wscoped_eraseTypes b h.2.2⟩
  | .proj _ _ e, h => by simpa [eraseTypes, Expr.WScoped, Expr.fvarsBelow] using wscoped_eraseTypes e h

/-- Raising the local levels from `p` by one. -/
def shiftUp (p i : Nat) : Nat := if p ≤ i then i + 1 else i

theorem shiftFrom_eraseTypes (p : Nat) :
    ∀ e : ConLeche.Expr, Expr.shiftFrom p (eraseTypes e) = eraseTypes (renameLocals (shiftUp p) e)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i _ => by
    simp only [eraseTypes, Expr.shiftFrom, renameLocals, shiftUp]
    split <;> simp
  | .app f a => by simp [eraseTypes, Expr.shiftFrom, renameLocals, shiftFrom_eraseTypes p f,
      shiftFrom_eraseTypes p a]
  | .lam a b => by simp [eraseTypes, Expr.shiftFrom, renameLocals, shiftFrom_eraseTypes p a,
      shiftFrom_eraseTypes p b]
  | .forallE a b => by simp [eraseTypes, Expr.shiftFrom, renameLocals, shiftFrom_eraseTypes p a,
      shiftFrom_eraseTypes p b]
  | .letE a v b => by simp [eraseTypes, Expr.shiftFrom, renameLocals, shiftFrom_eraseTypes p a,
      shiftFrom_eraseTypes p v, shiftFrom_eraseTypes p b]
  | .proj _ _ e => by simp [eraseTypes, Expr.shiftFrom, renameLocals, shiftFrom_eraseTypes p e]

theorem renameLocals_comp (g h : Nat → Nat) :
    ∀ e : ConLeche.Expr, renameLocals h (renameLocals g e) = renameLocals (h ∘ g) e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i t => by simp [renameLocals, renameLocals_comp g h t]
  | .app f a => by simp [renameLocals, renameLocals_comp g h f, renameLocals_comp g h a]
  | .lam a b => by simp [renameLocals, renameLocals_comp g h a, renameLocals_comp g h b]
  | .forallE a b => by simp [renameLocals, renameLocals_comp g h a, renameLocals_comp g h b]
  | .letE a v b => by
    simp [renameLocals, renameLocals_comp g h a, renameLocals_comp g h v, renameLocals_comp g h b]
  | .proj _ _ e => by simp [renameLocals, renameLocals_comp g h e]

theorem shiftUp_iterate (p : Nat) : ∀ (K i : Nat), (shiftUp p)^[K] i = if p ≤ i then i + K else i
  | 0, i => by simp
  | K + 1, i => by
    rw [Function.iterate_succ_apply', shiftUp_iterate p K i, shiftUp]
    by_cases h : p ≤ i
    · simp only [h, ite_true, show p ≤ i + K by omega]; omega
    · simp only [h, ite_false]

theorem iterate_shiftFrom_eraseTypes (p : Nat) :
    ∀ (K : Nat) (e : ConLeche.Expr),
      (Expr.shiftFrom p)^[K] (eraseTypes e) = eraseTypes (renameLocals (shiftUp p)^[K] e)
  | 0, e => by
    simp only [Function.iterate_zero, id]
    congr 1
    induction e <;> simp_all [renameLocals]
  | K + 1, e => by
    rw [Function.iterate_succ_apply', iterate_shiftFrom_eraseTypes p K e, shiftFrom_eraseTypes,
      renameLocals_comp, Function.iterate_succ']

universe v

theorem shiftE_succ {V : Type v} (K c : Nat) (σ : Nat → V) :
    shiftE K c (shiftE 1 (c + K) σ) = shiftE (K + 1) c σ := by
  funext i
  simp only [shiftE]
  by_cases h : i < c
  · simp [h, show i < c + K by omega]
  · simp [h, show ¬ (i + K < c + K) by omega, Nat.add_assoc]

theorem shiftE_zero {V : Type v} (c : Nat) (σ : Nat → V) : shiftE 0 c σ = σ := by
  funext i; simp [shiftE]

variable {acval : Name → (Name → Nat) → Term} {E : Env}

/-- **Shifting the local levels from `p` by `K` reads as dropping `K` values of the frame**: the reading at the raised levels, at frame `σ`, is the original reading at `σ` without the `K` values above the locals from `p` on. -/
theorem denote_iterate_shiftFrom (hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ) {V : Type v}
    [SetTheory V] {ψ : Name → Nat} {p d : Nat} (hpd : p ≤ d) {X : ConLeche.Expr} (hX : Expr.WScoped d X)
    {T : Term} (hT : denote acval E ψ d X = some T) :
    ∀ K, ∃ T', denote acval E ψ (d + K) ((Expr.shiftFrom p)^[K] X) = some T' ∧
      ∀ σ : Nat → V, interp V σ T' = interp V (shiftE K (d - p) σ) T
  | 0 => ⟨T, by simpa using hT, fun σ => by rw [shiftE_zero]⟩
  | K + 1 => by
    obtain ⟨T', hT', hσ⟩ := denote_iterate_shiftFrom (V := V) hacl hpd hX hT K
    have hw : Expr.WScoped (d + K) ((Expr.shiftFrom p)^[K] X) := by
      clear hT' hσ
      induction K with
      | zero => simpa using hX
      | succ K ih =>
        rw [Function.iterate_succ_apply']
        refine Expr.WScoped.of_wscopedB ?_
        rw [show d + (K + 1) = d + K + 1 by omega, Expr.wscopedB_shiftFrom _ (by omega)]
        exact Expr.WScoped.to_wscopedB ih
    have h := denote_shiftFrom (env := E) (φ := ψ) hacl (p := p) _ (d + K) (by omega) hw
    rw [hT', ← Function.iterate_succ_apply' (Expr.shiftFrom p), Option.map_some] at h
    refine ⟨_, by rw [show d + (K + 1) = d + K + 1 by omega]; exact h, fun σ => ?_⟩
    rw [interp_liftN, hσ, show d + K - p = (d - p) + K by omega, shiftE_succ]

/-- **Reading at raised levels**: an expression whose mentioned locals sit below `d` at the levels `pairs₁` and at the levels raised by `K` from `p` at `pairs₂` reads at `pairs₂` and depth `d + K`, at frame `σ`, as at `pairs₁` and depth `d` without the `K` frame values above the locals from `p` on. -/
theorem interp_readAt_shift (hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ) {V : Type v} [SetTheory V]
    {ψ : Name → Nat} {pairs₁ pairs₂ : List (Nat × Nat)} {p d K : Nat} (hpd : p ≤ d) {e : ConLeche.Expr}
    (hlv : ∀ y, mentionsLocal y e = true →
      levelOf pairs₁ y < d ∧ levelOf pairs₂ y = (shiftUp p)^[K] (levelOf pairs₁ y))
    (hT : ∃ T, denote acval E ψ d (renameLocals (levelOf pairs₁) e) = some T) (σ : Nat → V) :
    interp V σ (readAt acval E pairs₂ (d + K) e ψ) = interp V (shiftE K (d - p) σ) (readAt acval E pairs₁ d e ψ) := by
  obtain ⟨T, hT⟩ := hT
  have hX : Expr.WScoped d (eraseTypes (renameLocals (levelOf pairs₁) e)) := by
    refine wscoped_eraseTypes _ (fvarsBelow_of_mentions _ fun lv h => ?_)
    obtain ⟨i, hi, rfl⟩ := mentionsLocal_renameLocals e h
    exact (hlv i hi).1
  have hT₀ : denote acval E ψ d (eraseTypes (renameLocals (levelOf pairs₁) e)) = some T := by
    rw [← denote_erasedEq (erasedEq_eraseTypes _)]; exact hT
  obtain ⟨T', hT', hσ⟩ := denote_iterate_shiftFrom (V := V) hacl hpd hX hT₀ K
  have h₂ : denote acval E ψ (d + K) (renameLocals (levelOf pairs₂) e) = some T' := by
    rw [iterate_shiftFrom_eraseTypes, renameLocals_comp, ← denote_erasedEq (erasedEq_eraseTypes _)] at hT'
    rw [denote_erasedEq (renameLocals_erasedEq e fun y hy => (hlv y hy).2)]
    exact hT'
  simp only [readAt, h₂, hT, Option.getD_some]
  exact hσ σ

/-- **A telescope read at raised levels fits as the original read without the raised frame values.** -/
theorem spineFit_readTele_shift (hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ) {V : Type v} [SetTheory V]
    {ψ : Name → Nat} {pairs₁ pairs₂ : List (Nat × Nat)} {p K : Nat} :
    ∀ (xs : List Local) (d : Nat), p ≤ d →
      (∀ i x, xs[i]? = some x → (∀ y, mentionsLocal y x.type = true →
          levelOf pairs₁ y < d + i ∧ levelOf pairs₂ y = (shiftUp p)^[K] (levelOf pairs₁ y)) ∧
        ∃ T, denote acval E ψ (d + i) (renameLocals (levelOf pairs₁) x.type) = some T) →
      ∀ (σ : Nat → V) (vs : List V), SpineFit σ (readTele acval E pairs₂ (d + K) xs ψ) vs ↔
        SpineFit (shiftE K (d - p) σ) (readTele acval E pairs₁ d xs ψ) vs
  | [], _, _, _, _, vs => by cases vs <;> simp [readTele, SpineFit]
  | x :: xs, d, hpd, h, σ, vs => by
    cases vs with
    | nil => simp [readTele, SpineFit]
    | cons v vs =>
      obtain ⟨hlv, hT⟩ := h 0 x rfl
      have hx := interp_readAt_shift (V := V) hacl hpd (e := x.type) (fun y hy => by simpa using hlv y hy)
        (by simpa using hT) σ
      have ih := spineFit_readTele_shift (V := V) (ψ := ψ) (pairs₁ := pairs₁) (pairs₂ := pairs₂) (p := p) (K := K)
        hacl xs (d + 1) (by omega)
        (fun i y hy => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) y hy) (cons v σ) vs
      simp only [readTele, SpineFit]
      rw [hx, show d + K + 1 = d + 1 + K by omega, ih, show d + 1 - p = (d - p) + 1 by omega, ← cons_shiftE]

end Kernel.Proof.ModelConstruction
