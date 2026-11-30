/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Builtin.False
public import Metalean.SetSemantics.Consistency.Builtin.Iff
public import Metalean.SetSemantics.Consistency.Builtin.Nat
public import Metalean.SetSemantics.Consistency.Builtin.PropBlock
public import Metalean.SetSemantics.Consistency.RelativeSoundness
import Metalean.SetTheory.ZFC.Aczel.Universe
import Mathlib.Tactic.FinCases

/-!
# First-order arithmetic transfer (NT5–NT6)

Defines the first-order arithmetic language `𝓛` (`ArithTerm`, `ArithFormula`), proves satisfaction
equivalence in every model (`ArithFormula.denote_inhabited_iff`, NT5), and derives the final
arithmetic transfer theorems (`arithmetic_transfer`, `arithmetic_transfer_iff`,
`arithmetic_transfer_typeEq`, NT6).
-/

@[expose] public section

universe u

namespace Metalean

open ZFSet

/-- Heads for the canonical prelude types used by first-order arithmetic formulas `𝓛`. -/
structure ArithHeads (ζ : Sigs) where
  ηNat : Head ζ (.inductive Nat.sig)
  ηEq : Head ζ (.inductive Eq.sig)
  ηFalse : Head ζ (.inductive False.sig)
  ηTrue : Head ζ (.inductive True.sig)
  ηAnd : Head ζ (.inductive And.sig)
  ηOr : Head ζ (.inductive Or.sig)
  ηExists : Head ζ (.inductive Exists.sig)
  ηIff : Head ζ (.inductive Iff.sig)

/-- Each head in `H` points to its canonical positional block in `E`. -/
structure ArithHeads.Valid {ζ : Sigs} (E : Env ζ) (H : ArithHeads ζ) : Prop where
  nat : (E.get H.ηNat).block = Nat.block
  eq : (E.get H.ηEq).block = Eq.block
  «true» : (E.get H.ηTrue).block = True.block
  «and» : (E.get H.ηAnd).block = And.block
  «or» : (E.get H.ηOr).block = Or.block
  «exists» : (E.get H.ηExists).block = Exists.block
  iff : (E.get H.ηIff).block = Iff.block

/-- First-order arithmetic terms in `n` free `Nat` variables: variables, literals, `zero`,
`succ`, and binary operations `(g, F)`. -/
inductive ArithTerm (ζ : Sigs) (ηN : Head ζ (.inductive Nat.sig)) : Nat → Type
  | var {n : Nat} (i : Fin n) : ArithTerm ζ ηN n
  | lit {n : Nat} (k : ℕ) : ArithTerm ζ ηN n
  | zero {n : Nat} : ArithTerm ζ ηN n
  | succ {n : Nat} (t : ArithTerm ζ ηN n) : ArithTerm ζ ηN n
  | binOp {n : Nat} (g : Expr ζ 0 0) (F : ℕ → ℕ → ℕ)
      (t₁ t₂ : ArithTerm ζ ηN n) : ArithTerm ζ ηN n

namespace ArithTerm

variable {ζ : Sigs} {ηN : Head ζ (.inductive Nat.sig)}

/-- Syntactic embedding of an arithmetic term into `Expr ζ 0 n`. -/
def toExpr : {n : Nat} → ArithTerm ζ ηN n → Expr ζ 0 n
  | _, .var i => .var i
  | _, .lit k => Expr.natLit ηN k
  | _, .zero => Expr.zero ηN
  | _, .succ t => Expr.succ ηN t.toExpr
  | _, .binOp g _ t₁ t₂ => .app (.app g.wkClosed t₁.toExpr) t₂.toExpr

/-- Standard mathematical evaluation of an arithmetic term in `ℕ`. -/
def eval : {n : Nat} → ArithTerm ζ ηN n → (Fin n → ℕ) → ℕ
  | _, .var i, a => a i
  | _, .lit k, _ => k
  | _, .zero, _ => 0
  | _, .succ t, a => t.eval a + 1
  | _, .binOp _ F t₁ t₂, a => F (t₁.eval a) (t₂.eval a)

/-- Every binary operation symbol `(g, F)` occurring in the term satisfies `NatBinOpSem` in `ε`. -/
def Sound (ε : Atom ζ 0 → ZFSet.{u}) : {n : Nat} → ArithTerm ζ ηN n → Prop
  | _, .var _ => _root_.True
  | _, .lit _ => _root_.True
  | _, .zero => _root_.True
  | _, .succ t => t.Sound ε
  | _, .binOp g F t₁ t₂ => Nat.NatBinOpSem ε ηN g F ∧ t₁.Sound ε ∧ t₂.Sound ε

theorem denote_eq {ε : Atom ζ 0 → ZFSet.{u}} {n : Nat} (t : ArithTerm ζ ηN n)
    (ht : t.Sound ε) (a : Fin n → ℕ) :
    ε[Nat.Sem.numeral ε ηN ∘ a]⟦t.toExpr⟧ = Nat.Sem.numeral ε ηN (t.eval a) := by
  induction t with
  | var i => simp [toExpr, eval, Expr.denote]
  | lit k => simp [toExpr, eval]
  | zero => simp [toExpr, eval, Expr.zero, Expr.denote, Matrix.empty_eq]
  | succ t ih =>
    simp only [Sound] at ht
    simp [toExpr, eval, Expr.succ, Expr.denote, Matrix.empty_eq, Fin.const_fin_one, ih ht]
  | binOp g F t₁ t₂ ih₁ ih₂ =>
    simp only [Sound] at ht
    obtain ⟨hg, h₁, h₂⟩ := ht
    simp only [toExpr, eval, Expr.denote, Expr.denote_wkClosed, ih₁ h₁, ih₂ h₂]
    exact hg (t₁.eval a) (t₂.eval a)

end ArithTerm

/-- First-order arithmetic formulas `𝓛` in `n` free `Nat` variables: equality of `Nat` terms,
implication, universal quantification over `Nat`, `Expr.falseTy`, and canonical `False`, `True`,
`And`, `Or`, `Exists` (over `Nat`), and `Iff`. (`Not A` is `imp A false`.) -/
inductive ArithFormula {ζ : Sigs} (H : ArithHeads ζ) : Nat → Type
  | eq {n : Nat} (t₁ t₂ : ArithTerm ζ H.ηNat n) : ArithFormula H n
  | imp {n : Nat} (φ ψ : ArithFormula H n) : ArithFormula H n
  | all {n : Nat} (φ : ArithFormula H (n + 1)) : ArithFormula H n
  | falseTy {n : Nat} : ArithFormula H n
  | false {n : Nat} : ArithFormula H n
  | true {n : Nat} : ArithFormula H n
  | and {n : Nat} (φ ψ : ArithFormula H n) : ArithFormula H n
  | or {n : Nat} (φ ψ : ArithFormula H n) : ArithFormula H n
  | ex {n : Nat} (φ : ArithFormula H (n + 1)) : ArithFormula H n
  | iff {n : Nat} (φ ψ : ArithFormula H n) : ArithFormula H n

namespace ArithFormula

variable {ζ : Sigs} {E : Env ζ} {H : ArithHeads ζ}

/-- Negation `Not φ := φ → False`. -/
abbrev not {n : Nat} (φ : ArithFormula H n) : ArithFormula H n :=
  .imp φ .false

/-- Syntactic embedding of a formula in `𝓛` into `Expr ζ 0 n`. -/
def toExpr : {n : Nat} → ArithFormula H n → Expr ζ 0 n
  | _, .eq t₁ t₂ => Expr.eq H.ηEq (.succ .zero) (Expr.nat H.ηNat) t₁.toExpr t₂.toExpr
  | _, .imp φ ψ => .forallE φ.toExpr ψ.toExpr.wk
  | _, .all φ => .forallE (Expr.nat H.ηNat) φ.toExpr
  | _, .falseTy => (Expr.falseTy : Expr ζ 0 0).wkClosed
  | _, .false => Expr.false H.ηFalse
  | _, .true => Expr.true H.ηTrue
  | _, .and φ ψ => Expr.and H.ηAnd φ.toExpr ψ.toExpr
  | _, .or φ ψ => Expr.or H.ηOr φ.toExpr ψ.toExpr
  | _, .ex φ => Expr.existsE H.ηExists (.succ .zero) (Expr.nat H.ηNat)
      (.lam (Expr.nat H.ηNat) φ.toExpr)
  | _, .iff φ ψ => .ind H.ηIff 0 ![] ![φ.toExpr, ψ.toExpr] ![]

/-- Standard Tarski satisfaction `ℕ ⊨ φ^ℕ[a⃗]`. -/
def holds : {n : Nat} → ArithFormula H n → (Fin n → ℕ) → Prop
  | _, .eq t₁ t₂, a => t₁.eval a = t₂.eval a
  | _, .imp φ ψ, a => φ.holds a → ψ.holds a
  | _, .all φ, a => ∀ k : ℕ, φ.holds (Fin.snoc a k)
  | _, .falseTy, _ => _root_.False
  | _, .false, _ => _root_.False
  | _, .true, _ => _root_.True
  | _, .and φ ψ, a => φ.holds a ∧ ψ.holds a
  | _, .or φ ψ, a => φ.holds a ∨ ψ.holds a
  | _, .ex φ, a => ∃ k : ℕ, φ.holds (Fin.snoc a k)
  | _, .iff φ ψ, a => φ.holds a ↔ ψ.holds a

/-- Every binary operation symbol occurring in `φ` satisfies `NatBinOpSem` in `ε`. -/
def Sound (ε : Atom ζ 0 → ZFSet.{u}) : {n : Nat} → ArithFormula H n → Prop
  | _, .eq t₁ t₂ => t₁.Sound ε ∧ t₂.Sound ε
  | _, .imp φ ψ => φ.Sound ε ∧ ψ.Sound ε
  | _, .all φ => φ.Sound ε
  | _, .falseTy => _root_.True
  | _, .false => _root_.True
  | _, .true => _root_.True
  | _, .and φ ψ => φ.Sound ε ∧ ψ.Sound ε
  | _, .or φ ψ => φ.Sound ε ∧ ψ.Sound ε
  | _, .ex φ => φ.Sound ε
  | _, .iff φ ψ => φ.Sound ε ∧ ψ.Sound ε

private theorem snoc_comp_numeral {ε : Atom ζ 0 → ZFSet.{u}} {n : Nat}
    (a : Fin n → ℕ) (k : ℕ) :
    Fin.snoc (Nat.Sem.numeral ε H.ηNat ∘ a) (Nat.Sem.numeral ε H.ηNat k) =
      Nat.Sem.numeral ε H.ηNat ∘ Fin.snoc a k := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem map_vec2 {α β : Type*} (f : α → β) (x y : α) :
    (fun i : Fin 2 => f (![x, y] i)) = ![f x, f y] := by
  funext i; fin_cases i <;> rfl

private theorem map_vec1 {α β : Type*} (f : α → β) (x : α) :
    (fun i : Fin 1 => f (![x] i)) = ![f x] := by
  funext i; obtain rfl := Fin.eq_zero i; rfl

private theorem vec1_const_level (l : Level 0) :
    (![l] : Fin 1 → Level 0) = fun _ => l := by
  funext i; obtain rfl := Fin.eq_zero i; rfl

/-- Every arithmetic formula denotes a truth value in `truth = S_ 0`. -/
theorem denote_mem_truth (m : Env.Model.{u} E) (hH : H.Valid E) {n : Nat}
    (φ : ArithFormula H n) (a : Fin n → ℕ) :
    m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦φ.toExpr⟧ ∈ truth := by
  have hNat := Nat.Sem.of_model m hH.nat
  have hEq := Eq.Sem.of_model m hH.eq
  have hTrue := True.Sem.of_model m hH.true
  have hAnd := And.Sem.of_model m hH.and
  have hOr := Or.Sem.of_model m hH.or
  have hEx := Exists.Sem.of_model m hH.exists
  have hIff := Iff.Sem.of_model m hH.iff
  induction φ with
  | eq t₁ t₂ =>
    simp only [toExpr, Expr.eq, Expr.denote, map_vec2, map_vec1, vec1_const_level]
    exact hEq.mem_truth (.succ .zero) _ _ _
  | imp φ ψ ih₁ ih₂ =>
    have hpi : Aczel.pi (m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦φ.toExpr⟧)
        (fun _ => m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦ψ.toExpr⟧) ∈
        S_ (Level.eval ![] (Level.imax .zero .zero)) := by
      rw [Level.eval_imax]
      exact pi_mem_sort_imax (ih₁ a) fun x hx => by rw [app_map hx]; exact ih₂ a
    have h0 : Level.eval ![] (Level.imax .zero .zero) = 0 := by simp
    rw [h0] at hpi
    change m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦.forallE φ.toExpr ψ.toExpr.wk⟧ ∈ S_ 0
    simpa [Expr.denote, Expr.denote_wk] using hpi
  | all φ ih =>
    have hpi : Aczel.pi (m.atoms (.ind H.ηNat 0 ![] ![] ![]))
        (fun x => m.atoms[Fin.snoc (Nat.Sem.numeral m.atoms H.ηNat ∘ a) x]⟦φ.toExpr⟧) ∈
        S_ (Level.eval ![] (Level.imax .one .zero)) := by
      rw [Level.eval_imax]
      exact pi_mem_sort_imax hNat.sort_mem fun x hx => by
        rw [app_map hx]
        obtain ⟨k, rfl⟩ := hNat.numeral_surjective x hx
        rw [snoc_comp_numeral]
        exact ih (Fin.snoc a k)
    have h0 : Level.eval ![] (Level.imax .one .zero) = 0 := by simp
    rw [h0] at hpi
    change m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦.forallE (Expr.nat H.ηNat) φ.toExpr⟧ ∈ S_ 0
    simpa [Expr.nat, Expr.denote, Matrix.empty_eq] using hpi
  | falseTy =>
    simp [toExpr, Expr.denote_wkClosed]
  | false =>
    simpa [toExpr, Expr.false, Expr.denote, Matrix.empty_eq] using False.mem_truth m H.ηFalse
  | true =>
    simpa [toExpr, Expr.true, Expr.denote, Matrix.empty_eq] using hTrue.mem_truth
  | and φ ψ _ _ =>
    simp only [toExpr, Expr.and, Expr.denote, map_vec2, Matrix.empty_eq]
    exact hAnd.mem_truth _ _
  | or φ ψ _ _ =>
    simp only [toExpr, Expr.or, Expr.denote, map_vec2, Matrix.empty_eq]
    exact hOr.mem_truth _ _
  | ex φ _ =>
    simp only [toExpr, Expr.existsE, Expr.denote, map_vec2, Matrix.empty_eq]
    exact hEx.mem_truth (.succ .zero) _ _
  | iff φ ψ _ _ =>
    simp only [toExpr, Expr.denote, map_vec2, Matrix.empty_eq]
    exact hIff.mem_truth _ _

/-- **NT5 (First-order arithmetic satisfaction):** For any `φ ∈ 𝓛` whose binary function symbols
satisfy `NatBinOpSem` in `m`, `m.atoms[ν ∘ a]⟦φ⟧` is inhabited iff `ℕ ⊨ φ^ℕ[a]`. -/
theorem denote_inhabited_iff (m : Env.Model.{u} E) (hH : H.Valid E) {n : Nat}
    (φ : ArithFormula H n) (hφ : φ.Sound m.atoms) (a : Fin n → ℕ) :
    (∃ v, v ∈ m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦φ.toExpr⟧) ↔ φ.holds a := by
  have hNat := Nat.Sem.of_model m hH.nat
  have hEq := Eq.Sem.of_model m hH.eq
  have hTrue := True.Sem.of_model m hH.true
  have hAnd := And.Sem.of_model m hH.and
  have hOr := Or.Sem.of_model m hH.or
  have hEx := Exists.Sem.of_model m hH.exists
  have hIff := Iff.Sem.of_model m hH.iff
  induction φ with
  | eq t₁ t₂ =>
    obtain ⟨h₁, h₂⟩ := hφ
    have hd : m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦(ArithFormula.eq t₁ t₂).toExpr⟧ =
        m.atoms (.ind H.ηEq ⟨0, by decide⟩ (fun _ => .succ .zero)
          ![m.atoms (.ind H.ηNat 0 ![] ![] ![]), Nat.Sem.numeral m.atoms H.ηNat (t₁.eval a)]
          ![Nat.Sem.numeral m.atoms H.ηNat (t₂.eval a)]) := by
      simp only [toExpr, Expr.eq, Expr.denote, map_vec2, map_vec1, vec1_const_level,
        t₁.denote_eq h₁ a, t₂.denote_eq h₂ a, Matrix.empty_eq]
      rfl
    rw [hd, hEq.inhabited_iff (l := .succ .zero) hNat.sort_mem (hNat.numeral_mem _) (hNat.numeral_mem _)]
    exact hNat.numeral_injective.eq_iff
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hφ
    simp only [toExpr, holds, Expr.denote, Expr.denote_wk]
    rw [imp_inhabited_iff]
    exact imp_congr (ih₁ h₁ a) (ih₂ h₂ a)
  | all φ ih =>
    simp only [toExpr, holds, Expr.nat, Expr.denote, Matrix.empty_eq]
    rw [pi_inhabited_iff]
    constructor
    · intro h k
      have hk := h _ (hNat.numeral_mem k)
      rw [snoc_comp_numeral] at hk
      exact (ih hφ (Fin.snoc a k)).mp hk
    · intro h x hx
      obtain ⟨k, rfl⟩ := hNat.numeral_surjective x hx
      rw [snoc_comp_numeral]
      exact (ih hφ (Fin.snoc a k)).mpr (h k)
  | falseTy =>
    simp [toExpr, holds, Expr.denote_wkClosed]
  | false =>
    simp [toExpr, holds, Expr.false, Expr.denote, Matrix.empty_eq, False.empty m H.ηFalse]
  | true =>
    simpa [toExpr, holds, Expr.true, Expr.denote, Matrix.empty_eq] using hTrue.inhabited_iff
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hφ
    have hm₁ := φ.denote_mem_truth m hH a
    have hm₂ := ψ.denote_mem_truth m hH a
    simp only [toExpr, holds, Expr.and, Expr.denote, map_vec2, Matrix.empty_eq]
    rw [hAnd.inhabited_iff hm₁ hm₂]
    exact and_congr (ih₁ h₁ a) (ih₂ h₂ a)
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hφ
    have hm₁ := φ.denote_mem_truth m hH a
    have hm₂ := ψ.denote_mem_truth m hH a
    simp only [toExpr, holds, Expr.or, Expr.denote, map_vec2, Matrix.empty_eq]
    rw [hOr.inhabited_iff hm₁ hm₂]
    exact or_congr (ih₁ h₁ a) (ih₂ h₂ a)
  | ex φ ih =>
    have hpred : Aczel.lam (m.atoms (.ind H.ηNat 0 ![] ![] ![]))
        (fun x => m.atoms[Fin.snoc (Nat.Sem.numeral m.atoms H.ηNat ∘ a) x]⟦φ.toExpr⟧) ∈
        Aczel.pi (m.atoms (.ind H.ηNat 0 ![] ![] ![])) (fun _ => truth) := by
      refine Aczel.lam_mem_piMap fun x hx => ?_
      rw [app_map hx]
      obtain ⟨k, rfl⟩ := hNat.numeral_surjective x hx
      rw [snoc_comp_numeral]
      exact φ.denote_mem_truth m hH (Fin.snoc a k)
    have hd : m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦(ArithFormula.ex φ).toExpr⟧ =
        m.atoms (.ind H.ηExists 0 ![.succ .zero]
          ![m.atoms (.ind H.ηNat 0 ![] ![] ![]),
            Aczel.lam (m.atoms (.ind H.ηNat 0 ![] ![] ![]))
              (fun x => m.atoms[Fin.snoc (Nat.Sem.numeral m.atoms H.ηNat ∘ a) x]⟦φ.toExpr⟧)]
          ![]) := by
      simp only [toExpr, Expr.existsE, Expr.denote, map_vec2, Matrix.empty_eq]
    rw [hd, hEx.inhabited_iff (l := .succ .zero) hNat.sort_mem hpred]
    constructor
    · rintro ⟨w, hw, h, hh⟩
      obtain ⟨k, rfl⟩ := hNat.numeral_surjective w hw
      rw [Aczel.app_lam hw, snoc_comp_numeral] at hh
      exact ⟨k, (ih hφ (Fin.snoc a k)).mp ⟨h, hh⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨h, hh⟩ := (ih hφ (Fin.snoc a k)).mpr hk
      refine ⟨Nat.Sem.numeral m.atoms H.ηNat k, hNat.numeral_mem k, h, ?_⟩
      rw [Aczel.app_lam (hNat.numeral_mem k), snoc_comp_numeral]
      exact hh
  | iff φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hφ
    have hm₁ := φ.denote_mem_truth m hH a
    have hm₂ := ψ.denote_mem_truth m hH a
    simp only [toExpr, holds, Expr.denote, map_vec2, Matrix.empty_eq]
    change (∃ v, v ∈ m.atoms (.ind H.ηIff ⟨0, by decide⟩ ![]
      ![m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦φ.toExpr⟧,
        m.atoms[Nat.Sem.numeral m.atoms H.ηNat ∘ a]⟦ψ.toExpr⟧] ![])) ↔ _
    rw [hIff.inhabited_iff_iff hm₁ hm₂]
    exact iff_congr (ih₁ h₁ a) (ih₂ h₂ a)

end ArithFormula

/-! ## NT6: Final arithmetic transfer theorems -/

variable {ζ : Sigs} {E : Env ζ} {H : ArithHeads ζ}

/-- **NT6a (Direct transfer):** If a closed arithmetic formula `φ ∈ 𝓛` is provable in `E`,
then `ℕ ⊨ φ^ℕ`. -/
theorem arithmetic_transfer (hE : EnvWF E) (m : Env.Model.{u} E) (hH : H.Valid E)
    (φ : ArithFormula H 0) (hφ : φ.Sound m.atoms)
    {e : Expr ζ 0 0} (he : E[.nil] ⊢ e : φ.toExpr) :
    φ.holds ![] := by
  have hmem := (soundness m.semDecls m.semDeclRules hE he ![] .nil).mem
  rw [show (![] : Slots.{u} 0) = Nat.Sem.numeral m.atoms H.ηNat ∘ (![] : Fin 0 → ℕ) from
    Subsingleton.elim _ _] at hmem
  exact (φ.denote_inhabited_iff m hH hφ ![]).mp ⟨_, hmem⟩

/-- **NT6b (`Iff` bridge):** If `E` proves `Iff T φ` for a closed `Prop` `T` and closed `φ ∈ 𝓛`,
then `T` is true in `m` iff `ℕ ⊨ φ^ℕ`. -/
theorem arithmetic_transfer_iff (hE : EnvWF E) (m : Env.Model.{u} E) (hH : H.Valid E)
    (φ : ArithFormula H 0) (hφ : φ.Sound m.atoms)
    {T p : Expr ζ 0 0} (hT : E[.nil] ⊢ T : .prop)
    (hp : E[.nil] ⊢ p : .ind H.ηIff 0 ![] ![T, φ.toExpr] ![]) :
    (∃ v, v ∈ m.atoms[![]]⟦T⟧) ↔ φ.holds ![] := by
  have hTmem : m.atoms[![]]⟦T⟧ ∈ truth :=
    (soundness m.semDecls m.semDeclRules hE hT ![] .nil).mem
  have hφmem : m.atoms[![]]⟦φ.toExpr⟧ ∈ truth := by
    simpa [show (![] : Slots.{u} 0) = Nat.Sem.numeral m.atoms H.ηNat ∘ (![] : Fin 0 → ℕ) from
      Subsingleton.elim _ _] using φ.denote_mem_truth m hH ![]
  have hpmem := (soundness m.semDecls m.semDeclRules hE hp ![] .nil).mem
  have hvec : (fun i : Fin 2 => m.atoms[![]]⟦(![T, φ.toExpr] : Fin 2 → Expr ζ 0 0) i⟧) =
      ![m.atoms[![]]⟦T⟧, m.atoms[![]]⟦φ.toExpr⟧] := by
    funext i; fin_cases i <;> rfl
  have hIff := Iff.Sem.of_model m hH.iff
  have heq : m.atoms[![]]⟦T⟧ = m.atoms[![]]⟦φ.toExpr⟧ :=
    hIff.sound hTmem hφmem (by simpa [Expr.denote, hvec, Matrix.empty_eq] using hpmem)
  rw [heq, show (![] : Slots.{u} 0) = Nat.Sem.numeral m.atoms H.ηNat ∘ (![] : Fin 0 → ℕ) from
    Subsingleton.elim _ _]
  exact φ.denote_inhabited_iff m hH hφ ![]

/-- **NT6c (Conversion bridge):** If `T ≡ φ` (as types) in `E` for closed `φ ∈ 𝓛`, then `T` is
true in `m` iff `ℕ ⊨ φ^ℕ`. -/
theorem arithmetic_transfer_typeEq (hE : EnvWF E) (m : Env.Model.{u} E) (hH : H.Valid E)
    (φ : ArithFormula H 0) (hφ : φ.Sound m.atoms)
    {T : Expr ζ 0 0} (hT : E[.nil] ⊢ T ≡ φ.toExpr typ) :
    (∃ v, v ∈ m.atoms[![]]⟦T⟧) ↔ φ.holds ![] := by
  have heq : m.atoms[![]]⟦T⟧ = m.atoms[![]]⟦φ.toExpr⟧ := hT.denote_eq_closed₀ hE m
  rw [heq, show (![] : Slots.{u} 0) = Nat.Sem.numeral m.atoms H.ηNat ∘ (![] : Fin 0 → ℕ) from
    Subsingleton.elim _ _]
  exact φ.denote_inhabited_iff m hH hφ ![]

end Metalean
