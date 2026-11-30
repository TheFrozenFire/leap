import Kernel
import Metalean.Typing.Inversion
import Metalean.Typing.TypeEq
import Metalean.Metatheory.Injectivity
import Metalean.Metatheory.Unique
import Metalean.Checker.Value.SubstCongr

/-!
# Shared Decoding Relations, Representation Judgment `RepR`, and Representation Coherence

Uses the exact reviewed decoding relations (`arenaCell`, `RawUnivDenotes`, `UnivDenotes`) from
`LeapRefinement/Decode.lean` (`EndStatement/{Calls,Syntax}.lean`), together with the vertical-cut
expression denotation `CutExprDenotes`, loose-variable support `LooseIn` (Lemma 2), store
acyclicity `StoreAcyclic`, strictly-positive `RepR`, its weakening `RepR.wkLE`, representation
coherence `RepR.coherent` (Lemma 3, including `LamType`), and `StrongConvPost` (Lemma 1).
-/

namespace Probe

open Aeneas Aeneas.Std Result
open Metalean
open Metalean.Checker.Value

/-! ### Exact reviewed decoding relations (`LeapRefinement/Decode.lean`) -/

noncomputable def arenaCell {α : Type} (a : Kernel.verified_arena.Arena α) (i : Nat) : Option α :=
  if hi : i ≤ Usize.max then
    let idx := Usize.ofNatCore i (by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at hi ⊢
      have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
      omega)
    letI := Classical.propDecidable
    if h : ∃ o : Option α, Kernel.verified_arena.Arena.try_get a idx = Result.ok o then
      Classical.choose h
    else
      none
  else none

theorem arenaCell_eq_of_try_get {α : Type} (a : Kernel.verified_arena.Arena α) (idx : Usize)
    {o : Option α} (h : Kernel.verified_arena.Arena.try_get a idx = Result.ok o) :
    arenaCell a idx.val = o := by
  have hi : idx.val ≤ Usize.max := by
    have hb := idx.hBounds
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at hb ⊢
    omega
  unfold arenaCell
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  have hidx : Usize.ofNatCore idx.val (by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at hi ⊢
      have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
      omega) = idx := by
    apply UScalar.eq_of_val_eq; rfl
  dsimp only
  have h' : Kernel.verified_arena.Arena.try_get a (Usize.ofNatCore idx.val (by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits] at hi ⊢
      have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
      omega)) = Result.ok o := by rw [hidx]; exact h
  split
  · rename_i hex
    have hch := Classical.choose_spec hex
    simpa using hch.symm.trans h'
  · rename_i hne
    exact absurd ⟨o, h'⟩ hne

inductive RawUnivDenotes (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) : U32 → RawLevel ps.length → Prop where
  | zero {l : U32} :
      levels l.val = some .Zero →
      RawUnivDenotes levels ps hnodup l .zero
  | param {l p : U32} {i : Fin ps.length} :
      levels l.val = some (.Param p) →
      ps[i] = p →
      RawUnivDenotes levels ps hnodup l (.param i)
  | succ {l a : U32} {ra : RawLevel ps.length} :
      levels l.val = some (.Succ a) →
      RawUnivDenotes levels ps hnodup a ra →
      RawUnivDenotes levels ps hnodup l (.succ ra)
  | max {l a b : U32} {ra rb : RawLevel ps.length} :
      levels l.val = some (.Max a b) →
      RawUnivDenotes levels ps hnodup a ra →
      RawUnivDenotes levels ps hnodup b rb →
      RawUnivDenotes levels ps hnodup l (.max ra rb)
  | imax {l a b : U32} {ra rb : RawLevel ps.length} :
      levels l.val = some (.IMax a b) →
      RawUnivDenotes levels ps hnodup a ra →
      RawUnivDenotes levels ps hnodup b rb →
      RawUnivDenotes levels ps hnodup l (.imax ra rb)

def UnivDenotes (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) (l : U32) (u : Level ps.length) : Prop :=
  ∃ rl, RawUnivDenotes levels ps hnodup l rl ∧ u = ⟦rl⟧

theorem RawUnivDenotes.functional {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {r₁ r₂ : RawLevel ps.length}
    (h₁ : RawUnivDenotes levels ps hnodup l r₁)
    (h₂ : RawUnivDenotes levels ps hnodup l r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | zero hl =>
    cases h₂ with
    | zero _ => rfl
    | param h _ | succ h _ | max h _ _ | imax h _ _ => rw [hl] at h; cases h
  | param hl hi =>
    cases h₂ with
    | param hl' hi' =>
      rw [hl] at hl'; cases hl'
      have heq := List.Nodup.getElem_inj_iff hnodup |>.mp (hi.trans hi'.symm)
      rw [Fin.ext heq]
    | zero h | succ h _ | max h _ _ | imax h _ _ => rw [hl] at h; cases h
  | succ hl _ ih =>
    cases h₂ with
    | succ hl' ha => rw [hl] at hl'; cases hl'; rw [ih ha]
    | zero h | param h _ | max h _ _ | imax h _ _ => rw [hl] at h; cases h
  | max hl _ _ iha ihb =>
    cases h₂ with
    | max hl' ha hb => rw [hl] at hl'; cases hl'; rw [iha ha, ihb hb]
    | zero h | param h _ | succ h _ | imax h _ _ => rw [hl] at h; cases h
  | imax hl _ _ iha ihb =>
    cases h₂ with
    | imax hl' ha hb => rw [hl] at hl'; cases hl'; rw [iha ha, ihb hb]
    | zero h | param h _ | succ h _ | max h _ _ => rw [hl] at h; cases h

theorem UnivDenotes.functional {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u₁ u₂ : Level ps.length}
    (h₁ : UnivDenotes levels ps hnodup l u₁)
    (h₂ : UnivDenotes levels ps hnodup l u₂) : u₁ = u₂ := by
  obtain ⟨r₁, hr₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  rw [RawUnivDenotes.functional hr₁ hr₂]

/-! ### Vertical-cut expression denotation (`EndStatement.Syntax.ExprDenotes` on `{Bound, Sort, Lam, Pi}`) -/

inductive CutExprDenotes {ζ : Sigs}
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) :
    {n : Nat} → U32 → Expr ζ ps.length n → Prop where
  | bound {n : Nat} {e idx : U32} (hlt : idx.val < n) :
      nodes e.val = some (.Bound idx) →
      CutExprDenotes nodes levels ps hnodup e (.var (⟨n - 1 - idx.val, by omega⟩ : Var n))
  | sort {n : Nat} {e l : U32} {u : Level ps.length} :
      nodes e.val = some (.«Sort» l) →
      UnivDenotes levels ps hnodup l u →
      CutExprDenotes nodes levels ps hnodup e (.sort u)
  | lam {n : Nat} {e t b : U32} {t' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)} :
      nodes e.val = some (.Lam t b) →
      CutExprDenotes nodes levels ps hnodup t t' →
      CutExprDenotes nodes levels ps hnodup b b' →
      CutExprDenotes nodes levels ps hnodup e (.lam t' b')
  | pi {n : Nat} {e t b : U32} {t' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)} :
      nodes e.val = some (.Pi t b) →
      CutExprDenotes nodes levels ps hnodup t t' →
      CutExprDenotes nodes levels ps hnodup b b' →
      CutExprDenotes nodes levels ps hnodup e (.forallE t' b')

theorem CutExprDenotes.functional {ζ : Sigs}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {n : Nat} {e : U32} {r₁ r₂ : Expr ζ ps.length n}
    (h₁ : CutExprDenotes nodes levels ps hnodup e r₁)
    (h₂ : CutExprDenotes nodes levels ps hnodup e r₂) : r₁ = r₂ := by
  induction h₁ with
  | bound _ hn =>
    cases h₂ with
    | bound _ hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | sort h _ | lam h _ _ | pi h _ _ => rw [hn] at h; cases h
  | sort hn hu =>
    cases h₂ with
    | sort hn' hu' =>
      rw [hn] at hn'; cases Option.some.inj hn'
      rw [UnivDenotes.functional hu hu']
    | bound _ h | lam h _ _ | pi h _ _ => rw [hn] at h; cases h
  | lam hn _ _ iht ihb =>
    cases h₂ with
    | lam hn' ht hb => rw [hn] at hn'; cases Option.some.inj hn'; rw [iht ht, ihb hb]
    | bound _ h | sort h _ | pi h _ _ => rw [hn] at h; cases h
  | pi hn _ _ iht ihb =>
    cases h₂ with
    | pi hn' ht hb => rw [hn] at hn'; cases Option.some.inj hn'; rw [iht ht, ihb hb]
    | bound _ h | sort h _ | lam h _ _ => rw [hn] at h; cases h

/-- Syntactic loose de Bruijn index membership (Lemma 2 `FV(e)`). -/
inductive LooseIn (nodes : Nat → Option Kernel.expr_ast.Node) : U32 → Nat → Prop where
  | bound {e idx : U32} : nodes e.val = some (.Bound idx) → LooseIn nodes e idx.val
  | lamDom {e t b : U32} {i : Nat} :
      nodes e.val = some (.Lam t b) → LooseIn nodes t i → LooseIn nodes e i
  | lamBody {e t b : U32} {i : Nat} :
      nodes e.val = some (.Lam t b) → LooseIn nodes b (i + 1) → LooseIn nodes e i
  | piDom {e t b : U32} {i : Nat} :
      nodes e.val = some (.Pi t b) → LooseIn nodes t i → LooseIn nodes e i
  | piBody {e t b : U32} {i : Nat} :
      nodes e.val = some (.Pi t b) → LooseIn nodes b (i + 1) → LooseIn nodes e i

/-- Lemma 2 support invariance: substitutions agreeing on `LooseIn nodes e` give equal results. -/
theorem CutExprDenotes.subst_eq_of_loose_agree {ζ : Sigs}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {e : U32} {r : Expr ζ ps.length k}
    (hd : CutExprDenotes nodes levels ps hnodup e r) :
    ∀ {n : Nat} {σ₁ σ₂ : Subst ζ ps.length k n},
      (∀ i : Fin k, LooseIn nodes e (k - 1 - i.val) → σ₁ i = σ₂ i) →
      r.subst σ₁ = r.subst σ₂ := by
  induction hd with
  | @bound k' e' idx hlt hn =>
    intro n σ₁ σ₂ hagree
    have hidx : k' - 1 - (k' - 1 - idx.val) = idx.val := by omega
    exact hagree ⟨k' - 1 - idx.val, by omega⟩ (by rw [hidx]; exact .bound hn)
  | sort _ _ =>
    intro n σ₁ σ₂ _; rfl
  | @lam k' e' t b t' b' hn _ _ iht ihb =>
    intro n σ₁ σ₂ hagree
    simp only [Expr.subst]
    congr 1
    · exact iht fun i hi => hagree i (.lamDom hn hi)
    · apply ihb
      intro i
      refine Fin.lastCases ?_ ?_ i
      · intro _; simp [Subst.lift]
      · intro j hi
        simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte]
        have hidx : k' - j.val = (k' - 1 - j.val) + 1 := by omega
        have hi' : LooseIn nodes b ((k' - 1 - j.val) + 1) := by
          simpa [Fin.val_castSucc, hidx] using hi
        rw [hagree j (.lamBody hn hi')]
  | @pi k' e' t b t' b' hn _ _ iht ihb =>
    intro n σ₁ σ₂ hagree
    simp only [Expr.subst]
    congr 1
    · exact iht fun i hi => hagree i (.piDom hn hi)
    · apply ihb
      intro i
      refine Fin.lastCases ?_ ?_ i
      · intro _; simp [Subst.lift]
      · intro j hi
        simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte]
        have hidx : k' - j.val = (k' - 1 - j.val) + 1 := by omega
        have hi' : LooseIn nodes b ((k' - 1 - j.val) + 1) := by
          simpa [Fin.val_castSucc, hidx] using hi
        rw [hagree j (.piBody hn hi')]

/-- Metalean helper: `lam` typing inversion with full type equality. -/
theorem defeq_lam_ty_inv {ζ : Sigs} {E : Env ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {t₁ T : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ t₁.lam e' : T) :
    ∃ (l₁ u₁ : Level ℓ) (B : Expr ζ ℓ (n + 1)),
      E[Γ] ⊢ t₁ : .sort l₁ ∧ E[Γ.snoc t₁] ⊢ B : .sort u₁ ∧
      E[Γ.snoc t₁] ⊢ e' : B ∧ E[Γ] ⊢ T ≡ t₁.forallE B typ := by
  obtain ⟨B, hb, hT⟩ := DefeqR.lam_inv h hΓ
  obtain ⟨_, hPi⟩ := hT.right
  obtain ⟨l₁, u₁, hd₁, hB₁, _⟩ := Defeq.forallE_ty_inv hPi
  exact ⟨l₁, u₁, B, hd₁, hB₁, hb, hT⟩

theorem defeq_wkLE_snoc {ζ : Sigs} {E : Env ζ} {ℓ n p : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p) {D : Expr ζ ℓ n} {e B : Expr ζ ℓ (n + 1)}
    (hty : E[Γ.snoc D] ⊢ e : B) :
    E[(Γ ++ Δ).snoc (Expr.wkLE hnp D)] ⊢
      e.rename (Ren.lift fun v => v.castLE hnp) :
      B.rename (Ren.lift fun v => v.castLE hnp) := by
  induction Δ with
  | nil =>
    have hren : (Ren.lift fun v : Var n => v.castLE (Nat.le_refl n)) = Ren.id := by
      funext v; cases v using Fin.lastCases <;> simp [Ren.lift, Ren.id]
    rw [hren, Expr.rename_id, Expr.rename_id]
    simpa [Expr.wkLE_refl] using hty
  | @snoc m Δ t ih =>
    have hle : n ≤ m := Δ.le
    have h1 := Defeq.wkFrom (Γ ++ Δ) (.snoc .nil (Expr.wkLE hle D)) t (ih hle)
    have hren_eq : ∀ (x : Expr ζ ℓ (n + 1)),
        (x.rename (Ren.lift fun v => v.castLE hle)).wkFrom m =
          x.rename (Ren.lift fun v => v.castLE (Nat.le_succ_of_le hle)) := by
      intro x
      rw [Expr.wkFrom, Expr.rename_rename]
      congr 1
      funext v
      cases v using Fin.lastCases with
      | last => simp [Ren.comp, Ren.lift, Ren.wkFrom]
      | cast v =>
        have hlt : v.val < m := Nat.lt_of_lt_of_le v.isLt hle
        simp [Ren.comp, Ren.lift, Ren.wkFrom, hlt]
    rw [hren_eq, hren_eq] at h1
    have hins : (Γ ++ Δ).insert t (.snoc .nil (Expr.wkLE hle D)) =
        (Γ ++ Δ.snoc t).snoc (Expr.wkLE (Nat.le_succ_of_le hle) D) := by
      change ((Γ ++ Δ).snoc t).snoc (Expr.wkLE hle D).wk = _
      rw [Tele.append_snoc, Expr.wk_wkLE]
    rwa [hins] at h1

/-- Typed substitution congruence for `CutExprDenotes` restricted to `LooseIn`. -/
theorem ctx_snoc_append {ζ : Sigs} {ℓ n p : Nat} (Γ : Ctx ζ ℓ 0 n) (D : Expr ζ ℓ n)
    (Δ : Ctx ζ ℓ (n + 1) p) :
    (Γ.snoc D) ++ Δ = Γ ++ (Ctx.snoc .nil D ++ Δ) := by
  induction Δ with
  | nil => rfl
  | snoc Δ' t ih =>
    change ((Γ.snoc D) ++ Δ').snoc t = (Γ ++ (Ctx.snoc .nil D ++ Δ')).snoc t
    rw [ih]

theorem CutExprDenotes.subst_coherent {ζ : Sigs} {E : Env ζ}
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {e : U32} {r : Expr ζ ps.length k}
    (hd : CutExprDenotes nodes levels ps hnodup e r) :
    ∀ {n : Nat} {Γ : Ctx ζ ps.length 0 n} {σ₁ σ₂ : Subst ζ ps.length k n}
      {T₁ T₂ : Expr ζ ps.length n},
      E[Γ] ⊢ ok →
      (∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ps.length n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (i : Var k), LooseIn nodes e (k - 1 - i.val) →
          ∀ (U₁ U₂ : Expr ζ ps.length p),
            E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ i) : U₁ →
            E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ i) : U₂ →
            E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ i) ≡ Expr.wkLE hnp (σ₂ i) : U₁) →
      E[Γ] ⊢ r.subst σ₁ : T₁ →
      E[Γ] ⊢ r.subst σ₂ : T₂ →
      E[Γ] ⊢ r.subst σ₁ ≡ r.subst σ₂ : T₁ := by
  induction hd with
  | @bound k' e' idx hlt hn =>
    intro n Γ σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    have hidx : k' - 1 - (k' - 1 - idx.val) = idx.val := by omega
    have h1 := hσ n (Nat.le_refl n) .nil (by simpa using hΓ) ⟨k' - 1 - idx.val, by omega⟩
      (by rw [hidx]; exact .bound hn) T₁ T₂
      (by simpa [Expr.wkLE_refl] using ht₁) (by simpa [Expr.wkLE_refl] using ht₂)
    simpa [Expr.wkLE_refl] using h1
  | sort _ _ =>
    intro n Γ σ₁ σ₂ T₁ T₂ _ _ ht₁ _
    exact ht₁
  | @lam k' e' t b t' b' hn _ _ iht ihb =>
    intro n Γ σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    simp only [Expr.subst] at ht₁ ht₂ ⊢
    obtain ⟨l₁, u₁, B₁, hd₁, hB₁, hb₁, hT₁⟩ := defeq_lam_ty_inv hΓ ht₁
    obtain ⟨_, _, _, hd₂, _, hb₂, _⟩ := defeq_lam_ty_inv hΓ ht₂
    have hD : E[Γ] ⊢ t'.subst σ₁ ≡ t'.subst σ₂ : .sort l₁ :=
      iht hΓ (fun p hnp Δ hΓΔ i hi => hσ p hnp Δ hΓΔ i (.lamDom hn hi)) hd₁ hd₂
    have hΓ' : E[Γ.snoc (t'.subst σ₁)] ⊢ ok := .snoc hΓ ⟨_, hd₁⟩
    have hb₂' := Defeq.snocConvTy (TypeEq.ofDefEq hD.symm) hb₂
    have hσ' : ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx ζ ps.length (n + 1) p),
        E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ ok →
        ∀ (i : Var (k' + 1)), LooseIn nodes b (k' + 1 - 1 - i.val) →
          ∀ (U₁ U₂ : Expr ζ ps.length p),
            E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) : U₁ →
            E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₂.lift i) : U₂ →
            E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) ≡ Expr.wkLE hnp (σ₂.lift i) : U₁ := by
      intro p hnp Δ hΓΔ i
      refine Fin.lastCases ?_ ?_ i
      · intro _ U₁ U₂ hu₁ _
        simp only [Subst.lift, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hu₁ ⊢
        exact hu₁
      · intro j hi U₁ U₂ hu₁ hu₂
        simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte, Expr.wkLE_wk] at hu₁ hu₂ ⊢
        have hnp0 : n ≤ p := by omega
        have hctx : (Γ.snoc (t'.subst σ₁)) ++ Δ = Γ ++ (Ctx.snoc .nil (t'.subst σ₁) ++ Δ) :=
          ctx_snoc_append Γ _ Δ
        rw [hctx] at hΓΔ hu₁ hu₂ ⊢
        have hj := j.isLt
        have hidx : k' - j.val = (k' - 1 - j.val) + 1 := by omega
        have hi' : LooseIn nodes b ((k' - 1 - j.val) + 1) := by
          simpa [Fin.val_castSucc, hidx] using hi
        exact hσ p hnp0 (Ctx.snoc .nil (t'.subst σ₁) ++ Δ) hΓΔ j (.lamBody hn hi') U₁ U₂ hu₁ hu₂
    have hbEq := ihb hΓ' hσ' hb₁ hb₂'
    exact hT₁.symm.conv (.lamDF hD hB₁ (Defeq.snocConvTy (TypeEq.ofDefEq hD) hB₁) hbEq
      (Defeq.snocConvTy (TypeEq.ofDefEq hD) hbEq))
  | @pi k' e' t b t' b' hn _ _ iht ihb =>
    intro n Γ σ₁ σ₂ T₁ T₂ hΓ hσ ht₁ ht₂
    simp only [Expr.subst] at ht₁ ht₂ ⊢
    obtain ⟨l₁, l₂, hd₁, hb₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
    obtain ⟨_, _, hd₂, hb₂, _⟩ := Defeq.forallE_ty_inv ht₂
    have hD : E[Γ] ⊢ t'.subst σ₁ ≡ t'.subst σ₂ : .sort l₁ :=
      iht hΓ (fun p hnp Δ hΓΔ i hi => hσ p hnp Δ hΓΔ i (.piDom hn hi)) hd₁ hd₂
    have hΓ' : E[Γ.snoc (t'.subst σ₁)] ⊢ ok := .snoc hΓ ⟨_, hd₁⟩
    have hb₂' := Defeq.snocConvTy (TypeEq.ofDefEq hD.symm) hb₂
    have hσ' : ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx ζ ps.length (n + 1) p),
        E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ ok →
        ∀ (i : Var (k' + 1)), LooseIn nodes b (k' + 1 - 1 - i.val) →
          ∀ (U₁ U₂ : Expr ζ ps.length p),
            E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) : U₁ →
            E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₂.lift i) : U₂ →
            E[(Γ.snoc (t'.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) ≡ Expr.wkLE hnp (σ₂.lift i) : U₁ := by
      intro p hnp Δ hΓΔ i
      refine Fin.lastCases ?_ ?_ i
      · intro _ U₁ U₂ hu₁ _
        simp only [Subst.lift, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hu₁ ⊢
        exact hu₁
      · intro j hi U₁ U₂ hu₁ hu₂
        simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte, Expr.wkLE_wk] at hu₁ hu₂ ⊢
        have hnp0 : n ≤ p := by omega
        have hctx : (Γ.snoc (t'.subst σ₁)) ++ Δ = Γ ++ (Ctx.snoc .nil (t'.subst σ₁) ++ Δ) :=
          ctx_snoc_append Γ _ Δ
        rw [hctx] at hΓΔ hu₁ hu₂ ⊢
        have hj := j.isLt
        have hidx : k' - j.val = (k' - 1 - j.val) + 1 := by omega
        have hi' : LooseIn nodes b ((k' - 1 - j.val) + 1) := by
          simpa [Fin.val_castSucc, hidx] using hi
        exact hσ p hnp0 (Ctx.snoc .nil (t'.subst σ₁) ++ Δ) hΓΔ j (.piBody hn hi') U₁ U₂ hu₁ hu₂
    have hbEq := ihb hΓ' hσ' hb₁ hb₂'
    exact hT₁.symm.conv (.forallEDF hD hbEq (Defeq.snocConvTy (TypeEq.ofDefEq hD) hbEq))

/-! ### Generic table invariants, store monotonicity, and environment chains -/

def TableInv {T : Type} (t : Kernel.table.Table T) (P : Array U32 2#usize → T → Prop) : Prop :=
  ∀ s ∈ t.slots.val, s.key ≠ Kernel.table.EMPTY → P s.key s.value

def LossyInv {T : Type} {BITS : U32} (t : Kernel.table.Lossy T BITS) (P : U64 → T → Prop) : Prop :=
  ∀ s ∈ t.slots.val, s.epoch = t.epoch → P s.key s.value

def EnvIndexInv (ei : Kernel.nbe.env_index.EnvIndex) : Prop :=
  (ei.id_mask.bv &&& (ei.id_mask.bv + 1#32)) = 0#32 ∧
  ∀ w ∈ ei.slots.val, w ≠ 0#u32 → (w &&& ei.id_mask) ≠ 0#u32

def ArenaExt {α : Type} (a b : Kernel.verified_arena.Arena α) : Prop :=
  ∀ i x, arenaCell a i = some x → arenaCell b i = some x

structure StoreExtends (s₁ s₂ : Kernel.nbe.Store) : Prop where
  valsLen : s₁.vals.val.length ≤ s₂.vals.val.length
  valsSame : ∀ i (hi : i < s₁.vals.val.length),
    (s₂.vals.val[i]'(Nat.lt_of_lt_of_le hi valsLen)).val = (s₁.vals.val[i]'hi).val
  envsLen : s₁.envs.val.length ≤ s₂.envs.val.length
  envsSame : ∀ i (hi : i < s₁.envs.val.length),
    (s₂.envs.val[i]'(Nat.lt_of_lt_of_le hi envsLen)).parent = (s₁.envs.val[i]'hi).parent ∧
    (s₂.envs.val[i]'(Nat.lt_of_lt_of_le hi envsLen)).value = (s₁.envs.val[i]'hi).value ∧
    (s₂.envs.val[i]'(Nat.lt_of_lt_of_le hi envsLen)).len = (s₁.envs.val[i]'hi).len ∧
    (s₂.envs.val[i]'(Nat.lt_of_lt_of_le hi envsLen)).subst = (s₁.envs.val[i]'hi).subst ∧
    (s₂.envs.val[i]'(Nat.lt_of_lt_of_le hi envsLen)).frame_start = (s₁.envs.val[i]'hi).frame_start ∧
    (s₂.envs.val[i]'(Nat.lt_of_lt_of_le hi envsLen)).base = (s₁.envs.val[i]'hi).base
  uLevelsExt : ArenaExt s₁.u.levels s₂.u.levels

theorem StoreExtends.refl (s : Kernel.nbe.Store) : StoreExtends s s where
  valsLen := Nat.le_refl _
  valsSame _ _ := rfl
  envsLen := Nat.le_refl _
  envsSame _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  uLevelsExt _ _ h := h

theorem StoreExtends.trans {s₁ s₂ s₃ : Kernel.nbe.Store}
    (h₁ : StoreExtends s₁ s₂) (h₂ : StoreExtends s₂ s₃) : StoreExtends s₁ s₃ where
  valsLen := Nat.le_trans h₁.valsLen h₂.valsLen
  valsSame i hi :=
    (h₂.valsSame i (Nat.lt_of_lt_of_le hi h₁.valsLen)).trans (h₁.valsSame i hi)
  envsLen := Nat.le_trans h₁.envsLen h₂.envsLen
  envsSame i hi := by
    have hi₂ := Nat.lt_of_lt_of_le hi h₁.envsLen
    obtain ⟨p1, v1, l1, su1, f1, b1⟩ := h₁.envsSame i hi
    obtain ⟨p2, v2, l2, su2, f2, b2⟩ := h₂.envsSame i hi₂
    exact ⟨p2.trans p1, v2.trans v1, l2.trans l1, su2.trans su1, f2.trans f1, b2.trans b1⟩
  uLevelsExt i x hx := h₂.uLevelsExt i x (h₁.uLevelsExt i x hx)

structure EvalWorld where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  ps : List U32
  hnodup : ps.Nodup
  nodes : Nat → Option Kernel.expr_ast.Node
  srcLevels : Nat → Option Kernel.level_ast.Univ
  srcZeroLevel : srcLevels 0 = some .Zero
  sortLevelsValid : ∀ e l, nodes e = some (.«Sort» l) → ∃ u, UnivDenotes srcLevels ps hnodup l u

inductive ConsChainEnv (envs : List Kernel.nbe.EnvNode) : Kernel.nbe.EnvId → Nat → Prop where
  | root {e : Kernel.nbe.EnvId} (he : e.val < envs.length) :
      (envs[e.val]'he).len = 0#u32 →
      (envs[e.val]'he).subst = Kernel.nbe.NONE →
      (envs[e.val]'he).frame_start = Kernel.nbe.NONE →
      ConsChainEnv envs e 0
  | cons {e : Kernel.nbe.EnvId} {k : Nat} (he : e.val < envs.length) :
      (envs[e.val]'he).len.val = k + 1 →
      (envs[e.val]'he).subst = Kernel.nbe.NONE →
      (envs[e.val]'he).frame_start = Kernel.nbe.NONE →
      (envs[e.val]'he).base.val < envs.length →
      ConsChainEnv envs (envs[e.val]'he).parent k →
      ConsChainEnv envs e (k + 1)

theorem ConsChainEnv.unique_len {envs : List Kernel.nbe.EnvNode} {e : Kernel.nbe.EnvId}
    {k₁ k₂ : Nat} (h₁ : ConsChainEnv envs e k₁) (h₂ : ConsChainEnv envs e k₂) : k₁ = k₂ := by
  cases h₁ with
  | root _ hl₁ _ _ =>
    cases h₂ with
    | root _ _ _ _ => rfl
    | cons _ hl₂ _ _ _ _ => rw [hl₁] at hl₂; simp at hl₂
  | cons _ hl₁ _ _ _ _ =>
    cases h₂ with
    | root _ hl₂ _ _ => rw [hl₂] at hl₁; simp at hl₁
    | cons _ hl₂ _ _ _ _ => omega

inductive EnvChainGet (envs : List Kernel.nbe.EnvNode) : Kernel.nbe.EnvId → Nat → Kernel.nbe.V → Prop where
  | zero {e : Kernel.nbe.EnvId} (he : e.val < envs.length) :
      (envs[e.val]'he).len.val > 0 →
      (envs[e.val]'he).frame_start = Kernel.nbe.NONE →
      EnvChainGet envs e 0 (envs[e.val]'he).value
  | succ {e : Kernel.nbe.EnvId} {i : Nat} {v : Kernel.nbe.V} (he : e.val < envs.length) :
      (envs[e.val]'he).len.val > 0 →
      (envs[e.val]'he).frame_start = Kernel.nbe.NONE →
      EnvChainGet envs (envs[e.val]'he).parent i v →
      EnvChainGet envs e (i + 1) v

theorem EnvChainGet.functional {envs : List Kernel.nbe.EnvNode} {e : Kernel.nbe.EnvId} {i : Nat}
    {v₁ v₂ : Kernel.nbe.V} (h₁ : EnvChainGet envs e i v₁) (h₂ : EnvChainGet envs e i v₂) :
    v₁ = v₂ := by
  induction h₁ with
  | zero _ _ _ => cases h₂; rfl
  | succ _ _ _ _ ih => cases h₂ with | succ _ _ _ h₂' => exact ih h₂'

theorem EnvChainGet.mono {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂)
    {e : Kernel.nbe.EnvId} {i : Nat} {v : Kernel.nbe.V}
    (h : EnvChainGet s₁.envs.val e i v) : EnvChainGet s₂.envs.val e i v := by
  induction h with
  | @zero e' he hpos hfr =>
    have he₂ := Nat.lt_of_lt_of_le he hext.envsLen
    obtain ⟨_, hv, hl, _, hf, _⟩ := hext.envsSame e'.val he
    rw [← hv]
    exact .zero he₂ (by rw [hl]; exact hpos) (hf.trans hfr)
  | @succ e' i' v' he hpos hfr _ ih =>
    have he₂ := Nat.lt_of_lt_of_le he hext.envsLen
    obtain ⟨hp, _, hl, _, hf, _⟩ := hext.envsSame e'.val he
    exact .succ he₂ (by rw [hl]; exact hpos) (hf.trans hfr) (by rw [hp]; exact ih)

theorem ConsChainEnv.mono {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂)
    {e : Kernel.nbe.EnvId} {k : Nat} (h : ConsChainEnv s₁.envs.val e k) :
    ConsChainEnv s₂.envs.val e k := by
  induction h with
  | root he hl hs hf =>
    have he₂ := Nat.lt_of_lt_of_le he hext.envsLen
    obtain ⟨_, _, hl', hs', hf', _⟩ := hext.envsSame _ he
    exact .root he₂ (hl'.trans hl) (hs'.trans hs) (hf'.trans hf)
  | cons he hl hs hf hb _ ih =>
    have he₂ := Nat.lt_of_lt_of_le he hext.envsLen
    obtain ⟨hp', _, hl', hs', hf', hb'⟩ := hext.envsSame _ he
    exact .cons he₂ (by rw [hl']; exact hl) (hs'.trans hs) (hf'.trans hf)
      (by rw [hb']; exact Nat.lt_of_lt_of_le hb hext.envsLen) (by rw [hp']; exact ih)

theorem RawUnivDenotes.mono_ext {a b : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hext : ArenaExt a b) {ps : List U32} {hnodup : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (h : RawUnivDenotes (arenaCell a) ps hnodup l r) :
    RawUnivDenotes (arenaCell b) ps hnodup l r := by
  induction h with
  | zero hl => exact .zero (hext _ _ hl)
  | param hl hi => exact .param (hext _ _ hl) hi
  | succ hl _ ih => exact .succ (hext _ _ hl) ih
  | max hl _ _ iha ihb => exact .max (hext _ _ hl) iha ihb
  | imax hl _ _ iha ihb => exact .imax (hext _ _ hl) iha ihb

theorem UnivDenotes.mono_ext {a b : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hext : ArenaExt a b) {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u : Level ps.length}
    (h : UnivDenotes (arenaCell a) ps hnodup l u) :
    UnivDenotes (arenaCell b) ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr.mono_ext hext, rfl⟩

/-- Topological acyclicity of immutable value/env slots in `s`. -/
def StoreAcyclic (s : Kernel.nbe.Store) : Prop :=
  ∀ (v : Nat) (hv : v < s.vals.val.length),
    match (s.vals.val[v]'hv).val with
    | .Neutral (.Var _ ty) _ => ty.val < v
    | .Pi _ env _ | .Lam _ env _ =>
      ∀ i u, EnvChainGet s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < v
    | .LamType dv env _ =>
      dv.val < v ∧
      ∀ i u, EnvChainGet s.envs.val env i u → u ≠ Kernel.nbe.UNUSED → u.val < v
    | _ => True

/-! ### Representation judgment `RepR` (`ideas/kernel-contract.md:43–48`) -/

inductive RepR (W : EvalWorld) (s : Kernel.nbe.Store) :
    {n : Nat} → Ctx W.ζ W.ps.length 0 n → Kernel.nbe.V → Expr W.ζ W.ps.length n → Prop where
  | sort {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {l : U32}
      {u : Level W.ps.length} (hv : v.val < s.vals.val.length) :
      (s.vals.val[v.val]'hv).val = .«Sort» l →
      UnivDenotes (arenaCell s.u.levels) W.ps W.hnodup l u →
      RepR W s Γ v (.sort u)
  | var {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {lvl : U32} {ty : Kernel.nbe.V}
      (hv : v.val < s.vals.val.length) (hlvl : lvl.val < n) :
      (s.vals.val[v.val]'hv).val = .Neutral (.Var lvl ty) 0#u32 →
      RepR W s Γ ty (Ctx.get ⟨lvl.val, hlvl⟩ Γ) →
      RepR W s Γ v (.var ⟨lvl.val, hlvl⟩)
  | pi {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V}
      {dom body : U32} {env : Kernel.nbe.EnvId}
      {d : Expr W.ζ W.ps.length k} {b : Expr W.ζ W.ps.length (k + 1)}
      {σ : Subst W.ζ W.ps.length k n}
      (hv : v.val < s.vals.val.length) :
      (s.vals.val[v.val]'hv).val = .Pi dom env body →
      ConsChainEnv s.envs.val env k →
      CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom d →
      CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
      (∀ i : Fin k, (LooseIn W.nodes dom (k - 1 - i.val) ∨ LooseIn W.nodes body (k - 1 - i.val + 1)) →
        ∃ u, EnvChainGet s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) →
      (∀ i : Fin k, (LooseIn W.nodes dom (k - 1 - i.val) ∨ LooseIn W.nodes body (k - 1 - i.val + 1)) →
        ∀ u, EnvChainGet s.envs.val env (k - 1 - i.val) u → RepR W s Γ u (σ i)) →
      RepR W s Γ v ((Expr.forallE d b).subst σ)
  | lam {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V}
      {dom body : U32} {env : Kernel.nbe.EnvId}
      {d : Expr W.ζ W.ps.length k} {b : Expr W.ζ W.ps.length (k + 1)}
      {σ : Subst W.ζ W.ps.length k n}
      (hv : v.val < s.vals.val.length) :
      (s.vals.val[v.val]'hv).val = .Lam dom env body →
      ConsChainEnv s.envs.val env k →
      CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup dom d →
      CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
      (∀ i : Fin k, (LooseIn W.nodes dom (k - 1 - i.val) ∨ LooseIn W.nodes body (k - 1 - i.val + 1)) →
        ∃ u, EnvChainGet s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) →
      (∀ i : Fin k, (LooseIn W.nodes dom (k - 1 - i.val) ∨ LooseIn W.nodes body (k - 1 - i.val + 1)) →
        ∀ u, EnvChainGet s.envs.val env (k - 1 - i.val) u → RepR W s Γ u (σ i)) →
      RepR W s Γ v ((Expr.lam d b).subst σ)
  | lamType {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v dv : Kernel.nbe.V}
      {env : Kernel.nbe.EnvId} {body : U32}
      {D : Expr W.ζ W.ps.length n}
      {b : Expr W.ζ W.ps.length (k + 1)} {B : Expr W.ζ W.ps.length (n + 1)}
      {σ : Subst W.ζ W.ps.length k n}
      (hv : v.val < s.vals.val.length) :
      (s.vals.val[v.val]'hv).val = .LamType dv env body →
      ConsChainEnv s.envs.val env k →
      RepR W s Γ dv D →
      CutExprDenotes W.nodes W.srcLevels W.ps W.hnodup body b →
      (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
        ∃ u, EnvChainGet s.envs.val env (k - 1 - i.val) u ∧ u ≠ Kernel.nbe.UNUSED) →
      (∀ i : Fin k, LooseIn W.nodes body (k - 1 - i.val + 1) →
        ∀ u, EnvChainGet s.envs.val env (k - 1 - i.val) u → RepR W s Γ u (σ i)) →
      W.E[Γ.snoc D] ⊢ b.subst σ.lift : B →
      RepR W s Γ v (.forallE D B)

theorem RepR.mono {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂)
    {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {v : Kernel.nbe.V} {r : Expr W.ζ W.ps.length n}
    (h : RepR W s₁ Γ v r) : RepR W s₂ Γ v r := by
  induction h with
  | sort hv hval hu =>
    exact .sort (Nat.lt_of_lt_of_le hv hext.valsLen) ((hext.valsSame _ hv).trans hval)
      (hu.mono_ext hext.uLevelsExt)
  | var hv hlvl hval _ ih =>
    exact .var (Nat.lt_of_lt_of_le hv hext.valsLen) hlvl ((hext.valsSame _ hv).trans hval) ih
  | pi hv hval hch hd hb hex _ ih =>
    refine .pi (Nat.lt_of_lt_of_le hv hext.valsLen) ((hext.valsSame _ hv).trans hval)
      (hch.mono hext) hd hb
      (fun i hi => let ⟨u, hg, hne⟩ := hex i hi; ⟨u, hg.mono hext, hne⟩)
      (fun i hi u hg => ?_)
    obtain ⟨u0, hg0, _⟩ := hex i hi
    have heq := (hg0.mono hext).functional hg
    subst heq; exact ih i hi u0 hg0
  | lam hv hval hch hd hb hex _ ih =>
    refine .lam (Nat.lt_of_lt_of_le hv hext.valsLen) ((hext.valsSame _ hv).trans hval)
      (hch.mono hext) hd hb
      (fun i hi => let ⟨u, hg, hne⟩ := hex i hi; ⟨u, hg.mono hext, hne⟩)
      (fun i hi u hg => ?_)
    obtain ⟨u0, hg0, _⟩ := hex i hi
    have heq := (hg0.mono hext).functional hg
    subst heq; exact ih i hi u0 hg0
  | lamType hv hval hch _ hb hex _ hbody ihd ih =>
    refine .lamType (Nat.lt_of_lt_of_le hv hext.valsLen) ((hext.valsSame _ hv).trans hval)
      (hch.mono hext) ihd hb
      (fun i hi => let ⟨u, hg, hne⟩ := hex i hi; ⟨u, hg.mono hext, hne⟩)
      (fun i hi u hg => ?_) hbody
    obtain ⟨u0, hg0, _⟩ := hex i hi
    have heq := (hg0.mono hext).functional hg
    subst heq; exact ih i hi u0 hg0

theorem RepR.wkLE {W : EvalWorld} {s : Kernel.nbe.Store}
    {n p : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} (hnp : n ≤ p) (Δ : Ctx W.ζ W.ps.length n p)
    {v : Kernel.nbe.V} {r : Expr W.ζ W.ps.length n}
    (h : RepR W s Γ v r) : RepR W s (Γ ++ Δ) v (Expr.wkLE hnp r) := by
  induction h with
  | sort hv hval hu =>
    simpa [Expr.wkLE_sort] using RepR.sort hv hval hu
  | @var Γ' v' lvl ty hv hlvl hval _ ih =>
    have hget : Ctx.get ⟨lvl.val, Nat.lt_of_lt_of_le hlvl hnp⟩ (Γ' ++ Δ) =
        Expr.wkLE hnp (Ctx.get ⟨lvl.val, hlvl⟩ Γ') :=
      Ctx.get_append_wkLE (Γ := Γ') hnp Δ ⟨lvl.val, hlvl⟩
    have hvar : Expr.wkLE hnp (Expr.var ⟨lvl.val, hlvl⟩ : Expr W.ζ W.ps.length n) =
        Expr.var ⟨lvl.val, Nat.lt_of_lt_of_le hlvl hnp⟩ := by
      simp [Expr.wkLE, Expr.rename]
    rw [hvar]
    exact .var hv (Nat.lt_of_lt_of_le hlvl hnp) hval (hget ▸ ih)
  | pi hv hval hch hd hb hex _ ih =>
    simp only [Expr.wkLE_subst]
    exact .pi hv hval hch hd hb hex (fun i hi u hg => ih i hi u hg)
  | lam hv hval hch hd hb hex _ ih =>
    simp only [Expr.wkLE_subst]
    exact .lam hv hval hch hd hb hex (fun i hi u hg => ih i hi u hg)
  | lamType hv hval hch _ hb hex _ hbody ihd ih =>
    simp only [Expr.wkLE_forallE]
    have hty' := defeq_wkLE_snoc hnp Δ hbody
    rw [Expr.wkLE_lift_subst] at hty'
    exact .lamType hv hval hch ihd hb hex (fun i hi u hg => ih i hi u hg) hty'

theorem RepR.wk {W : EvalWorld} {s : Kernel.nbe.Store}
    {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} (T : Expr W.ζ W.ps.length n)
    {v : Kernel.nbe.V} {r : Expr W.ζ W.ps.length n}
    (h : RepR W s Γ v r) : RepR W s (Γ.snoc T) v r.wk := by
  have h1 := RepR.wkLE (Nat.le_succ n) (.snoc .nil T) h
  have hwk : Expr.wkLE (Nat.le_succ n) r = r.wk := by
    have := Expr.wk_wkLE (Nat.le_refl n) r; simpa [Expr.wkLE_refl] using this.symm
  simpa [hwk] using h1

/-- **Lemma 3 (Representation Coherence)**: any two typed representations of the same store
handle `v` in an acyclic store are definitionally equal. -/
theorem RepR.coherent {W : EvalWorld} {s : Kernel.nbe.Store} (hA : StoreAcyclic s) :
    ∀ {v : Kernel.nbe.V} {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n}
      {r₁ r₂ T₁ T₂ : Expr W.ζ W.ps.length n},
      W.E[Γ] ⊢ ok →
      RepR W s Γ v r₁ → RepR W s Γ v r₂ →
      W.E[Γ] ⊢ r₁ : T₁ → W.E[Γ] ⊢ r₂ : T₂ →
      W.E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
  intro v
  induction hvNat : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    intro n Γ r₁ r₂ T₁ T₂ hΓ h₁ h₂ ht₁ ht₂
    subst hvNat
    cases h₁ with
    | sort hv hval hu =>
      cases h₂ with
      | sort _ hval' hu' =>
        rw [hval] at hval'; cases hval'
        rw [UnivDenotes.functional hu hu'] at ht₁ ⊢; exact ht₁
      | var _ _ h _ | pi _ h _ _ _ _ _ | lam _ h _ _ _ _ _ | lamType _ h _ _ _ _ _ _ =>
        rw [hval] at h; cases h
    | var hv hlvl hval _ =>
      cases h₂ with
      | var _ _ hval' _ => rw [hval] at hval'; cases hval'; exact ht₁
      | sort _ h _ | pi _ h _ _ _ _ _ | lam _ h _ _ _ _ _ | lamType _ h _ _ _ _ _ _ =>
        rw [hval] at h; cases h
    | @pi k₁ _ _ dom body env d₁ b₁ σ₁ hv hval hch₁ hd₁ hb₁ hex₁ hsub₁ =>
      cases h₂ with
      | @pi k₂ _ _ _ _ _ d₂ b₂ σ₂ _ hval' hch₂ hd₂ hb₂ hex₂ hsub₂ =>
        rw [hval] at hval'; cases hval'
        have hk := hch₁.unique_len hch₂; subst hk
        have hdEq := CutExprDenotes.functional hd₁ hd₂; subst hdEq
        have hbEq := CutExprDenotes.functional hb₁ hb₂; subst hbEq
        have hdom_ac := hA v.val hv; rw [hval] at hdom_ac
        simp only [Expr.subst] at ht₁ ht₂ ⊢
        obtain ⟨l₁, l₂, hdt₁, hbt₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
        obtain ⟨_, _, hdt₂, hbt₂, _⟩ := Defeq.forallE_ty_inv ht₂
        have hσDom : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx W.ζ W.ps.length n p), W.E[Γ ++ Δ] ⊢ ok →
            ∀ (i : Var k₁), LooseIn W.nodes dom (k₁ - 1 - i.val) →
              ∀ (U₁ U₂ : Expr W.ζ W.ps.length p),
                W.E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ i) : U₁ →
                W.E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ i) : U₂ →
                W.E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ i) ≡ Expr.wkLE hnp (σ₂ i) : U₁ := by
          intro p hnp Δ hΓΔ i hi U₁ U₂ hu₁ hu₂
          obtain ⟨u₁, hg₁, hne₁⟩ := hex₁ i (Or.inl hi)
          exact ih u₁.val (hdom_ac _ u₁ hg₁ hne₁) rfl hΓΔ
            ((hsub₁ i (Or.inl hi) u₁ hg₁).wkLE hnp Δ)
            ((hsub₂ i (Or.inl hi) u₁ hg₁).wkLE hnp Δ) hu₁ hu₂
        have hD : W.E[Γ] ⊢ d₁.subst σ₁ ≡ d₁.subst σ₂ : .sort l₁ :=
          hd₁.subst_coherent hΓ hσDom hdt₁ hdt₂
        have hΓ' : W.E[Γ.snoc (d₁.subst σ₁)] ⊢ ok := .snoc hΓ ⟨_, hdt₁⟩
        have hbt₂' := Defeq.snocConvTy (TypeEq.ofDefEq hD.symm) hbt₂
        have hσBody : ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx W.ζ W.ps.length (n + 1) p),
            W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ ok →
            ∀ (i : Var (k₁ + 1)), LooseIn W.nodes body (k₁ + 1 - 1 - i.val) →
              ∀ (U₁ U₂ : Expr W.ζ W.ps.length p),
                W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) : U₁ →
                W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₂.lift i) : U₂ →
                W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) ≡ Expr.wkLE hnp (σ₂.lift i) : U₁ := by
          intro p hnp Δ hΓΔ i
          refine Fin.lastCases ?_ ?_ i
          · intro _ U₁ U₂ hu₁ _
            simp only [Subst.lift, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hu₁ ⊢; exact hu₁
          · intro j hi U₁ U₂ hu₁ hu₂
            simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte, Expr.wkLE_wk] at hu₁ hu₂ ⊢
            have hnp0 : n ≤ p := by omega
            have hctx : (Γ.snoc (d₁.subst σ₁)) ++ Δ = Γ ++ (Ctx.snoc .nil (d₁.subst σ₁) ++ Δ) :=
              ctx_snoc_append Γ _ Δ
            rw [hctx] at hΓΔ hu₁ hu₂ ⊢
            have hj := j.isLt
            have hidx : k₁ - j.val = (k₁ - 1 - j.val) + 1 := by omega
            have hi' : LooseIn W.nodes body ((k₁ - 1 - j.val) + 1) := by
              simpa [Fin.val_castSucc, hidx] using hi
            obtain ⟨u₁, hg₁, hne₁⟩ := hex₁ j (Or.inr hi')
            exact ih u₁.val (hdom_ac _ u₁ hg₁ hne₁) rfl hΓΔ
              ((hsub₁ j (Or.inr hi') u₁ hg₁).wkLE hnp0 (Ctx.snoc .nil (d₁.subst σ₁) ++ Δ))
              ((hsub₂ j (Or.inr hi') u₁ hg₁).wkLE hnp0 (Ctx.snoc .nil (d₁.subst σ₁) ++ Δ)) hu₁ hu₂
        have hB := hb₁.subst_coherent hΓ' hσBody hbt₁ hbt₂'
        exact hT₁.symm.conv (.forallEDF hD hB (Defeq.snocConvTy (TypeEq.ofDefEq hD) hB))
      | sort _ h _ | var _ _ h _ | lam _ h _ _ _ _ _ | lamType _ h _ _ _ _ _ _ =>
        rw [hval] at h; cases h
    | @lam k₁ _ _ dom body env d₁ b₁ σ₁ hv hval hch₁ hd₁ hb₁ hex₁ hsub₁ =>
      cases h₂ with
      | @lam k₂ _ _ _ _ _ d₂ b₂ σ₂ _ hval' hch₂ hd₂ hb₂ hex₂ hsub₂ =>
        rw [hval] at hval'; cases hval'
        have hk := hch₁.unique_len hch₂; subst hk
        have hdEq := CutExprDenotes.functional hd₁ hd₂; subst hdEq
        have hbEq := CutExprDenotes.functional hb₁ hb₂; subst hbEq
        have hdom_ac := hA v.val hv; rw [hval] at hdom_ac
        simp only [Expr.subst] at ht₁ ht₂ ⊢
        obtain ⟨l₁, u₁, B₁, hdt₁, hB₁, hbt₁, hT₁⟩ := defeq_lam_ty_inv hΓ ht₁
        obtain ⟨_, _, _, hdt₂, _, hbt₂, _⟩ := defeq_lam_ty_inv hΓ ht₂
        have hσDom : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx W.ζ W.ps.length n p), W.E[Γ ++ Δ] ⊢ ok →
            ∀ (i : Var k₁), LooseIn W.nodes dom (k₁ - 1 - i.val) →
              ∀ (U₁ U₂ : Expr W.ζ W.ps.length p),
                W.E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ i) : U₁ →
                W.E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₂ i) : U₂ →
                W.E[Γ ++ Δ] ⊢ Expr.wkLE hnp (σ₁ i) ≡ Expr.wkLE hnp (σ₂ i) : U₁ := by
          intro p hnp Δ hΓΔ i hi U₁ U₂ hu₁ hu₂
          obtain ⟨u₁, hg₁, hne₁⟩ := hex₁ i (Or.inl hi)
          exact ih u₁.val (hdom_ac _ u₁ hg₁ hne₁) rfl hΓΔ
            ((hsub₁ i (Or.inl hi) u₁ hg₁).wkLE hnp Δ)
            ((hsub₂ i (Or.inl hi) u₁ hg₁).wkLE hnp Δ) hu₁ hu₂
        have hD : W.E[Γ] ⊢ d₁.subst σ₁ ≡ d₁.subst σ₂ : .sort l₁ :=
          hd₁.subst_coherent hΓ hσDom hdt₁ hdt₂
        have hΓ' : W.E[Γ.snoc (d₁.subst σ₁)] ⊢ ok := .snoc hΓ ⟨_, hdt₁⟩
        have hbt₂' := Defeq.snocConvTy (TypeEq.ofDefEq hD.symm) hbt₂
        have hσBody : ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx W.ζ W.ps.length (n + 1) p),
            W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ ok →
            ∀ (i : Var (k₁ + 1)), LooseIn W.nodes body (k₁ + 1 - 1 - i.val) →
              ∀ (U₁ U₂ : Expr W.ζ W.ps.length p),
                W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) : U₁ →
                W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₂.lift i) : U₂ →
                W.E[(Γ.snoc (d₁.subst σ₁)) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) ≡ Expr.wkLE hnp (σ₂.lift i) : U₁ := by
          intro p hnp Δ hΓΔ i
          refine Fin.lastCases ?_ ?_ i
          · intro _ U₁ U₂ hu₁ _
            simp only [Subst.lift, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hu₁ ⊢; exact hu₁
          · intro j hi U₁ U₂ hu₁ hu₂
            simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte, Expr.wkLE_wk] at hu₁ hu₂ ⊢
            have hnp0 : n ≤ p := by omega
            have hctx : (Γ.snoc (d₁.subst σ₁)) ++ Δ = Γ ++ (Ctx.snoc .nil (d₁.subst σ₁) ++ Δ) :=
              ctx_snoc_append Γ _ Δ
            rw [hctx] at hΓΔ hu₁ hu₂ ⊢
            have hj := j.isLt
            have hidx : k₁ - j.val = (k₁ - 1 - j.val) + 1 := by omega
            have hi' : LooseIn W.nodes body ((k₁ - 1 - j.val) + 1) := by
              simpa [Fin.val_castSucc, hidx] using hi
            obtain ⟨u₁, hg₁, hne₁⟩ := hex₁ j (Or.inr hi')
            exact ih u₁.val (hdom_ac _ u₁ hg₁ hne₁) rfl hΓΔ
              ((hsub₁ j (Or.inr hi') u₁ hg₁).wkLE hnp0 (Ctx.snoc .nil (d₁.subst σ₁) ++ Δ))
              ((hsub₂ j (Or.inr hi') u₁ hg₁).wkLE hnp0 (Ctx.snoc .nil (d₁.subst σ₁) ++ Δ)) hu₁ hu₂
        have hB := hb₁.subst_coherent hΓ' hσBody hbt₁ hbt₂'
        exact hT₁.symm.conv (.lamDF hD hB₁ (Defeq.snocConvTy (TypeEq.ofDefEq hD) hB₁) hB
          (Defeq.snocConvTy (TypeEq.ofDefEq hD) hB))
      | sort _ h _ | var _ _ h _ | pi _ h _ _ _ _ _ | lamType _ h _ _ _ _ _ _ =>
        rw [hval] at h; cases h
    | @lamType k₁ _ _ dv env body D₁ b₁ B₁ σ₁ hv hval hch₁ hd₁ hb₁ hex₁ hsub₁ hty₁ =>
      cases h₂ with
      | @lamType k₂ _ _ _ _ _ D₂ b₂ B₂ σ₂ _ hval' hch₂ hd₂ hb₂ hex₂ hsub₂ hty₂ =>
        rw [hval] at hval'; cases hval'
        have hk := hch₁.unique_len hch₂; subst hk
        have hbEq := CutExprDenotes.functional hb₁ hb₂; subst hbEq
        have hlt_ac := hA v.val hv; rw [hval] at hlt_ac
        obtain ⟨l₁, u₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
        obtain ⟨_, _, hD₂, _, _⟩ := Defeq.forallE_ty_inv ht₂
        have hD : W.E[Γ] ⊢ D₁ ≡ D₂ : .sort l₁ :=
          ih dv.val hlt_ac.1 rfl hΓ hd₁ hd₂ hD₁ hD₂
        have hΓ' : W.E[Γ.snoc D₁] ⊢ ok := .snoc hΓ ⟨_, hD₁⟩
        have hty₂' := Defeq.snocConvTy (TypeEq.ofDefEq hD.symm) hty₂
        have hσBody : ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx W.ζ W.ps.length (n + 1) p),
            W.E[(Γ.snoc D₁) ++ Δ] ⊢ ok →
            ∀ (i : Var (k₁ + 1)), LooseIn W.nodes body (k₁ + 1 - 1 - i.val) →
              ∀ (U₁ U₂ : Expr W.ζ W.ps.length p),
                W.E[(Γ.snoc D₁) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) : U₁ →
                W.E[(Γ.snoc D₁) ++ Δ] ⊢ Expr.wkLE hnp (σ₂.lift i) : U₂ →
                W.E[(Γ.snoc D₁) ++ Δ] ⊢ Expr.wkLE hnp (σ₁.lift i) ≡ Expr.wkLE hnp (σ₂.lift i) : U₁ := by
          intro p hnp Δ hΓΔ i
          refine Fin.lastCases ?_ ?_ i
          · intro _ U₁ U₂ hu₁ _
            simp only [Subst.lift, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hu₁ ⊢; exact hu₁
          · intro j hi U₁ U₂ hu₁ hu₂
            simp only [Subst.lift, Fin.val_castSucc, j.isLt, ↓reduceDIte, Expr.wkLE_wk] at hu₁ hu₂ ⊢
            have hnp0 : n ≤ p := by omega
            have hctx : (Γ.snoc D₁) ++ Δ = Γ ++ (Ctx.snoc .nil D₁ ++ Δ) :=
              ctx_snoc_append Γ _ Δ
            rw [hctx] at hΓΔ hu₁ hu₂ ⊢
            have hj := j.isLt
            have hidx : k₁ - j.val = (k₁ - 1 - j.val) + 1 := by omega
            have hi' : LooseIn W.nodes body ((k₁ - 1 - j.val) + 1) := by
              simpa [Fin.val_castSucc, hidx] using hi
            obtain ⟨u₁, hg₁, hne₁⟩ := hex₁ j hi'
            exact ih u₁.val (hlt_ac.2 _ u₁ hg₁ hne₁) rfl hΓΔ
              ((hsub₁ j hi' u₁ hg₁).wkLE hnp0 (Ctx.snoc .nil D₁ ++ Δ))
              ((hsub₂ j hi' u₁ hg₁).wkLE hnp0 (Ctx.snoc .nil D₁ ++ Δ)) hu₁ hu₂
        have hbodyEq := hb₁.subst_coherent hΓ' hσBody hty₁ hty₂'
        have hBtyEq := Defeq.uniqTy W.hE hΓ' hbodyEq.right hty₂'
        obtain ⟨u, hB⟩ := hBtyEq.sort_uniq W.hE hΓ'
        have hu := TypeEq.sort_inj W.hE hΓ' (Defeq.uniqTy W.hE hΓ' hB.left hB₁)
        subst hu
        exact hT₁.symm.conv (.forallEDF hD hB (Defeq.snocConvTy (TypeEq.ofDefEq hD) hB))
      | sort _ h _ | var _ _ h _ | pi _ h _ _ _ _ _ | lam _ h _ _ _ _ _ =>
        rw [hval] at h; cases h

/-- **Lemma 1 (`StrongConvPost`, `ideas/kernel-refinement.md:161`)**:
conversion postcondition strong enough to be monotone under store extension and self-sustaining
across `s.equal` caching/backfilling. -/
def StrongConvPost (W : EvalWorld) (s : Kernel.nbe.Store) (x y : Kernel.nbe.V) : Prop :=
  ∀ {s' : Kernel.nbe.Store}, StoreExtends s s' →
    ∀ {n : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {a b A B : Expr W.ζ W.ps.length n},
      W.E[Γ] ⊢ ok →
      RepR W s' Γ x a → RepR W s' Γ y b →
      W.E[Γ] ⊢ a : A → W.E[Γ] ⊢ b : B →
      W.E[Γ] ⊢ a ≡ b : A

theorem StrongConvPost.mono {W : EvalWorld} {s₁ s₂ : Kernel.nbe.Store} (hext : StoreExtends s₁ s₂)
    {x y : Kernel.nbe.V} (h : StrongConvPost W s₁ x y) : StrongConvPost W s₂ x y :=
  fun hext' => h (hext.trans hext')

theorem StrongConvPost.refl {W : EvalWorld} {s : Kernel.nbe.Store}
    (hA : ∀ s', StoreExtends s s' → StoreAcyclic s') (x : Kernel.nbe.V) :
    StrongConvPost W s x x :=
  fun {_} hext {_ _ _ _ _ _} hΓ ha hb ht₁ ht₂ => RepR.coherent (hA _ hext) hΓ ha hb ht₁ ht₂

theorem StrongConvPost.symm {W : EvalWorld} {s : Kernel.nbe.Store}
    {x y : Kernel.nbe.V} (h : StrongConvPost W s x y) : StrongConvPost W s y x := by
  intro s' hext n Γ a b A B hΓ ha hb ht₁ ht₂
  have hba := h hext hΓ hb ha ht₂ ht₁
  have hteq := Defeq.uniqTy W.hE hΓ hba.right ht₁
  exact hteq.conv hba.symm

end Probe
