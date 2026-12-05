module

public import SessionTheory.Inductive.Slots
public import SessionTheory.Inductive.TeleApps
public import SessionTheory.Inductive.HeadSubst

@[expose] public section

/-!
# Judgments of a Stage Read in the Predecessor (L1)

A judgment of the extension `E₀.snoc (.inductive I)` at a rule set allowing only formation rules at the new
head reads, behind a slot context typing the slots of its formation instances, as a judgment of `E₀`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat}

/-- The head specification of a slot's role in the extension. -/
def slotSpec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Slot ι ℓ → HeadSpec (ζ₀.snoc (.inductive ι)) ℓ
  | .fam s ls => indHeadSpec (E₀.snoc (.inductive I)) .here s ls
  | .ctor s c ls => canonCtorHeadSpec (E₀.snoc (.inductive I)) .here s c ls
  | .recr s ls l => recrHeadSpec (E₀.snoc (.inductive I)) .here s ls l

/-- A slot term typed in the slot context at the reading of its role's head type. -/
def SlotOK (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N)
    (sl : Slot ι ℓ → Expr ζ₀ ℓ N) (x : Slot ι ℓ) : Prop :=
  E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢ ok ∧
  E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢
    slotInterp Level.param sl (slotSpec E₀ I x).ret typ ∧
  E₀[Ω] ⊢ sl x : (slotInterpCtx Level.param sl (slotSpec E₀ I x).tele).pi
    (slotInterp Level.param sl (slotSpec E₀ I x).ret)

/-- A slot whose formation rule the rule set allows at the new head. -/
def Permitted (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) (I : Inductive ζ₀ ι) : Slot ι ℓ → Prop
  | .fam _ _ => K.allow .here .indDF
  | .ctor _ _ _ => K.allow .here .ctorDF
  | .recr _ ls l => K.allow .here .recrDF ∧ I.RecAllowed ls l

/-- The reading of a judgment behind any slot context that types the slots of `S`. -/
def SlotsBody (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (S : Finset (Slot ι ℓ)) {n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∀ {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N),
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok → (∀ x ∈ S, SlotOK E₀ I Ω sl x) →
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl e₁ ≡ slotInterp Level.param sl e₂ :
      slotInterp Level.param sl t

theorem SlotsBody.mono {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {S S' : Finset (Slot ι ℓ)} {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hS : S ⊆ S') (h : SlotsBody E₀ I S Γ e₁ e₂ t) : SlotsBody E₀ I S' Γ e₁ e₂ t :=
  fun Ω sl hΓ hsl => h Ω sl hΓ fun x hx => hsl x (hS hx)

/-- A judgment of the extension with a finite set of permitted slots behind which it reads in `E₀`. -/
def SlotsSound (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) {n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ SlotsBody E₀ I S Γ e₁ e₂ t

open Classical in
theorem slotsSound_family {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    {α : Type} [Finite α] {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : α → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : ∀ a, SlotsSound E₀ I K Γ (e₁ a) (e₂ a) (t a)) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ ∀ a, SlotsBody E₀ I S Γ (e₁ a) (e₂ a) (t a) := by
  have := Fintype.ofFinite α
  choose S hP hB using h
  refine ⟨Finset.univ.biUnion S, fun x hx => ?_, fun a => SlotsBody.mono ?_ (hB a)⟩
  · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hx
    exact hP a x ha
  · exact Finset.subset_biUnion_of_mem S (Finset.mem_univ a)

variable {N : Nat} (sl : Slot ι ℓ → Expr ζ₀ ℓ N)

theorem slotSubst_inst {n : Nat} (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotSubst Level.param sl (Subst.id.extend a) = Subst.id.extend (slotInterp Level.param sl a) := by
  funext v
  by_cases h : v.val < N + n
  · have hv : v = Fin.castSucc ⟨v.val, h⟩ := Fin.ext rfl
    rw [hv, Subst.extend_castSucc]
    simp only [slotSubst, Fin.val_castSucc]
    split
    · rfl
    · rename_i h'
      rw [show (⟨v.val - N, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨v.val - N, by omega⟩ from Fin.ext rfl,
        Subst.extend_castSucc]
      simp only [Subst.id, slotInterp]
      congr 1
      apply Fin.ext
      simp
      omega
  · have hv : v = Fin.last (N + n) := Fin.ext (by simp; omega)
    rw [hv, Subst.extend_last]
    simp only [slotSubst, Fin.val_last]
    rw [dite_cond_eq_false (by simp), show (⟨N + n - N, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp),
      Subst.extend_last]

theorem slotInterp_inst {n : Nat} (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1))
    (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (e'.inst a) = (slotInterp Level.param sl e').inst (slotInterp Level.param sl a) := by
  rw [Expr.inst, slotInterp_subst, slotSubst_inst]
  rfl

theorem slotInterp_var_last {n : Nat} :
    slotInterp Level.param sl (.var (Fin.last n) : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)) =
      .var (Fin.last (N + n)) := by
  simp only [slotInterp]
  congr 1

open Classical in
/-- **L1 (`slots_sound`).** -/
theorem slots_sound {E₀ : Env ζ₀} (hE₀ : EnvWF E₀) {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hK : ∀ k, K.allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF)
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) : SlotsSound E₀ I K Γ e₁ e₂ t := by
  induction h with
  | var _ ih =>
    obtain ⟨S, hP, hB⟩ := ih
    refine ⟨S, hP, fun Ω sl hΓ hsl => ?_⟩
    have h := hB Ω sl hΓ hsl
    rw [← slotInterpCtx_get] at h ⊢
    exact .var h
  | symm _ ih =>
    obtain ⟨S, hP, hB⟩ := ih
    exact ⟨S, hP, fun Ω sl hΓ hsl => (hB Ω sl hΓ hsl).symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hP₁, hB₁⟩ := ih₁
    obtain ⟨S₂, hP₂, hB₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun x hx => (Finset.mem_union.mp hx).elim (hP₁ x) (hP₂ x), fun Ω sl hΓ hsl => ?_⟩
    exact (hB₁ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_left _ hx)).trans
      (hB₂ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_right _ hx))
  | sortDF =>
    refine ⟨∅, by simp, fun Ω sl _ _ => ?_⟩
    simp only [slotInterp, Level.inst_id]
    exact .sortDF
  | _ => sorry

end Leap.SessionTheory
