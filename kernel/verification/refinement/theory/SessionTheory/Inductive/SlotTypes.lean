module

public import SessionTheory.Inductive.Slots

@[expose] public section

/-!
# Readings That Depend Only on Family Slots

An expression of the extension with no constructor or recursor node at the new head
(`Expr.NoSelfCtorRecr`) reads the same behind two slot assignments that agree on family slots up to a
renaming of the slot context (`slotInterp_agree`).
-/

namespace Leap.SessionTheory

open Metalean

variable {ζ₀ : Sigs} {ι : IndSig}

theorem Expr.NoSelfCtorRecr.subst {ζ : Sigs} {ℓ m n : Nat} {σ : Subst (ζ.snoc (.inductive ι)) ℓ m n}
    (hσ : ∀ v, (σ v).NoSelfCtorRecr) {e : Expr (ζ.snoc (.inductive ι)) ℓ m} (h : e.NoSelfCtorRecr) :
    (e.subst σ).NoSelfCtorRecr := by
  induction e generalizing n with
  | var v => exact hσ v
  | sort | const => trivial
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact False.elim h
    | there _ => exact ⟨fun i => ihps i hσ (h.1 i), fun i => ihf i hσ (h.2.1 i), fun i => ihr i hσ (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here => exact False.elim h
    | there _ =>
      exact ⟨fun i => ihps i hσ (h.1 i), fun t => ihms t hσ (h.2.1 t),
        fun t c => ihmins t c hσ (h.2.2.1 t c), fun i => ihis i hσ (h.2.2.2.1 i), ihmaj hσ h.2.2.2.2⟩
  | ind _ _ _ _ _ ihps ihis => exact ⟨fun i => ihps i hσ (h.1 i), fun i => ihis i hσ (h.2 i)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα hσ h.1, ihr hσ h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα hσ h.1, ihr hσ h.2.1, iha hσ h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα hσ h.1, ihr hσ h.2.1, ihβ hσ h.2.2.1, ihf hσ h.2.2.2.1, ihh hσ h.2.2.2.2.1, iha hσ h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα hσ h.1, ihr hσ h.2.1, ihβ hσ h.2.2.1, ihf hσ h.2.2.2.1, iha hσ h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ hσ h.1, ih₂ hσ h.2⟩
  | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ =>
    refine ⟨ih₁ hσ h.1, ih₂ (fun v => ?_) h.2⟩
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift]; trivial
    · simp only [Subst.lift_castSucc]; exact (hσ w).rename _
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨ih₁ hσ h.1, ih₂ hσ h.2.1, ih₃ (fun v => ?_) h.2.2⟩
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift]; trivial
    · simp only [Subst.lift_castSucc]; exact (hσ w).rename _

/-- A head renaming of the extension that fixes the new head and keeps older heads older. -/
theorem Expr.NoSelfCtorRecr.mapHead_fixHere {ζ₁ ζ₂ : Sigs} {ℓ n : Nat}
    (r : HeadRen (ζ₁.snoc (.inductive ι)) (ζ₂.snoc (.inductive ι)))
    (hthere : ∀ {sig : Sig} (η : Head ζ₁ sig), ∃ η' : Head ζ₂ sig, r.apply (.there η) = .there η')
    {e : Expr (ζ₁.snoc (.inductive ι)) ℓ n} (h : e.NoSelfCtorRecr) : (e.mapHead r).NoSelfCtorRecr := by
  induction e with
  | ctor η _ _ _ _ _ _ ihps ihf ihr =>
    cases η with
    | here => exact False.elim h
    | there η' =>
      obtain ⟨η'', hη⟩ := hthere η'
      simp only [Expr.mapHead, hη]
      exact ⟨fun i => ihps i (h.1 i), fun i => ihf i (h.2.1 i), fun i => ihr i (h.2.2 i)⟩
  | recr η _ _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here => exact False.elim h
    | there η' =>
      obtain ⟨η'', hη⟩ := hthere η'
      simp only [Expr.mapHead, hη]
      exact ⟨fun i => ihps i (h.1 i), fun t => ihms t (h.2.1 t),
        fun t c => ihmins t c (h.2.2.1 t c), fun i => ihis i (h.2.2.2.1 i), ihmaj h.2.2.2.2⟩
  | var | sort | const => trivial
  | ind _ _ _ _ _ ihps ihis => exact ⟨fun i => ihps i (h.1 i), fun i => ihis i (h.2 i)⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα h.1, ihr h.2⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα h.1, ihr h.2.1, iha h.2.2⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, ihh h.2.2.2.2.1, iha h.2.2.2.2.2⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    exact ⟨ihα h.1, ihr h.2.1, ihβ h.2.2.1, ihf h.2.2.2.1, iha h.2.2.2.2⟩
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩

section Agree

variable {ℓ' ℓ N₁ N₂ : Nat} (lv : Param ℓ' → Level ℓ)

/-- Rename the slot context and keep the local variables after it. -/
def prefRen (ρ : Ren N₁ N₂) (n : Nat) : Ren (N₁ + n) (N₂ + n) := fun v =>
  if h : v.val < N₁ then ⟨(ρ ⟨v.val, h⟩).val, by have := (ρ ⟨v.val, h⟩).isLt; omega⟩
  else ⟨N₂ + (v.val - N₁), by omega⟩

theorem prefRen_natAdd (ρ : Ren N₁ N₂) {n : Nat} (v : Var n) :
    prefRen ρ n (Fin.natAdd N₁ v) = Fin.natAdd N₂ v := by
  apply Fin.ext
  simp [prefRen]

theorem prefRen_lift (ρ : Ren N₁ N₂) {n : Nat} : prefRen ρ (n + 1) = (prefRen ρ n).lift := by
  funext v
  apply Fin.ext
  simp only [prefRen, Ren.lift]
  by_cases h₁ : v.val < N₁
  · simp [h₁, show v.val < N₁ + n by omega]
  · by_cases h₂ : v.val < N₁ + n
    · simp [h₁, h₂]
    · simp [h₁, h₂]; omega

theorem wkN_rename_prefRen (ρ : Ren N₁ N₂) {n : Nat} (e : Expr ζ₀ ℓ N₁) :
    (e.wkN n).rename (prefRen ρ n) = (e.rename ρ).wkN n := by
  rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename]
  congr 1
  funext v
  apply Fin.ext
  simp [prefRen, Ren.comp, Ren.wkN]

/-- Two slot assignments agreeing on family slots up to a renaming of the slot context read an
expression without constructor or recursor nodes at the new head alike, up to that renaming. -/
theorem slotInterp_agree (ρ : Ren N₁ N₂) (sl₁ : Slot ι ℓ → Expr ζ₀ ℓ N₁) (sl₂ : Slot ι ℓ → Expr ζ₀ ℓ N₂)
    (hfam : ∀ s us, sl₂ (.fam s us) = (sl₁ (.fam s us)).rename ρ) {n : Nat}
    {e : Expr (ζ₀.snoc (.inductive ι)) ℓ' n} (h : e.NoSelfCtorRecr) :
    slotInterp lv sl₂ e = (slotInterp lv sl₁ e).rename (prefRen ρ n) :=
  match e with
  | .var v => by
    change Expr.var (Fin.natAdd N₂ v) = Expr.var (prefRen ρ n (Fin.natAdd N₁ v))
    exact congrArg Expr.var (prefRen_natAdd ρ v).symm
  | .sort _ => rfl
  | .const (.there _) _ => rfl
  | .ind .here s us ps is => by
    change ((sl₂ (.fam s us{lv})).wkN n).apps
        (Fin.append (fun p => slotInterp lv sl₂ (ps p)) (fun i => slotInterp lv sl₂ (is i))) =
      (((sl₁ (.fam s us{lv})).wkN n).apps
        (Fin.append (fun p => slotInterp lv sl₁ (ps p)) (fun i => slotInterp lv sl₁ (is i)))).rename
          (prefRen ρ n)
    rw [rename_apps, wkN_rename_prefRen, hfam]
    congr 1
    funext i
    refine Fin.addCases (fun p => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact slotInterp_agree ρ sl₁ sl₂ hfam (h.1 p)
    · rw [Fin.append_right, Fin.append_right]
      exact slotInterp_agree ρ sl₁ sl₂ hfam (h.2 j)
  | .ind (.there η) s us ps is => by
    change Expr.ind η s us{lv}
        (fun p => slotInterp lv sl₂ (ps p))
        (fun i => slotInterp lv sl₂ (is i)) =
      Expr.ind η s us{lv}
        (fun p => (slotInterp lv sl₁ (ps p)).rename (prefRen ρ n))
        (fun i => (slotInterp lv sl₁ (is i)).rename (prefRen ρ n))
    rw [funext fun p => slotInterp_agree ρ sl₁ sl₂ hfam (h.1 p),
      funext fun i => slotInterp_agree ρ sl₁ sl₂ hfam (h.2 i)]
  | .ctor .here .. => False.elim h
  | .ctor (.there η) s c us ps fds recFds => by
    change Expr.ctor η s c us{lv}
        (fun p => slotInterp lv sl₂ (ps p))
        (fun f => slotInterp lv sl₂ (fds f))
        (fun r => slotInterp lv sl₂ (recFds r)) =
      Expr.ctor η s c us{lv}
        (fun p => (slotInterp lv sl₁ (ps p)).rename (prefRen ρ n))
        (fun f => (slotInterp lv sl₁ (fds f)).rename (prefRen ρ n))
        (fun r => (slotInterp lv sl₁ (recFds r)).rename (prefRen ρ n))
    rw [funext fun p => slotInterp_agree ρ sl₁ sl₂ hfam (h.1 p),
      funext fun f => slotInterp_agree ρ sl₁ sl₂ hfam (h.2.1 f),
      funext fun r => slotInterp_agree ρ sl₁ sl₂ hfam (h.2.2 r)]
  | .recr .here .. => False.elim h
  | .recr (.there η) s us l ps ms mins is maj => by
    change Expr.recr η s us{lv} l{lv}
        (fun p => slotInterp lv sl₂ (ps p))
        (fun t => slotInterp lv sl₂ (ms t))
        (fun t c => slotInterp lv sl₂ (mins t c))
        (fun i => slotInterp lv sl₂ (is i))
        (slotInterp lv sl₂ maj) =
      Expr.recr η s us{lv} l{lv}
        (fun p => (slotInterp lv sl₁ (ps p)).rename (prefRen ρ n))
        (fun t => (slotInterp lv sl₁ (ms t)).rename (prefRen ρ n))
        (fun t c => (slotInterp lv sl₁ (mins t c)).rename (prefRen ρ n))
        (fun i => (slotInterp lv sl₁ (is i)).rename (prefRen ρ n))
        ((slotInterp lv sl₁ maj).rename (prefRen ρ n))
    rw [funext fun p => slotInterp_agree ρ sl₁ sl₂ hfam (h.1 p),
      funext fun t => slotInterp_agree ρ sl₁ sl₂ hfam (h.2.1 t),
      funext fun t => funext fun c => slotInterp_agree ρ sl₁ sl₂ hfam (h.2.2.1 t c),
      funext fun i => slotInterp_agree ρ sl₁ sl₂ hfam (h.2.2.2.1 i),
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.2.2]
  | .quot (.there η) l α r => by
    change Expr.quot η l{lv} (slotInterp lv sl₂ α) (slotInterp lv sl₂ r) =
      Expr.quot η l{lv} ((slotInterp lv sl₁ α).rename (prefRen ρ n)) ((slotInterp lv sl₁ r).rename (prefRen ρ n))
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2]
  | .quotMk (.there η) l α r a => by
    change Expr.quotMk η l{lv} (slotInterp lv sl₂ α) (slotInterp lv sl₂ r) (slotInterp lv sl₂ a) =
      Expr.quotMk η l{lv} ((slotInterp lv sl₁ α).rename (prefRen ρ n))
        ((slotInterp lv sl₁ r).rename (prefRen ρ n)) ((slotInterp lv sl₁ a).rename (prefRen ρ n))
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.1,
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2]
  | .quotLift (.there η) l₁ l₂ α r β f hh a => by
    change Expr.quotLift η l₁{lv} l₂{lv} (slotInterp lv sl₂ α) (slotInterp lv sl₂ r)
        (slotInterp lv sl₂ β) (slotInterp lv sl₂ f) (slotInterp lv sl₂ hh) (slotInterp lv sl₂ a) =
      Expr.quotLift η l₁{lv} l₂{lv} ((slotInterp lv sl₁ α).rename (prefRen ρ n))
        ((slotInterp lv sl₁ r).rename (prefRen ρ n)) ((slotInterp lv sl₁ β).rename (prefRen ρ n))
        ((slotInterp lv sl₁ f).rename (prefRen ρ n)) ((slotInterp lv sl₁ hh).rename (prefRen ρ n))
        ((slotInterp lv sl₁ a).rename (prefRen ρ n))
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.1,
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.2.1,
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.2.2.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.2.2.2]
  | .quotInd (.there η) l α r β f a => by
    change Expr.quotInd η l{lv} (slotInterp lv sl₂ α) (slotInterp lv sl₂ r)
        (slotInterp lv sl₂ β) (slotInterp lv sl₂ f) (slotInterp lv sl₂ a) =
      Expr.quotInd η l{lv} ((slotInterp lv sl₁ α).rename (prefRen ρ n))
        ((slotInterp lv sl₁ r).rename (prefRen ρ n)) ((slotInterp lv sl₁ β).rename (prefRen ρ n))
        ((slotInterp lv sl₁ f).rename (prefRen ρ n)) ((slotInterp lv sl₁ a).rename (prefRen ρ n))
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.1,
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.2.1,
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2.2.2]
  | .app f a => by
    change Expr.app (slotInterp lv sl₂ f) (slotInterp lv sl₂ a) =
      Expr.app ((slotInterp lv sl₁ f).rename (prefRen ρ n)) ((slotInterp lv sl₁ a).rename (prefRen ρ n))
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2]
  | .lam t b => by
    change Expr.lam (slotInterp lv sl₂ t) (slotInterp lv sl₂ b) =
      Expr.lam ((slotInterp lv sl₁ t).rename (prefRen ρ n)) ((slotInterp lv sl₁ b).rename (prefRen ρ n).lift)
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2, prefRen_lift]
  | .forallE t b => by
    change Expr.forallE (slotInterp lv sl₂ t) (slotInterp lv sl₂ b) =
      Expr.forallE ((slotInterp lv sl₁ t).rename (prefRen ρ n)) ((slotInterp lv sl₁ b).rename (prefRen ρ n).lift)
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2, prefRen_lift]
  | .letE t v b => by
    change Expr.letE (slotInterp lv sl₂ t) (slotInterp lv sl₂ v) (slotInterp lv sl₂ b) =
      Expr.letE ((slotInterp lv sl₁ t).rename (prefRen ρ n))
        ((slotInterp lv sl₁ v).rename (prefRen ρ n))
        ((slotInterp lv sl₁ b).rename (prefRen ρ n).lift)
    rw [slotInterp_agree ρ sl₁ sl₂ hfam h.1, slotInterp_agree ρ sl₁ sl₂ hfam h.2.1,
      slotInterp_agree ρ sl₁ sl₂ hfam h.2.2, prefRen_lift]

end Agree

end Leap.SessionTheory
