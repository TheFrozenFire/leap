module

public import SessionTheory.Inductive.SlotsSound

@[expose] public section

/-!
# Nodes at the New Head Unfolded to Their Head Terms (L2)

`unslot` replaces each node at the new head of `E₀.snoc (.inductive I)` by the η-expanded head term of its
role (`slotSpec`) applied to the node's arguments. It is what the slot reading of a term becomes after the
reading is mapped back into the extension and every slot variable is replaced by its head term. Along a
derivation at a rule set allowing only formation rules at the new head, a term is convertible to its unfolding
(`slots_back`).
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)

/-- Unfold every node at the new head to its role's head term applied to the node's arguments. -/
def unslot : {n : Nat} → Expr (ζ₀.snoc (.inductive ι)) ℓ n → Expr (ζ₀.snoc (.inductive ι)) ℓ n
  | _, .var v => .var v
  | _, .sort u => .sort u
  | _, .const η us => .const η us
  | n, .ind .here s us ps is =>
      ((slotSpec E₀ I (.fam s us)).term.wkClosed (n := n)).apps
        (Fin.append (fun p => unslot (ps p)) fun i => unslot (is i))
  | _, .ind (.there η) s us ps is => .ind (.there η) s us (fun p => unslot (ps p)) fun i => unslot (is i)
  | n, .ctor .here s c us ps fds recFds =>
      ((slotSpec E₀ I (.ctor s c us)).term.wkClosed (n := n)).apps
        (Fin.append (fun p => unslot (ps p)) (Fin.append (fun f => unslot (fds f)) fun r => unslot (recFds r)))
  | _, .ctor (.there η) s c us ps fds recFds =>
      .ctor (.there η) s c us (fun p => unslot (ps p)) (fun f => unslot (fds f)) fun r => unslot (recFds r)
  | n, .recr .here s us l ps ms mins is maj =>
      ((slotSpec E₀ I (.recr s us l)).term.wkClosed (n := n)).apps
        (Inductive.recrSubst (fun p => unslot (ps p)) (fun t => unslot (ms t)) (fun t c => unslot (mins t c))
          (fun i => unslot (is i)) (unslot maj))
  | _, .recr (.there η) s us l ps ms mins is maj =>
      .recr (.there η) s us l (fun p => unslot (ps p)) (fun t => unslot (ms t)) (fun t c => unslot (mins t c))
        (fun i => unslot (is i)) (unslot maj)
  | _, .quot η l α r => .quot η l (unslot α) (unslot r)
  | _, .quotMk η l α r a => .quotMk η l (unslot α) (unslot r) (unslot a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
      .quotLift η l₁ l₂ (unslot α) (unslot r) (unslot β) (unslot f) (unslot h) (unslot a)
  | _, .quotInd η l α r β f a => .quotInd η l (unslot α) (unslot r) (unslot β) (unslot f) (unslot a)
  | _, .app f a => .app (unslot f) (unslot a)
  | _, .lam t b => .lam (unslot t) (unslot b)
  | _, .forallE t b => .forallE (unslot t) (unslot b)
  | _, .letE t v b => .letE (unslot t) (unslot v) (unslot b)

theorem rename_apps' {ζ : Sigs} {m n k : Nat} (ρ : Ren m n) (f : Expr ζ ℓ m) (args : Fin k → Expr ζ ℓ m) :
    (f.apps args).rename ρ = (f.rename ρ).apps fun i => (args i).rename ρ := by
  rw [← Expr.subst_vars, Expr.subst_apps]
  simp only [Expr.subst_vars]

theorem unslot_rename {m n : Nat} (ρ : Ren m n) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ m) :
    unslot E₀ I (e.rename ρ) = (unslot E₀ I e).rename ρ := by
  induction e generalizing n with
  | var v => rfl
  | sort u => rfl
  | const η us => rfl
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [Expr.rename, unslot, rename_apps', Expr.wkClosed_rename, ihps, ihis]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [unslot, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [Expr.rename, unslot, rename_apps', Expr.wkClosed_rename, ihps, ihf, ihr]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [unslot, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [Expr.rename, unslot, rename_apps', Expr.wkClosed_rename, ihps, ihms, ihmins, ihis, ihmaj]
      congr 1
      have h := Inductive.recrSubst_comp (ps₁ := fun p => unslot E₀ I (ps p))
        (ms₁ := fun t => unslot E₀ I (ms t)) (mins₁ := fun t c => unslot E₀ I (mins t c))
        (is₁ := fun i => unslot E₀ I (is i)) (maj₁ := unslot E₀ I maj) (fun v => Expr.var (ρ v))
      simp only [Expr.subst_vars] at h
      refine h.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η => simp [unslot, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [unslot, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [unslot, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha => simp [unslot, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [unslot, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [unslot, ihf, iha]
  | lam t b iht ihb => simp [unslot, iht, ihb]
  | forallE t b iht ihb => simp [unslot, iht, ihb]
  | letE t v b iht ihv ihb => simp [unslot, iht, ihv, ihb]

theorem unslot_wk {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    unslot E₀ I e.wk = (unslot E₀ I e).wk := by
  simp only [Expr.wk, Expr.wkFrom, unslot_rename]

theorem unslot_subst {m n : Nat} (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n) (e : Expr (ζ₀.snoc (.inductive ι)) ℓ m) :
    unslot E₀ I (e.subst σ) = (unslot E₀ I e).subst fun v => unslot E₀ I (σ v) := by
  induction e generalizing n with
  | var v => rfl
  | sort u => rfl
  | const η us => rfl
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [Expr.subst, unslot, Expr.subst_apps, Expr.wkClosed_subst, ihps, ihis]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i <;> simp
    | there η => simp [unslot, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [Expr.subst, unslot, Expr.subst_apps, Expr.wkClosed_subst, ihps, ihf, ihr]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j <;> simp
    | there η => simp [unslot, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [Expr.subst, unslot, Expr.subst_apps, Expr.wkClosed_subst, ihps, ihms, ihmins, ihis, ihmaj]
      congr 1
      have h := Inductive.recrSubst_comp (ps₁ := fun p => unslot E₀ I (ps p))
        (ms₁ := fun t => unslot E₀ I (ms t)) (mins₁ := fun t c => unslot E₀ I (mins t c))
        (is₁ := fun i => unslot E₀ I (is i)) (maj₁ := unslot E₀ I maj) (fun v => unslot E₀ I (σ v))
      refine h.symm.trans ?_
      funext i
      simp [Subst.comp]
    | there η => simp [unslot, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [unslot, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [unslot, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha => simp [unslot, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [unslot, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [unslot, ihf, iha]
  | lam t b iht ihb =>
    simp only [Expr.subst, unslot, iht, ihb]
    congr 2
    funext v
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift, unslot]
    · simp [Subst.lift, unslot_wk]
  | forallE t b iht ihb =>
    simp only [Expr.subst, unslot, iht, ihb]
    congr 2
    funext v
    refine Fin.lastCases ?_ (fun w => ?_) v
    · simp [Subst.lift, unslot]
    · simp [Subst.lift, unslot_wk]
  | letE t v b iht ihv ihb =>
    simp only [Expr.subst, unslot, iht, ihv, ihb]
    congr 2
    funext u
    refine Fin.lastCases ?_ (fun w => ?_) u
    · simp [Subst.lift, unslot]
    · simp [Subst.lift, unslot_wk]

theorem unslot_inst {n : Nat} (e : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)) (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    unslot E₀ I (e.inst a) = (unslot E₀ I e).inst (unslot E₀ I a) := by
  rw [Expr.inst, unslot_subst, Expr.inst]
  congr 1
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · simp [Subst.extend_last]
  · simp [Subst.extend_castSucc, Subst.id, unslot]

/-- An older expression has no node at the new head. -/
theorem unslot_map {n : Nat} (Y : Expr ζ₀ ℓ n) :
    unslot E₀ I (Y.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))) = Y.map (.step .refl) := by
  induction Y with
  | var v => rfl
  | sort u => rfl
  | const η us => rfl
  | ind η s us ps is ihps ihis => simp [Expr.map, Head.map, unslot, ihps, ihis]
  | ctor η s c us ps fds recFds ihps ihf ihr => simp [Expr.map, Head.map, unslot, ihps, ihf, ihr]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    simp [Expr.map, Head.map, unslot, ihps, ihms, ihmins, ihis, ihmaj]
  | quot η l α r ihα ihr => simp [Expr.map, unslot, ihα, ihr]
  | quotMk η l α r a ihα ihr iha => simp [Expr.map, unslot, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha => simp [Expr.map, unslot, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha => simp [Expr.map, unslot, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha => simp [Expr.map, unslot, ihf, iha]
  | lam t b iht ihb => simp [Expr.map, unslot, iht, ihb]
  | forallE t b iht ihb => simp [Expr.map, unslot, iht, ihb]
  | letE t v b iht ihv ihb => simp [Expr.map, unslot, iht, ihv, ihb]

/-- An older expression substituted by the extension's terms unfolds to the expression substituted by their
unfoldings. -/
theorem unslot_map_subst {m n : Nat} (Y : Expr ζ₀ ℓ m) (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n) :
    unslot E₀ I ((Y.map (.step .refl)).subst σ) = (Y.map (.step .refl)).subst fun v => unslot E₀ I (σ v) := by
  rw [unslot_subst, unslot_map]

end Leap.SessionTheory
