/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.NoRec
import Metalean.Typing.Map
import Metalean.Typing.TypeEq
import Metalean.Typing.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Env
import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Lifting `Defeq` / `TeleWF` from `E₀` into `DefeqNoRec E₀ I` -/

theorem Defeq.toNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} {e₁ e₂ t : Expr ζ₀ ℓ n}
    (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec E₀ I (Γ.map (.step .refl)) (e₁.map (.step .refl)) (e₂.map (.step .refl)) (t.map (.step .refl)) :=
  DefeqR.map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl)
    (K₁ := .all) (K₂ := .noRec) (fun _ _ _ => trivial) h

theorem TeleWF.toNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ a b : Nat} {P : Level ℓ → Prop} {Γ : Ctx ζ₀ ℓ 0 a} {Δ : Ctx ζ₀ ℓ a b}
    (h : TeleWF E₀ P Γ Δ) :
    TeleWFNoRec E₀ I P (Γ.map (.step .refl)) (Δ.map (.step .refl)) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    refine .snoc ih ⟨u, hPu, ?_⟩
    simpa [Ctx.map_append] using Defeq.toNoRec (I := I) hty

theorem CtxWF.toNoRec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} (h : E₀[Γ] ⊢ ok) :
    CtxWFR (E₀.snoc (.inductive I)) .noRec (Γ.map (.step .refl)) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih ⟨u, Defeq.toNoRec (I := I) hty⟩

theorem CtxWFR.get_typed {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : CtxWFR E K Γ) (v : Var n) :
    ∃ u : Level ℓ, E[Γ] ⊢[K] Γ.get v : .sort u := by
  induction hΓ with
  | nil => exact v.elim0
  | @snoc m Γ t hΓ ht ih =>
    cases v using Fin.lastCases with
    | last =>
      obtain ⟨u, hty⟩ := ht
      exact ⟨u, by simpa [Ctx.get_last, Expr.wk] using hty.wk t⟩
    | cast w =>
      obtain ⟨u, hty⟩ := ih w
      have hne : w.val ≠ m := Nat.ne_of_lt w.isLt
      exact ⟨u, by simpa [Ctx.get, Fin.val_castSucc, hne, Expr.wk] using hty.wk t⟩

theorem KTele.Denotes.snoc {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ a b} {e : KExpr} {t : Expr ζ ℓ b}
    (hΔ : KTele.Denotes E ℓ a b kt Δ) (ht : KExpr.Denotes E ℓ b e t) :
    KTele.Denotes E ℓ a (b + 1) (kt.push e) (Δ.snoc t) where
  size := by have := Δ.le; have := hΔ.size; simp; omega
  entries j hj := by
    have hle := Δ.le
    by_cases hlt : j < b - a
    · have hget : (kt.push e)[j]'(by have := hΔ.size; simp; omega) = kt[j]'(by have := hΔ.size; omega) :=
        Array.getElem_push_lt (by have := hΔ.size; omega)
      rw [hget, Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
      exact hΔ.entries j hlt
    · have hjeq : j = b - a := by omega
      subst hjeq
      have hget : (kt.push e)[b - a]'(by have := hΔ.size; simp; omega) = e := by
        simpa [hΔ.size] using Array.getElem_push_eq (xs := kt) (x := e)
      rw [hget]
      have hcast : ∀ {m : Nat} (hm : m = b) (h1 : a ≤ m) (h2 : m < b + 1),
          KExpr.Denotes E ℓ b e t → KExpr.Denotes E ℓ m e ((Δ.snoc t).entry h1 h2) := by
        intro m hm h1 h2 h; subst hm; rw [Ctx.entry_snoc_self]; exact h
      exact hcast (by omega) _ _ ht

/-! ### Mutual soundness invariant for the `NoRec` family-only checker -/

private structure NoRecSound {ζ₀ : Sigs} {ι : IndSig} (kE₀ : KEnv) (kI : KInductive)
    (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (ℓ fuel : Nat) : Prop where
  inferWhnf :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e w ty : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecInferWhnf kE₀ kI ℓ fuel ctx e = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u)
  whnfAt :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty w : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecWhnfAt kE₀ kI ℓ fuel ctx e ty = some w →
      ∃ (e' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        DefeqNoRec E₀ I Γ e' w' T'
  whnfType :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t w : KExpr} {fl : FLevel},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecWhnfType kE₀ kI ℓ fuel ctx t = some (w, fl) →
      ∃ (t' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : RawLevel ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t t' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        FLevel.Denotes fl rl ∧
        DefeqNoRec E₀ I Γ t' w' (.sort ⟦rl⟧)
  check :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecCheck kE₀ kI ℓ fuel ctx e ty = true →
      ∃ (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        DefeqNoRec E₀ I Γ e' e' T'
  convType :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t₁ t₂ : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecConvType kE₀ kI ℓ fuel ctx t₁ t₂ = true →
      ∃ (t₁' t₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₁ t₁' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₂ t₂' ∧
        TypeEqNoRec E₀ I Γ t₁' t₂'
  checkTeleArgs :
    ∀ {n ℓ₀ a m : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
      {prefixArgs tele args : Array KExpr}
      {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
      {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      (hls : fls.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hpre : prefixArgs.size = a) →
      (∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v)) →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ →
      noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args = true →
      ∃ (hsz : args.size = m) (args' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (args' i)) ∧
        (∀ i : Fin m,
          DefeqNoRec E₀ I Γ (args' i) (args' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' (prev.castLE i.isLt.le))
              ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)})))

private theorem noRecSound_zero {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat} :
    NoRecSound kE₀ kI E₀ I ℓ 0 where
  inferWhnf _ _ h := by simp [noRecInferWhnf] at h
  whnfAt _ _ _ h := by simp [noRecWhnfAt] at h
  whnfType _ _ h := by simp [noRecWhnfType] at h
  check _ _ _ h := by simp [noRecCheck] at h
  convType _ _ h := by simp [noRecConvType] at h
  checkTeleArgs _ _ _ _ _ _ _ h := by simp [noRecCheckTeleArgs] at h

theorem ctx_entry_eq_proj' {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (i : Fin k) :
    Δ.entry (Nat.le_add_right a i.val) (Nat.add_lt_add_left i.isLt a) = Δ.proj i := by
  induction i using Fin.lastInduction with
  | last => cases Δ with | snoc _ _ => simp [Ctx.entry_snoc_self, Ctx.proj_last]
  | cast f ih =>
    cases Δ with
    | snoc _ _ =>
      simp [Ctx.entry_snoc_of_lt _ _ _ _ (Nat.add_lt_add_left f.isLt a), Ctx.proj_castSucc, ih]

private theorem KTele.Denotes.castZero {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {kt : Array KExpr} {Δ : Ctx ζ ℓ 0 m}
    (h : KTele.Denotes E ℓ 0 m kt Δ) :
    KTele.Denotes E ℓ 0 (0 + m) kt (Δ.castEnd (Nat.zero_add m).symm) := by
  have hgen : ∀ {b : Nat} (hb : m = b), KTele.Denotes E ℓ 0 m kt Δ → KTele.Denotes E ℓ 0 b kt (Δ.castEnd hb) := by
    intro b hb h; subst hb; exact h
  exact hgen (Nat.zero_add m).symm h

private theorem proj_castZero_subst_append_elim0 {ζ : Sigs} {ℓ₀ ℓ m n : Nat}
    (Δ : Ctx ζ ℓ₀ 0 m) (ls : Fin ℓ₀ → Level ℓ) (ps : Fin m → Expr ζ ℓ n) (p : Fin m) :
    Expr.subst (Fin.append Fin.elim0 fun prev : Fin p.val => ps (prev.castLE p.isLt.le))
      ((Ctx.proj p (Δ.castEnd (Nat.zero_add m).symm)){ls}) =
    Expr.subst (fun prev : Fin p.val => ps (prev.castLE p.isLt.le))
      ((Δ.entry (Nat.zero_le p.val) p.isLt){ls}) := by
  rw [← ctx_entry_eq_proj' (Δ.castEnd (Nat.zero_add m).symm) p]
  have hcast : ∀ {b : Nat} (hb : m = b) (a : Nat) (ha : a = p.val) (h1 : 0 ≤ a) (h2 : a < b)
      (σ : Fin a → Expr ζ ℓ n),
      (∀ v : Fin a, σ v = ps ⟨v.val, by omega⟩) →
      Expr.subst σ ((Ctx.entry (Δ.castEnd hb) h1 h2){ls}) =
        Expr.subst (fun prev : Fin p.val => ps (prev.castLE p.isLt.le))
          ((Δ.entry (Nat.zero_le p.val) p.isLt){ls}) := by
    intro b hb a ha h1 h2 σ hσ; subst hb; subst ha
    congr 1; funext v; exact hσ v
  exact hcast (Nat.zero_add m).symm (0 + p.val) (Nat.zero_add p.val) _ _ _ fun v => by
    cases v using Fin.addCases with
    | left u => exact u.elim0
    | right u => simp only [Fin.append_right, Fin.val_natAdd, Nat.zero_add]; rfl

private theorem KExpr.lift0_closed_denotes {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {e : KExpr} {e' : Expr ζ ℓ 0} (he : KExpr.Denotes E ℓ 0 e e') :
    KExpr.Denotes E ℓ n (e.lift 0 n) e'.wkClosed := by
  have h1 := KExpr.lift0_denotes (d := n) he
  rw [Expr.wkN_eq_rename] at h1
  have hwkEq : ∀ m : Nat, (e'.wkClosed : Expr ζ ℓ m) = e'.rename (fun v => v.elim0) := by
    intro m
    induction m with
    | zero =>
      change e' = e'.rename (fun v => v.elim0)
      rw [show (fun v : Var 0 => (v.elim0 : Var 0)) = Ren.id from funext fun v => v.elim0, Expr.rename_id]
    | succ m ih =>
      change (e'.wkClosed : Expr ζ ℓ m).wk = _
      rw [ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
      congr 1; funext v; exact v.elim0
  have hgen : ∀ {k : Nat} (hk : 0 + n = k),
      KExpr.Denotes E ℓ k (e.lift 0 n) e'.wkClosed := by
    intro k hk; subst hk
    rw [hwkEq]
    have hren : (fun v : Var 0 => (v.elim0 : Var (0 + n))) = Ren.wkN n := funext fun v => v.elim0
    rw [hren]; exact h1
  exact hgen (Nat.zero_add n)

private theorem snoc_get_there_step {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {sig : Sig} (η : Head ζ₀ sig) :
    (E₀.snoc (.inductive I)).get (.there η) = (E₀.get η).map (.step .refl) :=
  Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl) η

private theorem snoc_constType_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {kind : ConstKind} {nlevels : Nat} (η : Head ζ₀ (.const kind nlevels)) :
    ((E₀.snoc (.inductive I)).get (.there η)).constType = (E₀.get η).constType.map (.step .refl) := by
  rw [snoc_get_there_step η]
  cases E₀.get η <;> rfl

private theorem snoc_defValue_there {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {nlevels : Nat} (η : Head ζ₀ (.const .def nlevels)) :
    ((E₀.snoc (.inductive I)).get (.there η)).defValue = (E₀.get η).defValue.map (.step .refl) := by
  rw [snoc_get_there_step η]
  cases E₀.get η; rfl

private theorem noRecCheckTeleArgs_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n ℓ₀ a m : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
      {prefixArgs tele args : Array KExpr}
      {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
      {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      (hls : fls.size = ℓ₀) →
      (∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hpre : prefixArgs.size = a) →
      (∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v)) →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ →
      noRecCheckTeleArgs kE₀ kI ℓ (fuel + 1) ctx fls prefixArgs tele args = true →
      ∃ (hsz : args.size = m) (args' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (args' i)) ∧
        (∀ i : Fin m,
          DefeqNoRec E₀ I Γ (args' i) (args' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' (prev.castLE i.isLt.le))
              ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)}))) := by
  intro n ℓ₀ a m ctx Γ fls rls prefixArgs tele args σ₀ Δ hΓ hctx hls hdls hpre hdpre htele hchk
  simp only [noRecCheckTeleArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨hsz, hall⟩ := hchk
  have htSz : tele.size = m := by have := htele.size; omega
  have hargsSz : args.size = m := hsz.trans htSz
  have haux : ∀ k (hk : k ≤ m),
      ∃ args' : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n,
        (∀ i : Fin k, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(by omega)) (args' i)) ∧
        (∀ i : Fin k,
          DefeqNoRec E₀ I Γ (args' i) (args' i)
            (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' ⟨prev.val, by omega⟩)
              ((Δ.proj ⟨i.val, by omega⟩){fun j => (⟦rls j⟧ : Level ℓ)}))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ihk =>
      intro hk
      obtain ⟨prev', hdprev, htyprev⟩ := ihk (by omega)
      have hk_lt : k < tele.size := by omega
      have hstep := hall k hk_lt
      simp only [hk_lt, ↓reduceDIte] at hstep
      have harg_get : (args[k]?.getD default) = args[k]'(by omega) := by
        simp [Array.getElem?_eq_getElem (show k < args.size by omega)]
      rw [harg_get] at hstep
      have hcatSz : (prefixArgs ++ args.extract 0 k).size = a + k := by
        simp [hpre, Array.size_extract]; omega
      have hcatDen : ∀ v : Fin (a + k),
          KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
            ((prefixArgs ++ args.extract 0 k)[v.val]'(hcatSz.symm ▸ v.isLt))
            (Fin.append σ₀ prev' v) := by
        intro v
        cases v using Fin.addCases with
        | left p =>
          have hlt : p.val < prefixArgs.size := by omega
          simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left hlt]
          exact hdpre p
        | right q =>
          have hge : prefixArgs.size ≤ a + q.val := by omega
          simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
          have hidx : 0 + (a + q.val - prefixArgs.size) = q.val := by omega
          simpa [hidx] using hdprev q
      have hentDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ₀ (a + k) (tele[k]'hk_lt)
          (Δ.proj ⟨k, by omega⟩) := by
        rw [← ctx_entry_eq_proj' Δ ⟨k, by omega⟩]
        exact htele.entries k (by omega)
      have hexpDen : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n
          (instTeleEntry fls prefixArgs args tele k hk_lt)
          (Expr.subst (Fin.append σ₀ prev') ((Δ.proj ⟨k, by omega⟩){fun j => (⟦rls j⟧ : Level ℓ)})) := by
        unfold instTeleEntry
        exact KExpr.instSubst0_denotes hls hdls hcatSz hcatDen hentDen
      obtain ⟨ek, hdek, htyk⟩ := ih.check hΓ hctx hexpDen hstep
      let next' : Fin (k + 1) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
        fun i => if h : i.val < k then prev' ⟨i.val, h⟩ else ek
      refine ⟨next', ?_, ?_⟩
      · intro i
        dsimp only [next']
        split
        · rename_i hlt; exact hdprev ⟨i.val, hlt⟩
        · rename_i hge
          have heq : i.val = k := by omega
          simpa [heq] using hdek
      · intro i
        dsimp only [next']
        split
        · rename_i hlt
          have hfn : (fun prev : Fin i.val => if h : prev.val < k then prev' ⟨prev.val, h⟩ else ek) =
              (fun prev : Fin i.val => prev' ⟨prev.val, by omega⟩) := by
            funext prev; simp [show prev.val < k by omega]
          simpa [hfn] using htyprev ⟨i.val, hlt⟩
        · rename_i hge
          rcases i with ⟨iv, hiv⟩
          have heq : iv = k := by simp only at hge; omega
          subst heq
          have hfn' : (fun prev : Fin iv => if h : prev.val < iv then prev' ⟨prev.val, h⟩ else ek) = prev' :=
            funext fun prev => by simp [prev.isLt]
          simpa [hfn'] using htyk
  obtain ⟨args', hd, hty⟩ := haux m le_rfl
  exact ⟨hargsSz, args', hd, hty⟩

private theorem noRecWhnfAt_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty w : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecWhnfAt kE₀ kI ℓ (fuel + 1) ctx e ty = some w →
      ∃ (e' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        DefeqNoRec E₀ I Γ e' w' T' := by
  intro n ctx Γ e ty w T' hΓ hctx hT h
  simp only [noRecWhnfAt, Bind.bind] at h
  cases hi : noRecInferWhnf kE₀ kI ℓ fuel ctx e with
  | none => rw [hi] at h; cases h
  | some p =>
    rcases p with ⟨w', ty'⟩
    rw [hi, Option.bind_some] at h
    by_cases hc : noRecConvType kE₀ kI ℓ fuel ctx ty' ty = true
    · simp only [hc, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
      subst h
      obtain ⟨e', w'', Ty', _, hde, hdw, hdTy, hdef, _⟩ := ih.inferWhnf hΓ hctx hi
      obtain ⟨Ty'₂, T'₂, hdTy₂, hT₂, hconv⟩ := ih.convType hΓ hctx hc
      obtain rfl := hdTy.unique hdTy₂
      obtain rfl := hT.unique hT₂
      exact ⟨e', w'', hde, hdw, hconv.conv hdef⟩
    · simp only [Bool.not_eq_true] at hc; simp [hc, guard] at h

private theorem noRecWhnfType_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t w : KExpr} {fl : FLevel},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecWhnfType kE₀ kI ℓ (fuel + 1) ctx t = some (w, fl) →
      ∃ (t' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : RawLevel ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t t' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        FLevel.Denotes fl rl ∧
        DefeqNoRec E₀ I Γ t' w' (.sort ⟦rl⟧) := by
  intro n ctx Γ t w fl hΓ hctx h
  simp only [noRecWhnfType, Bind.bind] at h
  cases hi : noRecInferWhnf kE₀ kI ℓ fuel ctx t with
  | none => rw [hi] at h; cases h
  | some p =>
    rcases p with ⟨w₀, ty⟩
    rw [hi, Option.bind_some] at h
    obtain ⟨t', w', T', _, hdt, hdw, hdT, hdef, _⟩ := ih.inferWhnf hΓ hctx hi
    cases ty with
    | sort u =>
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hdT with | sort hru => exact ⟨t', w', _, hdt, hdw, hru, hdef⟩
    | _ =>
      cases hwt : noRecWhnfType kE₀ kI ℓ fuel ctx _ with
      | none => rw [hwt] at h; cases h
      | some q =>
        rcases q with ⟨wty, _⟩
        rw [hwt, Option.bind_some] at h
        cases wty with
        | sort u =>
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨T'₂, wty', _, hdT₂, hdwty, _, hdefT⟩ := ih.whnfType hΓ hctx hwt
          obtain rfl := hdT.unique hdT₂
          cases hdwty with | sort hru =>
          exact ⟨t', w', _, hdt, hdw, hru, (TypeEqR.ofDefEq hdefT).conv hdef⟩
        | _ => cases h

private theorem noRecCheck_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' →
      noRecCheck kE₀ kI ℓ (fuel + 1) ctx e ty = true →
      ∃ (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        DefeqNoRec E₀ I Γ e' e' T' := by
  intro n ctx Γ e ty T' hΓ hctx hT h
  simp only [noRecCheck] at h
  cases hi : noRecInferWhnf kE₀ kI ℓ fuel ctx e with
  | none => rw [hi] at h; cases h
  | some p =>
    rcases p with ⟨_, ty'⟩
    rw [hi] at h
    obtain ⟨e', _, Ty', _, hde, _, hdTy, hdef, _⟩ := ih.inferWhnf hΓ hctx hi
    obtain ⟨Ty'₂, T'₂, hdTy₂, hT₂, hconv⟩ := ih.convType hΓ hctx h
    obtain rfl := hdTy.unique hdTy₂
    obtain rfl := hT.unique hT₂
    exact ⟨e', hde, hconv.conv hdef.left⟩

private theorem noRecConvType_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {t₁ t₂ : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecConvType kE₀ kI ℓ (fuel + 1) ctx t₁ t₂ = true →
      ∃ (t₁' t₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₁ t₁' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₂ t₂' ∧
        TypeEqNoRec E₀ I Γ t₁' t₂' := by
  intro n ctx Γ t₁ t₂ hΓ hctx h
  simp only [noRecConvType] at h
  cases hw₁ : noRecWhnfType kE₀ kI ℓ fuel ctx t₁ with
  | none => rw [hw₁] at h; cases h
  | some p₁ =>
    rcases p₁ with ⟨w₁, fl₁⟩
    rw [hw₁] at h
    cases hw₂ : noRecWhnfType kE₀ kI ℓ fuel ctx t₂ with
    | none => rw [hw₂] at h; cases h
    | some p₂ =>
      rcases p₂ with ⟨w₂, fl₂⟩
      rw [hw₂] at h
      obtain ⟨t₁', w₁', rl₁, hdt₁, hdw₁, _, hdef₁⟩ := ih.whnfType hΓ hctx hw₁
      obtain ⟨t₂', w₂', rl₂, hdt₂, hdw₂, _, hdef₂⟩ := ih.whnfType hΓ hctx hw₂
      by_cases hbeq : (w₁ == w₂) = true
      · have heq := KExpr.eq_of_beq hbeq
        subst heq
        obtain rfl := hdw₁.unique hdw₂
        exact ⟨t₁', t₂', hdt₁, hdt₂, (TypeEqR.ofDefEq hdef₁).trans (TypeEqR.ofDefEq hdef₂).symm⟩
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        cases w₁ <;> cases w₂ <;> try cases h
        · -- sort / sort
          cases hdw₁ with | sort hl₁ =>
          cases hdw₂ with | sort hl₂ =>
          have hleq := kLevelEq_sound h hl₁ hl₂
          rw [hleq] at hdef₁
          exact ⟨t₁', t₂', hdt₁, hdt₂, (TypeEqR.ofDefEq hdef₁).trans (TypeEqR.ofDefEq hdef₂).symm⟩
        · -- ind / ind
          rename_i p₁ s₁ ls₁ ps₁ is₁ p₂ s₂ ls₂ ps₂ is₂
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
          obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hlsEq⟩, hpsSz⟩, hisSz⟩, hpsEq⟩, hisEq⟩ := h
          cases hdw₁ with | @ind _ _ _ _ _ _ _ _ _ ps₁' hs₁ is₁' hlu₁ hfls₁ hdfls₁ hps₁ hdps₁ his₁ hdis₁ =>
          cases hdw₂ with | @ind _ _ _ _ _ _ _ _ _ ps₂' hs₂ is₂' hlu₂ hfls₂ hdfls₂ hps₂ hdps₂ his₂ hdis₂ =>
          have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
          cases hpair
          have hls' := kLevelsEq_sound hlsEq hfls₁ hfls₂ hdfls₁ hdfls₂
          have hps' : ps₁' = ps₂' := by
            funext p
            have hp := hpsEq p.val (by omega)
            have hg1 : (ps₁[p.val]?.getD default) = ps₁[p.val]'(by omega) := by
              simp [Array.getElem?_eq_getElem (show p.val < ps₁.size by omega)]
            have hg2 : (ps₂[p.val]?.getD default) = ps₂[p.val]'(by omega) := by
              simp [Array.getElem?_eq_getElem (show p.val < ps₂.size by omega)]
            rw [hg1, hg2] at hp
            exact (hdps₁ p).unique (hp ▸ hdps₂ p)
          have his' : is₁' = is₂' := by
            funext i
            have hi := hisEq i.val (by omega)
            have hg1 : (is₁[i.val]?.getD default) = is₁[i.val]'(by omega) := by
              simp [Array.getElem?_eq_getElem (show i.val < is₁.size by omega)]
            have hg2 : (is₂[i.val]?.getD default) = is₂[i.val]'(by omega) := by
              simp [Array.getElem?_eq_getElem (show i.val < is₂.size by omega)]
            rw [hg1, hg2] at hi
            exact (hdis₁ i).unique (hi ▸ hdis₂ i)
          rw [hls', hps', his'] at hdef₁
          exact ⟨t₁', t₂', hdt₁, hdt₂, (TypeEqR.ofDefEq hdef₁).trans (TypeEqR.ofDefEq hdef₂).symm⟩
        · -- forallE / forallE
          simp only [Bool.and_eq_true] at h
          obtain ⟨hd_c, hb_c⟩ := h
          cases hdw₁ with | forallE hd₁ hb₁ =>
          cases hdw₂ with | forallE hd₂ hb₂ =>
          obtain ⟨d₁', d₂', hdd₁, hdd₂, hconvD⟩ := ih.convType hΓ hctx hd_c
          obtain rfl := hdd₁.unique hd₁
          obtain rfl := hdd₂.unique hd₂
          have ⟨ud₁, hd₁_ty⟩ := hconvD.left
          have hΓd₁ : CtxWFR (E₀.snoc (.inductive I)) .noRec (Γ.snoc d₁') := .snoc hΓ ⟨ud₁, hd₁_ty⟩
          have hctx_d₁ := hctx.snoc hd₁
          obtain ⟨b₁', b₂', hdb₁, hdb₂, hconvB⟩ := ih.convType hΓd₁ hctx_d₁ hb_c
          obtain rfl := hdb₁.unique hb₁
          obtain rfl := hdb₂.unique hb₂
          have hpi1 := TypeEqR.forallE_cod hd₁_ty hconvB
          have ⟨ub₂, hb₂_ty⟩ := hconvB.right
          have hpi2 := TypeEqR.forallE_dom hconvD hb₂_ty
          exact ⟨t₁', t₂', hdt₁, hdt₂,
            (TypeEqR.ofDefEq hdef₁).trans ((hpi1.trans hpi2).trans (TypeEqR.ofDefEq hdef₂).symm)⟩

private theorem noRecInferWhnf_step {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (ih : NoRecSound kE₀ kI E₀ I ℓ fuel) :
    ∀ {n : Nat} {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {e w ty : KExpr},
      CtxWFR (E₀.snoc (.inductive I)) .noRec Γ →
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ →
      noRecInferWhnf kE₀ kI ℓ (fuel + 1) ctx e = some (w, ty) →
      ∃ (e' w' T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (u : Level ℓ),
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
        KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T' ∧
        DefeqNoRec E₀ I Γ e' w' T' ∧
        DefeqNoRec E₀ I Γ T' T' (.sort u) := by
  intro n ctx Γ e w ty hΓ hctx h
  let E' := E₀.snoc (.inductive I)
  cases e with
  | bvar idx =>
    simp only [noRecInferWhnf, Bind.bind] at h
    cases hlu : ctxLookupType ctx idx with
    | none => rw [hlu] at h; cases h
    | some ty₀ =>
      rw [hlu, Option.bind_some] at h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt, htyDen⟩ := ctxLookupType_denotes hctx hlu
      obtain ⟨u, hgetTy⟩ := CtxWFR.get_typed hΓ ⟨n - 1 - idx, by omega⟩
      exact ⟨.var ⟨n - 1 - idx, by omega⟩, .var ⟨n - 1 - idx, by omega⟩, Γ.get ⟨n - 1 - idx, by omega⟩, u,
        .bvar hlt, .bvar hlt, htyDen, .var hgetTy, hgetTy⟩
  | sort fl =>
    simp only [noRecInferWhnf, Bind.bind] at h
    by_cases hv : checkLevelValid ℓ fl = true
    · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
      exact ⟨.sort ⟦rl⟧, .sort ⟦rl⟧, .sort (.succ ⟦rl⟧), .succ (.succ ⟦rl⟧),
        .sort hrl, .sort hrl, .sort (.succ hrl), .sortDF, .sortDF⟩
    · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
  | const pos fls =>
    simp only [noRecInferWhnf] at h
    cases hke : kE₀[pos]? with
    | none => rw [hke] at h; cases h
    | some ent =>
      rw [hke] at h
      cases ent with
      | «axiom» nlevels cty =>
        simp only [Bind.bind] at h
        by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
          obtain ⟨_, η, hlu, htyDen⟩ := hkE₀.getConst (show getConstType kE₀ pos = some (nlevels, cty) by simp [getConstType, hke])
          have hwf := hE₀.constEntryWF η
          obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
          have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
            have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
            simpa [E', snoc_constType_there, Expr.wkClosed] using h1
          have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
            rw [hctx.size]
            have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
            simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
          exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            htyDen', .constDF hct1 trivial, hct1⟩
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
      | «theorem» nlevels cty =>
        simp only [Bind.bind] at h
        by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
          obtain ⟨_, η, hlu, htyDen⟩ := hkE₀.getConst (show getConstType kE₀ pos = some (nlevels, cty) by simp [getConstType, hke])
          have hwf := hE₀.constEntryWF η
          obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
          have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
            have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
            simpa [E', snoc_constType_there, Expr.wkClosed] using h1
          have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
            rw [hctx.size]
            have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
            simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
          exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            htyDen', .constDF hct1 trivial, hct1⟩
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
      | «opaque» nlevels cty =>
        simp only [Bind.bind] at h
        by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
          obtain ⟨_, η, hlu, htyDen⟩ := hkE₀.getConst (show getConstType kE₀ pos = some (nlevels, cty) by simp [getConstType, hke])
          have hwf := hE₀.constEntryWF η
          obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
          have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
            have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
            simpa [E', snoc_constType_there, Expr.wkClosed] using h1
          have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
            rw [hctx.size]
            have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
            simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
          exact ⟨.const (.there η) (fun j => ⟦rls j⟧), .const (.there η) (fun j => ⟦rls j⟧), _, u,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls,
            htyDen', .constDF hct1 trivial, hct1⟩
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
      | «def» nlevels cty cval height =>
        simp only [Bind.bind] at h
        by_cases hv : (fls.size == nlevels && checkLevelsValid ℓ fls) = true
        · simp only [hv, guard, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
          obtain ⟨η, hlu, htyDen, hvalDen⟩ := hkE₀.getDef hke
          have hwf := hE₀.constEntryWF η
          obtain ⟨u, hct0⟩ := hwf.constType (Γ := .nil) (fun j => ⟦rls j⟧)
          have hdv0 := hwf.defValue (Γ := .nil) (fun j => ⟦rls j⟧)
          have hct1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) (.sort u) := by
            have h1 := (Defeq.toNoRec (I := I) hct0).wkClosed (Γ := Γ)
            simpa [E', snoc_constType_there, Expr.wkClosed] using h1
          have hdv1 : DefeqNoRec E₀ I Γ (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
            have h1 := (Defeq.toNoRec (I := I) hdv0).wkClosed (Γ := Γ)
            simpa [E', snoc_constType_there, snoc_defValue_there, Expr.wkClosed] using h1
          have hdelta : DefeqNoRec E₀ I Γ (.const (.there η) (fun j => ⟦rls j⟧))
              (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)}))
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) :=
            .delta hct1 hdv1 trivial
          have htyDen' : KExpr.Denotes E' ℓ n ((cty.instSubst fls #[] 0).lift 0 ctx.size)
              (Expr.wkClosed ((E'.get (.there η)).constType{fun j => (⟦rls j⟧ : Level ℓ)})) := by
            rw [hctx.size]
            have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (htyDen.map (E₂ := E') (.step .refl)))
            simpa [E', snoc_constType_there, Env.Prefix.sigs] using h1
          have hvalDen' : KExpr.Denotes E' ℓ n ((cval.instSubst fls #[] 0).lift 0 ctx.size)
              (Expr.wkClosed ((E'.get (.there η)).defValue{fun j => (⟦rls j⟧ : Level ℓ)})) := by
            rw [hctx.size]
            have h1 := KExpr.lift0_closed_denotes (n := n) (KExpr.instLevels0_denotes hflsSz hdrls (hvalDen.map (E₂ := E') (.step .refl)))
            simpa [E', snoc_defValue_there, Env.Prefix.sigs] using h1
          cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx ((cval.instSubst fls #[] 0).lift 0 ctx.size) ((cty.instSubst fls #[] 0).lift 0 ctx.size) with
          | none =>
            rw [hwa] at h
            simp only [pure] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.const (.there η) (fun j => ⟦rls j⟧), _, _, u,
              .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls, hvalDen', htyDen', hdelta, hct1⟩
          | some w₀ =>
            rw [hwa] at h
            simp only [pure] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨v'₂, w', hdv₂, hdw, hdefW⟩ := ih.whnfAt hΓ hctx htyDen' hwa
            obtain rfl := hvalDen'.unique hdv₂
            exact ⟨.const (.there η) (fun j => ⟦rls j⟧), w', _, u,
              .const (Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu) hflsSz hdrls, hdw, htyDen', hdelta.trans hdefW, hct1⟩
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
      | _ => cases h
  | ind pos s fls ps is =>
    simp only [noRecInferWhnf, getNoRecIndHeader] at h
    by_cases hself : pos = kE₀.size
    · subst hself
      simp only [beq_self_eq_true, ↓reduceIte, Bind.bind] at h
      by_cases hv : (fls.size == kI.nlevels && checkLevelsValid ℓ fls) = true
      · simp only [hv, guard, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hHdr.nlevelsEq
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
        cases hidx : kI.indices[s]? with
        | none => rw [hidx] at h; cases h
        | some idxTele =>
          rw [hidx, Option.bind_some] at h
          have hs : s < ι.nsorts := by
            have : s < kI.indices.size := by
              by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
            rw [hHdr.indicesSize] at this; exact this
          rw [Array.getElem?_eq_getElem (by rw [hHdr.indicesSize]; exact hs), Option.some.injEq] at hidx
          subst hidx
          by_cases hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kI.params ps = true
          · simp only [hchkP, ↓reduceIte] at h
            by_cases hchkI : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps (kI.indices[s]'(by rw [hHdr.indicesSize]; exact hs)) is = true
            · simp only [hchkI, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hlu : (ζ₀.snoc (.inductive ι)).lookup kE₀.size = some ⟨.inductive ι, .here⟩ := by
                rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ (.inductive ι)
              obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
                hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hHdr.params.map (E₂ := E') (.step .refl)).castZero hchkP
              obtain ⟨hisSz, is', hdis, hisTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
                ((hHdr.indices ⟨s, hs⟩).map (E₂ := E') (.step .refl)) hchkI
              obtain ⟨rlI, hrlI, heqI⟩ := hHdr.level
              have hlvEq : ((E'.get .here).block.level : Level ι.nlevels){fun j => (⟦rls j⟧ : Level ℓ)} =
                  (⟦rlI.inst rls⟧ : Level ℓ) := by
                change I.level{fun j => (⟦rls j⟧ : Level ℓ)} = _
                rw [← heqI]; exact (Level.mk_inst rls rlI).symm
              have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get .here).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
                intro p
                have hp := hpsTy p
                rw [proj_castZero_subst_append_elim0] at hp
                exact hp
              have hisTy' : ∀ i, DefeqNoRec E₀ I Γ (is' i) (is' i) ((E'.get .here).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps' is' i) := by
                intro i
                exact hisTy i
              refine ⟨.ind .here ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                .ind .here ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                .sort ⟦rlI.inst rls⟧, .succ ⟦rlI.inst rls⟧,
                .ind hs hlu hflsSz' hdrls hpsSz hdps hisSz hdis,
                .ind hs hlu hflsSz' hdrls hpsSz hdps hisSz hdis,
                .sort (hrlI.inst hflsSz' hdrls), ?_, .sortDF⟩
              rw [← hlvEq]
              exact .indDF hpsTy' hisTy' rfl
            · simp only [Bool.not_eq_true] at hchkI; simp [hchkI] at h
          · simp only [Bool.not_eq_true] at hchkP; simp [hchkP] at h
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
    · simp only [beq_iff_eq.not.mpr hself, Bool.false_eq_true, ↓reduceIte] at h
      cases hke : kE₀[pos]? with
      | none => rw [hke] at h; cases h
      | some ent =>
        rw [hke] at h
        cases ent with
        | «inductive» kIa =>
          simp only [Bind.bind] at h
          by_cases hv : (fls.size == kIa.nlevels && checkLevelsValid ℓ fls) = true
          · simp only [hv, guard, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            obtain ⟨hflsSz, hflsVal⟩ := hv
            obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
            have hflsSz' : fls.size = ιa.nlevels := hflsSz.trans hdena.nlevelsEq
            obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
            cases hidx : kIa.indices[s]? with
            | none => rw [hidx] at h; cases h
            | some idxTele =>
              rw [hidx, Option.bind_some] at h
              have hs : s < ιa.nsorts := by
                have : s < kIa.indices.size := by
                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
                rw [hdena.indicesSize] at this; exact this
              rw [Array.getElem?_eq_getElem (by rw [hdena.indicesSize]; exact hs), Option.some.injEq] at hidx
              subst hidx
              by_cases hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps = true
              · simp only [hchkP, ↓reduceIte] at h
                by_cases hchkI : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls ps (kIa.indices[s]'(by rw [hdena.indicesSize]; exact hs)) is = true
                · simp only [hchkI, pure, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
                  obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
                    hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hdena.params.map (E₂ := E') (.step .refl)).castZero hchkP
                  obtain ⟨hisSz, is', hdis, hisTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
                    ((hdena.indices ⟨s, hs⟩).map (E₂ := E') (.step .refl)) hchkI
                  obtain ⟨rlIa, hrlIa, heqIa⟩ := hdena.level
                  have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
                    dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
                  have hlvEq : ((E'.get (.there ηa)).block.level : Level ιa.nlevels){fun j => (⟦rls j⟧ : Level ℓ)} =
                      (⟦rlIa.inst rls⟧ : Level ℓ) := by
                    rw [hblk]
                    simp only [Inductive.map, ← heqIa]; exact (Level.mk_inst rls rlIa).symm
                  have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
                    intro p
                    have hp := hpsTy p
                    rw [proj_castZero_subst_append_elim0] at hp
                    rw [hblk]; exact hp
                  have hisTy' : ∀ i, DefeqNoRec E₀ I Γ (is' i) (is' i) ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps' is' i) := by
                    intro i
                    rw [hblk]; exact hisTy i
                  refine ⟨.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                    .ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                    .sort ⟦rlIa.inst rls⟧, .succ ⟦rlIa.inst rls⟧,
                    .ind hs hlu' hflsSz' hdrls hpsSz hdps hisSz hdis,
                    .ind hs hlu' hflsSz' hdrls hpsSz hdps hisSz hdis,
                    .sort (hrlIa.inst hflsSz' hdrls), ?_, .sortDF⟩
                  rw [← hlvEq]
                  exact .indDF hpsTy' hisTy' trivial
                · simp only [Bool.not_eq_true] at hchkI; simp [hchkI] at h
              · simp only [Bool.not_eq_true] at hchkP; simp [hchkP] at h
          · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
        | _ => cases h
  | ctor pos s c fls ps fds recFds =>
    simp only [noRecInferWhnf] at h
    cases hke : kE₀[pos]? with
    | none => rw [hke] at h; cases h
    | some ent =>
      rw [hke] at h
      cases ent with
      | «inductive» kIa =>
        simp only [Bind.bind] at h
        by_cases hv : (fls.size == kIa.nlevels && checkLevelsValid ℓ fls) = true
        · simp only [hv, guard, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          obtain ⟨ιa, ηa, hlu, hdena⟩ := hkE₀.getInd hke
          have hflsSz' : fls.size = ιa.nlevels := hflsSz.trans hdena.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          cases hcs : kIa.ctors[s]? with
          | none => rw [hcs] at h; cases h
          | some cs =>
            rw [hcs, Option.bind_some] at h
            have hs : s < ιa.nsorts := by
              have : s < kIa.ctors.size := by
                by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hcs; cases hcs
              rw [hdena.ctorsSize] at this; exact this
            rw [Array.getElem?_eq_getElem (by rw [hdena.ctorsSize]; exact hs), Option.some.injEq] at hcs
            subst hcs
            cases hkc : (kIa.ctors[s]'(by rw [hdena.ctorsSize]; exact hs))[c]? with
            | none => rw [hkc] at h; cases h
            | some kc =>
              rw [hkc, Option.bind_some] at h
              have hc : c < ιa.nctors ⟨s, hs⟩ := by
                have : c < (kIa.ctors[s]'(by rw [hdena.ctorsSize]; exact hs)).size := by
                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hkc; cases hkc
                rw [hdena.ctorsRow ⟨s, hs⟩] at this; exact this
              rw [Array.getElem?_eq_getElem (by rw [hdena.ctorsRow ⟨s, hs⟩]; exact hc), Option.some.injEq] at hkc
              subst hkc
              set kc := (kIa.ctors[s]'(by rw [hdena.ctorsSize]; exact hs))[c]'(by rw [hdena.ctorsRow ⟨s, hs⟩]; exact hc)
              have hcden := hdena.ctors ⟨s, hs⟩ ⟨c, hc⟩
              have hblk : (E'.get (.there ηa)).block = (E₀.get ηa).block.map (.step .refl) := by
                dsimp only [E']; rw [snoc_get_there_step ηa, Entry.block_map]
              by_cases hchkP : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls #[] kIa.params ps = true
              · simp only [hchkP, ↓reduceIte] at h
                by_cases hfdsSz : (fds.size == kc.ordinary.size) = true
                · simp only [hfdsSz, ↓reduceIte] at h
                  by_cases hrecSz : (recFds.size == kc.recursive.size) = true
                  · simp only [hrecSz, ↓reduceIte] at h
                    simp only [beq_iff_eq] at hfdsSz hrecSz
                    have hfdsSz' : fds.size = (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := hfdsSz.trans hcden.ordinarySize
                    have hrecSz' : recFds.size = (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hrecSz.trans hcden.recursiveSize
                    have hsI : s < kIa.indices.size := by rw [hdena.indicesSize]; exact hs
                    simp only [Array.getElem?_eq_getElem hsI, Option.bind_some] at h
                    split at h; swap; cases h
                    rename_i hordAll
                    split at h; swap; cases h
                    rename_i hrecAll
                    split at h; swap; cases h
                    rename_i htgtChk
                    simp only [pure] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hlu' := Env.lookup_map (E₁ := E₀.as) (E₂ := E'.as) (.step .refl) hlu
                    obtain ⟨hpsSz, ps', hdps, hpsTy⟩ := ih.checkTeleArgs (a := 0) (prefixArgs := #[])
                      hΓ hctx hflsSz' hdrls rfl (fun v => v.elim0) (hdena.params.map (E₂ := E') (.step .refl)).castZero hchkP
                    have hpsTy' : ∀ p, DefeqNoRec E₀ I Γ (ps' p) (ps' p) ((E'.get (.there ηa)).block.paramType (fun j => ⟦rls j⟧) ps' p) := by
                      intro p
                      have hp := hpsTy p
                      rw [proj_castZero_subst_append_elim0] at hp
                      rw [hblk]; exact hp
                    -- Check ordinary fields inductively
                    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Option.isSome_iff_exists] at hordAll hrecAll
                    have hordAux : ∀ k (hk : k ≤ (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields),
                        ∃ (fds' : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
                          (fLs : Fin k → Level ℓ),
                          (∀ f : Fin k, KExpr.Denotes E' ℓ n (fds[f.val]'(by omega)) (fds' f)) ∧
                          (∀ f : Fin k,
                            DefeqNoRec E₀ I Γ (fds' f) (fds' f)
                              (Expr.subst (Fin.append ps' fun prev : Fin f.val => fds' ⟨prev.val, by omega⟩)
                                ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨f.val, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)}))) ∧
                          (∀ f : Fin k,
                            DefeqNoRec E₀ I Γ
                              (Expr.subst (Fin.append ps' fun prev : Fin f.val => fds' ⟨prev.val, by omega⟩)
                                ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨f.val, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)}))
                              (Expr.subst (Fin.append ps' fun prev : Fin f.val => fds' ⟨prev.val, by omega⟩)
                                ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨f.val, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)}))
                              (.sort (fLs f))) := by
                      intro k
                      induction k with
                      | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun f => f.elim0, fun f => f.elim0, fun f => f.elim0⟩
                      | succ k ihk =>
                        intro hk
                        obtain ⟨prev', prevLs, hdprev, htyprev, hsortprev⟩ := ihk (by omega)
                        have hk_lt : k < kc.ordinary.size := by rw [hcden.ordinarySize]; omega
                        obtain ⟨hck, ⟨⟨wfk, flfk⟩, hwf_k⟩⟩ := hordAll k hk_lt
                        have hkf_get : (kc.ordinary[k]?.getD default) = kc.ordinary[k]'hk_lt := by
                          simp [Array.getElem?_eq_getElem hk_lt]
                        have hfd_get : (fds[k]?.getD default) = fds[k]'(by omega) := by
                          simp [Array.getElem?_eq_getElem (show k < fds.size by omega)]
                        rw [hkf_get] at hck hwf_k
                        rw [hfd_get] at hck
                        have hcatSz : (ps ++ fds.extract 0 k).size = ιa.nparams + k := by
                          simp [hpsSz, Array.size_extract]; omega
                        have hcatDen : ∀ v : Fin (ιa.nparams + k),
                            KExpr.Denotes E' ℓ n ((ps ++ fds.extract 0 k)[v.val]'(hcatSz.symm ▸ v.isLt))
                              (Fin.append ps' prev' v) := by
                          intro v
                          cases v using Fin.addCases with
                          | left p =>
                            simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps.size by omega)]
                            exact hdps p
                          | right q =>
                            have hge : ps.size ≤ ιa.nparams + q.val := by omega
                            simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge, Array.getElem_extract]
                            simpa [show 0 + (ιa.nparams + q.val - ps.size) = q.val by omega] using hdprev q
                        have hfDen : KExpr.Denotes E' ℓ n
                            ((kc.ordinary[k]'hk_lt).type.instSubst fls (ps ++ fds.extract 0 k) 0)
                            (Expr.subst (Fin.append ps' prev')
                              ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary ⟨k, by omega⟩).type{fun j => (⟦rls j⟧ : Level ℓ)})) := by
                          have h1 := ((hcden.ordinary ⟨k, by omega⟩).type).map (E₂ := E') (.step .refl)
                          have h2 := KExpr.instSubst0_denotes hflsSz' hdrls hcatSz hcatDen h1
                          rw [hblk]; exact h2
                        obtain ⟨ek, hdek, htyk⟩ := ih.check hΓ hctx hfDen hck
                        obtain ⟨ft', _, rlk, hdft', _, _, hdefk⟩ := ih.whnfType hΓ hctx hwf_k
                        obtain rfl := hfDen.unique hdft'
                        let next' : Fin (k + 1) → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
                          fun f => if h : f.val < k then prev' ⟨f.val, h⟩ else ek
                        let nextLs : Fin (k + 1) → Level ℓ :=
                          fun f => if h : f.val < k then prevLs ⟨f.val, h⟩ else ⟦rlk⟧
                        refine ⟨next', nextLs, ?_, ?_, ?_⟩
                        · intro f; dsimp only [next']; split
                          · rename_i hlt; exact hdprev ⟨f.val, hlt⟩
                          · rename_i hge; simpa [show f.val = k by omega] using hdek
                        · intro f; dsimp only [next']; split
                          · rename_i hlt
                            have hfn : (fun prev : Fin f.val => if h : prev.val < k then prev' ⟨prev.val, h⟩ else ek) =
                                (fun prev : Fin f.val => prev' ⟨prev.val, by omega⟩) := funext fun prev => by simp [show prev.val < k by omega]
                            simpa [hfn] using htyprev ⟨f.val, hlt⟩
                          · rename_i hge
                            rcases f with ⟨fv, hfv⟩
                            have heq : fv = k := by simp only at hge; omega
                            subst heq
                            have hfn' : (fun prev : Fin fv => if h : prev.val < fv then prev' ⟨prev.val, h⟩ else ek) = prev' :=
                              funext fun prev => by simp [prev.isLt]
                            simpa [hfn'] using htyk
                        · intro f; dsimp only [next', nextLs]; split
                          · rename_i hlt
                            have hfn : (fun prev : Fin f.val => if h : prev.val < k then prev' ⟨prev.val, h⟩ else ek) =
                                (fun prev : Fin f.val => prev' ⟨prev.val, by omega⟩) := funext fun prev => by simp [show prev.val < k by omega]
                            simpa [hfn] using hsortprev ⟨f.val, hlt⟩
                          · rename_i hge
                            rcases f with ⟨fv, hfv⟩
                            have heq : fv = k := by simp only at hge; omega
                            subst heq
                            have hfn' : (fun prev : Fin fv => if h : prev.val < fv then prev' ⟨prev.val, h⟩ else ek) = prev' :=
                              funext fun prev => by simp [prev.isLt]
                            simpa [hfn'] using hdefk.left
                    obtain ⟨fds', fieldLs, hdfds, hfdsTy, hfdsSort⟩ := hordAux _ le_rfl
                    -- Recursive fields
                    have hcatFullSz : (ps ++ fds).size = ιa.nparams + (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields := by
                      simp [hpsSz, hfdsSz']
                    have hcatFullDen : ∀ v : Fin (ιa.nparams + (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields),
                        KExpr.Denotes E' ℓ n ((ps ++ fds)[v.val]'(hcatFullSz.symm ▸ v.isLt))
                          (Fin.append ps' fds' v) := by
                      intro v
                      cases v using Fin.addCases with
                      | left p =>
                        simp only [Fin.val_castAdd, Fin.append_left, Array.getElem_append_left (show p.val < ps.size by omega)]
                        exact hdps p
                      | right f =>
                        have hge : ps.size ≤ ιa.nparams + f.val := by omega
                        simp only [Fin.val_natAdd, Fin.append_right, Array.getElem_append_right hge]
                        simpa [show ιa.nparams + f.val - ps.size = f.val by omega] using hdfds f
                    have hrecAll' : ∀ f : Fin (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields,
                        ∃ (rf' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : Level ℓ),
                          KExpr.Denotes E' ℓ n (recFds[f.val]'(hrecSz'.symm ▸ f.isLt)) rf' ∧
                          DefeqNoRec E₀ I Γ rf' rf'
                            ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                              (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' (Fin.append ps' fds')) ∧
                          DefeqNoRec E₀ I Γ
                            ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                              (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' (Fin.append ps' fds'))
                            ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                              (E'.get (.there ηa)).block (.there ηa) (fun j => ⟦rls j⟧) ps' (Fin.append ps' fds'))
                            (.sort rl) := by
                      intro f
                      have hf_lt : f.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact f.isLt
                      obtain ⟨hck, ⟨⟨_, flf⟩, hwf_f⟩⟩ := hrecAll f.val hf_lt
                      have hkrf_get : (kc.recursive[f.val]?.getD default) = kc.recursive[f.val]'hf_lt := by
                        simp [Array.getElem?_eq_getElem hf_lt]
                      have hrf_get : (recFds[f.val]?.getD default) = recFds[f.val]'(hrecSz'.symm ▸ f.isLt) := by
                        simp [Array.getElem?_eq_getElem (show f.val < recFds.size by omega)]
                      rw [hkrf_get] at hck hwf_f
                      rw [hrf_get] at hck
                      have hdena' : KInductive.Denotes E' (.there ηa) kIa (E'.get (.there ηa)).block := by
                        rw [hblk]; exact hdena.map (E₂ := E') (.step .refl)
                      obtain ⟨rfE', hrfEDen, hrfEEq⟩ := kRecFieldTypeExpr_spec hlu' hdena'
                        (s := ⟨s, hs⟩) (c := ⟨c, hc⟩) f (fun j => ⟦rls j⟧) ps' fds'
                      have hrfEDen0 : KExpr.Denotes E' ιa.nlevels (ιa.nparams + (ιa.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
                          (kRecFieldTypeExpr pos kIa kc.ordinary.size (kc.recursive[f.val]'hf_lt)) rfE' := by
                        simpa [kc, hcden.ordinarySize] using hrfEDen
                      have hrfEDen' := KExpr.instSubst0_denotes hflsSz' hdrls hcatFullSz hcatFullDen hrfEDen0
                      rw [hrfEEq] at hrfEDen'
                      obtain ⟨rf', hdrf', htyrf'⟩ := ih.check hΓ hctx hrfEDen' hck
                      obtain ⟨rt', _, rlf, hdrt', _, _, hdefrt⟩ := ih.whnfType hΓ hctx hwf_f
                      obtain rfl := hrfEDen'.unique hdrt'
                      exact ⟨rf', ⟦rlf⟧, hdrf', htyrf', hdefrt.left⟩
                    choose recFds' recFieldLs hdrec hrecTy hrecSort using hrecAll'
                    -- Target indices checked against `kIa.indices[s]` → `indDF` gives exact return type sort!
                    obtain ⟨htgtSz, tgtIs', hdtgt, htgtTy⟩ := ih.checkTeleArgs hΓ hctx hflsSz' hdrls hpsSz hdps
                      ((hdena.indices ⟨s, hs⟩).map (E₂ := E') (.step .refl)) htgtChk
                    have htgtEq : tgtIs' = (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') := by
                      funext i
                      have h1 := (hcden.targetIndices i).map (E₂ := E') (.step .refl)
                      have h2 := KExpr.instSubst0_denotes hflsSz' hdrls hcatFullSz hcatFullDen h1
                      have h3 := hdtgt i
                      simp only [Array.getElem_map] at h3
                      have h4 := h3.unique h2
                      rw [hblk]; exact h4
                    subst htgtEq
                    have htgtTy' : ∀ i, DefeqNoRec E₀ I Γ
                        ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i)
                        ((((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i)
                        ((E'.get (.there ηa)).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps'
                          (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds') i) := by
                      intro i
                      have h := htgtTy i
                      convert h using 1
                      rw [Inductive.indexType]
                      have hidxEq : ((E'.get (.there ηa)).block.indices ⟨s, hs⟩) = ((E₀.get ηa).block.indices ⟨s, hs⟩).map (.step .refl) := by
                        rw [hblk]; rfl
                      rw [hidxEq]; rfl
                    have hretSort : DefeqNoRec E₀ I Γ
                        (.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps'
                          (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds'))
                        (.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps'
                          (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds'))
                        (.sort ((E'.get (.there ηa)).block.level{fun j => ⟦rls j⟧})) :=
                      .indDF hpsTy' htgtTy' trivial
                    have hretDen : KExpr.Denotes E' ℓ n
                        (KExpr.ind pos s fls ps (kc.targetIndices.map fun ti => ti.instSubst fls (ps ++ fds) 0))
                        (.ind (.there ηa) ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps'
                          (((E'.get (.there ηa)).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦rls j⟧) ps' fds')) :=
                      .ind hs hlu' hflsSz' hdrls hpsSz hdps htgtSz hdtgt
                    refine ⟨.ctor (.there ηa) ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
                      .ctor (.there ηa) ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
                      _, _,
                      .ctor hs hc hlu' hflsSz' hdrls hpsSz hdps hfdsSz' hdfds hrecSz' hdrec,
                      .ctor hs hc hlu' hflsSz' hdrls hpsSz hdps hfdsSz' hdfds hrecSz' hdrec,
                      hretDen,
                      .ctorDF hpsTy' hfdsTy hrecTy hfdsSort hrecSort hretSort trivial,
                      hretSort⟩
                  · simp only [Bool.not_eq_true] at hrecSz; simp [hrecSz] at h
                · simp only [Bool.not_eq_true] at hfdsSz; simp [hfdsSz] at h
              · simp only [Bool.not_eq_true] at hchkP; simp [hchkP] at h
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at h
      | _ => cases h
  | forallE t b =>
    simp only [noRecInferWhnf, Bind.bind] at h
    cases ht : noRecWhnfType kE₀ kI ℓ fuel ctx t with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨_, u⟩
      rw [ht, Option.bind_some] at h
      cases hb : noRecWhnfType kE₀ kI ℓ fuel (ctx.push t) b with
      | none => rw [hb] at h; cases h
      | some pb =>
        rcases pb with ⟨_, v⟩
        rw [hb, Option.bind_some] at h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t', _, rlu, hdt, _, hrlu, hdeft⟩ := ih.whnfType hΓ hctx ht
        have hΓt : CtxWFR E' .noRec (Γ.snoc t') := .snoc hΓ ⟨⟦rlu⟧, hdeft.left⟩
        obtain ⟨b', _, rlv, hdb, _, hrlv, hdefb⟩ := ih.whnfType hΓt (hctx.snoc hdt) hb
        exact ⟨.forallE t' b', .forallE t' b', .sort (.imax ⟦rlu⟧ ⟦rlv⟧), .succ (.imax ⟦rlu⟧ ⟦rlv⟧),
          .forallE hdt hdb, .forallE hdt hdb, .sort (.imax hrlu hrlv),
          .forallEDF hdeft.left hdefb.left hdefb.left, .sortDF⟩
  | lam t b =>
    simp only [noRecInferWhnf, Bind.bind] at h
    cases ht : noRecWhnfType kE₀ kI ℓ fuel ctx t with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨_, u⟩
      rw [ht, Option.bind_some] at h
      cases hb : noRecInferWhnf kE₀ kI ℓ fuel (ctx.push t) b with
      | none => rw [hb] at h; cases h
      | some pb =>
        rcases pb with ⟨_, tb⟩
        rw [hb, Option.bind_some] at h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t', _, rlu, hdt, _, _, hdeft⟩ := ih.whnfType hΓ hctx ht
        have hΓt : CtxWFR E' .noRec (Γ.snoc t') := .snoc hΓ ⟨⟦rlu⟧, hdeft.left⟩
        obtain ⟨b', _, tb', v, hdb, _, hdtb, hdefb, htbSort⟩ := ih.inferWhnf hΓt (hctx.snoc hdt) hb
        exact ⟨.lam t' b', .lam t' b', .forallE t' tb', .imax ⟦rlu⟧ v,
          .lam hdt hdb, .lam hdt hdb, .forallE hdt hdtb,
          .lamDF hdeft.left htbSort htbSort hdefb.left hdefb.left,
          .forallEDF hdeft.left htbSort htbSort⟩
  | letE t v b =>
    simp only [noRecInferWhnf, Bind.bind] at h
    cases ht : noRecWhnfType kE₀ kI ℓ fuel ctx t with
    | none => rw [ht] at h; cases h
    | some pt =>
      rcases pt with ⟨_, u⟩
      rw [ht, Option.bind_some] at h
      by_cases hcv : noRecCheck kE₀ kI ℓ fuel ctx v t = true
      · simp only [hcv, guard, ↓reduceIte] at h
        cases hb0 : noRecInferWhnf kE₀ kI ℓ fuel (ctx.push t) b with
        | none => rw [hb0] at h; cases h
        | some _ =>
          rw [hb0, Option.bind_some] at h
          obtain ⟨t', _, rlu, hdt, _, _, hdeft⟩ := ih.whnfType hΓ hctx ht
          obtain ⟨v', hdv, hdefv⟩ := ih.check hΓ hctx hdt hcv
          have hΓt : CtxWFR E' .noRec (Γ.snoc t') := .snoc hΓ ⟨⟦rlu⟧, hdeft.left⟩
          obtain ⟨b', _, _, _, hdb, _, _, _, _⟩ := ih.inferWhnf hΓt (hctx.snoc hdt) hb0
          obtain ⟨bv', w', r', ur, hdbv, hdw, hdr, hdefbv, hrSort⟩ := ih.inferWhnf hΓ hctx h
          have hbvDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size v b) (b'.inst v') := by
            rw [show ctx.size = n by simpa using hctx.size]
            exact KExpr.subst1At_denotes hdv hdb
          obtain rfl := hdbv.unique hbvDen
          exact ⟨.letE t' v' b', w', r', ur, .letE hdt hdv hdb, hdw, hdr,
            (DefeqR.zeta hdeft.left hdefv hrSort hdefbv.left).trans hdefbv, hrSort⟩
      · simp only [Bool.not_eq_true] at hcv; simp [hcv, guard] at h
  | app f a =>
    simp only [noRecInferWhnf, Bind.bind] at h
    cases hf : noRecInferWhnf kE₀ kI ℓ fuel ctx f with
    | none => rw [hf] at h; cases h
    | some pf =>
      rcases pf with ⟨wf, tf⟩
      rw [hf, Option.bind_some] at h
      cases hwtf : noRecWhnfType kE₀ kI ℓ fuel ctx tf with
      | none => rw [hwtf] at h; cases h
      | some ptf =>
        rcases ptf with ⟨wtf, _⟩
        rw [hwtf, Option.bind_some] at h
        cases wtf with
        | forallE d cod =>
          dsimp only at h
          cases hd : noRecWhnfType kE₀ kI ℓ fuel ctx d with
          | none => rw [hd] at h; cases h
          | some pd =>
            rw [hd, Option.bind_some] at h
            cases hcod : noRecWhnfType kE₀ kI ℓ fuel (ctx.push d) cod with
            | none => rw [hcod] at h; cases h
            | some pcod =>
              rw [hcod, Option.bind_some] at h
              by_cases hca : noRecCheck kE₀ kI ℓ fuel ctx a d = true
              · simp only [hca, guard, ↓reduceIte] at h
                cases hres : noRecWhnfType kE₀ kI ℓ fuel ctx (KExpr.subst1At ℓ ctx.size a cod) with
                | none => rw [hres] at h; cases h
                | some _ =>
                  rw [hres, Option.bind_some] at h
                  obtain ⟨f', wf', tf', _, hdf, hdwf, hdtf, hdeff, _⟩ := ih.inferWhnf hΓ hctx hf
                  obtain ⟨tf'₂, wtf', _, hdtf₂, hdwtf, _, hdefwtf⟩ := ih.whnfType hΓ hctx hwtf
                  obtain rfl := hdtf.unique hdtf₂
                  cases hdwtf with | forallE hdd hdcod =>
                  obtain ⟨d'₂, _, rld, hdd₂, _, _, hdefd⟩ := ih.whnfType hΓ hctx hd
                  obtain rfl := hdd₂.unique hdd
                  have hΓd : CtxWFR E' .noRec (Γ.snoc d'₂) := .snoc hΓ ⟨⟦rld⟧, hdefd.left⟩
                  obtain ⟨cod'₂, _, rlcod, hdcod₂, _, _, hdefcod⟩ := ih.whnfType hΓd (hctx.snoc hdd) hcod
                  obtain rfl := hdcod₂.unique hdcod
                  obtain ⟨a', hda, hdefa⟩ := ih.check hΓ hctx hdd hca
                  have hcodInst : DefeqNoRec E₀ I Γ (cod'₂.inst a') (cod'₂.inst a') (.sort ⟦rlcod⟧) :=
                    DefeqR.inst_congr hdefcod.left hdefa HeadRuleSet.noRec_quotRegular
                  have happ : DefeqNoRec E₀ I Γ (.app f' a') (.app wf' a') (cod'₂.inst a') :=
                    .appDF hdefd.left hdefcod.left ((TypeEqR.ofDefEq hdefwtf).conv hdeff) hdefa hcodInst
                  have hresDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size a cod) (cod'₂.inst a') := by
                    rw [show ctx.size = n by simpa using hctx.size]
                    exact KExpr.subst1At_denotes hda hdcod
                  cases wf with
                  | lam td body =>
                    by_cases hctd : noRecConvType kE₀ kI ℓ fuel ctx td d = true
                    · simp only [hctd, ↓reduceIte] at h
                      cases hbody : noRecInferWhnf kE₀ kI ℓ fuel (ctx.push td) body with
                      | none =>
                        rw [hbody] at h; simp only [pure] at h
                        obtain ⟨rfl, rfl⟩ := h
                        exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
                      | some pb =>
                        rcases pb with ⟨_, tb⟩
                        rw [hbody] at h
                        by_cases hctb : noRecConvType kE₀ kI ℓ fuel (ctx.push d) tb cod = true
                        · simp only [hctb, ↓reduceIte] at h
                          cases hdwf with | lam hdtd hdbody =>
                          obtain ⟨td'₂, d'₃, hdtd₂, hdd₃, hconvTd⟩ := ih.convType hΓ hctx hctd
                          obtain rfl := hdtd₂.unique hdtd
                          obtain rfl := hdd₃.unique hdd
                          have ⟨utd, htdSort⟩ := hconvTd.left
                          have hΓtd : CtxWFR E' .noRec (Γ.snoc td'₂) := .snoc hΓ ⟨utd, htdSort⟩
                          obtain ⟨body'₂, _, tb', utb, hdbody₂, _, hdtb, hdefbody, htbSort⟩ :=
                            ih.inferWhnf hΓtd (hctx.snoc hdtd) hbody
                          obtain rfl := hdbody₂.unique hdbody
                          obtain ⟨tb'₂, cod'₃, hdtb₂, hdcod₃, hconvTb⟩ := ih.convType hΓd (hctx.snoc hdd) hctb
                          obtain rfl := hdtb.unique hdtb₂
                          obtain rfl := hdcod.unique hdcod₃
                          have ha_td : DefeqNoRec E₀ I Γ a' a' td'₂ := hconvTd.symm.conv hdefa
                          have hbeta : DefeqNoRec E₀ I Γ (.app (.lam td'₂ body'₂) a') (body'₂.inst a') (tb'.inst a') :=
                            .beta htdSort htbSort hdefbody.left ha_td
                              (DefeqR.inst_congr htbSort ha_td HeadRuleSet.noRec_quotRegular)
                              (DefeqR.inst_congr hdefbody.left ha_td HeadRuleSet.noRec_quotRegular)
                          have htbInst : TypeEqNoRec E₀ I Γ (tb'.inst a') (cod'₂.inst a') :=
                            TypeEqR.inst_congr₂ hconvTb hdefa HeadRuleSet.noRec_quotRegular
                          have hstep : DefeqNoRec E₀ I Γ (.app f' a') (body'₂.inst a') (cod'₂.inst a') :=
                            happ.trans (htbInst.conv hbeta)
                          have hredDen : KExpr.Denotes E' ℓ n (KExpr.subst1At ℓ ctx.size a body) (body'₂.inst a') := by
                            rw [show ctx.size = n by simpa using hctx.size]
                            exact KExpr.subst1At_denotes hda hdbody
                          cases hwa : noRecWhnfAt kE₀ kI ℓ fuel ctx (KExpr.subst1At ℓ ctx.size a body) (KExpr.subst1At ℓ ctx.size a cod) with
                          | none =>
                            rw [hwa] at h; simp only [pure] at h
                            obtain ⟨rfl, rfl⟩ := h
                            exact ⟨.app f' a', body'₂.inst a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, hredDen, hresDen, hstep, hcodInst⟩
                          | some w₀ =>
                            rw [hwa] at h; simp only [pure] at h
                            obtain ⟨rfl, rfl⟩ := h
                            obtain ⟨red'₂, w', hdred₂, hdw', hdefW⟩ := ih.whnfAt hΓ hctx hresDen hwa
                            obtain rfl := hredDen.unique hdred₂
                            exact ⟨.app f' a', w', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, hdw', hresDen, hstep.trans hdefW, hcodInst⟩
                        · simp only [hctb, Bool.false_eq_true, ↓reduceIte, pure] at h
                          obtain ⟨rfl, rfl⟩ := h
                          exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
                    · simp only [hctd, Bool.false_eq_true, ↓reduceIte, pure] at h
                      obtain ⟨rfl, rfl⟩ := h
                      exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
                  | _ =>
                    simp only [pure] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨.app f' a', .app wf' a', cod'₂.inst a', ⟦rlcod⟧, .app hdf hda, .app hdwf hda, hresDen, happ, hcodInst⟩
              · simp only [Bool.not_eq_true] at hca; simp [hca, guard] at h
        | _ => cases h
  | _ => simp [noRecInferWhnf] at h

private theorem noRecSound_ind {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I) :
    ∀ fuel : Nat, NoRecSound kE₀ kI E₀ I ℓ fuel
  | 0 => noRecSound_zero
  | fuel + 1 =>
    let ih := noRecSound_ind hE₀ hkE₀ hHdr fuel
    { inferWhnf := noRecInferWhnf_step hE₀ hkE₀ hHdr ih
      whnfAt := noRecWhnfAt_step ih
      whnfType := noRecWhnfType_step ih
      check := noRecCheck_step ih
      convType := noRecConvType_step ih
      checkTeleArgs := noRecCheckTeleArgs_step ih }

theorem noRecWhnfType_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {t w : KExpr} {fl : FLevel}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecWhnfType kE₀ kI ℓ fuel ctx t = some (w, fl)) :
    ∃ (t' w' : Expr (ζ₀.snoc (.inductive ι)) ℓ n) (rl : RawLevel ℓ),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t t' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n w w' ∧
      FLevel.Denotes fl rl ∧
      DefeqNoRec E₀ I Γ t' w' (.sort ⟦rl⟧) :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).whnfType hΓ hctx h

theorem noRecCheck_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e ty : KExpr} {T' : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hT : KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n ty T')
    (h : noRecCheck kE₀ kI ℓ fuel ctx e ty = true) :
    ∃ e' : Expr (ζ₀.snoc (.inductive ι)) ℓ n,
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n e e' ∧
      DefeqNoRec E₀ I Γ e' e' T' :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).check hΓ hctx hT h

theorem noRecConvType_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {t₁ t₂ : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecConvType kE₀ kI ℓ fuel ctx t₁ t₂ = true) :
    ∃ (t₁' t₂' : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₁ t₁' ∧
      KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n t₂ t₂' ∧
      TypeEqNoRec E₀ I Γ t₁' t₂' :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).convType hΓ hctx h

theorem noRecCheckTeleArgs_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n ℓ₀ a m : Nat}
    {ctx : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {prefixArgs tele args : Array KExpr}
    {σ₀ : Subst (ζ₀.snoc (.inductive ι)) ℓ a n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (hls : fls.size = ℓ₀)
    (hdls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hpre : prefixArgs.size = a)
    (hdpre : ∀ v : Fin a, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (prefixArgs[v.val]'(hpre.symm ▸ v.isLt)) (σ₀ v))
    (htele : KTele.Denotes (E₀.snoc (.inductive I)) ℓ₀ a (a + m) tele Δ)
    (h : noRecCheckTeleArgs kE₀ kI ℓ fuel ctx fls prefixArgs tele args = true) :
    ∃ (hsz : args.size = m) (args' : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (∀ i : Fin m, KExpr.Denotes (E₀.snoc (.inductive I)) ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (args' i)) ∧
      (∀ i : Fin m,
        DefeqNoRec E₀ I Γ (args' i) (args' i)
          (Expr.subst (Fin.append σ₀ fun prev : Fin i.val => args' (prev.castLE i.isLt.le))
            ((Δ.proj i){fun j => (⟦rls j⟧ : Level ℓ)}))) :=
  (noRecSound_ind hE₀ hkE₀ hHdr fuel).checkTeleArgs hΓ hctx hls hdls hpre hdpre htele h

theorem noRecCheckTele_sound {ζ₀ : Sigs} {ι : IndSig} {kE₀ : KEnv} {kI : KInductive}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ fuel n : Nat}
    {ctx tele : Array KExpr} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀) (hHdr : KIndHeader.Denotes E₀ kI I)
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) .noRec Γ)
    (hctx : KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 n ctx Γ)
    (h : noRecCheckTele kE₀ kI ℓ fuel ctx tele = true) :
    ∃ Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + tele.size),
      KTele.Denotes (E₀.snoc (.inductive I)) ℓ n (n + tele.size) tele Δ ∧
      TeleWFNoRec E₀ I (fun _ => True) Γ Δ := by
  simp only [noRecCheckTele, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  have haux : ∀ k (hk : k ≤ tele.size),
      ∃ Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k),
        KTele.Denotes (E₀.snoc (.inductive I)) ℓ n (n + k) (tele.extract 0 k) Δ ∧
        TeleWFNoRec E₀ I (fun _ => True) Γ Δ ∧
        CtxWFR (E₀.snoc (.inductive I)) .noRec (Γ ++ Δ) ∧
        KTele.Denotes (E₀.snoc (.inductive I)) ℓ 0 (n + k) (ctx ++ tele.extract 0 k) (Γ ++ Δ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨.nil, ⟨by simp, fun _ hj => by omega⟩, .nil, hΓ, ?_⟩
      simpa using hctx
    | succ k ihk =>
      intro hk
      obtain ⟨Δ, hΔ, hΔwf, hΓΔ, hctxΔ⟩ := ihk (by omega)
      obtain ⟨⟨w, fl⟩, hwk⟩ := h k (by omega)
      have hget : (tele[k]?.getD default) = tele[k]'(by omega) := by
        simp [Array.getElem?_eq_getElem (show k < tele.size by omega)]
      rw [hget] at hwk
      obtain ⟨tk', _, rlk, hdtk, _, _, hdeftk⟩ := noRecWhnfType_sound hE₀ hkE₀ hHdr hΓΔ hctxΔ hwk
      have hextr : tele.extract 0 (k + 1) = (tele.extract 0 k).push (tele[k]'(by omega)) := by
        apply Array.ext
        · simp [Array.size_extract]
        · intro i hi₁ hi₂
          simp only [Array.size_extract] at hi₁
          by_cases hlt : i < k
          · rw [Array.getElem_push_lt (by simp [Array.size_extract]; omega)]
            simp [Array.getElem_extract]
          · have heq : i = k := by omega
            subst i
            have hsz : (tele.extract 0 k).size = k := by simp [Array.size_extract]; omega
            have hpush : ((tele.extract 0 k).push (tele[k]'(by omega)))[k]'hi₂ = tele[k]'(by omega) := by
              simp
            rw [hpush]
            simp [Array.getElem_extract]
      refine ⟨Δ.snoc tk', ?_, .snoc hΔwf ⟨⟦rlk⟧, trivial, hdeftk.left⟩,
        .snoc hΓΔ ⟨⟦rlk⟧, hdeftk.left⟩, ?_⟩
      · rw [hextr]; exact hΔ.snoc hdtk
      · rw [hextr, ← Array.push_append]; exact hctxΔ.snoc hdtk
  obtain ⟨Δ, hΔ, hΔwf, _, _⟩ := haux tele.size le_rfl
  have hex : tele.extract 0 tele.size = tele := by
    apply Array.ext
    · simp
    · intro i _ _; simp
  rw [hex] at hΔ
  exact ⟨Δ, hΔ, hΔwf⟩

end Metalean.Checker.Value
