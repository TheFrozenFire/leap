/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope
import Metalean.Typing.Substitution
import Metalean.Typing.Map
import Metalean.SetSemantics.Consistency.Main

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Helper lemmas for context-building with fresh neutral variables -/

private theorem envTyped_id {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : EnvTyped E Γ Subst.id :=
  fun v => ⟨_, hΓ.var v⟩

private theorem envRep_params_nil {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    EnvRep E (.nil : Ctx ζ ℓ 0 0) (VEnv.mk (FLevel.params ℓ) List.nil) RawLevel.param Subst.id :=
  .mk (by simp) (fun j => by simpa using FLevel.denotes_params j) rfl (fun _ hi => absurd hi (by omega))

private theorem envRep_snoc_fresh {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {vs : List Val}
    {rls : Fin ℓ → RawLevel ℓ} {vty : Val} {t : Expr ζ ℓ n}
    (hρ : EnvRep E Γ (VEnv.mk fls vs) rls Subst.id)
    (ht : Val.Rep E Γ vty t) (htTy : E[Γ] ⊢ t typ) :
    EnvRep E (Γ.snoc t) (VEnv.mk fls (Val.neutral (.var n vty) List.nil :: vs)) rls Subst.id := by
  cases hρ with | mk hls hdls hvs hdvs =>
  refine .mk hls hdls (by simp [hvs]) fun idx hidx => ?_
  cases idx with
  | zero =>
    simp only [List.getElem_cons_zero]
    have hfin : (⟨n + 1 - 1 - 0, by omega⟩ : Var (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [hfin]
    obtain ⟨u, htu⟩ := htTy
    have htwk : E[Γ.snoc t] ⊢ t.wk : .sort u := by
      simpa [Expr.wk, Expr.wkFrom, Expr.rename] using htu.wk t
    exact .neutral (sp' := List.nil)
      (.var (Nat.lt_succ_self n) (ht.wk t) (.ofDefEq (by simpa [Ctx.get] using htwk)))
      rfl (fun _ hi => absurd hi (by simp))
  | succ k =>
    simp only [List.getElem_cons_succ]
    have hk : k < n := by omega
    have hprev := (hdvs k hk).wk t
    have hlt : n - 1 - k < n := by omega
    have hpos : 0 < n := by omega
    have hidxEq : n - 1 - k = n - (k + 1) := by omega
    simpa [Subst.id, Expr.wk, Expr.wkFrom, Ren.wkFrom, Expr.rename, hlt, hpos, hidxEq] using hprev

private theorem envRep_wkN_params {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} {fls : Array FLevel} {psVs : List Val}
    {rls : Fin ℓ → RawLevel ℓ}
    (hρ : EnvRep E Γ (VEnv.mk fls psVs) rls Subst.id) :
    EnvRep E (Γ ++ Δ) (VEnv.mk fls psVs) rls (fun p : Fin a => .var ⟨p.val, by have := Δ.le; omega⟩) := by
  induction Δ with
  | nil =>
    cases hρ with | mk h1 h2 h3 h4 =>
    exact .mk h1 h2 h3 fun idx hidx => by simpa [Subst.id] using h4 idx hidx
  | @snoc c Δ t ih =>
    cases ih with | mk h1 h2 h3 h4 =>
    have hle := Δ.le
    exact .mk h1 h2 h3 fun idx hidx => by
      have h := (h4 idx hidx).wk t
      have hlt : a - 1 - idx < c := by omega
      simpa [Expr.wk, Expr.wkFrom, Ren.wkFrom, Expr.rename, hlt] using h

private theorem level_param_inst_eq {ℓ : Nat} :
    (fun j : Fin ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = Level.param := by
  funext j; rfl

private theorem expr_instL_param_eq {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.instL (fun j => (⟦RawLevel.param j⟧ : Level ℓ)) = e := by
  rw [level_param_inst_eq]
  change e{(Level.param : Param ℓ → Level ℓ)} = e
  exact Expr.instL_param e

private theorem expr_instL_param_subst_id {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    (e.instL fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst Subst.id = e := by
  rw [expr_instL_param_eq, Expr.subst_id]

private theorem TypeEq.wk' {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (t : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc t] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (by simpa [Expr.wk, Expr.wkFrom, Expr.rename] using d.wk t)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem TypeEq.map_ctx {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h12 d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Entrywise convertible contexts (`CtxConv`) -/

/-- Two well-formed contexts of the same length whose corresponding types are definitionally equal. -/
private inductive CtxConv {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxConv E .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxConv E Γ₁ Γ₂ →
      E[Γ₁] ⊢ t₁ ≡ t₂ typ →
      CtxConv E (Γ₁.snoc t₁) (Γ₂.snoc t₂)

private theorem CtxConv.refl {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) : CtxConv E Γ Γ := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hty⟩ := ht
    exact .snoc ih (.ofDefEq hty)

private theorem CtxConv.get_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using TypeEq.wk' _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using TypeEq.wk' _ (ih w)

private theorem CtxConv.transport_and_symm {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) :
    (∀ {e₁ e₂ t}, E[Γ₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂] ⊢ e₁ ≡ e₂ : t) ∧
    (∀ {e₁ e₂ t}, E[Γ₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁] ⊢ e₁ ≡ e₂ : t) ∧
    (E[Γ₁] ⊢ ok → E[Γ₂] ⊢ ok) ∧
    (E[Γ₂] ⊢ ok → E[Γ₁] ⊢ ok) := by
  induction h with
  | nil => exact ⟨id, id, id, id⟩
  | @snoc n Γ₁ Γ₂ t₁ t₂ hprev ht ih =>
    obtain ⟨h12, h21, hwf12, hwf21⟩ := ih
    have ht_in_2 : E[Γ₂] ⊢ t₁ ≡ t₂ typ := TypeEq.map_ctx h12 ht
    have hwf_snoc12 : E[Γ₁.snoc t₁] ⊢ ok → E[Γ₂.snoc t₂] ⊢ ok := by
      intro hok
      cases hok with | snoc hok1 _ =>
      exact .snoc (hwf12 hok1) ht_in_2.right
    have hwf_snoc21 : E[Γ₂.snoc t₂] ⊢ ok → E[Γ₁.snoc t₁] ⊢ ok := by
      intro hok
      cases hok with | snoc hok2 _ =>
      exact .snoc (hwf21 hok2) ht.left
    have h12_snoc : ∀ {e₁ e₂ t}, E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t → E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₁.snoc t₂] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht hd
      have hsub : E[Γ₂.snoc t₂] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₁.snoc t₂ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₂⟩ := ht_in_2.right
          have htwk : E[Γ₂.snoc t₂] ⊢ t₂.wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using ht₂.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : t₂.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₂.snoc t₂) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₂.snoc t₂] ⊢ .var (Fin.last n) : ((Γ₁.snoc t₂).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢ Γ₁.get w ≡ Γ₂.get w typ := hprev.get_eq w
          have hget2 : E[Γ₂] ⊢ Γ₁.get w ≡ Γ₂.get w typ := TypeEq.map_ctx h12 hget
          have ⟨u, hw2⟩ := hget2.right
          have hw2wk : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using hw2.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢ .var w.castSucc : (Γ₂.get w).wk := by
            have h0 := Defeq.var (Γ := Γ₂.snoc t₂) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw2wk)
            simpa [Ctx.get, hne] using h0
          have hconv : E[Γ₂.snoc t₂] ⊢ (Γ₂.get w).wk ≡ (Γ₁.get w).wk typ := TypeEq.wk' t₂ hget2.symm
          change E[Γ₂.snoc t₂] ⊢ .var w.castSucc : ((Γ₁.snoc t₂).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    have h21_snoc : ∀ {e₁ e₂ t}, E[Γ₂.snoc t₂] ⊢ e₁ ≡ e₂ : t → E[Γ₁.snoc t₁] ⊢ e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₂.snoc t₁] ⊢ e₁ ≡ e₂ : t := Defeq.snocConvTy ht_in_2.symm hd
      have hsub : E[Γ₁.snoc t₁] ⊢ (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) ⊣ Γ₂.snoc t₁ := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₁⟩ := ht.left
          have htwk : E[Γ₁.snoc t₁] ⊢ t₁.wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using ht₁.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : t₁.wk := by
            simpa [Ctx.get] using Defeq.var (Γ := Γ₁.snoc t₁) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₁.snoc t₁] ⊢ .var (Fin.last n) : ((Γ₂.snoc t₁).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢ Γ₁.get w ≡ Γ₂.get w typ := hprev.get_eq w
          have ⟨u, hw1⟩ := hget.left
          have hw1wk : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using hw1.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢ .var w.castSucc : (Γ₁.get w).wk := by
            have h0 := Defeq.var (Γ := Γ₁.snoc t₁) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw1wk)
            simpa [Ctx.get, hne] using h0
          have hconv : E[Γ₁.snoc t₁] ⊢ (Γ₁.get w).wk ≡ (Γ₂.get w).wk typ := TypeEq.wk' t₁ hget
          change E[Γ₁.snoc t₁] ⊢ .var w.castSucc : ((Γ₂.snoc t₁).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]
          simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using h1.substitution hsub
    exact ⟨h12_snoc, h21_snoc, hwf_snoc12, hwf_snoc21⟩

private theorem CtxConv.toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) {e₁ e₂ t} (hd : E[Γ₁] ⊢ e₁ ≡ e₂ : t) : E[Γ₂] ⊢ e₁ ≡ e₂ : t :=
  h.transport_and_symm.1 hd

private theorem CtxConv.toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h : CtxConv E Γ₁ Γ₂) {e₁ e₂ t} (hd : E[Γ₂] ⊢ e₁ ≡ e₂ : t) : E[Γ₁] ⊢ e₁ ≡ e₂ : t :=
  h.transport_and_symm.2.1 hd

private theorem checkKTeleTypes_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    {ℓ fuel n : Nat} {Γ_syn Γ_val : Ctx ζ ℓ 0 n} {levelBound? : Option FLevel}
    {vs outVs : List Val} {tele : Array KExpr}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hΓ_syn : E[Γ_syn] ⊢ ok) (hΓ_val : E[Γ_val] ⊢ ok)
    (hconv0 : CtxConv E Γ_syn Γ_val)
    (hρ : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) vs) RawLevel.param Subst.id)
    (h : checkKTeleTypes kE ℓ fuel n levelBound? vs tele = some outVs) :
    ∃ (Δ_syn Δ_val : Ctx ζ ℓ n (n + tele.size)),
      KTele.Denotes E ℓ n (n + tele.size) tele Δ_syn ∧
      TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
        Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) Γ_syn Δ_syn ∧
      E[Γ_syn ++ Δ_syn] ⊢ ok ∧
      E[Γ_val ++ Δ_val] ⊢ ok ∧
      CtxConv E (Γ_syn ++ Δ_syn) (Γ_val ++ Δ_val) ∧
      EnvRep E (Γ_val ++ Δ_val) (VEnv.mk (FLevel.params ℓ) outVs) RawLevel.param Subst.id := by
  unfold checkKTeleTypes at h
  have hgo : ∀ (i : Nat) (hi : i ≤ tele.size) (curVs : List Val)
      (Δs Δv : Ctx ζ ℓ n (n + i)),
      KTele.Denotes E ℓ n (n + i) (tele.extract 0 i) Δs →
      TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
        Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) Γ_syn Δs →
      E[Γ_syn ++ Δs] ⊢ ok →
      E[Γ_val ++ Δv] ⊢ ok →
      CtxConv E (Γ_syn ++ Δs) (Γ_val ++ Δv) →
      EnvRep E (Γ_val ++ Δv) (VEnv.mk (FLevel.params ℓ) curVs) RawLevel.param Subst.id →
      checkKTeleTypes.go kE ℓ fuel n levelBound? tele i curVs = some outVs →
      ∃ (Δ_syn Δ_val : Ctx ζ ℓ n (n + tele.size)),
        KTele.Denotes E ℓ n (n + tele.size) tele Δ_syn ∧
        TeleWF E (fun u => ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
          Level.imax u ⟦rlv⟧ ≤ ⟦rlv⟧) Γ_syn Δ_syn ∧
        E[Γ_syn ++ Δ_syn] ⊢ ok ∧
        E[Γ_val ++ Δ_val] ⊢ ok ∧
        CtxConv E (Γ_syn ++ Δ_syn) (Γ_val ++ Δ_val) ∧
        EnvRep E (Γ_val ++ Δ_val) (VEnv.mk (FLevel.params ℓ) outVs) RawLevel.param Subst.id := by
    intro i
    induction hrem : tele.size - i generalizing i with
    | zero =>
      intro hi curVs Δs Δv hΔs hwfs hΓs hΓv hcv hρ₀ hcall
      have hieq : i = tele.size := by omega
      subst hieq
      unfold checkKTeleTypes.go at hcall
      simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at hcall
      subst hcall
      have hex : tele.extract 0 tele.size = tele := by
        apply Array.ext
        · simp
        · intro j _ _
          simp
      rw [hex] at hΔs
      exact ⟨Δs, Δv, hΔs, hwfs, hΓs, hΓv, hcv, hρ₀⟩
    | succ d ih =>
      intro hi curVs Δs Δv hΔs hwfs hΓs hΓv hcv hρ₀ hcall
      have hilt : i < tele.size := by omega
      unfold checkKTeleTypes.go at hcall
      simp only [hilt, ↓reduceDIte, Bind.bind] at hcall
      cases hinf : infer kE ℓ fuel (n + i) tele[i] (VEnv.mk (FLevel.params ℓ) curVs) with
      | none => rw [hinf] at hcall; cases hcall
      | some ty =>
        rw [hinf, Option.bind_some] at hcall
        cases hwty : whnf kE ℓ fuel true (n + i) ty with
        | none => rw [hwty] at hcall; cases hcall
        | some wty =>
          rw [hwty, Option.bind_some] at hcall
          cases wty with
          | sort u =>
            obtain ⟨t', T', hdt', htyRep, ht'Ty⟩ := infer_sound hE hkE hΓv hρ₀ (envTyped_id hΓv) hinf
            rw [expr_instL_param_subst_id] at ht'Ty
            have ⟨_, hTsort⟩ := ht'Ty.regular
            obtain ⟨rT, hrT, hdefT⟩ := whnf_sound hE hkE hΓv htyRep ⟨_, hTsort⟩ hwty
            cases hrT with | sort hru =>
            rename_i rlu
            have htSort_v : E[Γ_val ++ Δv] ⊢ t' : .sort ⟦rlu⟧ :=
              (TypeEq.ofDefEq (hdefT _ hTsort)).conv ht'Ty
            have htSort_s : E[Γ_syn ++ Δs] ⊢ t' : .sort ⟦rlu⟧ := hcv.toLeft htSort_v
            have hbound : ∀ lv (rlv : RawLevel ℓ), levelBound? = some lv → FLevel.Denotes lv rlv →
                Level.imax ⟦rlu⟧ ⟦rlv⟧ ≤ ⟦rlv⟧ := by
              intro lv rlv hlv hrlv
              rw [hlv] at hcall
              simp only [guard, pure] at hcall
              split at hcall; swap; cases hcall
              rename_i hle
              exact kLevelLe_sound hle (.imax hru hrlv) hrlv
            have hcall' : (eval kE ℓ fuel tele[i] (VEnv.mk (FLevel.params ℓ) curVs)).bind
                (fun vty => checkKTeleTypes.go kE ℓ fuel n levelBound? tele (i + 1)
                  (Val.neutral (.var (n + i) vty) List.nil :: curVs)) = some outVs := by
              cases hlb : levelBound? with
              | none => rw [hlb] at hcall; simpa using hcall
              | some lv =>
                rw [hlb] at hcall
                simp only [guard, pure] at hcall
                split at hcall; · simpa using hcall
                · cases hcall
            cases hvty : eval kE ℓ fuel tele[i] (VEnv.mk (FLevel.params ℓ) curVs) with
            | none => rw [hvty] at hcall'; cases hcall'
            | some vty =>
              rw [hvty, Option.bind_some] at hcall'
              obtain ⟨rt', hrt'Rep, hdeft'⟩ := eval_sound hE hkE hΓv hdt' hρ₀ hvty
              rw [expr_instL_param_subst_id] at hdeft'
              have hrt'Eq_v : E[Γ_val ++ Δv] ⊢ t' ≡ rt' : .sort _ := hdeft' _ htSort_v
              have hrt'Eq_s : E[Γ_syn ++ Δs] ⊢ t' ≡ rt' : .sort _ := hcv.toLeft hrt'Eq_v
              have hextr : tele.extract 0 (i + 1) = (tele.extract 0 i).push tele[i] := by
                apply Array.ext
                · simp [Array.size_extract]
                · intro j hj₁ hj₂
                  simp only [Array.size_extract] at hj₁
                  by_cases hj : j < i
                  · rw [Array.getElem_push_lt (by simp [Array.size_extract]; omega)]
                    simp [Array.getElem_extract]
                  · have hjeq : j = i := by omega
                    subst j
                    have hpush : ((tele.extract 0 i).push tele[i])[i]'hj₂ = tele[i] := by simp
                    rw [hpush]
                    simp [Array.getElem_extract]
              exact ih (i + 1) (by omega) (by omega)
                (Val.neutral (.var (n + i) vty) List.nil :: curVs)
                (Δs.snoc t') (Δv.snoc rt')
                (by rw [hextr]; exact hΔs.snoc hdt')
                (.snoc hwfs ⟨_, hbound, htSort_s⟩)
                (.snoc hΓs ⟨_, htSort_s⟩)
                (.snoc hΓv ⟨_, hrt'Eq_v.right⟩)
                (.snoc hcv (.ofDefEq hrt'Eq_s))
                (envRep_snoc_fresh hρ₀ hrt'Rep ⟨_, hrt'Eq_v.right⟩)
                hcall'
          | _ => cases hcall
  exact hgo 0 (Nat.zero_le _) vs .nil .nil ⟨by simp, fun _ hj => by omega⟩ .nil hΓ_syn hΓ_val hconv0 hρ h

/-! ### Stage 2 Soundness for non-inductive declarations (`axiom`, `def`, `theorem`, `opaque`, `quot`) -/

theorem checkDecl_axiom_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ty : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (h : checkDecl fuel kE₀ (.«axiom» nlevels ty) = some kE₁) :
    ∃ (ty' : Expr ζ₀ nlevels 0),
      EntryWF E₀ (.«axiom» ty') ∧
      EnvWF (E₀.snoc (.«axiom» ty')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«axiom» ty')) := by
  simp only [checkDecl, Bind.bind] at h
  cases hinf : infer kE₀ nlevels fuel 0 ty (VEnv.mk (FLevel.params nlevels) List.nil) with
  | none => rw [hinf] at h; cases h
  | some tTy =>
    rw [hinf, Option.bind_some] at h
    cases hw : whnf kE₀ nlevels fuel true 0 tTy with
    | none => rw [hw] at h; cases h
    | some wTy =>
      rw [hw, Option.bind_some] at h
      cases wTy with
      | sort u =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨ty', T', hdty', htTyRep, hty'Ty⟩ :=
          infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinf
        rw [expr_instL_param_subst_id] at hty'Ty
        have ⟨_, hTsort⟩ := hty'Ty.regular
        obtain ⟨rT, hrT, hdefT⟩ := whnf_sound hE₀ hkE₀ .nil htTyRep ⟨_, hTsort⟩ hw
        cases hrT with | sort hru =>
        have htySort : E₀[.nil] ⊢ ty' : .sort _ := (TypeEq.ofDefEq (hdefT _ hTsort)).conv hty'Ty
        have hent : EntryWF E₀ (.«axiom» ty') := .«axiom» ⟨_, htySort⟩
        refine ⟨ty', hent, .snoc hE₀ hent, hkE₀.snoc ?_⟩
        have hlu : (ζ₀.snoc (.const .«axiom» nlevels)).lookup kE₀.size = some ⟨.const .«axiom» nlevels, .here⟩ := by
          rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
        exact .«axiom» hlu (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
      | _ => cases h

theorem checkDecl_def_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ty val : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (h : checkDecl fuel kE₀ (.«def» nlevels ty val) = some kE₁) :
    ∃ (ty' val' : Expr ζ₀ nlevels 0),
      EntryWF E₀ (.«def» ty' val') ∧
      EnvWF (E₀.snoc (.«def» ty' val')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«def» ty' val')) := by
  simp only [checkDecl, Bind.bind] at h
  cases hinfT : infer kE₀ nlevels fuel 0 ty (VEnv.mk (FLevel.params nlevels) List.nil) with
  | none => rw [hinfT] at h; cases h
  | some tTy =>
    rw [hinfT, Option.bind_some] at h
    cases hw : whnf kE₀ nlevels fuel true 0 tTy with
    | none => rw [hw] at h; cases h
    | some wTy =>
      rw [hw, Option.bind_some] at h
      cases wTy with
      | sort u =>
        cases hev : eval kE₀ nlevels fuel ty (VEnv.mk (FLevel.params nlevels) List.nil) with
        | none => rw [hev] at h; cases h
        | some vTy =>
          rw [hev, Option.bind_some] at h
          cases hinfV : infer kE₀ nlevels fuel 0 val (VEnv.mk (FLevel.params nlevels) List.nil) with
          | none => rw [hinfV] at h; cases h
          | some tVal =>
            rw [hinfV, Option.bind_some] at h
            by_cases hc : conv kE₀ nlevels fuel 0 tVal vTy = true
            · simp only [hc, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
              subst h
              obtain ⟨ty', T', hdty', htTyRep, hty'Ty⟩ :=
                infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinfT
              rw [expr_instL_param_subst_id] at hty'Ty
              have ⟨_, hTsort⟩ := hty'Ty.regular
              obtain ⟨rT, hrT, hdefT⟩ := whnf_sound hE₀ hkE₀ .nil htTyRep ⟨_, hTsort⟩ hw
              cases hrT with | sort hru =>
              have htySort : E₀[.nil] ⊢ ty' : .sort _ := (TypeEq.ofDefEq (hdefT _ hTsort)).conv hty'Ty
              obtain ⟨rTy, hrTyRep, hdefTy⟩ := eval_sound hE₀ hkE₀ .nil hdty' envRep_params_nil hev
              rw [expr_instL_param_subst_id] at hdefTy
              have htyEq := hdefTy _ htySort
              obtain ⟨val', TVal, hdval', htValRep, hval'Ty⟩ :=
                infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinfV
              rw [expr_instL_param_subst_id] at hval'Ty
              have ⟨_, hTValSort⟩ := hval'Ty.regular
              have hconv := conv_sound hE₀ hkE₀ .nil htValRep hrTyRep hTValSort htyEq.right hc
              have hvalTy : E₀[.nil] ⊢ val' : ty' :=
                ((TypeEq.ofDefEq hconv).trans (TypeEq.ofDefEq htyEq.symm)).conv hval'Ty
              have hent : EntryWF E₀ (.«def» ty' val') := .«def» ⟨_, htySort⟩ hvalTy
              refine ⟨ty', val', hent, .snoc hE₀ hent, hkE₀.snoc ?_⟩
              have hlu : (ζ₀.snoc (.const .«def» nlevels)).lookup kE₀.size = some ⟨.const .«def» nlevels, .here⟩ := by
                rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
              exact .«def» hlu
                (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
                (by simpa [Env.get, Entry.defValue, Entry.map, Env.Prefix.sigs] using hdval'.map (.step .refl))
            · simp only [Bool.not_eq_true] at hc; simp [hc, guard] at h
      | _ => cases h

theorem checkDecl_theorem_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ty val : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (h : checkDecl fuel kE₀ (.«theorem» nlevels ty val) = some kE₁) :
    ∃ (ty' : Expr ζ₀ nlevels 0),
      EntryWF E₀ (.«opaque» ty') ∧
      EnvWF (E₀.snoc (.«opaque» ty')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«opaque» ty')) := by
  simp only [checkDecl, Bind.bind] at h
  cases hinfT : infer kE₀ nlevels fuel 0 ty (VEnv.mk (FLevel.params nlevels) List.nil) with
  | none => rw [hinfT] at h; cases h
  | some tTy =>
    rw [hinfT, Option.bind_some] at h
    cases hw : whnf kE₀ nlevels fuel true 0 tTy with
    | none => rw [hw] at h; cases h
    | some wTy =>
      rw [hw, Option.bind_some] at h
      cases wTy with
      | sort u =>
        by_cases hz : kLevelEq nlevels u .zero = true
        · simp only [hz, guard, pure, ↓reduceIte, Option.bind_some] at h
          cases hev : eval kE₀ nlevels fuel ty (VEnv.mk (FLevel.params nlevels) List.nil) with
          | none => rw [hev] at h; cases h
          | some vTy =>
            rw [hev, Option.bind_some] at h
            cases hinfV : infer kE₀ nlevels fuel 0 val (VEnv.mk (FLevel.params nlevels) List.nil) with
            | none => rw [hinfV] at h; cases h
            | some tVal =>
              rw [hinfV, Option.bind_some] at h
              by_cases hc : conv kE₀ nlevels fuel 0 tVal vTy = true
              · simp only [hc, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
                subst h
                obtain ⟨ty', T', hdty', htTyRep, hty'Ty⟩ :=
                  infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinfT
                rw [expr_instL_param_subst_id] at hty'Ty
                have ⟨_, hTsort⟩ := hty'Ty.regular
                obtain ⟨rT, hrT, hdefT⟩ := whnf_sound hE₀ hkE₀ .nil htTyRep ⟨_, hTsort⟩ hw
                cases hrT with | sort hru =>
                have htySort : E₀[.nil] ⊢ ty' : .sort _ := (TypeEq.ofDefEq (hdefT _ hTsort)).conv hty'Ty
                obtain ⟨rTy, hrTyRep, hdefTy⟩ := eval_sound hE₀ hkE₀ .nil hdty' envRep_params_nil hev
                rw [expr_instL_param_subst_id] at hdefTy
                have htyEq := hdefTy _ htySort
                obtain ⟨val', TVal, _, htValRep, hval'Ty⟩ :=
                  infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinfV
                rw [expr_instL_param_subst_id] at hval'Ty
                have ⟨_, hTValSort⟩ := hval'Ty.regular
                have hconv := conv_sound hE₀ hkE₀ .nil htValRep hrTyRep hTValSort htyEq.right hc
                have hvalTy : E₀[.nil] ⊢ val' : ty' :=
                  ((TypeEq.ofDefEq hconv).trans (TypeEq.ofDefEq htyEq.symm)).conv hval'Ty
                have hent : EntryWF E₀ (.«opaque» ty') := .«opaque» hvalTy ⟨_, htySort⟩
                refine ⟨ty', hent, .snoc hE₀ hent, hkE₀.snoc ?_⟩
                have hlu : (ζ₀.snoc (.const .«opaque» nlevels)).lookup kE₀.size = some ⟨.const .«opaque» nlevels, .here⟩ := by
                  rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
                exact .«opaque» hlu (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
              · simp only [Bool.not_eq_true] at hc; simp [hc] at h
        · simp only [Bool.not_eq_true] at hz; simp [hz, guard] at h
      | _ => cases h

theorem checkDecl_opaque_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel nlevels : Nat}
    {kE₀ kE₁ : KEnv} {ty val : KExpr}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (h : checkDecl fuel kE₀ (.«opaque» nlevels ty val) = some kE₁) :
    ∃ (ty' : Expr ζ₀ nlevels 0),
      EntryWF E₀ (.«opaque» ty') ∧
      EnvWF (E₀.snoc (.«opaque» ty')) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.«opaque» ty')) := by
  simp only [checkDecl, Bind.bind] at h
  cases hinfT : infer kE₀ nlevels fuel 0 ty (VEnv.mk (FLevel.params nlevels) List.nil) with
  | none => rw [hinfT] at h; cases h
  | some tTy =>
    rw [hinfT, Option.bind_some] at h
    cases hw : whnf kE₀ nlevels fuel true 0 tTy with
    | none => rw [hw] at h; cases h
    | some wTy =>
      rw [hw, Option.bind_some] at h
      cases wTy with
      | sort u =>
        cases hev : eval kE₀ nlevels fuel ty (VEnv.mk (FLevel.params nlevels) List.nil) with
        | none => rw [hev] at h; cases h
        | some vTy =>
          rw [hev, Option.bind_some] at h
          cases hinfV : infer kE₀ nlevels fuel 0 val (VEnv.mk (FLevel.params nlevels) List.nil) with
          | none => rw [hinfV] at h; cases h
          | some tVal =>
            rw [hinfV, Option.bind_some] at h
            by_cases hc : conv kE₀ nlevels fuel 0 tVal vTy = true
            · simp only [hc, guard, pure, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
              subst h
              obtain ⟨ty', T', hdty', htTyRep, hty'Ty⟩ :=
                infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinfT
              rw [expr_instL_param_subst_id] at hty'Ty
              have ⟨_, hTsort⟩ := hty'Ty.regular
              obtain ⟨rT, hrT, hdefT⟩ := whnf_sound hE₀ hkE₀ .nil htTyRep ⟨_, hTsort⟩ hw
              cases hrT with | sort hru =>
              have htySort : E₀[.nil] ⊢ ty' : .sort _ := (TypeEq.ofDefEq (hdefT _ hTsort)).conv hty'Ty
              obtain ⟨rTy, hrTyRep, hdefTy⟩ := eval_sound hE₀ hkE₀ .nil hdty' envRep_params_nil hev
              rw [expr_instL_param_subst_id] at hdefTy
              have htyEq := hdefTy _ htySort
              obtain ⟨val', TVal, _, htValRep, hval'Ty⟩ :=
                infer_sound hE₀ hkE₀ .nil envRep_params_nil (envTyped_id .nil) hinfV
              rw [expr_instL_param_subst_id] at hval'Ty
              have ⟨_, hTValSort⟩ := hval'Ty.regular
              have hconv := conv_sound hE₀ hkE₀ .nil htValRep hrTyRep hTValSort htyEq.right hc
              have hvalTy : E₀[.nil] ⊢ val' : ty' :=
                ((TypeEq.ofDefEq hconv).trans (TypeEq.ofDefEq htyEq.symm)).conv hval'Ty
              have hent : EntryWF E₀ (.«opaque» ty') := .«opaque» hvalTy ⟨_, htySort⟩
              refine ⟨ty', hent, .snoc hE₀ hent, hkE₀.snoc ?_⟩
              have hlu : (ζ₀.snoc (.const .«opaque» nlevels)).lookup kE₀.size = some ⟨.const .«opaque» nlevels, .here⟩ := by
                rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ _
              exact .«opaque» hlu (by simpa [Env.get, Entry.constType, Entry.map, Env.Prefix.sigs] using hdty'.map (.step .refl))
            · simp only [Bool.not_eq_true] at hc; simp [hc, guard] at h
      | _ => cases h

theorem checkDecl_quot_sound {ζ₀ : Sigs} {E₀ : Env ζ₀} {fuel eqPos : Nat}
    {kE₀ kE₁ : KEnv}
    (hE₀ : EnvWF E₀) (hkE₀ : KEnv.Denotes kE₀ E₀)
    (h : checkDecl fuel kE₀ (.quot eqPos) = some kE₁) :
    ∃ (ηEq : Head ζ₀ (.inductive Eq.sig)),
      EntryWF E₀ (.quot ηEq) ∧
      EnvWF (E₀.snoc (.quot ηEq)) ∧
      KEnv.Denotes kE₁ (E₀.snoc (.quot ηEq)) := by
  simp only [checkDecl] at h
  cases hke : kE₀[eqPos]? with
  | none => rw [hke] at h; cases h
  | some ent =>
    rw [hke] at h
    cases ent with
    | «inductive» kEq =>
      by_cases his : KEq.isEq kEq = true
      · simp only [his, guard, Bind.bind, pure, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨ι, η, hlu, hden⟩ := hkE₀.getInd hke
        obtain ⟨hι, hblock⟩ := KEq.isEq_sound hden his
        subst hι
        have hent : EntryWF E₀ (.quot η) := .quot hblock
        refine ⟨η, hent, .snoc hE₀ hent, hkE₀.snoc ?_⟩
        have hluQ : (ζ₀.snoc .quot).lookup kE₀.size = some ⟨.quot, .here⟩ := by
          rw [hkE₀.size]; exact sigs_lookup_snoc_self ζ₀ .quot
        have hluEq : (ζ₀.snoc .quot).lookup eqPos = some ⟨.inductive Eq.sig, .there η⟩ :=
          Env.lookup_map (E₁ := E₀.as) (E₂ := (E₀.snoc (.quot η)).as) (.step .refl) hlu
        exact .quot hluQ (by simpa [Env.get, Entry.eqHead, Entry.map, Head.map] using hluEq)
      · simp only [Bool.not_eq_true] at his; simp [his, guard] at h
    | _ => cases h

/-! ### Stage 2 Soundness for ordinary inductive blocks (`InductiveBlockWF` + `SetSmall`) -/

private theorem checkKOrdFields_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    {ι : IndSig} {kI : KInductive} {fuel : Nat} {requireSmall : Bool}
    {Γp_syn Γp_val : Ctx ζ ι.nlevels 0 ι.nparams}
    {psVs outVs : List Val} {ords : Array KField} {rlI : RawLevel ι.nlevels}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hnl : kI.nlevels = ι.nlevels) (hnp : kI.params.size = ι.nparams)
    (hrlI : FLevel.Denotes kI.level rlI)
    (hΓs : E[Γp_syn] ⊢ ok) (hΓv : E[Γp_val] ⊢ ok)
    (hcv0 : CtxConv E Γp_syn Γp_val)
    (hρ0 : EnvRep E Γp_val (VEnv.mk (FLevel.params ι.nlevels) psVs) RawLevel.param Subst.id)
    (h : checkKOrdFields kE kI fuel requireSmall psVs ords = some outVs) :
    ∃ (fds : (f : Fin ords.size) → Field ζ ι f.val)
      (Δ_syn Δ_val : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ords.size)),
      (∀ f : Fin ords.size, KField.Denotes E ords[f.val] (fds f)) ∧
      (∀ f : Fin ords.size, Δ_syn.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds f).type) ∧
      (∀ f : Fin ords.size,
        ∃ (Δpre : Ctx ζ ι.nlevels ι.nparams (ι.nparams + f.val)),
          (∀ g : Fin f.val, Δpre.entry (Nat.le_add_right ι.nparams g.val) (Nat.add_lt_add_left g.isLt ι.nparams) = (fds ⟨g.val, by omega⟩).type) ∧
          FieldWF E (Γp_syn ++ Δpre) (fds f)) ∧
      (requireSmall = true → ∀ f : Fin ords.size, Level.imax (fds f).level ⟦rlI⟧ ≤ ⟦rlI⟧) ∧
      E[Γp_syn ++ Δ_syn] ⊢ ok ∧
      E[Γp_val ++ Δ_val] ⊢ ok ∧
      CtxConv E (Γp_syn ++ Δ_syn) (Γp_val ++ Δ_val) ∧
      EnvRep E (Γp_val ++ Δ_val) (VEnv.mk (FLevel.params ι.nlevels) outVs) RawLevel.param Subst.id := by
  unfold checkKOrdFields at h
  rw [hnp] at h
  have hgo : ∀ (k : Nat) (hk : k ≤ ords.size) (curVs : List Val)
      (fds₀ : (f : Fin k) → Field ζ ι f.val)
      (Δs Δv : Ctx ζ ι.nlevels ι.nparams (ι.nparams + k)),
      (∀ f : Fin k, KField.Denotes E (ords[f.val]'(by omega)) (fds₀ f)) →
      (∀ f : Fin k, Δs.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds₀ f).type) →
      (∀ f : Fin k,
        ∃ (Δpre : Ctx ζ ι.nlevels ι.nparams (ι.nparams + f.val)),
          (∀ g : Fin f.val, Δpre.entry (Nat.le_add_right ι.nparams g.val) (Nat.add_lt_add_left g.isLt ι.nparams) = (fds₀ ⟨g.val, by omega⟩).type) ∧
          FieldWF E (Γp_syn ++ Δpre) (fds₀ f)) →
      (requireSmall = true → ∀ f : Fin k, Level.imax (fds₀ f).level ⟦rlI⟧ ≤ ⟦rlI⟧) →
      E[Γp_syn ++ Δs] ⊢ ok →
      E[Γp_val ++ Δv] ⊢ ok →
      CtxConv E (Γp_syn ++ Δs) (Γp_val ++ Δv) →
      EnvRep E (Γp_val ++ Δv) (VEnv.mk (FLevel.params ι.nlevels) curVs) RawLevel.param Subst.id →
      checkKOrdFields.go kE kI fuel requireSmall ords ι.nparams k curVs = some outVs →
      ∃ (fds : (f : Fin ords.size) → Field ζ ι f.val)
        (Δ_syn Δ_val : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ords.size)),
        (∀ f : Fin ords.size, KField.Denotes E ords[f.val] (fds f)) ∧
        (∀ f : Fin ords.size, Δ_syn.entry (Nat.le_add_right ι.nparams f.val) (Nat.add_lt_add_left f.isLt ι.nparams) = (fds f).type) ∧
        (∀ f : Fin ords.size,
          ∃ (Δpre : Ctx ζ ι.nlevels ι.nparams (ι.nparams + f.val)),
            (∀ g : Fin f.val, Δpre.entry (Nat.le_add_right ι.nparams g.val) (Nat.add_lt_add_left g.isLt ι.nparams) = (fds ⟨g.val, by omega⟩).type) ∧
            FieldWF E (Γp_syn ++ Δpre) (fds f)) ∧
        (requireSmall = true → ∀ f : Fin ords.size, Level.imax (fds f).level ⟦rlI⟧ ≤ ⟦rlI⟧) ∧
        E[Γp_syn ++ Δ_syn] ⊢ ok ∧
        E[Γp_val ++ Δ_val] ⊢ ok ∧
        CtxConv E (Γp_syn ++ Δ_syn) (Γp_val ++ Δ_val) ∧
        EnvRep E (Γp_val ++ Δ_val) (VEnv.mk (FLevel.params ι.nlevels) outVs) RawLevel.param Subst.id := by
    intro k
    induction hrem : ords.size - k generalizing k with
    | zero =>
      intro hk curVs fds₀ Δs Δv hdf hent hwf hsm hΓs₀ hΓv₀ hcv hρ call
      have hkeq : k = ords.size := by omega
      subst hkeq
      unfold checkKOrdFields.go at call
      simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at call
      subst call
      exact ⟨fds₀, Δs, Δv, hdf, hent, hwf, hsm, hΓs₀, hΓv₀, hcv, hρ⟩
    | succ d ih =>
      intro hk curVs fds₀ Δs Δv hdf hent hwf hsm hΓs₀ hΓv₀ hcv hρ call
      have hklt : k < ords.size := by omega
      unfold checkKOrdFields.go at call
      simp only [hklt, ↓reduceDIte, hnl, Bind.bind] at call
      by_cases hlv : checkLevelValid ι.nlevels ords[k].level = true
      · simp only [hlv, guard, pure, ↓reduceIte, Option.bind_some] at call
        cases hinf : infer kE ι.nlevels fuel (ι.nparams + k) ords[k].type (VEnv.mk (FLevel.params ι.nlevels) curVs) with
        | none => rw [hinf] at call; cases call
        | some t =>
          rw [hinf, Option.bind_some] at call
          by_cases hc : conv kE ι.nlevels fuel (ι.nparams + k) t (.sort ords[k].level) = true
          · simp only [hc, ↓reduceIte, Option.bind_some] at call
            obtain ⟨rlf, hrlf⟩ := checkLevelValid_sound hlv
            obtain ⟨ft', T', hdft', htRep, hft'Ty⟩ := infer_sound hE hkE hΓv₀ hρ (envTyped_id hΓv₀) hinf
            rw [expr_instL_param_subst_id] at hft'Ty
            have ⟨_, hTsort⟩ := hft'Ty.regular
            have hconv := conv_sound hE hkE hΓv₀ htRep (.sort hrlf) hTsort .sortDF hc
            have hftSort_v : E[Γp_val ++ Δv] ⊢ ft' : .sort ⟦rlf⟧ := (TypeEq.ofDefEq hconv).conv hft'Ty
            have hftSort_s : E[Γp_syn ++ Δs] ⊢ ft' : .sort ⟦rlf⟧ := hcv.toLeft hftSort_v
            have hsm_k : requireSmall = true → Level.imax ⟦rlf⟧ ⟦rlI⟧ ≤ ⟦rlI⟧ := by
              intro hrs
              rw [hrs] at call
              simp only [↓reduceIte] at call
              split at call; swap; cases call
              rename_i hle
              exact kLevelLe_sound hle (.imax hrlf hrlI) hrlI
            have hcall' : (eval kE ι.nlevels fuel ords[k].type (VEnv.mk (FLevel.params ι.nlevels) curVs)).bind
                (fun vty => checkKOrdFields.go kE kI fuel requireSmall ords ι.nparams (k + 1)
                  (Val.neutral (.var (ι.nparams + k) vty) List.nil :: curVs)) = some outVs := by
              cases hrs : requireSmall with
              | false => rw [hrs] at call; simpa using call
              | true =>
                rw [hrs] at call
                simp only [↓reduceIte] at call
                split at call; · simpa using call
                · cases call
            cases hev : eval kE ι.nlevels fuel ords[k].type (VEnv.mk (FLevel.params ι.nlevels) curVs) with
            | none => rw [hev] at hcall'; cases hcall'
            | some vty =>
              rw [hev, Option.bind_some] at hcall'
              obtain ⟨rft', hrft'Rep, hdefft'⟩ := eval_sound hE hkE hΓv₀ hdft' hρ hev
              rw [expr_instL_param_subst_id] at hdefft'
              have hrftEq_v : E[Γp_val ++ Δv] ⊢ ft' ≡ rft' : .sort ⟦rlf⟧ := hdefft' _ hftSort_v
              have hrftEq_s : E[Γp_syn ++ Δs] ⊢ ft' ≡ rft' : .sort ⟦rlf⟧ := hcv.toLeft hrftEq_v
              let fd_k : Field ζ ι k := ⟨ft', ⟦rlf⟧⟩
              let fds₁ : (f : Fin (k + 1)) → Field ζ ι f.val :=
                Fin.lastCases (motive := fun f : Fin (k + 1) => Field ζ ι f.val) fd_k fds₀
              refine ih (k + 1) (by omega) (by omega)
                (Val.neutral (.var (ι.nparams + k) vty) List.nil :: curVs) fds₁ (Δs.snoc ft') (Δv.snoc rft')
                ?_ ?_ ?_ ?_ (.snoc hΓs₀ ⟨_, hftSort_s⟩) (.snoc hΓv₀ ⟨_, hrftEq_v.right⟩)
                (.snoc hcv (.ofDefEq hrftEq_s)) (envRep_snoc_fresh hρ hrft'Rep ⟨_, hrftEq_v.right⟩) hcall'
              · intro f
                cases f using Fin.lastCases with
                | last =>
                  simpa [fds₁, fd_k] using KField.Denotes.mk hdft' ⟨rlf, hrlf, rfl⟩
                | cast g =>
                  simpa [fds₁] using hdf g
              · intro f
                cases f using Fin.lastCases with
                | last =>
                  simp [fds₁, fd_k]
                | cast g =>
                  simpa [fds₁, Ctx.entry_snoc_of_lt _ _ _ _ (Nat.add_lt_add_left g.isLt ι.nparams)] using hent g
              · intro f
                cases f using Fin.lastCases with
                | last =>
                  refine ⟨Δs, fun g => ?_, ?_⟩
                  · change Δs.entry _ _ = (fds₁ g.castSucc).type
                    rw [show fds₁ g.castSucc = fds₀ g from Fin.lastCases_castSucc g]
                    exact hent g
                  · dsimp only [fds₁]; rw [Fin.lastCases_last]; exact ⟨hftSort_s⟩
                | cast g =>
                  obtain ⟨Δpre, hpre, hwf'⟩ := hwf g
                  refine ⟨Δpre, fun j => ?_, by dsimp only [fds₁]; rw [Fin.lastCases_castSucc]; exact hwf'⟩
                  change Δpre.entry _ _ = (fds₁ (⟨j.val, by omega⟩ : Fin k).castSucc).type
                  rw [show fds₁ (⟨j.val, by omega⟩ : Fin k).castSucc = fds₀ ⟨j.val, by omega⟩ from
                    Fin.lastCases_castSucc ⟨j.val, by omega⟩]
                  exact hpre j
              · intro hrs f
                cases f using Fin.lastCases with
                | last => simpa [fds₁, fd_k] using hsm_k hrs
                | cast g => simpa [fds₁] using hsm hrs g
          · simp only [Bool.not_eq_true] at hc; simp [hc] at call
      · simp only [Bool.not_eq_true] at hlv; simp [hlv, guard] at call
  exact hgo 0 (Nat.zero_le _) psVs (fun f => f.elim0) .nil .nil
    (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun _ f => f.elim0)
    hΓs hΓv hcv0 hρ0 h

private theorem checkKIdxArgs_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ}
    {ℓ n a m : Nat} {fuel : Nat}
    {Γ_syn Γ_val : Ctx ζ ℓ 0 n} {Γ_p : Ctx ζ ℓ 0 a}
    {Δ_idx : Ctx ζ ℓ a (a + m)}
    {curVs psVs : List Val} {idxTele args : Array KExpr} {vis : Array Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E)
    (hΓv : E[Γ_val] ⊢ ok) (hcv : CtxConv E Γ_syn Γ_val)
    (hρ : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) curVs) RawLevel.param Subst.id)
    (hpa : a ≤ n)
    (hρp : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) psVs) RawLevel.param
      (fun p : Fin a => .var ⟨p.val, by omega⟩))
    (hσp : E[Γ_val] ⊢ (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ⊣ Γ_p)
    (hidxWF : TeleWF E (fun _ => True) Γ_p Δ_idx)
    (hidxDen : KTele.Denotes E ℓ a (a + m) idxTele Δ_idx)
    (h : checkTeleM
      (infer kE ℓ fuel n · (VEnv.mk (FLevel.params ℓ) curVs))
      (eval kE ℓ fuel · (VEnv.mk (FLevel.params ℓ) curVs))
      (eval kE ℓ fuel)
      (conv kE ℓ fuel n)
      (FLevel.params ℓ) psVs idxTele args = some vis) :
    ∃ (hsz : args.size = m) (is' : Fin m → Expr ζ ℓ n),
      (∀ i : Fin m, KExpr.Denotes E ℓ n (args[i.val]'(hsz.symm ▸ i.isLt)) (is' i)) ∧
      (∀ i : Fin m,
        E[Γ_syn] ⊢ is' i :
          (Δ_idx.proj i).subst
            (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n))
              fun prev : Fin i.val => is' (prev.castLE i.isLt.le))) := by
  unfold checkTeleM at h
  by_cases hsz : idxTele.size = args.size
  · simp only [hsz, ↓reduceDIte] at h
    have hm : idxTele.size = m := by have := hidxDen.size; omega
    have hargsSz : args.size = m := hsz.symm.trans hm
    have hgo : ∀ (i : Nat) (hi : i ≤ m) (curVals : List Val) (acc : Array Val)
        (is₀ : Fin i → Expr ζ ℓ n) (ris₀ : Fin i → Expr ζ ℓ n),
        (∀ j : Fin i, KExpr.Denotes E ℓ n (args[j.val]'(by omega)) (is₀ j)) →
        (∀ j : Fin i,
          E[Γ_val] ⊢ is₀ j ≡ ris₀ j :
            (Δ_idx.proj ⟨j.val, by omega⟩).subst
              (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n))
                fun prev : Fin j.val => is₀ ⟨prev.val, by omega⟩)) →
        EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) curVals) RawLevel.param
          (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ris₀) →
        checkTeleM.go (infer kE ℓ fuel n · (VEnv.mk (FLevel.params ℓ) curVs))
          (eval kE ℓ fuel · (VEnv.mk (FLevel.params ℓ) curVs))
          (eval kE ℓ fuel) (conv kE ℓ fuel n)
          (FLevel.params ℓ) idxTele args hsz i curVals acc = some vis →
        ∃ (is' : Fin m → Expr ζ ℓ n),
          (∀ j : Fin m, KExpr.Denotes E ℓ n (args[j.val]'(hargsSz.symm ▸ j.isLt)) (is' j)) ∧
          (∀ j : Fin m,
            E[Γ_val] ⊢ is' j :
              (Δ_idx.proj j).subst
                (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n))
                  fun prev : Fin j.val => is' (prev.castLE j.isLt.le))) := by
      intro i
      induction hrem : m - i generalizing i with
      | zero =>
        intro hi _ _ is₀ _ hdis hisEq _ _
        have hieq : i = m := by omega
        subst hieq
        exact ⟨is₀, hdis, fun j => (hisEq j).left⟩
      | succ d ih =>
        intro hi curVals acc is₀ ris₀ hdis hisEq hρ_i hcall
        have hilt : i < idxTele.size := by omega
        unfold checkTeleM.go at hcall
        simp only [hilt, ↓reduceDIte, Bind.bind] at hcall
        cases hinf : infer kE ℓ fuel n (args[i]'(by omega)) (VEnv.mk (FLevel.params ℓ) curVs) with
        | none => rw [hinf] at hcall; cases hcall
        | some tArg =>
          rw [hinf, Option.bind_some] at hcall
          cases hexp : eval kE ℓ fuel idxTele[i] (VEnv.mk (FLevel.params ℓ) curVals) with
          | none => rw [hexp] at hcall; cases hcall
          | some tExp =>
            rw [hexp, Option.bind_some] at hcall
            by_cases hc : conv kE ℓ fuel n tArg tExp = true
            · simp only [hc, guard, pure, ↓reduceIte, Option.bind_some] at hcall
              cases hev : eval kE ℓ fuel (args[i]'(by omega)) (VEnv.mk (FLevel.params ℓ) curVs) with
              | none => rw [hev] at hcall; cases hcall
              | some vArg =>
                rw [hev, Option.bind_some] at hcall
                obtain ⟨ei', Ti', hdei', htArgRep, hei'Ty⟩ := infer_sound hE hkE hΓv hρ (envTyped_id hΓv) hinf
                rw [expr_instL_param_subst_id] at hei'Ty
                have hentDen : KExpr.Denotes E ℓ (a + i) idxTele[i] (Δ_idx.proj ⟨i, by omega⟩) := by
                  rw [← ctx_entry_eq_proj' Δ_idx ⟨i, by omega⟩]
                  exact hidxDen.entries i (by omega)
                obtain ⟨rExp, hrExpRep, hdefExp⟩ := eval_sound hE hkE hΓv hentDen hρ_i hexp
                rw [expr_instL_param_eq] at hdefExp
                -- Get sort typing of `(Δ_idx.proj i)` under `is₀`, then congruence to `ris₀`
                let xs : Fin m → Expr ζ ℓ n := fun q => if hq : q.val < i then is₀ ⟨q.val, hq⟩ else .sort .zero
                have hExpIsType : E[Γ_val] ⊢ (Δ_idx.proj ⟨i, by omega⟩).subst
                    (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) is₀) typ := by
                  have h1 := hidxWF.entry_isType (p := ⟨i, by omega⟩) (xs := xs) hσp (fun q hq => by
                    have hqlt : q.val < i := hq
                    have hxq : xs q = is₀ ⟨q.val, hqlt⟩ := by simp [xs, hqlt]
                    have hprev : (fun prev : Fin q.val => xs (prev.castLE q.isLt.le)) =
                        (fun prev : Fin q.val => is₀ ⟨prev.val, by have := prev.isLt; omega⟩) := by
                      funext prev
                      have hplt : prev.val < i := by have := prev.isLt; omega
                      simp [xs, hplt]
                    rw [hxq, hprev, ctx_entry_eq_proj' Δ_idx q]
                    exact (hisEq ⟨q.val, hqlt⟩).left)
                  have hprev : (fun prev : Fin i => xs (prev.castLE (by omega))) = is₀ := by
                    funext prev; simp [xs, prev.isLt]
                  rw [hprev, ctx_entry_eq_proj' Δ_idx ⟨i, by omega⟩] at h1
                  exact h1
                obtain ⟨u, hExpTy_is⟩ := hExpIsType
                have hExpCongr : E[Γ_val] ⊢
                    (Δ_idx.proj ⟨i, by omega⟩).subst
                      (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) is₀) ≡
                    (Δ_idx.proj ⟨i, by omega⟩).subst
                      (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ris₀) : .sort u := by
                  refine Defeq.subst_congr_or_eq hE hΓv ?_ hExpTy_is
                  intro v
                  cases v using Fin.addCases with
                  | left p =>
                    simp only [Fin.append_left]
                    exact .inl trivial
                  | right j =>
                    simp only [Fin.append_right]
                    exact .inr ⟨_, hisEq j⟩
                have hExpEq := hdefExp (.sort u) hExpCongr.right
                have ⟨_, hTiSort⟩ := hei'Ty.regular
                have hconv := conv_sound hE hkE hΓv htArgRep hrExpRep hTiSort hExpEq.right hc
                have hei'Ty' : E[Γ_val] ⊢ ei' :
                    (Δ_idx.proj ⟨i, by omega⟩).subst
                      (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) is₀) :=
                  ((TypeEq.ofDefEq hconv).trans
                    ((TypeEq.ofDefEq hExpEq.symm).trans (.ofDefEq hExpCongr.symm))).conv hei'Ty
                obtain ⟨rei', hrei'Rep, hdefei'⟩ := eval_sound hE hkE hΓv hdei' hρ hev
                rw [expr_instL_param_subst_id] at hdefei'
                have hei'Eq := hdefei' _ hei'Ty'
                let is₁ : Fin (i + 1) → Expr ζ ℓ n := fun j =>
                  if hlt : j.val < i then is₀ ⟨j.val, hlt⟩ else ei'
                let ris₁ : Fin (i + 1) → Expr ζ ℓ n := fun j =>
                  if hlt : j.val < i then ris₀ ⟨j.val, hlt⟩ else rei'
                have hρ_next : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) (vArg :: curVals)) RawLevel.param
                    (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) ris₁) := by
                  cases hρ_i with | mk h1 h2 h3 h4 =>
                  refine .mk h1 h2 (by simp [h3]; omega) fun idx hidx => ?_
                  cases idx with
                  | zero =>
                    simp only [List.getElem_cons_zero]
                    have hfin : (⟨a + (i + 1) - 1 - 0, by omega⟩ : Var (a + (i + 1))) =
                        Fin.natAdd a (Fin.last i) := Fin.ext (by simp)
                    rw [hfin, Fin.append_right]
                    have hdif : ris₁ (Fin.last i) = rei' := by simp [ris₁]
                    rw [hdif]
                    exact hrei'Rep
                  | succ k =>
                    simp only [List.getElem_cons_succ]
                    have hk : k < a + i := by omega
                    have hprev := h4 k hk
                    by_cases hka : a + i - 1 - k < a
                    · have hfin1 : (⟨a + (i + 1) - 1 - (k + 1), by omega⟩ : Var (a + (i + 1))) =
                          Fin.castAdd (i + 1) ⟨a + i - 1 - k, hka⟩ := Fin.ext (by simp; omega)
                      have hfin2 : (⟨a + i - 1 - k, by omega⟩ : Var (a + i)) =
                          Fin.castAdd i ⟨a + i - 1 - k, hka⟩ := Fin.ext (by simp)
                      rw [hfin1, Fin.append_left]
                      rw [hfin2, Fin.append_left] at hprev
                      exact hprev
                    · have hfin1 : (⟨a + (i + 1) - 1 - (k + 1), by omega⟩ : Var (a + (i + 1))) =
                          Fin.natAdd a ⟨i - 1 - k, by omega⟩ := Fin.ext (by simp; omega)
                      have hfin2 : (⟨a + i - 1 - k, by omega⟩ : Var (a + i)) =
                          Fin.natAdd a ⟨i - 1 - k, by omega⟩ := Fin.ext (by simp; omega)
                      rw [hfin1, Fin.append_right]
                      rw [hfin2, Fin.append_right] at hprev
                      have hlt' : i - 1 - k < i := by omega
                      have hdif : ris₁ ⟨i - 1 - k, by omega⟩ = ris₀ ⟨i - 1 - k, hlt'⟩ := by
                        simp [ris₁, hlt']
                      rw [hdif]
                      exact hprev
                refine ih (i + 1) (by omega) (by omega) (vArg :: curVals) (acc.push vArg) is₁ ris₁
                  ?_ ?_ hρ_next hcall
                · intro j; dsimp only [is₁]; split
                  · rename_i hlt; exact hdis ⟨j.val, hlt⟩
                  · rename_i hge
                    have hjeq : j.val = i := by omega
                    simpa [hjeq] using hdei'
                · intro j; dsimp only [is₁, ris₁]; split
                  · rename_i hlt
                    have hprev : (fun prev : Fin j.val => if h : prev.val < i then is₀ ⟨prev.val, h⟩ else ei') =
                        (fun prev : Fin j.val => is₀ ⟨prev.val, by have := prev.isLt; omega⟩) := by
                      funext prev; simp [show prev.val < i by have := prev.isLt; omega]
                    rw [hprev]
                    exact hisEq ⟨j.val, hlt⟩
                  · rename_i hge
                    have hjeq : j.val = i := by omega
                    have hprev : (fun prev : Fin j.val => if h : prev.val < i then is₀ ⟨prev.val, h⟩ else ei') =
                        (fun prev : Fin j.val => is₀ ⟨prev.val, by have := prev.isLt; omega⟩) := by
                      funext prev; simp [show prev.val < i by have := prev.isLt; omega]
                    rw [hprev]
                    cases j with | mk jv hjlt =>
                    dsimp only at hjeq; subst hjeq
                    exact hei'Eq
            · simp only [Bool.not_eq_true] at hc; simp [hc, guard] at hcall
    have hρ_0 : EnvRep E Γ_val (VEnv.mk (FLevel.params ℓ) psVs) RawLevel.param
        (Fin.append (fun p : Fin a => (.var ⟨p.val, by omega⟩ : Expr ζ ℓ n)) (Fin.elim0 : Fin 0 → Expr ζ ℓ n)) := by
      cases hρp with | mk h1 h2 h3 h4 =>
      refine .mk h1 h2 h3 fun idx hidx => ?_
      have h5 := h4 idx hidx
      have hfin : (⟨a + 0 - 1 - idx, by omega⟩ : Var (a + 0)) = Fin.castAdd 0 ⟨a - 1 - idx, by omega⟩ := Fin.ext (by simp)
      rw [hfin, Fin.append_left]
      exact h5
    obtain ⟨is', hdis, hisTy⟩ := hgo 0 (Nat.zero_le _) psVs (Array.mkEmpty idxTele.size) Fin.elim0 Fin.elim0
      (fun j => j.elim0) (fun j => j.elim0) hρ_0 h
    exact ⟨hargsSz, is', hdis, fun i => hcv.toLeft (hisTy i)⟩
  · simp [hsz] at h

end Metalean.Checker.Value
