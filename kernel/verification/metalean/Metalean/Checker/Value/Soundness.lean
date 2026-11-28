/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CaseFnDenotes
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inversion
import Metalean.Typing.Env
import Metalean.Typing.Structure
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Conversion
import Metalean.Metatheory.Unique

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Mutual fuel-indexed soundness invariant (internal to Stage 1) -/

private structure FuelSound {ζ : Sigs} (kE : KEnv) (E : Env ζ) (ℓ fuel : Nat) : Prop where
  eval :
    ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
      {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val},
      E[Γ] ⊢ ok →
      KExpr.Denotes E ℓ₀ k e e' →
      EnvRep E Γ ρ ls σ →
      eval kE ℓ fuel e ρ = some v →
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ v r ∧
        ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T
  apply :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ vf f →
      Val.Rep E Γ va a →
      apply kE ℓ fuel vf va = some vr →
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T
  whnf :
    ∀ {unfoldDelta : Bool} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v e →
      (∃ T, E[Γ] ⊢ e : T) →
      whnf kE ℓ fuel unfoldDelta n v = some w →
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ w r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T
  inferVal :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v e →
      (∃ T, E[Γ] ⊢ e : T) →
      inferVal kE ℓ fuel n v = some vt →
      ∃ T : Expr ζ ℓ n,
        Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T
  inferOnly :
    ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
      {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val},
      E[Γ] ⊢ ok →
      KExpr.Denotes E ℓ₀ k e e' →
      EnvRep E Γ ρ ls σ →
      (∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T) →
      inferOnly kE ℓ fuel n e ρ = some vt →
      ∃ T : Expr ζ ℓ n,
        Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T
  conv :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v₁ e₁ →
      Val.Rep E Γ v₂ e₂ →
      E[Γ] ⊢ e₁ : T₁ →
      E[Γ] ⊢ e₂ : T₂ →
      conv kE ℓ fuel n v₁ v₂ = true →
      E[Γ] ⊢ e₁ ≡ e₂ : T₁
  quote :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v e →
      (∃ T, E[Γ] ⊢ e : T) →
      quote kE ℓ fuel n v = some ke →
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n ke r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T
  infer :
    ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
      {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val},
      E[Γ] ⊢ ok →
      EnvRep E Γ ρ ls σ →
      EnvTyped E Γ σ →
      infer kE ℓ fuel n e ρ = some vt →
      ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
        KExpr.Denotes E ℓ₀ k e e' ∧
        Val.Rep E Γ vt T ∧
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T

/-! ### Reusable Soundness Helpers -/

private theorem typeEq_sort_right {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hAB : E[Γ] ⊢ A ≡ B typ) (hB : E[Γ] ⊢ B : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  have ⟨w, hw⟩ := hAB.sort_uniq hE hΓ
  have hu : w = u := (Defeq.uniqTy hE hΓ hw.right hB).sort_inj hE hΓ
  subst hu
  exact hw

private theorem typeEq_sort_left {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hAB : E[Γ] ⊢ A ≡ B typ) (hA : E[Γ] ⊢ A : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  have ⟨w, hw⟩ := hAB.sort_uniq hE hΓ
  have hu : w = u := (Defeq.uniqTy hE hΓ hw.left hA).sort_inj hE hΓ
  subst hu
  exact hw

private theorem typeEq_inst_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A : Expr ζ ℓ n} {C B : Expr ζ ℓ (n + 1)} {a : Expr ζ ℓ n}
    (hCB : E[Γ.snoc A] ⊢ C ≡ B typ) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ C.inst a ≡ B.inst a typ := by
  induction hCB using Relation.TransGen.trans_induction_on with
  | single h => obtain ⟨u, hu⟩ := h; exact .ofDefEq (hu.inst_congr₂ ha)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem applySpine_head_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {h : Expr ζ ℓ n} {sp : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ applySpine h sp : T) : ∃ Th, E[Γ] ⊢ h : Th := by
  induction sp generalizing T with
  | nil => exact ⟨T, ht⟩
  | cons a sp ih =>
    have ⟨_, _, hf, _, _⟩ := Defeq.app_inv ht
    exact ih hf

private theorem apps_congr_defeq {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ t : Expr ζ ℓ n} {as₁ as₂ : Fin m → Expr ζ ℓ n}
    (_hE : EnvWF E) (_hΓ : E[Γ] ⊢ ok)
    (hf : ∀ {T}, E[Γ] ⊢ f₁ : T → E[Γ] ⊢ f₁ ≡ f₂ : T)
    (ha : ∀ (i : Fin m) {T}, E[Γ] ⊢ as₁ i : T → E[Γ] ⊢ as₁ i ≡ as₂ i : T)
    (ht : E[Γ] ⊢ f₁.apps as₁ : t) :
    E[Γ] ⊢ f₁.apps as₁ ≡ f₂.apps as₂ : t := by
  induction m generalizing t with
  | zero => exact hf ht
  | succ m ih =>
    rw [Expr.apps_last] at ht
    rw [Expr.apps_last, Expr.apps_last]
    have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
    have ⟨_, hπ⟩ := hft.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := ih (fun i {_} h => ha i.castSucc h) hft
    have ha' := ha (Fin.last m) hat
    exact hres.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))

private theorem eval_array_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n ℓ₀ k m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {ks : Array KExpr} {es : Fin m → Expr ζ ℓ₀ k} {vs : Array Val}
    (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hsz : ks.size = m)
    (hden : ∀ i : Fin m, KExpr.Denotes E ℓ₀ k (ks[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hρ : EnvRep E Γ ρ ls σ)
    (hmap : ks.mapM (eval kE ℓ fuel · ρ) = some vs) :
    vs.size = m ∧
      ∃ rs : Fin m → Expr ζ ℓ n,
        (∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(by have := (array_mapM_eq_some hmap).1; omega)) (rs i)) ∧
        ∀ i : Fin m, ∀ T,
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ ≡ rs i : T := by
  obtain ⟨hvsz, hget⟩ := array_mapM_eq_some hmap
  have hsz' : vs.size = m := hvsz.trans hsz
  have hall : ∀ i : Fin m,
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (vs[i.val]'(hsz'.symm ▸ i.isLt)) r ∧
        ∀ T, E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun i =>
    ih.eval hΓ (hden i) hρ (hget i.val (hsz.symm ▸ i.isLt) (hsz'.symm ▸ i.isLt))
  choose rs hrs hdef using hall
  exact ⟨hsz', rs, hrs, hdef⟩

private theorem foldrSpineM_apply_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₀ vr : Val} {e₀ : Expr ζ ℓ n}
    {vsp : List Val} {sp' : List (Expr ζ ℓ n)}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hv₀ : Val.Rep E Γ v₀ e₀)
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hfold : foldrSpineM (apply kE ℓ fuel) v₀ vsp = some vr) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ applySpine e₀ sp' : T → E[Γ] ⊢ applySpine e₀ sp' ≡ r : T := by
  induction vsp generalizing sp' vr with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineM, Option.some.injEq] at hfold
      subst hfold
      exact ⟨e₀, hv₀, fun _ ht => ht⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [foldrSpineM, Bind.bind] at hfold
      cases hf : foldrSpineM (apply kE ℓ fuel) v₀ vsp with
      | none => rw [hf] at hfold; cases hfold
      | some vmid =>
        rw [hf] at hfold
        obtain ⟨rmid, hrmid, hdefmid⟩ := ihsp hlen
          (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hf
        have hva : Val.Rep E Γ va a := hsp 0 (Nat.zero_lt_succ _)
        obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ hrmid hva hfold
        refine ⟨r, hr, fun T ht => ?_⟩
        simp only [applySpine_cons] at ht ⊢
        have h1 : E[Γ] ⊢ .app (applySpine e₀ sp') a ≡ .app rmid a : T :=
          (Frame.app a).plug_defeq hE hΓ (fun h => hdefmid _ h) ht
        exact h1.trans (hdefr T h1.right)

private theorem array_foldlM_apply_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₀ vr : Val} {e₀ : Expr ζ ℓ n}
    {xs : Array Val} {es : Fin m → Expr ζ ℓ n}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hv₀ : Val.Rep E Γ v₀ e₀)
    (hsz : xs.size = m)
    (hxs : ∀ i : Fin m, Val.Rep E Γ (xs[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hfold : xs.foldlM (apply kE ℓ fuel) v₀ = some vr) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ e₀.apps es : T → E[Γ] ⊢ e₀.apps es ≡ r : T := by
  obtain ⟨steps, h0, hlast, hstep⟩ := array_foldlM_eq_some hfold
  suffices hgo : ∀ (k : Nat) (hk : k ≤ m),
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (steps ⟨k, by omega⟩) r ∧
        ∀ T, E[Γ] ⊢ e₀.apps (fun i : Fin k => es ⟨i.val, by omega⟩) : T →
          E[Γ] ⊢ e₀.apps (fun i : Fin k => es ⟨i.val, by omega⟩) ≡ r : T by
    obtain ⟨r, hr, hdef⟩ := hgo m (Nat.le_refl m)
    have hfin : (⟨m, by omega⟩ : Fin (xs.size + 1)) = Fin.last xs.size := Fin.ext (by simp [hsz])
    rw [hfin, hlast] at hr
    refine ⟨r, hr, fun T ht => ?_⟩
    simpa [Fin.eta] using hdef T (by simpa [Fin.eta] using ht)
  intro k
  induction k with
  | zero =>
    intro _
    have hfin : (⟨0, by omega⟩ : Fin (xs.size + 1)) = 0 := Fin.ext rfl
    rw [hfin, h0]
    exact ⟨e₀, hv₀, fun _ ht => by simpa [Expr.apps] using ht⟩
  | succ k ihk =>
    intro hk
    obtain ⟨rmid, hrmid, hdefmid⟩ := ihk (by omega)
    have hst := hstep ⟨k, by omega⟩
    have hcast : (⟨k, by omega⟩ : Fin xs.size).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
    have hsucc : (⟨k, by omega⟩ : Fin xs.size).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
    rw [hcast, hsucc] at hst
    obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ hrmid (hxs ⟨k, by omega⟩) hst
    refine ⟨r, hr, fun T ht => ?_⟩
    rw [Expr.apps_last] at ht ⊢
    have h1 : E[Γ] ⊢ .app (e₀.apps fun i : Fin k => es ⟨i.val, by omega⟩) (es ⟨k, by omega⟩) ≡
        .app rmid (es ⟨k, by omega⟩) : T :=
      (Frame.app (es ⟨k, by omega⟩)).plug_defeq hE hΓ (fun h => hdefmid _ h) ht
    exact h1.trans (hdefr T h1.right)

private theorem envRep_inst_levels {ℓ ℓ₀ m : Nat}
    {fls : Array FLevel} {rls : Fin m → RawLevel ℓ₀}
    {ls : Fin ℓ₀ → RawLevel ℓ} {ρls : Array FLevel}
    (hls : fls.size = m)
    (hdls : ∀ j : Fin m, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hρls : ρls.size = ℓ₀)
    (hdρls : ∀ j : Fin ℓ₀, FLevel.Denotes (ρls[j.val]'(hρls.symm ▸ j.isLt)) (ls j)) :
    ∀ j : Fin m,
      FLevel.Denotes ((fls.map (·.inst ρls))[j.val]'(by simp [hls])) ((rls j).inst ls) := by
  intro j
  simp only [Array.getElem_map]
  exact (hdls j).inst hρls hdρls

private theorem level_inst_mk {ℓ ℓ₀ : Nat} (ls : Fin ℓ₀ → RawLevel ℓ) (rl : RawLevel ℓ₀) :
    Level.inst (fun j => (⟦ls j⟧ : Level ℓ)) (⟦rl⟧ : Level ℓ₀) = ⟦rl.inst ls⟧ :=
  (Level.mk_inst ls rl).symm

private theorem level_mk_inst_fn {ℓ ℓ₀ m : Nat} (rls : Fin m → RawLevel ℓ₀)
    (ls : Fin ℓ₀ → RawLevel ℓ) :
    (fun j : Fin m => Level.inst (fun i => (⟦ls i⟧ : Level ℓ)) (⟦rls j⟧ : Level ℓ₀)) =
      (fun j : Fin m => (⟦(rls j).inst ls⟧ : Level ℓ)) := by
  funext j
  exact (Level.mk_inst ls (rls j)).symm

private theorem expr_apps_zero_eq {ζ : Sigs} {ℓ n k : Nat} (hk : k = 0)
    (e : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) : e.apps args = e := by
  subst hk; rfl

private theorem ctors_congr_sort {ι : IndSig} {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val) :
    ι.ctors s₁ c₁ = ι.ctors s₂ c₂ := by
  subst hs; congr 1; exact Fin.ext hc

private theorem isStructure_congr_sort {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    (hst : I.IsStructure s₁ c₁) : I.IsStructure s₂ c₂ := by
  subst hs; obtain rfl : c₁ = c₂ := Fin.ext hc; exact hst

private theorem projTerm_congr_sort {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    {E : Env ζ} {η : Head ζ (.inductive ι)}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    (hst : (E.get η).block.IsStructure s₁ c₁)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {f₁ : Fin (ι.ctors s₁ c₁).nfields} {f₂ : Fin (ι.ctors s₂ c₂).nfields}
    (hf : f₁.val = f₂.val) (maj : Expr ζ ℓ n) :
    hst.projTerm η ls ps f₁ maj =
      (isStructure_congr_sort hs hc hst).projTerm η ls ps f₂ maj := by
  subst hs; obtain rfl : c₁ = c₂ := Fin.ext hc; obtain rfl : f₁ = f₂ := Fin.ext hf; rfl

private theorem fin_val_eq_of_heq {a b : Nat} {x : Fin a} {y : Fin b} (hab : a = b) (h : x ≍ y) :
    x.val = y.val := by
  subst hab; cases eq_of_heq h; rfl

private def exprCast {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) : Expr ζ ℓ k₂ :=
  h ▸ e

private def ctxCast {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : Ctx ζ ℓ a₂ b₂ :=
  ha ▸ hb ▸ Δ

private theorem exprCast_heq {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) :
    exprCast h e ≍ e := by subst h; rfl

private theorem ctxCast_heq {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : ctxCast ha hb Δ ≍ Δ := by subst ha; subst hb; rfl

private theorem exprCast_instL_heq {ζ : Sigs} {ℓ ℓ' k₁ k₂ : Nat} (h : k₁ = k₂)
    (ls : Param ℓ → Level ℓ') (e : Expr ζ ℓ k₁) :
    (exprCast h e).instL ls ≍ e.instL ls := by subst h; rfl

private theorem ctxCast_instL_heq {ζ : Sigs} {ℓ ℓ' a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ls : Param ℓ → Level ℓ') (Δ : Ctx ζ ℓ a₁ b₁) :
    (ctxCast ha hb Δ){ls} ≍ Δ{ls} := by subst ha; subst hb; rfl

private theorem tele_le {α : Nat → Type _} {a b : Nat} (Δ : Tele α a b) : a ≤ b := by
  induction Δ with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

private theorem tele_eq_nil {α : Nat → Type _} {a : Nat} (Δ : Tele α a a) : Δ = .nil := by
  generalize hb : a = b at Δ
  cases Δ with
  | nil => rfl
  | snoc Δ' _ => exact absurd (tele_le Δ') (by omega)

private theorem recField_iotaIH_zero {ζ : Sigs} {ℓ n nfields arity : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {target : ι.SortIdx}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {σ : Subst ζ ℓ (ι.nparams + nfields) n} {r : Expr ζ ℓ n}
    (rf : RecField ζ ι nfields arity target) (har0 : arity = 0)
    (hk : ι.nparams + nfields + arity = ι.nparams + nfields) :
    rf.iotaIH η ls l ps ms mins σ r =
      .recr η target ls l ps ms mins
        (fun i => ((exprCast hk ((rf.indices i).instSelf η)).instL ls).subst σ) r := by
  subst har0
  cases rf with | mk tele indices _ =>
  have hnil : tele = .nil := tele_eq_nil tele
  subst hnil
  unfold RecField.iotaIH RecField.instantiatedTelescope RecField.instantiatedIndices
  simp only [Ctx.lam, Tele.foldr, Expr.applyBound, Expr.wkN, Subst.liftN, exprCast, Ctx.substN]
  rfl

private theorem auxCtor_iotaIH_zero {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (ac : AuxCtor ζ ι a (ι.auxCtors a c)) (r : Fin (ι.auxCtors a c).nIhs)
    (har0 : (ι.auxCtors a c).ihArity r = 0)
    {k' : Nat} (hk : ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity r = k')
    {σ' : Subst ζ ℓ k' n} (hσ : Fin.append (Fin.append ps fds) recFds ≍ σ') :
    ac.iotaIH η ls l ps ms mins fds recFds r =
      .recr η ((ι.auxCtors a c).ihTarget r) ls l ps ms mins
        (fun i => ((exprCast hk ((ac.ihIndices r i).instSelf η)).instL ls).subst σ')
        (Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos r)) := by
  cases ac with | mk ihTele ihIndices h1 h2 =>
  unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
  dsimp only
  clear h1 h2
  generalize hΔ : ihTele r = Δ
  generalize hi : ihIndices r = inds
  clear hΔ hi ihTele ihIndices
  generalize (ι.auxCtors a c).ihArity r = ar at Δ inds har0 hk
  subst har0
  have hnil : Δ = .nil := tele_eq_nil Δ
  subst hnil
  simp only [Ctx.lam, Tele.foldr, Expr.applyBound, Expr.wkN, Subst.liftN, Ctx.substN]
  congr 1; funext i
  exact eq_of_heq (congr(Expr.subst (m := $hk) $hσ $((exprCast_instL_heq hk ls ((inds i).instSelf η)).symm)))

/-! ### Step 1: `eval_step` -/

private theorem eval_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
      {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val},
      E[Γ] ⊢ ok →
      KExpr.Denotes E ℓ₀ k e e' →
      EnvRep E Γ ρ ls σ →
      eval kE ℓ (fuel + 1) e ρ = some v →
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ v r ∧
        ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T := by
  intro n ℓ₀ k Γ e e' ρ ls σ v hΓ hden hρ hev
  cases hρ with | @mk flsρ vsρ _ _ _ _ hρls hdρls hρvs hdρvs =>
  have hρ' := EnvRep.mk hρls hdρls hρvs hdρvs
  cases hden with
  | @bvar _ idx hlt =>
    simp only [eval, VEnv.values] at hev
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hev
    subst hev
    refine ⟨σ ⟨k - 1 - idx, by omega⟩, hdρvs idx hlt, fun T ht => ?_⟩
    simpa [Expr.instL, Expr.subst] using ht
  | @sort _ fl rl hl =>
    simp only [eval, VEnv.levels, Option.some.injEq] at hev
    subst hev
    refine ⟨.sort ⟦rl.inst ls⟧, .sort (hl.inst hρls hdρls), fun T ht => ?_⟩
    simpa [Expr.instL, Expr.subst, level_inst_mk] using ht
  | @const _ pos nlevels kind η fls rls hlu hsz hdls =>
    simp only [eval, VEnv.levels, Option.some.injEq] at hev
    subst hev
    refine ⟨.const η (fun j => ⟦(rls j).inst ls⟧),
      .neutral (sp' := []) (.const hlu (by simp [hsz]) (envRep_inst_levels hsz hdls hρls hdρls)) rfl
        (fun _ hi => absurd hi (by simp)),
      fun T ht => ?_⟩
    simpa [Expr.instL, Expr.subst, level_mk_inst_fn] using ht
  | @ind _ pos s ι η fls fps fis rls ps' hs is' hlu hls hdls hps hdps his hdis =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hmp : fps.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
    | none => rw [hmp] at hev; cases hev
    | some vps =>
      rw [hmp, Option.bind_some] at hev
      cases hmi : fis.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
      | none => rw [hmi] at hev; cases hev
      | some vis =>
        rw [hmi, Option.bind_some, Option.some.injEq] at hev
        subst hev
        obtain ⟨hvps, rps, hrps, hdefps⟩ := eval_array_sound ih hΓ hps hdps hρ' hmp
        obtain ⟨hvis, ris, hris, hdefis⟩ := eval_array_sound ih hΓ his hdis hρ' hmi
        refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
          .neutral (sp' := []) (.ind hs hlu (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls) hvps hrps hvis hris)
            rfl (fun _ hi => absurd hi (by simp)),
          fun T ht => ?_⟩
        simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at ht ⊢
        have ⟨ps₁, is₁, hps₁, his₁, hT⟩ := Defeq.ind_inv ht
        have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
        have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
        exact hT.symm.conv ((Defeq.indDF hps₁ his₁).symm.trans (Defeq.indDF hps₂ his₂))
  | @ctor _ pos s c ι η fls fps ffds frecFds rls ps' hs hc fds' recFds'
      hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hmp : fps.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
    | none => rw [hmp] at hev; cases hev
    | some vps =>
      rw [hmp, Option.bind_some] at hev
      cases hmf : ffds.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
      | none => rw [hmf] at hev; cases hev
      | some vfds =>
        rw [hmf, Option.bind_some] at hev
        cases hmr : frecFds.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
        | none => rw [hmr] at hev; cases hev
        | some vrec =>
          rw [hmr, Option.bind_some, Option.some.injEq] at hev
          subst hev
          obtain ⟨hvps, rps, hrps, hdefps⟩ := eval_array_sound ih hΓ hps hdps hρ' hmp
          obtain ⟨hvfds, rfds, hrfds, hdeffds⟩ := eval_array_sound ih hΓ hfds hdfds hρ' hmf
          obtain ⟨hvrec, rrec, hrrec, hdefrec⟩ := eval_array_sound ih hΓ hrec hdrec hρ' hmr
          refine ⟨.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦(rls j).inst ls⟧) rps rfds rrec,
            .neutral (sp' := []) (.ctor hs hc hlu (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls)
              hvps hrps hvfds hrfds hvrec hrrec) rfl (fun _ hi => absurd hi (by simp)),
            fun T ht => ?_⟩
          simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at ht ⊢
          have hB := hE.inductiveWF η
          have ⟨ps₁, fds₁, rec₁, hps₁, hfds₁, hrec₁, _, hT⟩ := Defeq.ctor_inv ht
          have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
          have hfds₂ := fun f => (hfds₁ f).trans (hdeffds f _ (hfds₁ f).right)
          have hrec₂ := fun f => (hrec₁ f).trans (hdefrec f _ (hrec₁ f).right)
          have hleft := Defeq.ctorDF hps₁ hfds₁ hrec₁
            (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁ (fun g _ => hfds₁ g))
            (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁ hfds₁).choose_spec)
            (Defeq.indDF hps₁ fun i => hB.targetIndex_congr _ _ i hps₁ hfds₁)
          have hright := Defeq.ctorDF hps₂ hfds₂ hrec₂
            (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₂ (fun g _ => hfds₂ g))
            (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₂ hfds₂).choose_spec)
            (Defeq.indDF hps₂ fun i => hB.targetIndex_congr _ _ i hps₂ hfds₂)
          exact hT.symm.conv (hleft.symm.trans hright)
  | @recr _ pos sNat ι η s fls fl fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
      hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hmp : fps.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
    | none => rw [hmp] at hev; cases hev
    | some vps =>
      rw [hmp, Option.bind_some] at hev
      cases hmm : fms.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
      | none => rw [hmm] at hev; cases hev
      | some vms =>
        rw [hmm, Option.bind_some] at hev
        cases hmmin : fmins.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
        | none => rw [hmmin] at hev; cases hev
        | some vmins =>
          rw [hmmin, Option.bind_some] at hev
          cases hmi : fis.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
          | none => rw [hmi] at hev; cases hev
          | some vis =>
            rw [hmi, Option.bind_some] at hev
            cases hmaj : eval kE ℓ fuel fmaj (VEnv.mk flsρ vsρ) with
            | none => rw [hmaj] at hev; cases hev
            | some vmaj =>
              rw [hmaj, Option.bind_some, Option.some.injEq] at hev
              subst hev
              obtain ⟨hvps, rps, hrps, hdefps⟩ := eval_array_sound ih hΓ hps hdps hρ' hmp
              obtain ⟨hvms_sz, hvms_get⟩ := array_mapM_eq_some hmm
              have hvms : vms.size = ι.motiveCount := hvms_sz.trans hms
              have hallms : ∀ t : ι.SortIdx,
                  ∃ r, Val.Rep E Γ (vms[ι.motiveIdx t]'(hvms.symm ▸ ι.motiveIdx_lt t)) r ∧
                  ∀ T, E[Γ] ⊢ ((ms' t).instL fun j => ⟦ls j⟧).subst σ : T →
                    E[Γ] ⊢ ((ms' t).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun t =>
                ih.eval hΓ (hdms t) hρ' (hvms_get _ (hms.symm ▸ ι.motiveIdx_lt t) (hvms.symm ▸ ι.motiveIdx_lt t))
              choose rms hrms hdefms using hallms
              obtain ⟨hvmins_sz, hvmins_get⟩ := array_mapM_eq_some hmmin
              have hvmins : vmins.size = ι.minorCount := hvmins_sz.trans hmins
              have hallmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
                  ∃ r, Val.Rep E Γ (vmins[ι.minorIdx t c]'(hvmins.symm ▸ ι.minorIdx_lt t c)) r ∧
                  ∀ T, E[Γ] ⊢ ((mins' t c).instL fun j => ⟦ls j⟧).subst σ : T →
                    E[Γ] ⊢ ((mins' t c).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun t c =>
                ih.eval hΓ (hdmins t c) hρ'
                  (hvmins_get _ (hmins.symm ▸ ι.minorIdx_lt t c) (hvmins.symm ▸ ι.minorIdx_lt t c))
              choose rmins hrmins hdefmins using hallmins
              obtain ⟨hvis, ris, hris, hdefis⟩ := eval_array_sound ih hΓ his hdis hρ' hmi
              obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.eval hΓ hdmaj hρ' hmaj
              refine ⟨.recr η s (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ rps rms rmins ris rmaj,
                .neutral (sp' := []) (.recr hlu hs (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls)
                  (hdl.inst hρls hdρls) hvps hrps hvms hrms hvmins hrmins hvis hris hrmaj)
                  rfl (fun _ hi => absurd hi (by simp)),
                fun T ht => ?_⟩
              simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
              have hB := hE.inductiveWF η
              have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres, hT⟩ :=
                Defeq.recr_inv ht
              have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
              have hms₂ := fun t => (hms₁ t).trans (hdefms t _ (hms₁ t).right)
              have hmins₂ := fun t c => (hmins₁ t c).trans (hdefmins t c _ (hmins₁ t c).right)
              have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
              have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
              have hres₂ := hB.motiveResult_congr s hΓ hps₂ (hms₂ s) his₂ hmaj₂
              exact hT.symm.conv
                ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres).symm.trans
                  (Defeq.recrDF hallowed hps₂ hms₂ hmins₂ his₂ hmaj₂ hres₂))
  | @quot _ pos η fl rl kα kr α' r' hlu hl hdα hdr =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hα : eval kE ℓ fuel kα (VEnv.mk flsρ vsρ) with | none => rw [hα] at hev; cases hev | some vα =>
    rw [hα, Option.bind_some] at hev
    cases hr : eval kE ℓ fuel kr (VEnv.mk flsρ vsρ) with | none => rw [hr] at hev; cases hev | some vr =>
    rw [hr, Option.bind_some, Option.some.injEq] at hev; subst hev
    obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hdα hρ' hα
    obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hdr hρ' hr
    refine ⟨.quot η ⟦rl.inst ls⟧ rα rr,
      .neutral (sp' := []) (.quot hlu (hl.inst hρls hdρls) hrα hrr) rfl (fun _ hi => absurd hi (by simp)),
      fun T ht => ?_⟩
    simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
    have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv ht
    exact ht.quot_inv.symm.conv (.quotDF (hdefα _ hαt) (hdefr _ hrt))
  | @quotMk _ pos η fl rl kα kr ka α' r' a' hlu hl hdα hdr hda =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hα : eval kE ℓ fuel kα (VEnv.mk flsρ vsρ) with | none => rw [hα] at hev; cases hev | some vα =>
    rw [hα, Option.bind_some] at hev
    cases hr : eval kE ℓ fuel kr (VEnv.mk flsρ vsρ) with | none => rw [hr] at hev; cases hev | some vr =>
    rw [hr, Option.bind_some] at hev
    cases ha : eval kE ℓ fuel ka (VEnv.mk flsρ vsρ) with | none => rw [ha] at hev; cases hev | some va =>
    rw [ha, Option.bind_some, Option.some.injEq] at hev; subst hev
    obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hdα hρ' hα
    obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hdr hρ' hr
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ hda hρ' ha
    refine ⟨.quotMk η ⟦rl.inst ls⟧ rα rr ra,
      .neutral (sp' := []) (.quotMk hlu (hl.inst hρls hdρls) hrα hrr hra) rfl (fun _ hi => absurd hi (by simp)),
      fun T ht => ?_⟩
    simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
    have ⟨α₁, r₁, a₁, hα₁, hr₁, ha₁, hT⟩ := Defeq.quotMk_prem ht
    have hα₂ := hα₁.trans (hdefα _ hα₁.right)
    have hr₂ := hr₁.trans (hdefr _ hr₁.right)
    have ha₂ := ha₁.trans (hdefa _ ha₁.right)
    exact hT.symm.conv ((Defeq.quotMkDF hα₁ hr₁ ha₁).symm.trans (Defeq.quotMkDF hα₂ hr₂ ha₂))
  | @quotLift _ pos η fl₁ fl₂ rl₁ rl₂ kα kr kβ kf kh ka α' r' β' f' h' a' hlu hl₁ hl₂ hdα hdr hdβ hdf hdh hda =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hα : eval kE ℓ fuel kα (VEnv.mk flsρ vsρ) with | none => rw [hα] at hev; cases hev | some vα =>
    rw [hα, Option.bind_some] at hev
    cases hr : eval kE ℓ fuel kr (VEnv.mk flsρ vsρ) with | none => rw [hr] at hev; cases hev | some vr =>
    rw [hr, Option.bind_some] at hev
    cases hβ : eval kE ℓ fuel kβ (VEnv.mk flsρ vsρ) with | none => rw [hβ] at hev; cases hev | some vβ =>
    rw [hβ, Option.bind_some] at hev
    cases hf : eval kE ℓ fuel kf (VEnv.mk flsρ vsρ) with | none => rw [hf] at hev; cases hev | some vf =>
    rw [hf, Option.bind_some] at hev
    cases hh : eval kE ℓ fuel kh (VEnv.mk flsρ vsρ) with | none => rw [hh] at hev; cases hev | some vh =>
    rw [hh, Option.bind_some] at hev
    cases ha : eval kE ℓ fuel ka (VEnv.mk flsρ vsρ) with | none => rw [ha] at hev; cases hev | some va =>
    rw [ha, Option.bind_some, Option.some.injEq] at hev; subst hev
    obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hdα hρ' hα
    obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hdr hρ' hr
    obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hΓ hdβ hρ' hβ
    obtain ⟨rf, hrf, hdeff⟩ := ih.eval hΓ hdf hρ' hf
    obtain ⟨rh, hrh, hdefh⟩ := ih.eval hΓ hdh hρ' hh
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ hda hρ' ha
    refine ⟨.quotLift η ⟦rl₁.inst ls⟧ ⟦rl₂.inst ls⟧ rα rr rβ rf rh ra,
      .neutral (sp' := []) (.quotLift hlu (hl₁.inst hρls hdρls) (hl₂.inst hρls hdρls)
        hrα hrr hrβ hrf hrh hra) rfl (fun _ hi => absurd hi (by simp)),
      fun T ht => ?_⟩
    simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
    have ⟨α₁, r₁, β₁, f₁, h₁, a₁, hα₁, hr₁, hβ₁, hf₁, hh₁, ha₁, hT⟩ := Defeq.quotLift_prem ht
    exact hT.symm.conv
      ((Defeq.quotLiftDF hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁).symm.trans
        (Defeq.quotLiftDF (hα₁.trans (hdefα _ hα₁.right)) (hr₁.trans (hdefr _ hr₁.right))
          (hβ₁.trans (hdefβ _ hβ₁.right)) (hf₁.trans (hdeff _ hf₁.right))
          (hh₁.trans (hdefh _ hh₁.right)) (ha₁.trans (hdefa _ ha₁.right))))
  | @quotInd _ pos η fl rl kα kr kβ kf ka α' r' β' f' a' hlu hl hdα hdr hdβ hdf hda =>
    simp only [eval, VEnv.levels, Bind.bind] at hev
    cases hα : eval kE ℓ fuel kα (VEnv.mk flsρ vsρ) with | none => rw [hα] at hev; cases hev | some vα =>
    rw [hα, Option.bind_some] at hev
    cases hr : eval kE ℓ fuel kr (VEnv.mk flsρ vsρ) with | none => rw [hr] at hev; cases hev | some vr =>
    rw [hr, Option.bind_some] at hev
    cases hβ : eval kE ℓ fuel kβ (VEnv.mk flsρ vsρ) with | none => rw [hβ] at hev; cases hev | some vβ =>
    rw [hβ, Option.bind_some] at hev
    cases hf : eval kE ℓ fuel kf (VEnv.mk flsρ vsρ) with | none => rw [hf] at hev; cases hev | some vf =>
    rw [hf, Option.bind_some] at hev
    cases ha : eval kE ℓ fuel ka (VEnv.mk flsρ vsρ) with | none => rw [ha] at hev; cases hev | some va =>
    rw [ha, Option.bind_some, Option.some.injEq] at hev; subst hev
    obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hdα hρ' hα
    obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hdr hρ' hr
    obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hΓ hdβ hρ' hβ
    obtain ⟨rf, hrf, hdeff⟩ := ih.eval hΓ hdf hρ' hf
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ hda hρ' ha
    refine ⟨.quotInd η ⟦rl.inst ls⟧ rα rr rβ rf ra,
      .neutral (sp' := []) (.quotInd hlu (hl.inst hρls hdρls) hrα hrr hrβ hrf hra) rfl
        (fun _ hi => absurd hi (by simp)),
      fun T ht => ?_⟩
    simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
    have ⟨α₁, r₁, β₁, f₁, a₁, hα₁, hr₁, hβ₁, hf₁, ha₁, hres, hT⟩ := Defeq.quotInd_prem ht
    have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
    have ha₂ := ha₁.trans (hdefa _ ha₁.right)
    have ⟨_, hm⟩ := hβ₁.regular
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres₂ : E[Γ] ⊢ .app β₁ a₁ ≡ .app rβ ra : .prop :=
      .appDF hq hp hβ₂ ha₂ (hp.inst_congr ha₂)
    exact hT.symm.conv
      ((Defeq.quotIndDF hα₁ hr₁ hβ₁ hf₁ ha₁ hres).symm.trans
        (Defeq.quotIndDF (hα₁.trans (hdefα _ hα₁.right)) (hr₁.trans (hdefr _ hr₁.right))
          hβ₂ (hf₁.trans (hdeff _ hf₁.right)) ha₂ hres₂))
  | @app _ kf ka f' a' hdf hda =>
    simp only [eval, Bind.bind] at hev
    cases hf : eval kE ℓ fuel kf (VEnv.mk flsρ vsρ) with | none => rw [hf] at hev; cases hev | some vf =>
    rw [hf, Option.bind_some] at hev
    cases ha : eval kE ℓ fuel ka (VEnv.mk flsρ vsρ) with | none => rw [ha] at hev; cases hev | some va =>
    rw [ha, Option.bind_some] at hev
    obtain ⟨rf, hrf, hdeff⟩ := ih.eval hΓ hdf hρ' hf
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ hda hρ' ha
    obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ hrf hra hev
    refine ⟨r, hr, fun T ht => ?_⟩
    simp only [Expr.instL, Expr.subst] at ht ⊢
    have ⟨_, _, hft, hat, hT⟩ := Defeq.app_inv ht
    have ⟨_, hπ⟩ := hft.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := hdeff _ hft
    have ha' := hdefa _ hat
    have happ : E[Γ] ⊢ .app _ _ ≡ .app rf ra : T :=
      hT.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))
    exact happ.trans (hdefr T happ.right)
  | lam hdd hdb =>
    simp only [eval, Option.some.injEq] at hev
    subst hev
    exact ⟨_, .lam hρ' hdd hdb, fun _ ht => ht⟩
  | forallE hdd hdb =>
    simp only [eval, Option.some.injEq] at hev
    subst hev
    exact ⟨_, .pi hρ' hdd hdb, fun _ ht => ht⟩
  | @letE _ kt kv kb t' v' b' hdt hdv hdb =>
    simp only [eval, Bind.bind] at hev
    cases hv : eval kE ℓ fuel kv (VEnv.mk flsρ vsρ) with | none => rw [hv] at hev; cases hev | some vv =>
    rw [hv, Option.bind_some] at hev
    obtain ⟨rv, hrv, hdefv⟩ := ih.eval hΓ hdv hρ' hv
    obtain ⟨r, hr, hdefr⟩ := ih.eval hΓ hdb (hρ'.push hrv) hev
    refine ⟨r, hr, fun T ht => ?_⟩
    simp only [Expr.instL, Expr.subst] at ht ⊢
    have hzeta := WHRed.zeta_defeq hE hΓ ht
    have ⟨_, _, hvalt, _, _⟩ := Defeq.letE_inv ht hΓ
    have heqv := hdefv _ hvalt
    have hinst_ty : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) : T := by
      rw [← Expr.inst_subst_lift]; exact hzeta.right
    have hsub : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) ≡
        (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T :=
      Defeq.subst_congr_or_eq hE hΓ (fun w => by
        cases w using Fin.lastCases with
        | last => exact .inr ⟨_, by simpa using heqv⟩
        | cast u => exact .inl (by simp)) hinst_ty
    have hsub' : E[Γ] ⊢ ((b'.instL fun j => ⟦ls j⟧).subst σ.lift).inst ((v'.instL fun j => ⟦ls j⟧).subst σ) ≡
        (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T := by
      rw [Expr.inst_subst_lift]
      exact hsub
    exact hzeta.trans (hsub'.trans (hdefr T hsub.right))

/-! ### Step 2: `apply_step` -/

private theorem apply_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ vf f →
      Val.Rep E Γ va a →
      apply kE ℓ (fuel + 1) vf va = some vr →
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T := by
  intro n Γ vf va vr f a hΓ hf ha happ
  cases hf with
  | sort => simp [apply] at happ
  | pi => simp [apply] at happ
  | lamType => simp [apply] at happ
  | @lam dom body ρ ℓ₀ k ls σ dom' body' hρ _ hdb =>
    simp only [apply] at happ
    obtain ⟨r, hr, hdefr⟩ := ih.eval hΓ hdb (hρ.push ha) happ
    refine ⟨r, hr, fun T ht => ?_⟩
    have hbeta := WHRed.beta_defeq hE hΓ ht
    have hright : E[Γ] ⊢ (body'.instL fun j => ⟦ls j⟧).subst (σ.extend a) : T := by
      rw [← Expr.inst_subst_lift]; exact hbeta.right
    have h1 := hdefr T hright
    exact hbeta.trans (by rw [Expr.inst_subst_lift]; exact h1)
  | neutral hhd hlen hsp =>
    simp only [apply, Option.some.injEq] at happ
    subst happ
    refine ⟨.app (applySpine _ _) a,
      .neutral (sp' := a :: _) hhd (by simp [hlen]) (fun i hi => by
        cases i with
        | zero => exact ha
        | succ j => exact hsp j (by simpa using hi)),
      fun _ ht => ht⟩

/-! ### Step 3: `whnf_step` (with primary & auxiliary recursor helpers) -/

private theorem whnf_recr_primary_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n pos : Nat}
    {unfoldDelta : Bool} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {s₀ : Fin ι.nsorts}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vps vms vmins vis : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {is' : Fin (ι.nindices s₀) → Expr ζ ℓ n} {maj' : Expr ζ ℓ n}
    {sp' : List (Expr ζ ℓ n)}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hkI : kE[pos]? = some (.inductive kI))
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : vis.size = ι.nindices s₀)
    (hdis : ∀ i : Fin (ι.nindices s₀), Val.Rep E Γ (vis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : ∃ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hw : whnf kE ℓ (fuel + 1) unfoldDelta n
      (.neutral (.recr pos (.inl s₀.val) fls fl vps vms vmins vis vmaj) vsp) = some w) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
        E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r : T := by
  have hvRep : Val.Rep E Γ (.neutral (.recr pos (.inl s₀.val) fls fl vps vms vmins vis vmaj) vsp)
      (applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp') :=
    .neutral (.recr hlu rfl hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj) hlen hsp
  obtain ⟨T0, hT0⟩ := ht0
  obtain ⟨Th, hrecTy⟩ := applySpine_head_typed hT0
  simp only [whnf, hkI] at hw
  split at hw
  · -- Primary K-like reduction (Theorem 2.9)
    rename_i res hkl
    have hs_lt : s₀.val < kI.ctors.size := by rw [hden.ctorsSize]; exact s₀.isLt
    simp only [Array.getElem?_eq_getElem hs_lt, Bind.bind, Option.bind_some] at hkl
    split at hkl; swap; cases hkl
    rename_i hnc1
    simp only [beq_iff_eq] at hnc1
    have hc0_lt : 0 < ι.nctors s₀ := by rw [← hden.ctorsRow s₀, hnc1]; omega
    let c₀ : Fin (ι.nctors s₀) := ⟨0, hc0_lt⟩
    have hcden := hden.ctors s₀ c₀
    have hkc_eq : (kI.ctors[s₀.val]'hs_lt)[0]! = (kI.ctors[s₀.val]'hs_lt)[0]'(by omega) :=
      getElem!_pos _ 0 (by omega)
    rw [hkc_eq] at hkl
    split at hkl; swap; cases hkl
    rename_i hcond
    simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hcond
    obtain ⟨⟨hord0, hrec0⟩, hlev0⟩ := hcond
    have hnf0 : (ι.ctors s₀ c₀).nfields = 0 := by rw [← hcden.ordinarySize]; exact hord0
    have hnr0 : (ι.ctors s₀ c₀).nrecFields = 0 := by rw [← hcden.recursiveSize]; exact hrec0
    cases hci : ((kI.ctors[s₀.val]'hs_lt)[0]'(by omega)).targetIndices.mapM
        (eval kE ℓ fuel · (VEnv.mk fls vps.toList.reverse)) with
    | none => rw [hci] at hkl; cases hkl
    | some ctorIs =>
      rw [hci, Option.bind_some] at hkl
      split at hkl; swap; simp at hkl
      rename_i hallConv
      have hmi_eq : kI.minorIdx (.inl s₀.val) 0 = ι.minorIdx (.inl s₀) c₀ :=
        hden.minorIdx_eq (.inl s₀) c₀
      have hmi_lt : kI.minorIdx (.inl s₀.val) 0 < vmins.size := by
        rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inl s₀) c₀
      rw [Array.getElem?_eq_getElem hmi_lt] at hkl
      simp only [Option.some.injEq] at hw hkl; subst hw
      cases hfold : foldrSpineM (apply kE ℓ fuel) (vmins[kI.minorIdx (.inl s₀.val) 0]'hmi_lt) vsp with
      | none => rw [hfold] at hkl; cases hkl
      | some v' =>
        rw [hfold, Option.bind_some] at hkl
        have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inl s₀.val) 0]'hmi_lt) (mins' (.inl s₀) c₀) := by
          simpa [hmi_eq] using hdmins (.inl s₀) c₀
        obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ hminRep hlen hsp hfold
        have hB := hE.inductiveWF η
        have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hrecTy
        have hpsu p := hB.paramType_conv p hps₁
        have hisu i := hB.indexType_conv i hps₁ his₁
        have hlevEq : (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} = .zero := by
          obtain ⟨rlI, hrlI, heqI⟩ := hden.level
          rw [← heqI, ← Level.mk_inst]
          exact kLevelEq_sound hlev0 (hrlI.inst hls hdls) .zero
        have hindProp : E[Γ] ⊢ .ind η s₀ (fun j => ⟦rls j⟧) ps' is' : .prop := by
          have h2 : E[Γ] ⊢ .ind η s₀ (fun j => ⟦rls j⟧) ps₁ is₁ ≡
              .ind η s₀ (fun j => ⟦rls j⟧) ps' is' : .sort ((E.get η).block.level{fun j => ⟦rls j⟧}) :=
            Defeq.indDF hps₁ his₁
          rw [hlevEq] at h2; exact h2.right
        have hmajTy : E[Γ] ⊢ maj' : .ind η s₀ (fun j => ⟦rls j⟧) ps' is' :=
          (TypeEq.ofDefEq (Defeq.indDF hps₁ his₁)).conv (by simpa [Inductive.sortType_inl] using hmaj₁.right)
        have hρps : EnvRep E Γ (VEnv.mk fls vps.toList.reverse) rls
            (Fin.append ps' (fun f : Fin (ι.ctors s₀ c₀).nfields => absurd f.isLt (by omega))) := by
          refine .mk hls hdls (by simp [hps, hnf0]) fun idx hidx => ?_
          rw [List.getElem_reverse]
          have hv : (⟨ι.nparams + (ι.ctors s₀ c₀).nfields - 1 - idx, by omega⟩ :
              Var (ι.nparams + (ι.ctors s₀ c₀).nfields)) =
              Fin.castAdd _ ⟨ι.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
          rw [hv, Fin.append_left]
          simpa [hps, hnf0] using hdps ⟨ι.nparams - 1 - idx, by omega⟩
        obtain ⟨hctorIsSz, rctorIs, hrctorIs, hdefCtorIs⟩ :=
          eval_array_sound ih hΓ hcden.targetSize hcden.targetIndices hρps hci
        let fds0 : Fin (ι.ctors s₀ c₀).nfields → Expr ζ ℓ n := fun f => absurd f.isLt (by omega)
        let rec0 : Fin (ι.ctors s₀ c₀).nrecFields → Expr ζ ℓ n := fun f => absurd f.isLt (by omega)
        have hctorTy0 : E[Γ] ⊢ .ctor η s₀ c₀ (fun j => ⟦rls j⟧) ps' fds0 rec0 :
            .ind η s₀ (fun j => ⟦rls j⟧) ps' (fun i =>
              ((((E.get η).block.ctors s₀ c₀).targetIndices i).instL fun j => ⟦rls j⟧).subst
                (Fin.append ps' fds0)) :=
          Defeq.ctorDF
            (fds₁ := fds0) (fds₂ := fds0) (recFds₁ := rec0) (recFds₂ := rec0)
            (fieldLevels := fun f => absurd f.isLt (by omega))
            (recFieldLevels := fun f => absurd f.isLt (by omega))
            hpsu (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
            (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
            (Defeq.indDF hpsu fun i =>
              (hB.targetIndex_congr s₀ c₀ i hpsu (fds₁ := fds0) (fds₂ := fds0)
                (fun f => absurd f.isLt (by omega))).left)
        have ⟨_, hconvIdx⟩ := all2Arr_eq_true hallConv
        have hisEq : ∀ i : Fin (ι.nindices s₀),
            E[Γ] ⊢ is' i ≡
              ((((E.get η).block.ctors s₀ c₀).targetIndices i).instL fun j => ⟦rls j⟧).subst
                (Fin.append ps' fds0) :
              (E.get η).block.indexType (fun j => ⟦rls j⟧) s₀ ps' is' i := by
          intro i
          have hti := (hB.targetIndex_congr s₀ c₀ i hpsu (fds₁ := fds0) (fds₂ := fds0)
            (fun f => absurd f.isLt (by omega))).left
          have h1 := hdefCtorIs i _ hti
          have hc := ih.conv hΓ (hdis i) (hrctorIs i) (hisu i) h1.right
            (hconvIdx i.val (by omega) (by omega))
          exact hc.trans (Defeq.retype hE hΓ h1.symm hc.right)
        have hctorTy : E[Γ] ⊢ .ctor η s₀ c₀ (fun j => ⟦rls j⟧) ps' fds0 rec0 :
            .ind η s₀ (fun j => ⟦rls j⟧) ps' is' :=
          (TypeEq.ofDefEq (Defeq.indDF hpsu hisEq)).symm.conv hctorTy0
        have hklike : ∀ {T}, E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
            E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ mins' (.inl s₀) c₀ : T := by
          intro T hT
          have hkl' := WHRed.klike_defeq hE hΓ hindProp hmajTy hctorTy hT
          have hiota0 : (E.get η).block.iotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' s₀ c₀ fds0 rec0 = mins' (.inl s₀) c₀ := by
            unfold Inductive.iotaRhs
            rw [expr_apps_zero_eq hnr0, expr_apps_zero_eq hnr0, expr_apps_zero_eq hnf0]
          rwa [hiota0] at hkl'
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
            E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
          have h1 := applySpine_head_defeq hE hΓ (fun h => hklike h) hT
          h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hkl
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
  · -- K-like did not fire: WHNF the major premise
    simp only [Bind.bind] at hw
    cases hmajW : whnf kE ℓ fuel true n vmaj with
    | none => rw [hmajW] at hw; cases hw
    | some majV =>
      rw [hmajW, Option.bind_some] at hw
      have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
        have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hrecTy
        exact ⟨_, hm.right⟩
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hΓ hdmaj hmajTy0 hmajW
      have hrecMaj : ∀ {T}, E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
          E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡
            .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' rmaj : T := fun hT =>
        (Frame.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is').plug_defeq hE hΓ
          (fun hm => hdefmaj _ hm) hT
      split at hw
      · -- Primary ι reduction on constructor major premise
        rename_i pos' s' c' fls₂ vps₂ vfds vrec
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨hpeq, hseq⟩ := hmatch
        subst pos'; subst s'
        cases hrmaj with | @neutral _ _ _ spM hhd hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd with | @ctor _ _ _ _ _ _ _ _ _ _ _ hs' hc' fdsC recC hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        have hs_lt : s₀.val < kI.ctors.size := by rw [hden.ctorsSize]; exact s₀.isLt
        have hc_lt : c' < (kI.ctors[s₀.val]'hs_lt).size := by rw [hden.ctorsRow s₀]; exact hc'
        have hmi_eq : kI.minorIdx (.inl s₀.val) c' = ι.minorIdx (.inl s₀) ⟨c', hc'⟩ :=
          hden.minorIdx_eq (.inl s₀) ⟨c', hc'⟩
        have hmi_lt : kI.minorIdx (.inl s₀.val) c' < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inl s₀) ⟨c', hc'⟩
        simp only [Array.getElem?_eq_getElem hs_lt, Option.bind_some,
          Array.getElem?_eq_getElem hc_lt, Array.getElem?_eq_getElem hmi_lt] at hw
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        have hcden := hden.ctors s₀ ⟨c', hc'⟩
        cases hihs : (Array.ofFn fun idx : Fin ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive.size => idx).mapM
            (fun idx =>
              if ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[idx].tele.isEmpty = true then
                (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[idx].indices.mapM
                  (eval kE ℓ fuel · (VEnv.mk fls (vfds.toList.reverse ++ vps.toList.reverse)))).bind
                  fun ihIs => some (Val.neutral (.recr pos ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[idx].target fls fl vps vms vmins ihIs vrec[idx.val]!) [])
              else
                eval kE ℓ fuel
                  (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size vfds.size
                    ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[idx].target
                    ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[idx].tele
                    ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[idx].indices)
                  (VEnv.mk (fls.push fl)
                    (vfds.toList.reverse ++ vps.toList.reverse ++ [vrec[idx.val]!] ++ vmins.toList.reverse ++ vms.toList.reverse))) with
        | none => rw [hihs] at hw; cases hw
        | some ihs =>
          rw [hihs, Option.bind_some] at hw
          cases hr1 : vfds.foldlM (apply kE ℓ fuel) (vmins[kI.minorIdx (.inl s₀.val) c']'hmi_lt) with
          | none => rw [hr1] at hw; cases hw
          | some r1 =>
            rw [hr1, Option.bind_some] at hw
            cases hr2 : vrec.foldlM (apply kE ℓ fuel) r1 with
            | none => rw [hr2] at hw; cases hw
            | some r2 =>
              rw [hr2, Option.bind_some] at hw
              cases hr3 : ihs.foldlM (apply kE ℓ fuel) r2 with
              | none => rw [hr3] at hw; cases hw
              | some r3 =>
                rw [hr3, Option.bind_some] at hw
                cases hfold : foldrSpineM (apply kE ℓ fuel) r3 vsp with
                | none => rw [hfold] at hw; cases hw
                | some v' =>
                  rw [hfold, Option.bind_some] at hw
                  obtain ⟨hihsSz, hihsGet⟩ := array_mapM_eq_some hihs
                  have hihsSz' : ihs.size = (ι.ctors s₀ ⟨c', hc'⟩).nrecFields := by
                    simpa [hcden.recursiveSize] using hihsSz
                  have hallIhs : ∀ r : Fin (ι.ctors s₀ ⟨c', hc'⟩).nrecFields,
                      ∃ ri : Expr ζ ℓ n,
                        Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
                        ∀ T, E[Γ] ⊢ (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).iotaIH
                          η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append ps' fdsC) (recC r) : T →
                          E[Γ] ⊢ (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).iotaIH
                            η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append ps' fdsC) (recC r) ≡ ri : T := by
                    intro r
                    have hr_lt : r.val < ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive.size := by
                      rw [hcden.recursiveSize]; exact r.isLt
                    have hstep_r := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
                    simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
                    have hrfden := hcden.recursive r
                    have hr_get : vrec[r.val]! = vrec[r.val]'(hrec₂.symm ▸ r.isLt) :=
                      getElem!_pos vrec r.val (hrec₂.symm ▸ r.isLt)
                    rw [hr_get] at hstep_r
                    split at hstep_r
                    · rename_i hempty
                      simp only [Array.isEmpty_iff_size_eq_zero] at hempty
                      have har0 : (ι.ctors s₀ ⟨c', hc'⟩).recursiveArity r = 0 := by
                        have hsz := hrfden.tele.size
                        rw [hempty] at hsz; omega
                      cases hmapIs : (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices.mapM
                          (eval kE ℓ fuel · (VEnv.mk fls (vfds.toList.reverse ++ vps.toList.reverse))) with
                      | none => rw [hmapIs] at hstep_r; cases hstep_r
                      | some ihIs =>
                        rw [hmapIs, Option.bind_some, Option.some.injEq] at hstep_r
                        have hρfds := EnvRep.of_reverse_append hls hdls hps hdps hfds₂ hdfds₂
                        have hrfEqK : ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields + (ι.ctors s₀ ⟨c', hc'⟩).recursiveArity r =
                            ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields := by omega
                        have hrfIdxDen : ∀ i : Fin (ι.allNindices ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r)),
                            KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields)
                              ((((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices[i.val]'(
                                hrfden.indicesSize.symm ▸ i.isLt))
                              (exprCast hrfEqK (((((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).indices i).instSelf η)) := fun i =>
                          (hrfden.indices i).heqCast hrfEqK (exprCast_heq hrfEqK _).symm
                        obtain ⟨hihIsSz, rihIs, hrihIs, hdefIhIs⟩ :=
                          eval_array_sound ih hΓ hrfden.indicesSize hrfIdxDen hρfds hmapIs
                        refine ⟨.recr η ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r)
                            (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' rihIs (recC r),
                          ?_, fun T hT => ?_⟩
                        · rw [← hstep_r]
                          exact .neutral (sp' := []) (.recr hlu hrfden.targetEq hls hdls hdl hps hdps hms hdms
                            hmins hdmins hihIsSz hrihIs (hdrec₂ r)) rfl (fun _ hi => absurd hi (by simp))
                        · have hih_eq := recField_iotaIH_zero (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r) har0 hrfEqK
                            (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧) (ps := ps') (ms := ms') (mins := mins')
                            (σ := Fin.append ps' fdsC) (r := recC r)
                          rw [hih_eq] at hT ⊢
                          have hB := hE.inductiveWF η
                          have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
                            Defeq.recr_inv hT
                          have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
                          have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
                          exact hT₁.symm.conv
                            ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
                              (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
                    · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins (hdrec₂ r)
                        hps hdps hfds₂ hdfds₂
                      have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
                      obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
                        hrfden.tele hrfden.indicesSize hrfden.indices
                        (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsC (recC r)
                      have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
                          (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size vfds.size
                            (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).target
                            (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).tele
                            (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices) ihE' := by
                        simpa [hden.nlevelsEq, hnp, hms, hmins, hfds₂, hrfden.targetEq] using hihDen
                      obtain ⟨ri, hri, hdefri⟩ := ih.eval hΓ hihDen' hihEnv hstep_r
                      refine ⟨ri, hri, fun T hT => ?_⟩
                      have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
                          snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
                        funext j; cases j using Fin.lastCases <;> simp [snocFn]
                      rw [hs1, hihEq] at hdefri
                      exact hdefri T hT
                  choose rihs hrihs hdefihs using hallIhs
                  have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inl s₀.val) c']'hmi_lt)
                      (mins' (.inl s₀) ⟨c', hc'⟩) := by
                    simpa [hmi_eq] using hdmins (.inl s₀) ⟨c', hc'⟩
                  obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hminRep hfds₂ hdfds₂ hr1
                  obtain ⟨e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hΓ he1 hrec₂ hdrec₂ hr2
                  obtain ⟨e3, he3, hdef3⟩ := array_foldlM_apply_sound hE ih hΓ he2 hihsSz' hrihs hr3
                  obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ he3 hlen hsp hfold
                  have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
                      E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e3 : T := by
                    intro T hT
                    have h1 := hrecMaj hT
                    have h2 := WHRed.iota_defeq hE hΓ h1.right
                    have h3 := apps_congr_defeq hE hΓ
                      (fun h => apps_congr_defeq hE hΓ (fun h' => hdef1 _ h') (fun _ {_} h' => h') h)
                      (fun i {_} h => hdefihs i _ h) h2.right
                    have h4 := apps_congr_defeq hE hΓ (fun h => hdef2 _ h) (fun _ {_} h => h) h3.right
                    exact h1.trans (h2.trans (h3.trans (h4.trans (hdef3 T h4.right))))
                  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
                      E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
                    have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
                    h1.trans (hdefr' T h1.right)
                  obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
                  exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      · -- Primary structure η reduction (removable check #10)
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hstCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hstCond
        obtain ⟨hist, hs0eq⟩ := hstCond
        obtain ⟨hs0, hc0, hst⟩ := KInductive.isStructure_sound hden hist
        have hs_eq : s₀ = ⟨0, hs0⟩ := Fin.ext hs0eq
        subst hs_eq
        have hct0 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0
        have hc0' : 0 < (kI.ctors[0]'hct0).size := by rw [hden.ctorsRow ⟨0, hs0⟩]; exact hc0
        have hmi_eq : kI.minorIdx (.inl 0) 0 = ι.minorIdx (.inl ⟨0, hs0⟩) ⟨0, hc0⟩ :=
          hden.minorIdx_eq (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
        have hmi0 : 0 < vmins.size := by
          have := ι.minorIdx_lt (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
          simp only [IndSig.minorIdx, IndSig.primaryMinorOffset] at this; omega
        simp only [Array.getElem?_eq_getElem hct0, Option.bind_some,
          Array.getElem?_eq_getElem hc0', Array.getElem?_eq_getElem hmi0] at hw
        cases hr1 : (Array.ofFn fun f : Fin (kI.ctors[0][0]).ordinary.size =>
            Val.neutral (.structProj pos 0 f.val fls vps majV) []).foldlM (apply kE ℓ fuel) (vmins[0]'hmi0) with
        | none => rw [hr1] at hw; cases hw
        | some r1 =>
          rw [hr1, Option.bind_some] at hw
          cases hfold : foldrSpineM (apply kE ℓ fuel) r1 vsp with
          | none => rw [hfold] at hw; cases hw
          | some v' =>
            rw [hfold, Option.bind_some] at hw
            have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
            have hminRep : Val.Rep E Γ (vmins[0]'hmi0) (mins' (.inl ⟨0, hs0⟩) ⟨0, hc0⟩) := by
              have := hdmins (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
              simpa [IndSig.minorIdx, IndSig.primaryMinorOffset] using this
            let projs := Array.ofFn fun f : Fin (kI.ctors[0][0]).ordinary.size =>
              Val.neutral (.structProj pos 0 f.val fls vps majV) []
            have hprojsSz : projs.size = (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields := by
              simp [projs, hcden.ordinarySize]
            have hprojsRep : ∀ f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields,
                Val.Rep E Γ (projs[f.val]'(hprojsSz.symm ▸ f.isLt))
                  (hst.projTerm η (fun j => ⟦rls j⟧) ps' f rmaj) := by
              intro f
              simp only [projs, Array.getElem_ofFn]
              exact .neutral (sp' := []) (.structProj hs0 hst f.isLt hlu hls hdls hps hdps hrmaj) rfl
                (fun _ hi => absurd hi (by simp))
            obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hminRep hprojsSz hprojsRep hr1
            obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ he1 hlen hsp hfold
            have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
                E[Γ] ⊢ .recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e1 : T := by
              intro T hT
              have h1 := hrecMaj hT
              have h2 := WHRed.structIota_defeq hst hE hΓ h1.right
              have hnr0 : (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nrecFields = 0 :=
                Fin.eq_zero_of_isEmpty hst.no_recursive
              have hiota_eq : (E.get η).block.iotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨0, hs0⟩ ⟨0, hc0⟩
                  (fun f => hst.projTerm η (fun j => ⟦rls j⟧) ps' f rmaj) hst.recursive =
                  (mins' (.inl ⟨0, hs0⟩) ⟨0, hc0⟩).apps
                    (fun f => hst.projTerm η (fun j => ⟦rls j⟧) ps' f rmaj) := by
                unfold Inductive.iotaRhs
                rw [expr_apps_zero_eq hnr0, expr_apps_zero_eq hnr0]
              rw [hiota_eq] at h2
              exact h1.trans (h2.trans (hdef1 T h2.right))
            have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
                E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
              have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
              h1.trans (hdefr' T h1.right)
            obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
            exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_recr_aux_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n pos : Nat}
    {unfoldDelta : Bool} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vps vms vmins vis : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {is' : Fin (ι.auxNindices a) → Expr ζ ℓ n} {maj' : Expr ζ ℓ n}
    {sp' : List (Expr ζ ℓ n)}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hkI : kE[pos]? = some (.inductive kI))
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : vis.size = ι.auxNindices a)
    (hdis : ∀ i : Fin (ι.auxNindices a), Val.Rep E Γ (vis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : ∃ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hw : whnf kE ℓ (fuel + 1) unfoldDelta n
      (.neutral (.recr pos (.inr a.val) fls fl vps vms vmins vis vmaj) vsp) = some w) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
        E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r : T := by
  have hvRep : Val.Rep E Γ (.neutral (.recr pos (.inr a.val) fls fl vps vms vmins vis vmaj) vsp)
      (applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp') :=
    .neutral (.recr hlu rfl hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj) hlen hsp
  obtain ⟨T0, hT0⟩ := ht0
  obtain ⟨Th, hrecTy⟩ := applySpine_head_typed hT0
  have ha_lt : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  obtain ⟨kIa, hkIa, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
  simp only [whnf, hkI, Array.getElem?_eq_getElem ha_lt, hkIa] at hw
  split at hw
  · -- Auxiliary K-like reduction (Theorem 2.9)
    rename_i res hkl
    have hcs : (kI.auxSorts[a.val]'ha_lt).sort < kIa.ctors.size := by
      rw [hkIa_den.ctorsSize, hauxden.sortEq]; exact aux.sort.isLt
    simp only [Array.getElem?_eq_getElem hcs, Bind.bind, Option.bind_some] at hkl
    split at hkl; swap; cases hkl
    rename_i hnc1
    simp only [beq_iff_eq] at hnc1
    have hsort_row : (kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs).size = ι.auxNctors a := by
      have h1 : kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs =
          kIa.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt) := by
        congr 1; exact hauxden.sortEq
      rw [h1, hkIa_den.ctorsRow aux.sort, aux.nctors_eq]
    have hc0_lt : 0 < ι.auxNctors a := by rw [← hsort_row, hnc1]; omega
    let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_lt⟩
    let c₀' : Fin (aux.containerSig.nctors aux.sort) := c₀.cast aux.nctors_eq.symm
    have hkcA_pos : (kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]! =
        (kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega) :=
      getElem!_pos _ 0 (by omega)
    have hkcA_eq : (kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega) =
        (kIa.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt))[c₀'.val]'(
          (hkIa_den.ctorsRow aux.sort).symm ▸ c₀'.isLt) := by
      simp only [c₀', c₀, Fin.val_cast]; congr 2; exact hauxden.sortEq
    have hkcAden : KCtor.Denotes E aux.head
        ((kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega))
        ((E.get aux.head).block.ctors aux.sort c₀') := by
      rw [hkcA_eq]; exact hkIa_den.ctors aux.sort c₀'
    have hac0_lt : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc0_lt
    have hacden := hauxden.ctors c₀
    rw [hkcA_pos, Array.getElem?_eq_getElem hac0_lt] at hkl
    simp only [Option.bind_some] at hkl
    split at hkl; swap; cases hkl
    rename_i hcond
    simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hcond
    obtain ⟨⟨⟨hord0, hrec0⟩, hih0⟩, hlev0⟩ := hcond
    have harity_eq := aux.ctorArity_eq c₀
    have hnf0 : (ι.auxCtors a c₀).ctorNfields = 0 := by rw [← harity_eq.1, ← hkcAden.ordinarySize]; exact hord0
    have hnr0 : (ι.auxCtors a c₀).ctorNrecFields = 0 := by rw [← harity_eq.2, ← hkcAden.recursiveSize]; exact hrec0
    have hnih0 : (ι.auxCtors a c₀).nIhs = 0 := by rw [← hacden.ihFieldPosSize]; exact hih0
    cases hvp : (kI.auxSorts[a.val]'ha_lt).params.mapM (eval kE ℓ fuel · (VEnv.mk fls vps.toList.reverse)) with
    | none => rw [hvp] at hkl; cases hkl
    | some vauxPs =>
      rw [hvp, Option.bind_some] at hkl
      cases hci : ((kIa.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega)).targetIndices.mapM
          (eval kE ℓ fuel · (VEnv.mk ((kI.auxSorts[a.val]'ha_lt).levels.map (·.inst fls)) vauxPs.toList.reverse)) with
      | none => rw [hci] at hkl; cases hkl
      | some ctorIs =>
        rw [hci, Option.bind_some] at hkl
        split at hkl; swap; simp at hkl
        rename_i hallConv
        have hmi_eq : kI.minorIdx (.inr a.val) 0 = ι.minorIdx (.inr a) c₀ :=
          hden.minorIdx_eq (.inr a) c₀
        have hmi_lt : kI.minorIdx (.inr a.val) 0 < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
        rw [Array.getElem?_eq_getElem hmi_lt] at hkl
        simp only [Option.some.injEq] at hw hkl; subst hw
        cases hfold : foldrSpineM (apply kE ℓ fuel) (vmins[kI.minorIdx (.inr a.val) 0]'hmi_lt) vsp with
        | none => rw [hfold] at hkl; cases hkl
        | some v' =>
          rw [hfold, Option.bind_some] at hkl
          have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) 0]'hmi_lt) (mins' (.inr a) c₀) := by
            simpa [hmi_eq] using hdmins (.inr a) c₀
          obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ hminRep hlen hsp hfold
          -- Establish auxiliary K-like defeq
          have hB := hE.inductiveWF η
          have hB_a := hB.auxInductiveWF a
          have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hrecTy
          have hpsu p := hB.paramType_conv p hps₁
          have hauxPs q := hB.auxParams_typed a q hpsu
          have hauxIs i := hB_a.indexType_conv i (hB.auxParams_congr a · hps₁) (fun k => his₁ (k.cast aux.nindices_eq))
          choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
          have hauxLs_eq : (E.get η).block.auxLevels a (fun j => ⟦rls j⟧) =
              fun q => (⟦(rlsAux q).inst rls⟧ : Level ℓ) := by
            funext q
            unfold Inductive.auxLevels
            rw [← hrlAuxEq q, ← Level.mk_inst]; rfl
          have hlevEq : (E.get aux.head).block.level{(E.get η).block.auxLevels a (fun j => ⟦rls j⟧)} = .zero := by
            obtain ⟨rlIa, hrlIa, heqIa⟩ := hkIa_den.level
            rw [← heqIa, hauxLs_eq, ← Level.mk_inst]
            exact kLevelEq_sound hlev0
              (hrlIa.inst (by simp [hauxden.levelsSize]) (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls))
              .zero
          have hsortEq : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps₁ is₁ ≡
              (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' :
              .sort ((E.get aux.head).block.level{(E.get η).block.auxLevels a (fun j => ⟦rls j⟧)}) := by
            rw [Inductive.sortType_inr, Inductive.sortType_inr]
            exact Defeq.indDF (hB.auxParams_congr a · hps₁) (fun i => his₁ (i.cast aux.nindices_eq))
          have hindProp : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' : .prop := by
            rw [hlevEq] at hsortEq; exact hsortEq.right
          have hmajTy : E[Γ] ⊢ maj' : (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' :=
            (TypeEq.ofDefEq hsortEq).conv hmaj₁.right
          -- Evaluate auxParams and targetIndices
          obtain ⟨hvauxPsSz, rauxPs, hrauxPs, hdefAuxPs⟩ :=
            eval_array_sound ih hΓ hauxden.paramsSize hauxden.params (EnvRep.of_array hls hdls hps hdps) hvp
          have hauxPsDef : ∀ q, E[Γ] ⊢ (E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps' q ≡ rauxPs q :
              (E.get aux.head).block.paramType ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') q := fun q =>
            hdefAuxPs q _ (hauxPs q)
          have hnf0' : (aux.containerSig.ctors aux.sort c₀').nfields = 0 := harity_eq.1.trans hnf0
          have hnr0' : (aux.containerSig.ctors aux.sort c₀').nrecFields = 0 := harity_eq.2.trans hnr0
          let afds0 : Fin (aux.containerSig.ctors aux.sort c₀').nfields → Expr ζ ℓ n :=
            fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _)
          let arec0 : Fin (aux.containerSig.ctors aux.sort c₀').nrecFields → Expr ζ ℓ n :=
            fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _)
          have hρaux : EnvRep E Γ
              (VEnv.mk ((kI.auxSorts[a.val]'ha_lt).levels.map (·.inst fls)) vauxPs.toList.reverse)
              (fun q => (rlsAux q).inst rls)
              (Fin.append rauxPs afds0) := by
            refine .mk (by simp [hauxden.levelsSize])
              (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls)
              (by rw [List.length_reverse, Array.length_toList, hvauxPsSz, hnf0', Nat.add_zero])
              fun idx hidx => ?_
            rw [List.getElem_reverse]
            have hidx' : idx < aux.containerSig.nparams := by rw [hnf0', Nat.add_zero] at hidx; exact hidx
            have hv : (⟨aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c₀').nfields - 1 - idx, by omega⟩ :
                Var (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c₀').nfields)) =
                Fin.castAdd _ ⟨aux.containerSig.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp [hnf0'])
            rw [hv, Fin.append_left]
            simpa [hvauxPsSz, hnf0'] using
              hrauxPs ⟨aux.containerSig.nparams - 1 - idx, by dsimp only [aux] at hidx' ⊢; omega⟩
          obtain ⟨hctorIsSz, rctorIs, hrctorIs, hdefCtorIs⟩ :=
            eval_array_sound ih hΓ hkcAden.targetSize hkcAden.targetIndices hρaux hci
          have hctorTy0 : E[Γ] ⊢ (E.get η).block.auxCtorTerm η (fun j => ⟦rls j⟧) ps' a c₀
              (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) :
              .ind aux.head aux.sort ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                (fun i => ((((E.get aux.head).block.ctors aux.sort c₀').targetIndices i).instL
                  ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))).subst
                  (Fin.append ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') afds0)) := by
            unfold Inductive.auxCtorTerm
            exact Defeq.ctorDF
              (fds₁ := afds0) (fds₂ := afds0) (recFds₁ := arec0) (recFds₂ := arec0)
              (fieldLevels := fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
              (recFieldLevels := fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
              hauxPs (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
              (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
              (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
              (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
              (Defeq.indDF hauxPs fun i =>
                (hB_a.targetIndex_congr aux.sort c₀' i hauxPs (fds₁ := afds0) (fds₂ := afds0)
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))).left)
          have ⟨_, hconvIdx⟩ := all2Arr_eq_true hallConv
          have hisEq : ∀ i : Fin (aux.containerSig.nindices aux.sort),
              E[Γ] ⊢ is' (i.cast aux.nindices_eq) ≡
                ((((E.get aux.head).block.ctors aux.sort c₀').targetIndices i).instL
                  ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))).subst
                  (Fin.append ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') afds0) :
                (E.get aux.head).block.indexType ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                  aux.sort ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                  (fun k => is' (k.cast aux.nindices_eq)) i := by
            intro i
            have hti_congr := hB_a.targetIndex_congr aux.sort c₀' i hauxPsDef (fds₁ := afds0) (fds₂ := afds0)
              (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
            have h1 := hdefCtorIs i _ (by rw [← hauxLs_eq]; exact hti_congr.right)
            rw [← hauxLs_eq] at h1
            have hc := ih.conv hΓ (hdis (i.cast aux.nindices_eq)) (hrctorIs i)
              (hauxIs i) h1.right (hconvIdx i.val (by omega) (by omega))
            exact hc.trans (Defeq.retype hE hΓ (hti_congr.trans h1).symm hc.right)
          have hctorTy : E[Γ] ⊢ (E.get η).block.auxCtorTerm η (fun j => ⟦rls j⟧) ps' a c₀
              (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) :
              (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' := by
            rw [Inductive.sortType_inr]
            exact (TypeEq.ofDefEq (Defeq.indDF hauxPs hisEq)).symm.conv hctorTy0
          have hklike : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
              E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ mins' (.inr a) c₀ : T := by
            intro T hT
            have hkl' := WHRed.klike_aux_defeq hE hΓ hindProp hmajTy hctorTy hT
            have hiota0 : (E.get η).block.auxIotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' a c₀
                (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) = mins' (.inr a) c₀ := by
              unfold Inductive.auxIotaRhs
              rw [expr_apps_zero_eq hnih0, expr_apps_zero_eq hnr0, expr_apps_zero_eq hnf0]
            rwa [hiota0] at hkl'
          have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
              E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
            have h1 := applySpine_head_defeq hE hΓ (fun h => hklike h) hT
            h1.trans (hdefr' T h1.right)
          obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hkl
          exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
  · -- Auxiliary K-like did not fire: WHNF major premise
    simp only [Bind.bind] at hw
    cases hmajW : whnf kE ℓ fuel true n vmaj with
    | none => rw [hmajW] at hw; cases hw
    | some majV =>
      rw [hmajW, Option.bind_some] at hw
      have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
        have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hrecTy
        exact ⟨_, hm.right⟩
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hΓ hdmaj hmajTy0 hmajW
      have hrecMaj : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
          E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡
            .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' rmaj : T := fun hT =>
        (Frame.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is').plug_defeq hE hΓ
          (fun hm => hdefmaj _ hm) hT
      split at hw
      · -- Auxiliary ι reduction on container constructor
        rename_i cPos cSort c' fls₂ vps₂ vfds vrec
        by_cases hmatch : (cPos == (kI.auxSorts[a.val]'ha_lt).containerPos && cSort == (kI.auxSorts[a.val]'ha_lt).sort) = true; swap
        · simp only [Bool.not_eq_true] at hmatch; simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hw; simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hmatch, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨hpeq, hseq⟩ := hmatch
        subst cPos; subst cSort
        cases hrmaj with | @neutral _ _ _ spM hhd hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd with | @ctor _ _ _ _ _ _ _ _ _ rlsC psC hs' hc' fdsC recC hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hauxden.containerLookup.symm.trans hlu')
        cases hpair
        have hsortEq : (⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ : Fin aux.containerSig.nsorts) = aux.sort :=
          Fin.ext hauxden.sortEq
        generalize (⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ : Fin aux.containerSig.nsorts) = sA at hc' fdsC recC hfds₂ hdfds₂ hrec₂ hdrec₂ hdefmaj hsortEq
        subst hsortEq
        have hc_aux : c' < ι.auxNctors a := by
          rw [← aux.nctors_eq]; exact hc'
        let c₀ : Fin (ι.auxNctors a) := ⟨c', hc_aux⟩
        have hac_lt : c' < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc_aux
        have hmi_eq : kI.minorIdx (.inr a.val) c' = ι.minorIdx (.inr a) c₀ :=
          hden.minorIdx_eq (.inr a) c₀
        have hmi_lt : kI.minorIdx (.inr a.val) c' < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
        simp only [Array.getElem?_eq_getElem hac_lt, Array.getElem?_eq_getElem hmi_lt] at hw
        by_cases hszCond : (vfds.size == ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields &&
            vrec.size == ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNrecFields) = true; swap
        · simp only [Bool.not_eq_true] at hszCond; simp only [hszCond, Bool.false_eq_true, ↓reduceIte] at hw; simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hszCond, ↓reduceIte] at hw
        have hacden := hauxden.ctors c₀
        have harity_eq := aux.ctorArity_eq c₀
        have hfds_sz : vfds.size = (ι.auxCtors a c₀).ctorNfields := by
          rw [hfds₂]; simpa [c₀] using harity_eq.1
        have hrec_sz : vrec.size = (ι.auxCtors a c₀).ctorNrecFields := by
          rw [hrec₂]; simpa [c₀] using harity_eq.2
        have hdfds_aux : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
            Val.Rep E Γ (vfds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fdsC (f.cast harity_eq.1.symm)) := by
          intro f; simpa using hdfds₂ (f.cast harity_eq.1.symm)
        have hdrec_aux : ∀ f : Fin (ι.auxCtors a c₀).ctorNrecFields,
            Val.Rep E Γ (vrec[f.val]'(hrec_sz.symm ▸ f.isLt)) (recC (f.cast harity_eq.2.symm)) := by
          intro f; simpa using hdrec₂ (f.cast harity_eq.2.symm)
        cases hihs : (Array.ofFn fun idx : Fin ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos.size => idx).mapM
            (fun idx =>
              (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[idx.val]?).bind fun target =>
              (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[idx.val]?).bind fun tele =>
              (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[idx.val]?).bind fun idxs =>
              if ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[idx] < vfds.size then
                vfds[((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[idx]]?.bind fun r =>
                  if tele.isEmpty = true then
                    (idxs.mapM (eval kE ℓ fuel · (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse)))).bind
                      fun ihIs => some (Val.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                  else
                    eval kE ℓ fuel
                      (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size (vfds.size + vrec.size) target tele idxs)
                      (VEnv.mk (fls.push fl)
                        (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse ++ [r] ++ vmins.toList.reverse ++ vms.toList.reverse))
              else
                vrec[((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[idx] - vfds.size]?.bind fun r =>
                  if tele.isEmpty = true then
                    (idxs.mapM (eval kE ℓ fuel · (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse)))).bind
                      fun ihIs => some (Val.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                  else
                    eval kE ℓ fuel
                      (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size (vfds.size + vrec.size) target tele idxs)
                      (VEnv.mk (fls.push fl)
                        (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse ++ [r] ++ vmins.toList.reverse ++ vms.toList.reverse))) with
        | none => rw [hihs] at hw; cases hw
        | some ihs =>
          rw [hihs, Option.bind_some] at hw
          cases hr1 : vfds.foldlM (apply kE ℓ fuel) (vmins[kI.minorIdx (.inr a.val) c']'hmi_lt) with
          | none => rw [hr1] at hw; cases hw
          | some r1 =>
            rw [hr1, Option.bind_some] at hw
            cases hr2 : vrec.foldlM (apply kE ℓ fuel) r1 with
            | none => rw [hr2] at hw; cases hw
            | some r2 =>
              rw [hr2, Option.bind_some] at hw
              cases hr3 : ihs.foldlM (apply kE ℓ fuel) r2 with
              | none => rw [hr3] at hw; cases hw
              | some r3 =>
                rw [hr3, Option.bind_some] at hw
                cases hfold : foldrSpineM (apply kE ℓ fuel) r3 vsp with
                | none => rw [hfold] at hw; cases hw
                | some v' =>
                  rw [hfold, Option.bind_some] at hw
                  let fdsA : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n :=
                    fun f => fdsC (f.cast harity_eq.1.symm)
                  let recA : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ n :=
                    fun f => recC (f.cast harity_eq.2.symm)
                  obtain ⟨hihsSz, hihsGet⟩ := array_mapM_eq_some hihs
                  have hihsSz' : ihs.size = (ι.auxCtors a c₀).nIhs := by
                    rw [hihsSz, Array.size_ofFn]; exact hacden.ihFieldPosSize
                  have hallIhs : ∀ r : Fin (ι.auxCtors a c₀).nIhs,
                      ∃ ri : Expr ζ ℓ n,
                        Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
                        ∀ T, E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r : T →
                          E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r ≡ ri : T := by
                    intro r
                    have hr_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos.size := by
                      rw [hacden.ihFieldPosSize]; exact r.isLt
                    have htg_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget.size := by
                      rw [hacden.ihTargetSize]; exact r.isLt
                    have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele.size := by
                      rw [hacden.ihTeleSize]; exact r.isLt
                    have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices.size := by
                      rw [hacden.ihIndicesSize]; exact r.isLt
                    have hstep_r := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
                    simp only [Array.getElem_ofFn, Fin.getElem_fin, Array.getElem?_eq_getElem htg_lt,
                      Array.getElem?_eq_getElem ht_lt, Array.getElem?_eq_getElem hi_lt,
                      Option.bind_some] at hstep_r
                    have hfpEq : ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[r.val]'hr_lt =
                        ((ι.auxCtors a c₀).ihFieldPos r).val := hacden.ihFieldPos r
                    rw [hfpEq] at hstep_r
                    have hfpLt := ((ι.auxCtors a c₀).ihFieldPos r).isLt
                    have hstep_vr : ∃ vr,
                        Val.Rep E Γ vr (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)) ∧
                        (if (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt).isEmpty = true then
                          ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt).mapM
                            (eval kE ℓ fuel · (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse)))).bind
                            fun ihIs => some (Val.neutral (.recr pos (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[r.val]'htg_lt)
                              fls fl vps vms vmins ihIs vr) [])
                        else
                          eval kE ℓ fuel
                            (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size (vfds.size + vrec.size)
                              (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[r.val]'htg_lt)
                              (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
                              (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt))
                            (VEnv.mk (fls.push fl)
                              (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse ++ [vr] ++ vmins.toList.reverse ++ vms.toList.reverse))) =
                        some (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) := by
                      by_cases hlt : ((ι.auxCtors a c₀).ihFieldPos r).val < vfds.size
                      · simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem hlt, Option.bind_some] at hstep_r
                        refine ⟨vfds[((ι.auxCtors a c₀).ihFieldPos r).val]'hlt, ?_, hstep_r⟩
                        have hcast : (ι.auxCtors a c₀).ihFieldPos r =
                            Fin.castAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩ := Fin.ext rfl
                        conv_rhs => rw [hcast, Fin.append_left]
                        exact hdfds_aux ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩
                      · simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem (by omega : ((ι.auxCtors a c₀).ihFieldPos r).val - vfds.size < vrec.size),
                          Option.bind_some] at hstep_r
                        refine ⟨vrec[((ι.auxCtors a c₀).ihFieldPos r).val - vfds.size]'(by omega), ?_, hstep_r⟩
                        have hcast : (ι.auxCtors a c₀).ihFieldPos r =
                            Fin.natAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val - (ι.auxCtors a c₀).ctorNfields, by omega⟩ :=
                          Fin.ext (by simp; omega)
                        conv_rhs => rw [hcast, Fin.append_right]
                        simpa [hfds_sz] using hdrec_aux ⟨((ι.auxCtors a c₀).ihFieldPos r).val - (ι.auxCtors a c₀).ctorNfields, by omega⟩
                    obtain ⟨vr, hvr_rep, hstep_r⟩ := hstep_vr
                    have hfieldsSz : (vfds ++ vrec).size = (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields := by
                      simp [hfds_sz, hrec_sz]
                    have hfieldsRev : (vfds ++ vrec).toList.reverse = vrec.toList.reverse ++ vfds.toList.reverse := by
                      simp
                    have hfieldsRep : ∀ i : Fin ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields),
                        Val.Rep E Γ ((vfds ++ vrec)[i.val]'(hfieldsSz.symm ▸ i.isLt)) (Fin.append fdsA recA i) := by
                      intro i
                      cases i using Fin.addCases with
                      | left f =>
                        rw [Array.getElem_append_left (by rw [hfds_sz]; exact f.isLt), Fin.append_left]
                        exact hdfds_aux f
                      | right rf =>
                        rw [Array.getElem_append_right (by rw [hfds_sz]; exact Nat.le_add_right _ _), Fin.append_right]
                        simpa [hfds_sz] using hdrec_aux rf
                    split at hstep_r
                    · -- arity = 0
                      rename_i hempty
                      simp only [Array.isEmpty_iff_size_eq_zero] at hempty
                      have har0 : (ι.auxCtors a c₀).ihArity r = 0 := by
                        have hsz := (hacden.ihTele r).size
                        rw [hempty] at hsz; omega
                      cases hmapIs : (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt).mapM
                          (eval kE ℓ fuel · (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse))) with
                      | none => rw [hmapIs] at hstep_r; cases hstep_r
                      | some ihIs =>
                        rw [hmapIs, Option.bind_some, Option.some.injEq] at hstep_r
                        have hρall : EnvRep E Γ
                            (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse)) rls
                            (Fin.append ps' (Fin.append fdsA recA)) := by
                          rw [← hfieldsRev]
                          exact EnvRep.of_reverse_append hls hdls hps hdps hfieldsSz hfieldsRep
                        have hidxEqK : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                            ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) := by omega
                        have hidxDen : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                            KExpr.Denotes E ι.nlevels (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields))
                              ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)[i.val]'(
                                (hacden.ihIndicesRow r).symm ▸ i.isLt))
                              (exprCast hidxEqK (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
                          (hacden.ihIndices r i).heqCast hidxEqK (exprCast_heq hidxEqK _).symm
                        obtain ⟨hihIsSz, rihIs, hrihIs, hdefIhIs⟩ :=
                          eval_array_sound ih hΓ (hacden.ihIndicesRow r) hidxDen hρall hmapIs
                        refine ⟨.recr η ((ι.auxCtors a c₀).ihTarget r)
                            (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' rihIs (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)),
                          ?_, fun T hT => ?_⟩
                        · rw [← hstep_r]
                          exact .neutral (sp' := []) (.recr hlu (hacden.ihTarget r) hls hdls hdl hps hdps hms hdms
                            hmins hdmins hihIsSz hrihIs hvr_rep) rfl (fun _ hi => absurd hi (by simp))
                        · have hsub : Fin.append (Fin.append ps' fdsA) recA ≍ Fin.append ps' (Fin.append fdsA recA) :=
                            Function.hfunext (congrArg Fin (Nat.add_assoc _ _ _)) fun v₁ v₂ hv => by
                              have hveq := fin_val_eq_of_heq (Nat.add_assoc _ _ _) hv
                              cases v₁ using Fin.addCases with
                              | left u =>
                                cases u using Fin.addCases with
                                | left p =>
                                  have h2 : v₂ = Fin.castAdd _ p := Fin.ext (by simp only [Fin.val_castAdd] at hveq ⊢; exact hveq.symm)
                                  subst h2; simp
                                | right f =>
                                  have h2 : v₂ = Fin.natAdd _ (Fin.castAdd _ f) := Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd] at hveq ⊢; exact hveq.symm)
                                  subst h2; simp
                              | right rf =>
                                have h2 : v₂ = Fin.natAdd _ (Fin.natAdd _ rf) := Fin.ext (by simp only [Fin.val_natAdd] at hveq ⊢; omega)
                                subst h2; simp
                          have hih_eq := auxCtor_iotaIH_zero
                            (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧)
                            (ps := ps') (ms := ms') (mins := mins')
                            (aux.ctors c₀) r har0 hidxEqK hsub
                          rw [hih_eq] at hT ⊢
                          have hB := hE.inductiveWF η
                          have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
                            Defeq.recr_inv hT
                          have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
                          have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
                          exact hT₁.symm.conv
                            ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
                              (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
                    · -- arity > 0: use `mkRecIHExpr_spec` + `EnvRep.of_ihEnv`!
                      have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins hvr_rep
                        hps hdps hfieldsSz hfieldsRep
                      rw [hfieldsRev] at hihEnv
                      have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
                      have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
                          ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) := by omega
                      have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                          ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r := by omega
                      have hteleCast : KTele.Denotes E ι.nlevels
                          (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields))
                          (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r)
                          (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
                          (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
                        (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
                      have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                          KExpr.Denotes E ι.nlevels
                            (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r)
                            ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)[i.val]'(
                              (hacden.ihIndicesRow r).symm ▸ i.isLt))
                            (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
                        (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
                      obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
                        hteleCast (hacden.ihIndicesRow r) hidxCast
                        (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append fdsA recA)
                        (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r))
                      have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
                          (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size (vfds.size + vrec.size)
                            (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[r.val]'htg_lt)
                            (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
                            (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)) ihE' := by
                        simpa [c₀, hden.nlevelsEq, hnp, hms, hmins, hfds_sz, hrec_sz, hacden.ihTarget r] using hihDen
                      obtain ⟨ri, hri, hdefri⟩ := ih.eval hΓ hihDen' hihEnv hstep_r
                      refine ⟨ri, hri, fun T hT => ?_⟩
                      have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
                          snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
                        funext j; cases j using Fin.lastCases <;> simp [snocFn]
                      rw [hs1, hihEq] at hdefri
                      have hsub_eq : Ctx.lam
                            (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
                              (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
                              (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
                              (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
                              (fun i => Expr.subst (Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r))
                                (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
                              ((Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
                            (Ctx.substN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r)
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
                          (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r := by
                        unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
                        have hsub : Fin.append ps' (Fin.append fdsA recA) ≍ Fin.append (Fin.append ps' fdsA) recA :=
                          Function.hfunext (congrArg Fin (by omega)) fun v₁ v₂ hv => by
                            cases v₂ using Fin.addCases with
                            | left u =>
                              cases u using Fin.addCases with
                              | left p =>
                                have h1 : v₁ = Fin.castAdd _ p := Fin.ext (by
                                  have := fin_val_eq_of_heq (by omega) hv; simp [this])
                                subst h1; simp
                              | right f =>
                                have h1 : v₁ = Fin.natAdd _ (Fin.castAdd _ f) := Fin.ext (by
                                  have := fin_val_eq_of_heq (by omega) hv; simp [this])
                                subst h1; simp
                            | right rf =>
                              have h1 : v₁ = Fin.natAdd _ (Fin.natAdd _ rf) := Fin.ext (by
                                have := fin_val_eq_of_heq (by omega) hv; simp [this]; omega)
                              subst h1; simp
                        have hsubLift : Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r) ≍
                            Subst.liftN (Fin.append (Fin.append ps' fdsA) recA) ((ι.auxCtors a c₀).ihArity r) :=
                          congr(Subst.liftN (m := $(by omega)) $hsub _)
                        have h1 : Ctx.substN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r)
                              ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}) =
                            Ctx.substN (Fin.append (Fin.append ps' fdsA) recA) ((ι.auxCtors a c₀).ihArity r)
                              ((((aux.ctors c₀).ihTele r).instSelf η){fun j => (⟦rls j⟧ : Level ℓ)}) :=
                          eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
                            $(ctxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihTele r).instSelf η))))
                        have h2 : (fun i => Expr.subst
                              (Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r))
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)))) =
                            (fun i => Expr.subst
                              (Subst.liftN (Fin.append (Fin.append ps' fdsA) recA) ((ι.auxCtors a c₀).ihArity r))
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))) := by
                          funext i
                          exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
                            $(exprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))))
                        rw [h1, h2]
                      rw [← hsub_eq] at hT ⊢
                      exact hdefri T hT
                  choose rihs hrihs hdefihs using hallIhs
                  have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) c']'hmi_lt)
                      (mins' (.inr a) c₀) := by
                    simpa [hmi_eq] using hdmins (.inr a) c₀
                  obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hminRep hfds_sz hdfds_aux hr1
                  obtain ⟨e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hΓ he1 hrec_sz hdrec_aux hr2
                  obtain ⟨e3, he3, hdef3⟩ := array_foldlM_apply_sound hE ih hΓ he2 hihsSz' hrihs hr3
                  obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ he3 hlen hsp hfold
                  have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
                      E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e3 : T := by
                    intro T hT
                    have h1 := hrecMaj hT
                    have hctor_eq : Expr.ctor aux.head aux.sort ⟨c', hc'⟩
                        (fun j => ⟦rlsC j⟧) psC fdsC recC =
                        Expr.ctor aux.head aux.sort (c₀.cast aux.nctors_eq.symm)
                          (fun j => ⟦rlsC j⟧) psC (fun f => fdsA (f.cast harity_eq.1))
                          (fun f => recA (f.cast harity_eq.2)) := by
                      congr 1
                    rw [hctor_eq] at h1
                    have h2 := WHRed.auxIota_defeq (c := c₀) hE hΓ h1.right
                    have h3 := apps_congr_defeq hE hΓ
                      (fun h => apps_congr_defeq hE hΓ (fun h' => hdef1 _ h') (fun _ {_} h' => h') h)
                      (fun i {_} h => hdefihs i _ h) h2.right
                    have h4 := apps_congr_defeq hE hΓ (fun h => hdef2 _ h) (fun _ {_} h => h) h3.right
                    exact h1.trans (h2.trans (h3.trans (h4.trans (hdef3 T h4.right))))
                  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
                      E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
                    have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
                    h1.trans (hdefr' T h1.right)
                  obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
                  exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      · -- Auxiliary structure η reduction (Corollary 2.10, `WHRed.structAuxIota_defeq`)
        by_cases hstCond : (kIa.isStructure && (kI.auxSorts[a.val]'ha_lt).sort == 0) = true; swap
        · simp only [Bool.not_eq_true] at hstCond; simp only [hstCond, Bool.false_eq_true, ↓reduceIte] at hw; simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hstCond, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hstCond
        obtain ⟨hist, hsort0⟩ := hstCond
        obtain ⟨hs0, hc0, hst⟩ := KInductive.isStructure_sound hkIa_den hist
        have hauxSortEq : aux.sort = ⟨0, hs0⟩ := Fin.ext (by rw [← hauxden.sortEq, hsort0])
        have hc0_aux : 0 < ι.auxNctors a := by rw [← aux.nctors_eq, hauxSortEq]; exact hc0
        let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_aux⟩
        have hct0 : 0 < kIa.ctors.size := by rw [hkIa_den.ctorsSize]; exact hs0
        have hc0' : 0 < (kIa.ctors[0]'hct0).size := by rw [hkIa_den.ctorsRow ⟨0, hs0⟩]; exact hc0
        have hac0 : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc0_aux
        have hmi_eq : kI.minorIdx (.inr a.val) 0 = ι.minorIdx (.inr a) c₀ :=
          hden.minorIdx_eq (.inr a) c₀
        have hmi0 : kI.minorIdx (.inr a.val) 0 < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
        simp only [Array.getElem?_eq_getElem hct0, Option.bind_some,
          Array.getElem?_eq_getElem hc0', Array.getElem?_eq_getElem hac0,
          Array.getElem?_eq_getElem hmi0] at hw
        by_cases hszCond : ((kIa.ctors[0][0]).ordinary.size == ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ctorNfields &&
            ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ctorNrecFields == 0) = true; swap
        · simp only [Bool.not_eq_true] at hszCond; simp only [hszCond, Bool.false_eq_true, ↓reduceIte] at hw; simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hszCond, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hszCond
        have hkcAden := hkIa_den.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
        have hacden := hauxden.ctors c₀
        have harity_eq := aux.ctorArity_eq c₀
        have hcsigEq : aux.containerSig.ctors ⟨0, hs0⟩ ⟨0, hc0⟩ =
            aux.containerSig.ctors aux.sort (c₀.cast aux.nctors_eq.symm) :=
          ctors_congr_sort hauxSortEq.symm rfl
        have hnfEq : (kIa.ctors[0][0]).ordinary.size = (ι.auxCtors a c₀).ctorNfields := by
          rw [hkcAden.ordinarySize, hcsigEq]; exact harity_eq.1
        have hnr0 : (ι.auxCtors a c₀).ctorNrecFields = 0 := by
          rw [← harity_eq.2, ← hcsigEq]
          exact Fin.eq_zero_of_isEmpty hst.no_recursive
        cases hvp : (kI.auxSorts[a.val]'ha_lt).params.mapM (eval kE ℓ fuel · (VEnv.mk fls vps.toList.reverse)) with
        | none => rw [hvp] at hw; cases hw
        | some vauxPs =>
          rw [hvp, Option.bind_some] at hw
          choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
          have hauxLs_eq : (E.get η).block.auxLevels a (fun j => ⟦rls j⟧) =
              fun q => (⟦(rlsAux q).inst rls⟧ : Level ℓ) := by
            funext q; unfold Inductive.auxLevels; rw [← hrlAuxEq q, ← Level.mk_inst]; rfl
          obtain ⟨hvauxPsSz, rauxPs, hrauxPs, hdefAuxPs⟩ :=
            eval_array_sound ih hΓ hauxden.paramsSize hauxden.params (EnvRep.of_array hls hdls hps hdps) hvp
          let projs := Array.ofFn fun f : Fin (kIa.ctors[0][0]).ordinary.size =>
            Val.neutral (.structProj (kI.auxSorts[a.val]'ha_lt).containerPos 0 f.val
              ((kI.auxSorts[a.val]'ha_lt).levels.map (·.inst fls)) vauxPs majV) []
          let projExprs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n := fun f =>
            hst.projTerm aux.head (fun q => ⟦(rlsAux q).inst rls⟧) rauxPs
              (f.cast (by rw [← hnfEq, hkcAden.ordinarySize])) rmaj
          have hprojsSz : projs.size = (ι.auxCtors a c₀).ctorNfields := by simp [projs, hnfEq]
          have hprojsRep : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
              Val.Rep E Γ (projs[f.val]'(hprojsSz.symm ▸ f.isLt)) (projExprs f) := by
            intro f
            simp only [projs, projExprs, Array.getElem_ofFn]
            exact .neutral (sp' := []) (.structProj hs0 hst (by rw [← hkcAden.ordinarySize, hnfEq]; exact f.isLt)
              hauxden.containerLookup (by simp [hauxden.levelsSize])
              (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls)
              hvauxPsSz hrauxPs hrmaj) rfl (fun _ hi => absurd hi (by simp))
          cases hihs : (Array.ofFn fun idx : Fin ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos.size => idx).mapM
              (fun idx =>
                (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget[idx.val]?).bind fun target =>
                (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[idx.val]?).bind fun tele =>
                (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[idx.val]?).bind fun idxs =>
                (projs[((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos[idx]]?).bind fun r =>
                if tele.isEmpty = true then
                  (idxs.mapM (eval kE ℓ fuel · (VEnv.mk fls (projs.toList.reverse ++ vps.toList.reverse)))).bind
                    fun ihIs => some (Val.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                else
                  eval kE ℓ fuel
                    (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size projs.size target tele idxs)
                    (VEnv.mk (fls.push fl)
                      (projs.toList.reverse ++ vps.toList.reverse ++ [r] ++ vmins.toList.reverse ++ vms.toList.reverse))) with
          | none => rw [hihs] at hw; cases hw
          | some ihs =>
            rw [hihs, Option.bind_some] at hw
            cases hr1 : projs.foldlM (apply kE ℓ fuel) (vmins[kI.minorIdx (.inr a.val) 0]'hmi0) with
            | none => rw [hr1] at hw; cases hw
            | some r1 =>
              rw [hr1, Option.bind_some] at hw
              cases hr2 : ihs.foldlM (apply kE ℓ fuel) r1 with
              | none => rw [hr2] at hw; cases hw
              | some r2 =>
                rw [hr2, Option.bind_some] at hw
                cases hfold : foldrSpineM (apply kE ℓ fuel) r2 vsp with
                | none => rw [hfold] at hw; cases hw
                | some v' =>
                  rw [hfold, Option.bind_some] at hw
                  -- Compare `projExprs` with `hst.projTerm` using `auxParams`
                  have hB := hE.inductiveWF η
                  have hB_a := hB.auxInductiveWF a
                  have hst_a : (E.get aux.head).block.IsStructure aux.sort (c₀.cast aux.nctors_eq.symm) :=
                    isStructure_congr_sort hauxSortEq.symm rfl hst
                  let trueProjs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n := fun f =>
                    hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                      ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                      (f.cast harity_eq.1.symm) rmaj
                  have hprojCongr : ∀ (f : Fin (ι.auxCtors a c₀).ctorNfields) {T},
                      E[Γ] ⊢ trueProjs f : T → E[Γ] ⊢ trueProjs f ≡ projExprs f : T := by
                    intro f T hT
                    have ⟨ps₁, _, _, _, _, _, hps₁, _, _, _, _, _, _⟩ := Defeq.recr_inv hrecTy
                    have hpsu p := hB.paramType_conv p hps₁
                    have hauxPs q := hB.auxParams_typed a q hpsu
                    have hpsDef q := hdefAuxPs q _ (hauxPs q)
                    have hpeq : projExprs f =
                        hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                          rauxPs (f.cast harity_eq.1.symm) rmaj := by
                      dsimp only [projExprs, hst_a]
                      rw [hauxLs_eq]
                      exact projTerm_congr_sort hauxSortEq.symm rfl hst rfl rmaj
                    rw [hpeq]
                    have h1 := hst_a.projTerm_congr hB_a (f.cast harity_eq.1.symm) hpsDef
                      (by
                        dsimp only [trueProjs] at hT
                        rw [hst_a.projTerm_eq_recr] at hT
                        have ⟨ps₂, _, _, is₁, _, _, hps₂, _, _, _, hmaj', _, _⟩ := Defeq.recr_inv hT
                        have his₁ : is₁ = hst_a.indices := funext hst_a.no_indices.elim
                        rw [Inductive.sortType_inl, his₁] at hmaj'
                        exact (TypeEq.ofDefEq (Defeq.indDF hps₂ (fun i => hst_a.no_indices.elim i))).conv hmaj'.right)
                    exact Defeq.retype hE hΓ h1 hT
                  -- Evaluate IHs
                  let rec0 : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ n :=
                    fun f => absurd f.isLt (by omega)
                  obtain ⟨hihsSz, hihsGet⟩ := array_mapM_eq_some hihs
                  have hihsSz' : ihs.size = (ι.auxCtors a c₀).nIhs := by
                    rw [hihsSz, Array.size_ofFn]; exact hacden.ihFieldPosSize
                  have hallIhs : ∀ r : Fin (ι.auxCtors a c₀).nIhs,
                      ∃ ri : Expr ζ ℓ n,
                        Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
                        ∀ T, E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r : T →
                          E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r ≡ ri : T := by
                    intro r
                    have hr_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos.size := by
                      rw [hacden.ihFieldPosSize]; exact r.isLt
                    have htg_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget.size := by
                      rw [hacden.ihTargetSize]; exact r.isLt
                    have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele.size := by
                      rw [hacden.ihTeleSize]; exact r.isLt
                    have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices.size := by
                      rw [hacden.ihIndicesSize]; exact r.isLt
                    have hstep_r := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
                    simp only [Array.getElem_ofFn, Fin.getElem_fin, Array.getElem?_eq_getElem htg_lt,
                      Array.getElem?_eq_getElem ht_lt, Array.getElem?_eq_getElem hi_lt,
                      Option.bind_some] at hstep_r
                    have hfpEq : ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos[r.val]'hr_lt =
                        ((ι.auxCtors a c₀).ihFieldPos r).val := hacden.ihFieldPos r
                    have hfpLt : ((ι.auxCtors a c₀).ihFieldPos r).val < projs.size := by
                      have := ((ι.auxCtors a c₀).ihFieldPos r).isLt; omega
                    rw [hfpEq, Array.getElem?_eq_getElem hfpLt] at hstep_r
                    simp only [Option.bind_some] at hstep_r
                    have hfpRep : Val.Rep E Γ (projs[((ι.auxCtors a c₀).ihFieldPos r).val]'hfpLt)
                        (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)) := by
                      have hcast : (ι.auxCtors a c₀).ihFieldPos r =
                          Fin.castAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩ := Fin.ext rfl
                      conv_rhs => rw [hcast, Fin.append_left]
                      exact hprojsRep ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩
                    split at hstep_r
                    · rename_i hempty
                      simp only [Array.isEmpty_iff_size_eq_zero] at hempty
                      have har0 : (ι.auxCtors a c₀).ihArity r = 0 := by
                        have hsz := (hacden.ihTele r).size
                        rw [hempty] at hsz; omega
                      cases hmapIs : (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt).mapM
                          (eval kE ℓ fuel · (VEnv.mk fls (projs.toList.reverse ++ vps.toList.reverse))) with
                      | none => rw [hmapIs] at hstep_r; cases hstep_r
                      | some ihIs =>
                        rw [hmapIs, Option.bind_some, Option.some.injEq] at hstep_r
                        have hρall := EnvRep.of_reverse_append hls hdls hps hdps hprojsSz hprojsRep
                        have hidxEqK : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                            ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
                        have hidxDen : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                            KExpr.Denotes E ι.nlevels (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
                              ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
                                (hacden.ihIndicesRow r).symm ▸ i.isLt))
                              (exprCast hidxEqK (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
                          (hacden.ihIndices r i).heqCast hidxEqK (exprCast_heq hidxEqK _).symm
                        obtain ⟨hihIsSz, rihIs, hrihIs, hdefIhIs⟩ :=
                          eval_array_sound ih hΓ (hacden.ihIndicesRow r) hidxDen hρall hmapIs
                        refine ⟨.recr η ((ι.auxCtors a c₀).ihTarget r)
                            (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' rihIs (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)),
                          ?_, fun T hT => ?_⟩
                        · rw [← hstep_r]
                          exact .neutral (sp' := []) (.recr hlu (hacden.ihTarget r) hls hdls hdl hps hdps hms hdms
                            hmins hdmins hihIsSz hrihIs hfpRep) rfl (fun _ hi => absurd hi (by simp))
                        · have hsub : Fin.append (Fin.append ps' projExprs) rec0 ≍ Fin.append ps' projExprs :=
                            Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
                              cases v₁ using Fin.addCases with
                              | left u =>
                                have hveq := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv
                                have h2 : v₂ = u := Fin.ext (by simp only [Fin.val_castAdd] at hveq; exact hveq.symm)
                                subst h2; simp
                              | right rf => exact absurd rf.isLt (by omega)
                          have hih_eq := auxCtor_iotaIH_zero
                            (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧)
                            (ps := ps') (ms := ms') (mins := mins')
                            (aux.ctors c₀) r har0 hidxEqK hsub
                          rw [hih_eq] at hT ⊢
                          have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
                            Defeq.recr_inv hT
                          have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
                          have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
                          exact hT₁.symm.conv
                            ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
                              (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
                    · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins hfpRep
                        hps hdps hprojsSz hprojsRep
                      have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
                      have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
                          ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
                      have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                          ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r := by omega
                      have hteleCast : KTele.Denotes E ι.nlevels
                          (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
                          (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                          (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
                          (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
                        (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
                      have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                          KExpr.Denotes E ι.nlevels
                            (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                            ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
                              (hacden.ihIndicesRow r).symm ▸ i.isLt))
                            (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
                        (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
                      obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
                        hteleCast (hacden.ihIndicesRow r) hidxCast
                        (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs
                        (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
                      have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
                          (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size projs.size
                            (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget[r.val]'htg_lt)
                            (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
                            (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)) ihE' := by
                        rw [hden.nlevelsEq, hnp, hms, hmins, hprojsSz, hacden.ihTarget r]; exact hihDen
                      obtain ⟨ri, hri, hdefri⟩ := ih.eval hΓ hihDen' hihEnv hstep_r
                      refine ⟨ri, hri, fun T hT => ?_⟩
                      have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
                          snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
                        funext j; cases j using Fin.lastCases <;> simp [snocFn]
                      rw [hs1, hihEq] at hdefri
                      have hsub_eq : Ctx.lam
                            (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
                              (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
                              (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
                              (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
                              (fun i => Expr.subst (Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r))
                                (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
                              ((Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
                            (Ctx.substN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r)
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
                          (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r := by
                        unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
                        have hsub : Fin.append ps' projExprs ≍ Fin.append (Fin.append ps' projExprs) rec0 :=
                          Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
                            cases v₂ using Fin.addCases with
                            | left u =>
                              have h1 : v₁ = u := Fin.ext (by have := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv; simp [this])
                              subst h1; simp
                            | right rf => exact absurd rf.isLt (by omega)
                        have hsubLift : Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r) ≍
                            Subst.liftN (Fin.append (Fin.append ps' projExprs) rec0) ((ι.auxCtors a c₀).ihArity r) :=
                          congr(Subst.liftN (m := $(by omega)) $hsub _)
                        have h1 : Ctx.substN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r)
                              ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}) =
                            Ctx.substN (Fin.append (Fin.append ps' projExprs) rec0) ((ι.auxCtors a c₀).ihArity r)
                              ((((aux.ctors c₀).ihTele r).instSelf η){fun j => (⟦rls j⟧ : Level ℓ)}) :=
                          eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
                            $(ctxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihTele r).instSelf η))))
                        have h2 : (fun i => Expr.subst
                              (Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r))
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)))) =
                            (fun i => Expr.subst
                              (Subst.liftN (Fin.append (Fin.append ps' projExprs) rec0) ((ι.auxCtors a c₀).ihArity r))
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))) := by
                          funext i
                          exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
                            $(exprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))))
                        rw [h1, h2]
                      rw [← hsub_eq] at hT ⊢
                      exact hdefri T hT
                  choose rihs hrihs hdefihs using hallIhs
                  -- Relate trueProjs IHs to projExprs IHs via `Defeq.subst_congr_or_eq`!
                  have hihCongr : ∀ (r : Fin (ι.auxCtors a c₀).nIhs) {T},
                      E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r : T →
                      E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r ≡
                        (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r : T := by
                    intro r T hT
                    -- Both sides are `ihE'.subst` with `trueProjs` vs `projExprs`!
                    have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
                    have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele.size := by
                      rw [hacden.ihTeleSize]; exact r.isLt
                    have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices.size := by
                      rw [hacden.ihIndicesSize]; exact r.isLt
                    have ⟨ps₁, _, _, _, _, _, hps₁, _, _, _, _, _, _⟩ := Defeq.recr_inv hrecTy
                    have hpsu p := hB.paramType_conv p hps₁
                    have hauxPs q := hB.auxParams_typed a q hpsu
                    have hpsDef q := hdefAuxPs q _ (hauxPs q)
                    -- Use `Defeq.subst_congr_or_eq` on `ihBody` over `trueProjs` vs `projExprs`
                    -- Simpler: `trueProjs f ≡ projExprs f` at `hst_a.projType`!
                    have hmaj_ty : E[Γ] ⊢ rmaj : .ind aux.head aux.sort
                        ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                        ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') hst_a.indices := by
                      have h1 := hrecMaj hrecTy
                      have ⟨ps₂, _, _, is₂, _, _, hps₂, _, _, _, hmaj₂, _, _⟩ := Defeq.recr_inv h1.right
                      have his₂ : (fun i => is₂ (i.cast aux.nindices_eq)) = hst_a.indices :=
                        funext hst_a.no_indices.elim
                      have h2 : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps₂ is₂ ≡
                          .ind aux.head aux.sort ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                            ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') hst_a.indices typ := by
                        rw [Inductive.sortType_inr, his₂]
                        exact .ofDefEq (Defeq.indDF (hB.auxParams_congr a · hps₂) (fun i => hst_a.no_indices.elim i))
                      exact h2.conv hmaj₂.right
                    have htf : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
                        ∃ Tf, E[Γ] ⊢ trueProjs f ≡ projExprs f : Tf := fun f =>
                      let ht := hst_a.projTerm_hasType hB_a (f.cast harity_eq.1.symm) hΓ hauxPs hmaj_ty
                      ⟨_, hprojCongr f ht⟩
                    -- Use `mkRecIHExpr_spec` to express both sides as `(ihE'{...}).subst σ`!
                    have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
                        ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
                    have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                        ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r := by omega
                    have hteleCast : KTele.Denotes E ι.nlevels
                        (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
                        (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                        (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
                        (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
                      (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
                    have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                        KExpr.Denotes E ι.nlevels
                          (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                          ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
                            (hacden.ihIndicesRow r).symm ▸ i.isLt))
                          (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
                      (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
                    obtain ⟨ihE₁, hihDen₁, hihEq₁⟩ := mkRecIHExpr_spec hlu
                      hteleCast (hacden.ihIndicesRow r) hidxCast
                      (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs
                      (Fin.append trueProjs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
                    obtain ⟨ihE₂, hihDen₂, hihEq₂⟩ := mkRecIHExpr_spec hlu
                      hteleCast (hacden.ihIndicesRow r) hidxCast
                      (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs
                      (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
                    have hihE_eq : ihE₁ = ihE₂ := hihDen₁.unique hihDen₂
                    subst hihE_eq
                    have hrewrite : ∀ (fds : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n),
                        (Ctx.lam
                          (.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
                            (fun p => (ps' p).wkN ((ι.auxCtors a c₀).ihArity r))
                            (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
                            (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
                            (fun i => Expr.subst
                              (Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r))
                              (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η))))
                            ((Fin.append fds rec0 ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
                          (Ctx.substN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r)
                            ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}))) =
                        (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fds rec0 r := by
                      intro fds
                      unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
                      have hsub : Fin.append ps' fds ≍ Fin.append (Fin.append ps' fds) rec0 :=
                        Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
                          cases v₂ using Fin.addCases with
                          | left u =>
                            have h1 : v₁ = u := Fin.ext (by have := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv; simp [this])
                            subst h1; simp
                          | right rf => exact absurd rf.isLt (by omega)
                      have hsubLift : Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r) ≍
                          Subst.liftN (Fin.append (Fin.append ps' fds) rec0) ((ι.auxCtors a c₀).ihArity r) :=
                        congr(Subst.liftN (m := $(by omega)) $hsub _)
                      have h1 : Ctx.substN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r)
                            ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}) =
                          Ctx.substN (Fin.append (Fin.append ps' fds) rec0) ((ι.auxCtors a c₀).ihArity r)
                            ((((aux.ctors c₀).ihTele r).instSelf η){fun j => (⟦rls j⟧ : Level ℓ)}) :=
                        eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
                          $(ctxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihTele r).instSelf η))))
                      have h2 : (fun i => Expr.subst
                            (Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r))
                            (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)))) =
                          (fun i => Expr.subst
                            (Subst.liftN (Fin.append (Fin.append ps' fds) rec0) ((ι.auxCtors a c₀).ihArity r))
                            (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))) := by
                        funext i
                        exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
                          $(exprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))))
                      rw [h1, h2]
                    rw [← hrewrite trueProjs, ← hihEq₁] at hT ⊢
                    rw [← hrewrite projExprs, ← hihEq₂]
                    refine Defeq.subst_congr_or_eq hE hΓ (fun v => ?_) hT
                    cases v using Fin.addCases with
                    | left u =>
                      cases u using Fin.addCases with
                      | left w => exact .inl (by simp)
                      | right _ =>
                        simp only [Fin.append_left, Fin.append_right]
                        generalize (ι.auxCtors a c₀).ihFieldPos r = fp
                        cases fp using Fin.addCases with
                        | left f =>
                          simp only [Fin.append_left]
                          exact .inr (htf f)
                        | right rf => exact absurd rf.isLt (by omega)
                    | right f =>
                      cases f using Fin.addCases with
                      | left p => exact .inl (by simp)
                      | right f' =>
                        simp only [Fin.append_right]
                        exact .inr (htf f')
                  have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) 0]'hmi0)
                      (mins' (.inr a) c₀) := by
                    simpa [hmi_eq] using hdmins (.inr a) c₀
                  obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hminRep hprojsSz hprojsRep hr1
                  obtain ⟨e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hΓ he1 hihsSz' hrihs hr2
                  obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ he2 hlen hsp hfold
                  have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
                      E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e2 : T := by
                    intro T hT
                    have h1 := hrecMaj hT
                    have h2 := WHRed.structAuxIota_defeq (c := c₀) hst_a hE hΓ h1.right
                    have hrecEq : (fun f => hst_a.no_recursive.elim (f.cast harity_eq.2.symm)) = rec0 :=
                      funext fun f => absurd f.isLt (by omega)
                    rw [hrecEq] at h2
                    have hiota_eq : (E.get η).block.auxIotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' a c₀ trueProjs rec0 =
                        ((mins' (.inr a) c₀).apps trueProjs).apps
                          (fun r => (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r) := by
                      unfold Inductive.auxIotaRhs Inductive.auxIotaIHs
                      rw [expr_apps_zero_eq hnr0]
                    rw [hiota_eq] at h2
                    have h3 := apps_congr_defeq hE hΓ
                      (fun h =>
                        have h' := apps_congr_defeq hE hΓ (fun h₀ => h₀) (fun f {_} hf => hprojCongr f hf) h
                        h'.trans (hdef1 _ h'.right))
                      (fun r {_} hr =>
                        have h' := hihCongr r hr
                        h'.trans (hdefihs r _ h'.right)) h2.right
                    exact h1.trans (h2.trans (h3.trans (hdef2 T h3.right)))
                  have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
                      E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
                    have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
                    h1.trans (hdefr' T h1.right)
                  obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
                  exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {unfoldDelta : Bool} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v e →
      (∃ T, E[Γ] ⊢ e : T) →
      whnf kE ℓ (fuel + 1) unfoldDelta n v = some w →
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ w r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T := by
  intro unfoldDelta n Γ v w e hΓ hv ht0 hw
  cases hv with
  | sort hl => simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, .sort hl, fun _ h => h⟩
  | lam hρ hd hb => simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, .lam hρ hd hb, fun _ h => h⟩
  | pi hρ hd hb => simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, .pi hρ hd hb, fun _ h => h⟩
  | lamType hvd hρ hb hbt =>
    simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, .lamType hvd hρ hb hbt, fun _ h => h⟩
  | @neutral vh vsp h' sp' hhd hlen hsp =>
    have hvRep : Val.Rep E Γ (.neutral vh vsp) (applySpine h' sp') := .neutral hhd hlen hsp
    obtain ⟨T0, hT0⟩ := ht0
    obtain ⟨Th, hheadTy⟩ := applySpine_head_typed hT0
    cases hhd with
    | var hlt hty heq =>
      simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
    | ind hs hlu hls hdls hps hdps his hdis =>
      simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
    | ctor hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
    | quot hlu hl hα hr =>
      simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
    | quotMk hlu hl hα hr ha =>
      simp only [whnf, Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
    | @const pos nlevels kind η fls rls hlu hls hdls =>
      simp only [whnf] at hw
      split at hw; swap
      · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
      cases hget : kE[pos]? with
      | none => rw [hget] at hw; simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
      | some ent =>
        rw [hget] at hw
        cases ent with
        | «def» nl ty val height =>
          simp only [Bind.bind] at hw
          obtain ⟨η', hlu', _, hvalDen⟩ := hkE.getDef hget
          have hpair := Option.some.inj (hlu'.symm.trans hlu)
          cases hpair
          cases hev : eval kE ℓ fuel val (VEnv.mk fls []) with
          | none => rw [hev] at hw; cases hw
          | some vb =>
            rw [hev, Option.bind_some] at hw
            cases hfold : foldrSpineM (apply kE ℓ fuel) vb vsp with
            | none => rw [hfold] at hw; cases hw
            | some v' =>
              rw [hfold, Option.bind_some] at hw
              obtain ⟨rb, hrb, hdefb⟩ := ih.eval hΓ hvalDen (EnvRep.of_nil hls hdls) hev
              obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ hrb hlen hsp hfold
              have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
                  E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r' : T := fun T hT => by
                have hdelta : ∀ {Th'}, E[Γ] ⊢ .const η (fun j => ⟦rls j⟧) : Th' →
                    E[Γ] ⊢ .const η (fun j => ⟦rls j⟧) ≡ rb : Th' := fun h => by
                  have h1 := WHRed.delta_defeq hE h
                  have hsub := Expr.subst_closed ((E.get η).defValue.instL fun j => ⟦rls j⟧) (Fin.elim0 : Subst ζ ℓ 0 n)
                  have h2 := hdefb _ (by rw [hsub]; exact h1.right)
                  rw [hsub] at h2
                  exact h1.trans h2
                have h1 := applySpine_head_defeq hE hΓ hdelta hT
                exact h1.trans (hdefr' T h1.right)
              obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
              exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
        | _ => simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
    | @structProj pos s f ι η hs c hst hf fls vps vmaj rls ps' maj' hlu hls hdls hps hdps hdmaj =>
      simp only [whnf, Bind.bind] at hw
      cases hmajW : whnf kE ℓ fuel true n vmaj with
      | none => rw [hmajW] at hw; cases hw
      | some majV =>
        rw [hmajW, Option.bind_some] at hw
        have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
          rw [hst.projTerm_eq_recr] at hheadTy
          have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hheadTy
          exact ⟨_, hm.right⟩
        obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hΓ hdmaj hmajTy0 hmajW
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' s' c' fls₂ vps₂ vfds vrec
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨hpeq, hseq⟩, hceq⟩ := hmatch
        subst pos'; subst s'; subst hceq
        cases hrmaj with | @neutral _ _ _ spM hhd' hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd' with | @ctor _ _ _ _ _ _ _ _ _ _ _ hs' hc' fds' _ hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        obtain rfl := hst.ctor_unique ⟨0, hc'⟩
        have hf_lt : f < vfds.size := by rw [hfds₂]; exact hf
        simp only [Array.getElem?_eq_getElem hf_lt] at hw
        cases hfold : foldrSpineM (apply kE ℓ fuel) (vfds[f]'hf_lt) vsp with
        | none => rw [hfold] at hw; cases hw
        | some v' =>
          rw [hfold, Option.bind_some] at hw
          obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ (hdfds₂ ⟨f, hf⟩) hlen hsp hfold
          have hstep1 : ∀ T, E[Γ] ⊢ applySpine (hst.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' : T →
              E[Γ] ⊢ applySpine (hst.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' ≡ r' : T := fun T hT => by
            have hhead : ∀ {Th'}, E[Γ] ⊢ hst.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' : Th' →
                E[Γ] ⊢ hst.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' ≡ fds' ⟨f, hf⟩ : Th' := fun h => by
              rw [hst.projTerm_eq_recr] at h
              have h1 := (Frame.recr η (.inl ⟨s, hs⟩) _ _ _ _ _ _).plug_defeq hE hΓ (fun hm => hdefmaj _ hm) h
              dsimp only [Frame.plug, applySpine] at h1
              rw [← hst.projTerm_eq_recr, ← hst.projTerm_eq_recr] at h1
              exact h1.trans (hst.projTerm_ctor_defeq ⟨f, hf⟩ hE hΓ h1.right)
            have h1 := applySpine_head_defeq hE hΓ hhead hT
            exact h1.trans (hdefr' T h1.right)
          obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
          exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
    | @quotLift pos η fl₁ fl₂ rl₁ rl₂ vα vr vβ vf vh va α' r' β' f' h' a' hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      simp only [whnf, Bind.bind] at hw
      cases hqaW : whnf kE ℓ fuel true n va with
      | none => rw [hqaW] at hw; cases hw
      | some qaV =>
        rw [hqaW, Option.bind_some] at hw
        have haTy0 : ∃ Ta, E[Γ] ⊢ a' : Ta := by
          have ⟨_, _, _, _, _, _, _, _, _, _, _, ha', _⟩ := Defeq.quotLift_prem hheadTy
          exact ⟨_, ha'.right⟩
        obtain ⟨ra, hra, hdefa⟩ := ih.whnf hΓ ha haTy0 hqaW
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' flq vαq vrq va₀
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hpeq
        simp only [beq_iff_eq] at hpeq; subst pos'
        cases hra with | @neutral _ _ _ spM hhd' hlen_q _ =>
        cases spM with | cons _ _ => simp at hlen_q | nil =>
        cases hhd' with | quotMk hlu' hlq hαq hrq ha₀ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        cases happ : apply kE ℓ fuel vf va₀ with
        | none => rw [happ] at hw; cases hw
        | some vr₀ =>
          rw [happ, Option.bind_some] at hw
          cases hfold : foldrSpineM (apply kE ℓ fuel) vr₀ vsp with
          | none => rw [hfold] at hw; cases hw
          | some v' =>
            rw [hfold, Option.bind_some] at hw
            obtain ⟨r₀, hr₀, hdefr₀⟩ := ih.apply hΓ hf ha₀ happ
            obtain ⟨rSp, hrSp, hdefrSp⟩ := foldrSpineM_apply_sound hE ih hΓ hr₀ hlen hsp hfold
            have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a') sp' : T →
                E[Γ] ⊢ applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a') sp' ≡ rSp : T := fun T hT => by
              have hhead : ∀ {Th'}, E[Γ] ⊢ .quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a' : Th' →
                  E[Γ] ⊢ .quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a' ≡ r₀ : Th' := fun h => by
                have h1 := (Frame.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h').plug_defeq hE hΓ (fun hm => hdefa _ hm) h
                have h2 := WHRed.quotIota_defeq hE hΓ h1.right
                exact h1.trans (h2.trans (hdefr₀ _ h2.right))
              have h1 := applySpine_head_defeq hE hΓ hhead hT
              exact h1.trans (hdefrSp T h1.right)
            obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hrSp ⟨T0, (hstep1 T0 hT0).right⟩ hw
            exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
    | @quotInd pos η fl rl vα vr vβ vf va α' r' β' f' a' hlu hl hα hr hβ hf ha =>
      simp only [whnf, Bind.bind] at hw
      cases hqaW : whnf kE ℓ fuel true n va with
      | none => rw [hqaW] at hw; cases hw
      | some qaV =>
        rw [hqaW, Option.bind_some] at hw
        have haTy0 : ∃ Ta, E[Γ] ⊢ a' : Ta := by
          have ⟨_, _, _, _, _, _, _, _, _, ha', _, _⟩ := Defeq.quotInd_prem hheadTy
          exact ⟨_, ha'.right⟩
        obtain ⟨ra, hra, hdefa⟩ := ih.whnf hΓ ha haTy0 hqaW
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' flq vαq vrq va₀
        split at hw; swap
        · simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hpeq
        simp only [beq_iff_eq] at hpeq; subst pos'
        cases hra with | @neutral _ _ _ spM hhd' hlen_q _ =>
        cases spM with | cons _ _ => simp at hlen_q | nil =>
        cases hhd' with | quotMk hlu' hlq hαq hrq ha₀ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        cases happ : apply kE ℓ fuel vf va₀ with
        | none => rw [happ] at hw; cases hw
        | some vr₀ =>
          rw [happ, Option.bind_some] at hw
          cases hfold : foldrSpineM (apply kE ℓ fuel) vr₀ vsp with
          | none => rw [hfold] at hw; cases hw
          | some v' =>
            rw [hfold, Option.bind_some] at hw
            obtain ⟨r₀, hr₀, hdefr₀⟩ := ih.apply hΓ hf ha₀ happ
            obtain ⟨rSp, hrSp, hdefrSp⟩ := foldrSpineM_apply_sound hE ih hΓ hr₀ hlen hsp hfold
            have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.quotInd η ⟦rl⟧ α' r' β' f' a') sp' : T →
                E[Γ] ⊢ applySpine (.quotInd η ⟦rl⟧ α' r' β' f' a') sp' ≡ rSp : T := fun T hT => by
              have hhead : ∀ {Th'}, E[Γ] ⊢ .quotInd η ⟦rl⟧ α' r' β' f' a' : Th' →
                  E[Γ] ⊢ .quotInd η ⟦rl⟧ α' r' β' f' a' ≡ r₀ : Th' := fun h => by
                have h1 := (Frame.quotInd η ⟦rl⟧ α' r' β' f').plug_defeq hE hΓ (fun hm => hdefa _ hm) h
                have h2 := WHRed.quotIndIota_defeq hE hΓ h1.right
                exact h1.trans (h2.trans (hdefr₀ _ h2.right))
              have h1 := applySpine_head_defeq hE hΓ hhead hT
              exact h1.trans (hdefrSp T h1.right)
            obtain ⟨r, hr, hdefr⟩ := ih.whnf hΓ hrSp ⟨T0, (hstep1 T0 hT0).right⟩ hw
            exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
    | @recr pos sNat ι η s fls fl vps vms vmins vis vmaj rls rl ps' ms' mins' is' maj'
        hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      subst hs
      cases s with
      | inl s₀ =>
        exact whnf_recr_primary_step hE ih hΓ hlu hkI hden hls hdls hdl hps hdps hms hdms
          hmins hdmins his hdis hdmaj hlen hsp ⟨T0, hT0⟩ hw
      | inr a =>
        exact whnf_recr_aux_step hE hkE ih hΓ hlu hkI hden hls hdls hdl hps hdps hms hdms
          hmins hdmins his hdis hdmaj hlen hsp ⟨T0, hT0⟩ hw

/-! ### Step 4: `inferVal_step` -/

private theorem infer_app_type {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {tf va vr : Val} {f a Tf : Expr ζ ℓ n}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (htf : Val.Rep E Γ tf Tf) (hva : Val.Rep E Γ va a)
    (hfTy : E[Γ] ⊢ f : Tf) (happTy : ∃ T, E[Γ] ⊢ .app f a : T)
    (hstep : (match (generalizing := false) tf with
      | .lamType _ ρ' body' => inferOnly kE ℓ fuel n body' (ρ'.push va)
      | _ =>
        (whnf kE ℓ fuel true n tf).bind fun w =>
          match w with
          | .pi _ ρ' body' => eval kE ℓ fuel body' (ρ'.push va)
          | .lamType _ ρ' body' => inferOnly kE ℓ fuel n body' (ρ'.push va)
          | _ => none) = some vr) :
    ∃ T : Expr ζ ℓ n, Val.Rep E Γ vr T ∧ E[Γ] ⊢ .app f a : T := by
  obtain ⟨Tapp, hTapp⟩ := happTy
  have ⟨A, B, hf₁, ha₁, hres⟩ := Defeq.app_inv hTapp
  have hTf_eq : E[Γ] ⊢ Tf ≡ .forallE A B typ := Defeq.uniqTy hE hΓ hfTy hf₁
  have hTf_ty : ∃ U, E[Γ] ⊢ Tf : U := let ⟨u, hu⟩ := hfTy.regular; ⟨.sort u, hu⟩
  have hlamTypeCase : ∀ {vd : Val} {ρ' : VEnv} {body' : KExpr} {D : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)}
      {ℓ₀ k : Nat} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {body'' : Expr ζ ℓ₀ (k + 1)},
      Val.Rep E Γ vd D → EnvRep E Γ ρ' ls σ → KExpr.Denotes E ℓ₀ (k + 1) body' body'' →
      E[Γ.snoc D] ⊢ Expr.subst σ.lift (body''.instL fun j => ⟦ls j⟧) : C →
      E[Γ] ⊢ .forallE D C ≡ .forallE A B typ →
      inferOnly kE ℓ fuel n body' (ρ'.push va) = some vr →
      ∃ T : Expr ζ ℓ n, Val.Rep E Γ vr T ∧ E[Γ] ⊢ .app f a : T := by
    intro vd ρ' body' D C ℓ₀ k ls σ body'' _ hρ' hbd' hbodyTy hDC hinf
    have ⟨hDA, hCB⟩ := hDC.forallE_inj hE hΓ
    have haD : E[Γ] ⊢ a : D := hDA.symm.conv ha₁
    have hinstTy : E[Γ] ⊢ (body''.instL fun j => ⟦ls j⟧).subst (σ.extend a) : C.inst a := by
      rw [← Expr.inst_subst_lift]
      exact hbodyTy.inst_congr haD
    obtain ⟨R, hR, hRty⟩ := ih.inferOnly hΓ hbd' (hρ'.push hva) ⟨_, hinstTy⟩ hinf
    have hCR : E[Γ] ⊢ C.inst a ≡ R typ := Defeq.uniqTy hE hΓ hinstTy hRty
    have hBC : E[Γ] ⊢ B.inst a ≡ C.inst a typ :=
      (typeEq_inst_congr hCB haD).symm
    exact ⟨R, hR, (hres.trans (hBC.trans hCR)).conv hTapp⟩
  cases tf with
  | lamType vd ρ' body' =>
    cases htf with | lamType hvd hρ' hbd' hbodyTy =>
    exact hlamTypeCase hvd hρ' hbd' hbodyTy hTf_eq hstep
  | _ =>
    simp only at hstep
    cases hw : whnf kE ℓ fuel true n _ with
    | none => rw [hw] at hstep; cases hstep
    | some w =>
      rw [hw, Option.bind_some] at hstep
      obtain ⟨rw, hrw, hdefw⟩ := ih.whnf hΓ htf hTf_ty hw
      have ⟨uTf, huTf⟩ := hfTy.regular
      have hTfW : E[Γ] ⊢ rw ≡ .forallE A B typ :=
        (TypeEq.ofDefEq (hdefw _ huTf)).symm.trans hTf_eq
      cases w with
      | pi dom' ρ' body' =>
        cases hrw with | @pi _ _ _ ℓ₀ k ls σ dom'' body'' hρ' hd' hb' =>
        have ⟨hDA, hCB⟩ := hTfW.forallE_inj hE hΓ
        have haD : E[Γ] ⊢ a : (dom''.instL fun j => ⟦ls j⟧).subst σ := hDA.symm.conv ha₁
        have ⟨_, hπTy⟩ := hTfW.left
        have ⟨_, ⟨wCod, hcodTy⟩⟩ := hπTy.forallE_inv
        have hinstTy : E[Γ] ⊢ (body''.instL fun j => ⟦ls j⟧).subst (σ.extend a) : .sort wCod := by
          rw [← Expr.inst_subst_lift]
          exact hcodTy.inst_congr haD
        obtain ⟨R, hR, hdefR⟩ := ih.eval hΓ hb' (hρ'.push hva) hstep
        have hdefR' := hdefR _ hinstTy
        rw [← Expr.inst_subst_lift] at hdefR'
        have hBR : E[Γ] ⊢ B.inst a ≡ R typ := (typeEq_inst_congr hCB haD).symm.trans (.ofDefEq hdefR')
        exact ⟨R, hR, (hres.trans hBR).conv hTapp⟩
      | lamType vd ρ' body' =>
        cases hrw with | lamType hvd hρ' hbd' hbodyTy =>
        exact hlamTypeCase hvd hρ' hbd' hbodyTy hTfW hstep
      | _ => simp at hstep

private theorem inferVal_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v e →
      (∃ T, E[Γ] ⊢ e : T) →
      inferVal kE ℓ (fuel + 1) n v = some vt →
      ∃ T : Expr ζ ℓ n,
        Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T := by
  intro n Γ v vt e hΓ hv ht0 hinf
  obtain ⟨T0, hT0⟩ := ht0
  cases hv with
  | sort hl =>
    simp only [inferVal, Option.some.injEq] at hinf; subst hinf
    exact ⟨.sort ⟦.succ _⟧, .sort (.succ hl), Defeq.sortDF⟩
  | @lam dom body ρ ℓ₀ k ls σ dom' body' hρ hdd hdb =>
    simp only [inferVal, Bind.bind] at hinf
    cases hev : eval kE ℓ fuel dom ρ with
    | none => rw [hev] at hinf; cases hinf
    | some vd =>
      rw [hev, Option.bind_some, Option.some.injEq] at hinf; subst hinf
      have ⟨B, hbody, hπ⟩ := Defeq.lam_inv hT0 hΓ
      have ⟨_, hπTy⟩ := hπ.right
      have ⟨⟨u, hdom⟩, ⟨_, hB⟩⟩ := hπTy.forallE_inv
      obtain ⟨D, hD, hdefD⟩ := ih.eval hΓ hdd hρ hev
      have hD_eq := hdefD _ hdom
      have hbody' := Defeq.snocConv hD_eq hbody
      refine ⟨.forallE D B, .lamType hD hρ hdb hbody', ?_⟩
      exact (TypeEq.forallE_dom_congr hE hΓ (.ofDefEq hD_eq) ⟨_, hB⟩).conv (.lamDF hdom hB hB hbody hbody)
  | @pi dom body ρ ℓ₀ k ls σ dom' body' hρ hdd hdb =>
    simp only [inferVal, Bind.bind] at hinf
    cases htd : inferOnly kE ℓ fuel n dom ρ with | none => rw [htd] at hinf; cases hinf | some td =>
    rw [htd, Option.bind_some] at hinf
    cases hwu : whnf kE ℓ fuel true n td with | none => rw [hwu] at hinf; cases hinf | some wu =>
    rw [hwu, Option.bind_some] at hinf
    cases wu with | sort u => _ | _ => simp at hinf
    simp only at hinf
    cases hvd : eval kE ℓ fuel dom ρ with | none => rw [hvd] at hinf; cases hinf | some vd =>
    rw [hvd, Option.bind_some] at hinf
    cases htb : inferOnly kE ℓ fuel (n + 1) body (ρ.push (.neutral (.var n vd) [])) with
    | none => rw [htb] at hinf; cases hinf
    | some tb =>
    rw [htb, Option.bind_some] at hinf
    cases hww : whnf kE ℓ fuel true (n + 1) tb with | none => rw [hww] at hinf; cases hinf | some ww =>
    rw [hww, Option.bind_some] at hinf
    cases ww with | sort w => _ | _ => simp at hinf
    simp only [Option.some.injEq] at hinf; subst hinf
    have ⟨u₀, w₀, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨Td, hTd, hdomTd⟩ := ih.inferOnly hΓ hdd hρ ⟨_, hdom₀⟩ htd
    have ⟨_, hTdReg⟩ := hdomTd.regular
    obtain ⟨ru, hru, hdefu⟩ := ih.whnf hΓ hTd ⟨_, hTdReg⟩ hwu
    cases hru with | sort hlu =>
    have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
    obtain ⟨D, hD, hdefD⟩ := ih.eval hΓ hdd hρ hvd
    have hD_eq := hdefD _ hdom_u
    have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hD_eq.right⟩
    have hcod_D := Defeq.snocConv hD_eq hcod₀
    obtain ⟨Tb, hTb, hcodTb⟩ := ih.inferOnly hΓ' hdb (EnvRep.push_fresh hρ hD hD_eq.right) ⟨_, hcod_D⟩ htb
    have ⟨_, hTbReg⟩ := hcodTb.regular
    obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hΓ' hTb ⟨_, hTbReg⟩ hww
    cases hrw with | sort hlw =>
    have hcod_w : E[Γ.snoc D] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTbReg)).conv hcodTb
    have hcod_orig := Defeq.snocConv hD_eq.symm hcod_w
    exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hcod_orig hcod_orig⟩
  | @lamType vd ρ body D B ℓ₀ k ls σ body' hvd hρ hdb hbodyTy =>
    simp only [inferVal, Bind.bind] at hinf
    cases htd : inferVal kE ℓ fuel n vd with | none => rw [htd] at hinf; cases hinf | some td =>
    rw [htd, Option.bind_some] at hinf
    cases hwu : whnf kE ℓ fuel true n td with | none => rw [hwu] at hinf; cases hinf | some wu =>
    rw [hwu, Option.bind_some] at hinf
    cases wu with | sort u => _ | _ => simp at hinf
    simp only at hinf
    cases htbt : inferOnly kE ℓ fuel (n + 1) body (ρ.push (.neutral (.var n vd) [])) with
    | none => rw [htbt] at hinf; cases hinf
    | some tbt =>
    rw [htbt, Option.bind_some] at hinf
    cases htB : inferVal kE ℓ fuel (n + 1) tbt with | none => rw [htB] at hinf; cases hinf | some tB =>
    rw [htB, Option.bind_some] at hinf
    cases hww : whnf kE ℓ fuel true (n + 1) tB with | none => rw [hww] at hinf; cases hinf | some ww =>
    rw [hww, Option.bind_some] at hinf
    cases ww with | sort w => _ | _ => simp at hinf
    simp only [Option.some.injEq] at hinf; subst hinf
    have ⟨u₀, w₀, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨Td, hTd, hdomTd⟩ := ih.inferVal hΓ hvd ⟨_, hdom₀⟩ htd
    have ⟨_, hTdReg⟩ := hdomTd.regular
    obtain ⟨ru, hru, hdefu⟩ := ih.whnf hΓ hTd ⟨_, hTdReg⟩ hwu
    cases hru with | sort hlu =>
    have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
    have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hdom_u⟩
    obtain ⟨B', hB', hbodyB'⟩ := ih.inferOnly hΓ' hdb (EnvRep.push_fresh hρ hvd hdom_u) ⟨_, hbodyTy⟩ htbt
    have ⟨_, hB'Reg⟩ := hbodyB'.regular
    obtain ⟨TB', hTB', hB'TB'⟩ := ih.inferVal hΓ' hB' ⟨_, hB'Reg⟩ htB
    have ⟨_, hTB'Reg⟩ := hB'TB'.regular
    obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hΓ' hTB' ⟨_, hTB'Reg⟩ hww
    cases hrw with | sort hlw =>
    have hB'_w : E[Γ.snoc D] ⊢ B' : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTB'Reg)).conv hB'TB'
    have hBB' : E[Γ.snoc D] ⊢ B ≡ B' typ := Defeq.uniqTy hE hΓ' hbodyTy hbodyB'
    have hB_w : E[Γ.snoc D] ⊢ B : .sort ⟦_⟧ := (typeEq_sort_right hE hΓ' hBB' hB'_w).left
    exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hB_w hB_w⟩
  | @neutral vh vsp h' sp' hhd hlen hsp =>
    obtain ⟨Th0, hheadTy0⟩ := applySpine_head_typed hT0
    -- Reusable spine folding using `infer_app_type`
    have hfoldSpine : ∀ {th : Val} {Th : Expr ζ ℓ n},
        Val.Rep E Γ th Th → E[Γ] ⊢ h' : Th →
        foldrSpineM (fun tf va => do
          match tf with
          | .lamType _ ρ' body' => inferOnly kE ℓ fuel n body' (ρ'.push va)
          | _ =>
            match ← whnf kE ℓ fuel true n tf with
            | .pi _ ρ' body' => eval kE ℓ fuel body' (ρ'.push va)
            | .lamType _ ρ' body' => inferOnly kE ℓ fuel n body' (ρ'.push va)
            | _ => none) th vsp = some vt →
        ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ applySpine h' sp' : T := by
      intro th Th hTh hheadTy hfold
      clear hheadTy0 hhd hinf
      induction vsp generalizing sp' vt T0 with
      | nil =>
        cases sp' with
        | nil =>
          simp only [foldrSpineM, Option.some.injEq] at hfold; subst hfold
          exact ⟨Th, hTh, hheadTy⟩
        | cons _ _ => simp at hlen
      | cons va vsp ihsp =>
        cases sp' with
        | nil => simp at hlen
        | cons a sp' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [foldrSpineM, Bind.bind] at hfold
          cases hf : foldrSpineM _ th vsp with
          | none => rw [hf] at hfold; cases hfold
          | some tf =>
            rw [hf, Option.bind_some] at hfold
            have ⟨_, _, hft, _, _⟩ := Defeq.app_inv hT0
            obtain ⟨Tf, hTf, hfTy⟩ := ihsp _ hlen (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hft hf
            exact infer_app_type hE ih hΓ hTf (hsp 0 (Nat.zero_lt_succ _)) hfTy ⟨T0, hT0⟩ hfold
    cases hhd with
    | var hlt hty heq =>
      simp only [inferVal, Bind.bind, Option.bind_some] at hinf
      exact hfoldSpine hty (heq.conv (hΓ.var ⟨_, hlt⟩)) hinf
    | @const pos nlevels kind η fls rls hlu hls hdls =>
      simp only [inferVal, Bind.bind] at hinf
      cases hgc : getConstType kE pos with
      | none => rw [hgc] at hinf; cases hinf
      | some p =>
        cases p with | mk nl' ty' =>
        rw [hgc, Option.bind_some] at hinf
        obtain ⟨kind', η', hlu', htyDen⟩ := hkE.getConst hgc
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        cases hev : eval kE ℓ fuel ty' (VEnv.mk fls []) with
        | none => rw [hev] at hinf; cases hinf
        | some th =>
          rw [hev, Option.bind_some] at hinf
          obtain ⟨T, hT, hdefT⟩ := ih.eval hΓ htyDen (EnvRep.of_nil hls hdls) hev
          have ⟨u, hu⟩ := (hE.constEntryWF η).constType (Γ := Γ) (fun j => ⟦rls j⟧)
          have hsub := Expr.subst_closed ((E.get η).constType.instL fun j => ⟦rls j⟧) (Fin.elim0 : Subst ζ ℓ 0 n)
          have hdefT' := hdefT _ (by rw [hsub]; exact hu)
          rw [hsub] at hdefT'
          exact hfoldSpine hT ((TypeEq.ofDefEq hdefT').conv (Defeq.constDF hu)) hinf
    | @ind pos s ι η fls vps vis rls ps' hs is' hlu hls hdls hps hdps his hdis =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      simp only [inferVal, hkI, Bind.bind, Option.bind_some] at hinf
      obtain ⟨rlI, hrlI, heqI⟩ := hden.level
      have ⟨ps₁, is₁, hps₁, his₁, _⟩ := Defeq.ind_inv hheadTy0
      have hty : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is' : .sort ⟦rlI.inst rls⟧ := by
        have hlv : (⟦rlI.inst rls⟧ : Level ℓ) = (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} := by
          rw [← heqI]; exact Level.mk_inst rls rlI
        rw [hlv]
        exact (Defeq.indDF hps₁ his₁).right
      exact hfoldSpine (.sort (hrlI.inst hls hdls)) hty hinf
    | @ctor pos s c ι η fls vps vfds vrec rls ps' hs hc fds' rec'
        hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
      have hc_lt : c < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
      simp only [inferVal, hkI, Array.getElem?_eq_getElem hs_lt, Option.bind_some,
        Array.getElem?_eq_getElem hc_lt, Bind.bind] at hinf
      cases hmi : ((kI.ctors[s]'hs_lt)[c]'hc_lt).targetIndices.mapM
          (eval kE ℓ fuel · (VEnv.mk fls (vfds.toList.reverse ++ vps.toList.reverse))) with
      | none => rw [hmi] at hinf; cases hinf
      | some vis =>
        rw [hmi, Option.bind_some] at hinf
        have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have hρf := EnvRep.of_reverse_append hls hdls hps hdps hfds hdfds
        obtain ⟨hvis, ris, hris, hdefis⟩ := eval_array_sound ih hΓ hcden.targetSize hcden.targetIndices hρf hmi
        have hB := hE.inductiveWF η
        have ⟨ps₁, fds₁, _, hps₁, hfds₁, _, _, hctor_inv⟩ := Defeq.ctor_inv hheadTy0
        have hpsu p := hB.paramType_conv p hps₁
        have hfdsu f := (TypeEq.ofDefEq (hB.ordinaryFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f hps₁ (fun g _ => hfds₁ g))).conv (hfds₁ f).right
        have htis : ∀ i, E[Γ] ⊢ ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦rls j⟧)).subst (Fin.append ps' fds') ≡ ris i :
            (E.get η).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps'
              (fun k => ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices k).instL (fun j => ⟦rls j⟧)).subst (Fin.append ps' fds')) i := fun i =>
          hdefis i _ (hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hpsu hfdsu).left
        have hteq : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps₁ (fun i =>
              ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦rls j⟧)).subst (Fin.append ps₁ fds₁)) ≡
            .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' ris typ := by
          have h1 := Defeq.indDF hps₁ (fun i => hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hps₁ hfds₁)
          have h2 := Defeq.indDF hpsu htis
          exact .ofDefEq (h1.trans h2)
        exact hfoldSpine
          (.neutral (sp' := []) (.ind hs hlu hls hdls hps hdps hvis hris) rfl (fun _ hi => absurd hi (by simp)))
          ((hctor_inv.trans hteq).conv hheadTy0) hinf
    | @recr pos sNat ι η s fls fl vps vms vmins vis vmaj rls rl ps' ms' mins' is' maj'
        hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      subst hs
      have hmi_eq : kI.motiveIdx (IndSig.sortIdxToSum s) = ι.motiveIdx s := hden.motiveIdx_eq s
      have hmi_lt : kI.motiveIdx (IndSig.sortIdxToSum s) < vms.size := by
        rw [hmi_eq, hms]; exact ι.motiveIdx_lt s
      simp only [inferVal, hkI, Array.getElem?_eq_getElem hmi_lt, Bind.bind, Option.bind_some] at hinf
      cases hr1 : vis.foldlM (apply kE ℓ fuel) (vms[kI.motiveIdx (IndSig.sortIdxToSum s)]'hmi_lt) with
      | none => rw [hr1] at hinf; cases hinf
      | some r1 =>
        rw [hr1, Option.bind_some] at hinf
        cases hr2 : apply kE ℓ fuel r1 vmaj with
        | none => rw [hr2] at hinf; cases hinf
        | some th =>
          rw [hr2, Option.bind_some] at hinf
          have hmRep : Val.Rep E Γ (vms[kI.motiveIdx (IndSig.sortIdxToSum s)]'hmi_lt) (ms' s) := by
            simpa [hmi_eq] using hdms s
          obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hmRep his hdis hr1
          obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ he1 hdmaj hr2
          have ⟨ps₁, ms₁, _, is₁, maj₁, _, hps₁, hms₁, _, his₁, hmaj₁, hres, hT_inv⟩ := Defeq.recr_inv hheadTy0
          have hres' : E[Γ] ⊢ Inductive.motiveResult (ms' s) is' maj' : .sort ⟦rl⟧ := hres.right
          have h1 : E[Γ] ⊢ .app ((ms' s).apps is') maj' ≡ .app e1 maj' : .sort ⟦rl⟧ :=
            (Frame.app maj').plug_defeq hE hΓ (fun h => hdef1 _ h) hres'
          have h2 := h1.trans (hdefr _ h1.right)
          exact hfoldSpine hr ((hT_inv.trans ((TypeEq.ofDefEq hres).trans (.ofDefEq h2))).conv hheadTy0) hinf
    | @structProj pos s f ι η hs c hst hf fls vps vmaj rls ps' maj' hlu hls hdls hps hdps hdmaj =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
      have h0lt : 0 < ι.nctors ⟨s, hs⟩ := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have hc0 : c.val = 0 := congrArg Fin.val (hst.ctor_unique ⟨0, h0lt⟩).symm
      have hc_lt : 0 < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩, ← hc0]; exact c.isLt
      have hcden := hden.ctors ⟨s, hs⟩ c
      have hkc_eq : (kI.ctors[s]'hs_lt)[0]'hc_lt = (kI.ctors[s]'hs_lt)[c.val]'(by rw [hden.ctorsRow ⟨s, hs⟩]; exact c.isLt) := by
        congr 1; exact hc0.symm
      have hf_lt : f < ((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary.size := by
        rw [hkc_eq, hcden.ordinarySize]; exact hf
      simp only [inferVal, hkI, Array.getElem?_eq_getElem hs_lt, Option.bind_some, Bind.bind,
        Array.getElem?_eq_getElem hc_lt, Array.getElem?_eq_getElem hf_lt] at hinf
      let prevProjs := Array.ofFn fun i : Fin f =>
        Val.neutral (.structProj pos s i.val fls vps vmaj) []
      cases hev : eval kE ℓ fuel (((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary[f]'hf_lt).type
          (VEnv.mk fls (prevProjs.toList.reverse ++ vps.toList.reverse)) with
      | none => rw [hev] at hinf; cases hinf
      | some th =>
        rw [hev, Option.bind_some] at hinf
        have hprevSz : prevProjs.size = f := by simp [prevProjs]
        have hprevRep : ∀ i : Fin f,
            Val.Rep E Γ (prevProjs[i.val]'(hprevSz.symm ▸ i.isLt))
              (hst.projTerm η (fun j => ⟦rls j⟧) ps' (i.castLE hf.le) maj') := by
          intro i
          simp only [prevProjs, Array.getElem_ofFn]
          exact .neutral (sp' := []) (.structProj hs hst (Nat.lt_trans i.isLt hf) hlu hls hdls hps hdps hdmaj) rfl
            (fun _ hi => absurd hi (by simp))
        have hρp := EnvRep.of_reverse_append hls hdls hps hdps hprevSz hprevRep
        have hfdDen : KExpr.Denotes E ι.nlevels (ι.nparams + f)
            (((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary[f]'hf_lt).type
            (((E.get η).block.ctors ⟨s, hs⟩ c).ordinary ⟨f, hf⟩).type := by
          simpa [hkc_eq] using (hcden.ordinary ⟨f, hf⟩).type
        obtain ⟨T, hT, hdefT⟩ := ih.eval hΓ hfdDen hρp hev
        have hB := hE.inductiveWF η
        rw [hst.projTerm_eq_recr] at hheadTy0
        have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
        have hpsu p := hB.paramType_conv p hps₁
        have his₁ : is₁ = hst.indices := funext hst.no_indices.elim
        have hmaj_ty : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' hst.indices := by
          rw [Inductive.sortType_inl, his₁] at hmaj₁
          exact (TypeEq.ofDefEq (Defeq.indDF hps₁ (fun i => hst.no_indices.elim i))).conv hmaj₁.right
        have hprojTy := hst.projTerm_hasType hB ⟨f, hf⟩ hΓ hpsu hmaj_ty
        rw [hst.projType_eq] at hprojTy
        have ⟨_, hprojReg⟩ := hprojTy.regular
        have hdefT' := hdefT _ hprojReg
        exact hfoldSpine hT ((TypeEq.ofDefEq hdefT').conv hprojTy) hinf
    | quot hlu hl hα hr =>
      simp only [inferVal, Bind.bind, Option.bind_some] at hinf
      have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv hheadTy0
      exact hfoldSpine (.sort hl) (Defeq.quotDF hαt hrt) hinf
    | quotMk hlu hl hα hr ha =>
      simp only [inferVal, Bind.bind, Option.bind_some] at hinf
      exact hfoldSpine
        (.neutral (sp' := []) (.quot hlu hl hα hr) rfl (fun _ hi => absurd hi (by simp)))
        (hheadTy0.quotMk_inv.conv hheadTy0) hinf
    | quotLift hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      simp only [inferVal, Bind.bind, Option.bind_some] at hinf
      have ⟨_, _, β', _, _, _, _, _, hβ', _, _, _, hT_inv⟩ := Defeq.quotLift_prem hheadTy0
      exact hfoldSpine hβ ((hT_inv.trans (.ofDefEq hβ')).conv hheadTy0) hinf
    | quotInd hlu hl hα hr hβ hf ha =>
      simp only [inferVal, Bind.bind] at hinf
      cases happ : apply kE ℓ fuel _ _ with
      | none => rw [happ] at hinf; cases hinf
      | some th =>
        rw [happ, Option.bind_some] at hinf
        obtain ⟨r, hr_, hdefr⟩ := ih.apply hΓ hβ ha happ
        have ⟨_, _, β', _, a', _, _, hβ', _, ha', hres, hT_inv⟩ := Defeq.quotInd_prem hheadTy0
        have h1 := hdefr _ hres.right
        exact hfoldSpine hr_ ((hT_inv.trans ((TypeEq.ofDefEq hres).trans (.ofDefEq h1))).conv hheadTy0) hinf

/-! ### Step 5: `inferOnly_step` -/

private theorem inferOnly_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
      {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val},
      E[Γ] ⊢ ok →
      KExpr.Denotes E ℓ₀ k e e' →
      EnvRep E Γ ρ ls σ →
      (∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T) →
      inferOnly kE ℓ (fuel + 1) n e ρ = some vt →
      ∃ T : Expr ζ ℓ n,
        Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
  intro n ℓ₀ k Γ e e' ρ ls σ vt hΓ hden hρ ht0 hinf
  obtain ⟨T0, hT0⟩ := ht0
  cases hρ with | @mk flsρ vsρ _ _ _ _ hρls hdρls hρvs hdρvs =>
  have hρ' := EnvRep.mk hρls hdρls hρvs hdρvs
  cases hden with
  | @bvar _ idx hlt =>
    simp only [inferOnly, VEnv.values, Bind.bind] at hinf
    rw [List.getElem?_eq_getElem (by omega), Option.bind_some] at hinf
    simp only [Expr.instL, Expr.subst] at hT0 ⊢
    exact ih.inferVal hΓ (hdρvs idx hlt) ⟨T0, hT0⟩ hinf
  | @sort _ fl rl hl =>
    simp only [inferOnly, VEnv.levels, Option.some.injEq] at hinf; subst hinf
    simp only [Expr.instL, Expr.subst, level_inst_mk]
    exact ⟨.sort ⟦.succ (rl.inst ls)⟧, .sort (.succ (hl.inst hρls hdρls)), Defeq.sortDF⟩
  | @lam _ kd kb d' b' hdd hdb =>
    simp only [inferOnly, Bind.bind] at hinf
    cases hev : eval kE ℓ fuel kd (VEnv.mk flsρ vsρ) with | none => rw [hev] at hinf; cases hinf | some vd =>
    rw [hev, Option.bind_some, Option.some.injEq] at hinf; subst hinf
    simp only [Expr.instL, Expr.subst] at hT0 ⊢
    have ⟨B, hbody, hπ⟩ := Defeq.lam_inv hT0 hΓ
    have ⟨_, hπTy⟩ := hπ.right
    have ⟨⟨_, hdom⟩, ⟨_, hB⟩⟩ := hπTy.forallE_inv
    obtain ⟨D, hD, hdefD⟩ := ih.eval hΓ hdd hρ' hev
    have hD_eq := hdefD _ hdom
    have hbody' := Defeq.snocConv hD_eq hbody
    exact ⟨.forallE D B, .lamType hD hρ' hdb hbody',
      (TypeEq.forallE_dom_congr hE hΓ (.ofDefEq hD_eq) ⟨_, hB⟩).conv (.lamDF hdom hB hB hbody hbody)⟩
  | @forallE _ kd kb d' b' hdd hdb =>
    simp only [inferOnly, Bind.bind] at hinf
    cases htd : inferOnly kE ℓ fuel n kd (VEnv.mk flsρ vsρ) with | none => rw [htd] at hinf; cases hinf | some td =>
    rw [htd, Option.bind_some] at hinf
    cases hwu : whnf kE ℓ fuel true n td with | none => rw [hwu] at hinf; cases hinf | some wu =>
    rw [hwu, Option.bind_some] at hinf
    cases wu with | sort u => _ | _ => simp at hinf
    simp only at hinf
    cases hvd : eval kE ℓ fuel kd (VEnv.mk flsρ vsρ) with | none => rw [hvd] at hinf; cases hinf | some vd =>
    rw [hvd, Option.bind_some] at hinf
    cases htb : inferOnly kE ℓ fuel (n + 1) kb ((VEnv.mk flsρ vsρ).push (.neutral (.var n vd) [])) with
    | none => rw [htb] at hinf; cases hinf
    | some tb =>
    rw [htb, Option.bind_some] at hinf
    cases hww : whnf kE ℓ fuel true (n + 1) tb with | none => rw [hww] at hinf; cases hinf | some ww =>
    rw [hww, Option.bind_some] at hinf
    cases ww with | sort w => _ | _ => simp at hinf
    simp only [Option.some.injEq] at hinf; subst hinf
    simp only [Expr.instL, Expr.subst] at hT0 ⊢
    have ⟨_, _, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨Td, hTd, hdomTd⟩ := ih.inferOnly hΓ hdd hρ' ⟨_, hdom₀⟩ htd
    have ⟨_, hTdReg⟩ := hdomTd.regular
    obtain ⟨ru, hru, hdefu⟩ := ih.whnf hΓ hTd ⟨_, hTdReg⟩ hwu
    cases hru with | sort hlu =>
    have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
    obtain ⟨D, hD, hdefD⟩ := ih.eval hΓ hdd hρ' hvd
    have hD_eq := hdefD _ hdom_u
    have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hD_eq.right⟩
    have hcod_D := Defeq.snocConv hD_eq hcod₀
    obtain ⟨Tb, hTb, hcodTb⟩ := ih.inferOnly hΓ' hdb (EnvRep.push_fresh hρ' hD hD_eq.right) ⟨_, hcod_D⟩ htb
    have ⟨_, hTbReg⟩ := hcodTb.regular
    obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hΓ' hTb ⟨_, hTbReg⟩ hww
    cases hrw with | sort hlw =>
    have hcod_w : E[Γ.snoc D] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTbReg)).conv hcodTb
    have hcod_orig := Defeq.snocConv hD_eq.symm hcod_w
    exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hcod_orig hcod_orig⟩
  | @letE _ kt kv kb t' v' b' hdt hdv hdb =>
    simp only [inferOnly, Bind.bind] at hinf
    cases hv : eval kE ℓ fuel kv (VEnv.mk flsρ vsρ) with | none => rw [hv] at hinf; cases hinf | some vv =>
    rw [hv, Option.bind_some] at hinf
    simp only [Expr.instL, Expr.subst] at hT0 ⊢
    have hzeta := WHRed.zeta_defeq hE hΓ hT0
    have ⟨_, _, hvalt, _, _⟩ := Defeq.letE_inv hT0 hΓ
    obtain ⟨rv, hrv, hdefv⟩ := ih.eval hΓ hdv hρ' hv
    have heqv := hdefv _ hvalt
    have hinst_ty : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) : T0 := by
      rw [← Expr.inst_subst_lift]; exact hzeta.right
    have hsub : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) ≡
        (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T0 :=
      Defeq.subst_congr_or_eq hE hΓ (fun w => by
        cases w using Fin.lastCases with
        | last => exact .inr ⟨_, by simpa using heqv⟩
        | cast u => exact .inl (by simp)) hinst_ty
    obtain ⟨T, hT, hbodyTy⟩ := ih.inferOnly hΓ hdb (hρ'.push hrv) ⟨T0, hsub.right⟩ hinf
    have hTT0 : E[Γ] ⊢ T0 ≡ T typ := Defeq.uniqTy hE hΓ hsub.right hbodyTy
    exact ⟨T, hT, hTT0.conv hT0⟩
  | @app _ kf ka f' a' hdf hda =>
    simp only [inferOnly, Bind.bind] at hinf
    cases htf : inferOnly kE ℓ fuel n kf (VEnv.mk flsρ vsρ) with | none => rw [htf] at hinf; cases hinf | some tf =>
    rw [htf, Option.bind_some] at hinf
    cases hva : eval kE ℓ fuel ka (VEnv.mk flsρ vsρ) with | none => rw [hva] at hinf; cases hinf | some va =>
    rw [hva, Option.bind_some] at hinf
    simp only [Expr.instL, Expr.subst] at hT0 ⊢
    have ⟨_, _, hft, hat, hT_inv⟩ := Defeq.app_inv hT0
    obtain ⟨Tf, hTf, hfTy⟩ := ih.inferOnly hΓ hdf hρ' ⟨_, hft⟩ htf
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ hda hρ' hva
    have ha_eq := hdefa _ hat
    have ⟨_, hπ⟩ := hft.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have happ_eq : E[Γ] ⊢ .app _ _ ≡ .app _ ra : T0 :=
      hT_inv.symm.conv (.appDF ht₁ ht' hft ha_eq (ht'.inst_congr ha_eq))
    obtain ⟨T, hT, happRa⟩ := infer_app_type hE ih hΓ hTf hra hfTy ⟨T0, happ_eq.right⟩ hinf
    exact ⟨T, hT, (Defeq.uniqTy hE hΓ happ_eq.right happRa).conv hT0⟩
  | @const _ pos nlevels kind η fls rls hlu hsz hdls =>
    simp only [inferOnly, VEnv.levels, Bind.bind] at hinf
    cases hgc : getConstType kE pos with | none => rw [hgc] at hinf; cases hinf | some p =>
    cases p with | mk nl' ty' =>
    rw [hgc, Option.bind_some] at hinf
    obtain ⟨kind', η', hlu', htyDen⟩ := hkE.getConst hgc
    have hpair := Option.some.inj (hlu'.symm.trans hlu)
    cases hpair
    obtain ⟨T, hT, hdefT⟩ := ih.eval hΓ htyDen
      (EnvRep.of_nil (by simp [hsz]) (envRep_inst_levels hsz hdls hρls hdρls)) hinf
    simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
    have ⟨u, hu⟩ := (hE.constEntryWF η).constType (Γ := Γ) (fun j => ⟦(rls j).inst ls⟧)
    have hsub := Expr.subst_closed ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧) (Fin.elim0 : Subst ζ ℓ 0 n)
    have hdefT' := hdefT _ (by rw [hsub]; exact hu)
    rw [hsub] at hdefT'
    exact ⟨T, hT, (TypeEq.ofDefEq hdefT').conv (Defeq.constDF hu)⟩
  | @ind _ pos s ι η fls fps fis rls ps' hs is' hlu hls hdls hps hdps his hdis =>
    obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
    simp only [inferOnly, VEnv.levels, hkI, Option.some.injEq] at hinf; subst hinf
    obtain ⟨rlI, hrlI, heqI⟩ := hden.level
    simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at hT0 ⊢
    have ⟨ps₁, is₁, hps₁, his₁, _⟩ := Defeq.ind_inv hT0
    have hty : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧)
        (fun i => ((ps' i).instL fun j => ⟦ls j⟧).subst σ)
        (fun i => ((is' i).instL fun j => ⟦ls j⟧).subst σ) :
        .sort ⟦rlI.inst fun j => (rls j).inst ls⟧ := by
      have hlv : (⟦rlI.inst fun j => (rls j).inst ls⟧ : Level ℓ) =
          (E.get η).block.level{fun j => (⟦(rls j).inst ls⟧ : Level ℓ)} := by
        rw [← heqI]; exact Level.mk_inst (fun j => (rls j).inst ls) rlI
      rw [hlv]
      exact (Defeq.indDF hps₁ his₁).right
    exact ⟨_, .sort (hrlI.inst (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls)), hty⟩
  | @ctor _ pos s c ι η fls fps ffds frecFds rls ps' hs hc fds' rec'
      hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
    have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
    have hc_lt : c < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
    simp only [inferOnly, VEnv.levels, hkI, Array.getElem?_eq_getElem hs_lt, Option.bind_some,
      Array.getElem?_eq_getElem hc_lt, Bind.bind] at hinf
    cases hmp : fps.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with | none => rw [hmp] at hinf; cases hinf | some vps =>
    rw [hmp, Option.bind_some] at hinf
    cases hmf : ffds.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with | none => rw [hmf] at hinf; cases hinf | some vfds =>
    rw [hmf, Option.bind_some] at hinf
    cases hmi : ((kI.ctors[s]'hs_lt)[c]'hc_lt).targetIndices.mapM
        (eval kE ℓ fuel · (VEnv.mk (fls.map (·.inst flsρ)) (vfds.toList.reverse ++ vps.toList.reverse))) with
    | none => rw [hmi] at hinf; cases hinf
    | some vis =>
      rw [hmi, Option.bind_some, Option.some.injEq] at hinf; subst hinf
      obtain ⟨hvps, rps, hrps, hdefps⟩ := eval_array_sound ih hΓ hps hdps hρ' hmp
      obtain ⟨hvfds, rfds, hrfds, hdeffds⟩ := eval_array_sound ih hΓ hfds hdfds hρ' hmf
      have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
      have hρf := EnvRep.of_reverse_append (by simp [hls])
        (envRep_inst_levels hls hdls hρls hdρls) hvps hrps hvfds hrfds
      obtain ⟨hvis, ris, hris, hdefis⟩ := eval_array_sound ih hΓ hcden.targetSize hcden.targetIndices hρf hmi
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at hT0 ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, fds₁, _, hps₁, hfds₁, _, _, hctor_inv⟩ := Defeq.ctor_inv hT0
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hfds₂ := fun f => (hfds₁ f).trans (hdeffds f _ (hfds₁ f).right)
      have hpsu₂ p := hB.paramType_conv p hps₂
      have hfdsu₂ f := (TypeEq.ofDefEq (hB.ordinaryFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f hps₂ (fun g _ => hfds₂ g))).conv (hfds₂ f).right
      have htis : ∀ i, E[Γ] ⊢ ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦(rls j).inst ls⟧)).subst (Fin.append rps rfds) ≡ ris i :
          (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩ rps
            (fun k => ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices k).instL (fun j => ⟦(rls j).inst ls⟧)).subst (Fin.append rps rfds)) i := fun i =>
        hdefis i _ (hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hpsu₂ hfdsu₂).left
      have hteq : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) ps₁ (fun i =>
            ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦(rls j).inst ls⟧)).subst (Fin.append ps₁ fds₁)) ≡
          .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris typ := by
        have h1 := Defeq.indDF hps₂ (fun i => hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hps₂ hfds₂)
        have h2 := Defeq.indDF hpsu₂ htis
        exact .ofDefEq (h1.trans h2)
      refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
        .neutral (sp' := []) (.ind hs hlu (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls) hvps hrps hvis hris)
          rfl (fun _ hi => absurd hi (by simp)),
        (hctor_inv.trans hteq).conv hT0⟩
  | @recr _ pos sNat ι η s fls fl fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
      hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
    obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
    subst hs
    have hmi_eq : kI.motiveIdx (IndSig.sortIdxToSum s) = ι.motiveIdx s := hden.motiveIdx_eq s
    have hmi_lt : kI.motiveIdx (IndSig.sortIdxToSum s) < fms.size := by
      rw [hmi_eq, hms]; exact ι.motiveIdx_lt s
    simp only [inferOnly, hkI, Array.getElem?_eq_getElem hmi_lt, Bind.bind, Option.bind_some] at hinf
    cases hvm : eval kE ℓ fuel (fms[kI.motiveIdx (IndSig.sortIdxToSum s)]'hmi_lt) (VEnv.mk flsρ vsρ) with
    | none => rw [hvm] at hinf; cases hinf
    | some vm =>
      rw [hvm, Option.bind_some] at hinf
      cases hmi : fis.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with | none => rw [hmi] at hinf; cases hinf | some vis =>
      rw [hmi, Option.bind_some] at hinf
      cases hmaj : eval kE ℓ fuel fmaj (VEnv.mk flsρ vsρ) with | none => rw [hmaj] at hinf; cases hinf | some vmaj =>
      rw [hmaj, Option.bind_some] at hinf
      cases hr1 : vis.foldlM (apply kE ℓ fuel) vm with | none => rw [hr1] at hinf; cases hinf | some r1 =>
      rw [hr1, Option.bind_some] at hinf
      have hmDen : KExpr.Denotes E ℓ₀ k (fms[kI.motiveIdx (IndSig.sortIdxToSum s)]'hmi_lt) (ms' s) := by
        simpa [hmi_eq] using hdms s
      obtain ⟨rm, hrm, hdefm⟩ := ih.eval hΓ hmDen hρ' hvm
      obtain ⟨hvis, ris, hris, hdefis⟩ := eval_array_sound ih hΓ his hdis hρ' hmi
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.eval hΓ hdmaj hρ' hmaj
      obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hrm hvis hris hr1
      obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ he1 hrmaj hinf
      simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, ms₁, _, is₁, maj₁, _, hps₁, hms₁, _, his₁, hmaj₁, hres, hT_inv⟩ := Defeq.recr_inv hT0
      have hm₂ := (hms₁ s).trans (hdefm _ (hms₁ s).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hres₂ := hB.motiveResult_congr s hΓ hps₁ hm₂ his₂ hmaj₂
      have h1 : E[Γ] ⊢ .app (rm.apps ris) rmaj ≡ .app e1 rmaj : .sort ⟦rl.inst ls⟧ :=
        (Frame.app rmaj).plug_defeq hE hΓ (fun h => hdef1 _ h) hres₂.right
      have h2 := h1.trans (hdefr _ h1.right)
      exact ⟨r, hr, (hT_inv.trans ((TypeEq.ofDefEq hres₂).trans (.ofDefEq h2))).conv hT0⟩
  | @quot _ pos η fl rl kα kr α' r' hlu hl hdα hdr =>
    simp only [inferOnly, VEnv.levels, Option.some.injEq] at hinf; subst hinf
    simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
    have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv hT0
    exact ⟨.sort ⟦rl.inst ls⟧, .sort (hl.inst hρls hdρls), Defeq.quotDF hαt hrt⟩
  | @quotMk _ pos η fl rl kα kr ka α' r' a' hlu hl hdα hdr hda =>
    simp only [inferOnly, VEnv.levels, Bind.bind] at hinf
    cases hα : eval kE ℓ fuel kα (VEnv.mk flsρ vsρ) with | none => rw [hα] at hinf; cases hinf | some vα =>
    rw [hα, Option.bind_some] at hinf
    cases hr : eval kE ℓ fuel kr (VEnv.mk flsρ vsρ) with | none => rw [hr] at hinf; cases hinf | some vr =>
    rw [hr, Option.bind_some, Option.some.injEq] at hinf; subst hinf
    obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hdα hρ' hα
    obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hdr hρ' hr
    simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
    have ⟨α₁, r₁, _, hα₁, hr₁, _, hT_inv⟩ := Defeq.quotMk_prem hT0
    have hq := Defeq.quotDF (η := η) (hα₁.trans (hdefα _ hα₁.right)) (hr₁.trans (hdefr _ hr₁.right))
    exact ⟨.quot η ⟦rl.inst ls⟧ rα rr,
      .neutral (sp' := []) (.quot hlu (hl.inst hρls hdρls) hrα hrr) rfl (fun _ hi => absurd hi (by simp)),
      (hT_inv.trans (.ofDefEq hq)).conv hT0⟩
  | @quotLift _ pos η fl₁ fl₂ rl₁ rl₂ kα kr kβ kf kh ka α' r' β' f' h' a' hlu hl₁ hl₂ hdα hdr hdβ hdf hdh hda =>
    simp only [inferOnly] at hinf
    obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hΓ hdβ hρ' hinf
    simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
    have ⟨_, _, β₁, _, _, _, _, _, hβ₁, _, _, _, hT_inv⟩ := Defeq.quotLift_prem hT0
    exact ⟨rβ, hrβ, (hT_inv.trans (.ofDefEq (hβ₁.trans (hdefβ _ hβ₁.right)))).conv hT0⟩
  | @quotInd _ pos η fl rl kα kr kβ kf ka α' r' β' f' a' hlu hl hdα hdr hdβ hdf hda =>
    simp only [inferOnly, Bind.bind] at hinf
    cases hβ : eval kE ℓ fuel kβ (VEnv.mk flsρ vsρ) with | none => rw [hβ] at hinf; cases hinf | some vβ =>
    rw [hβ, Option.bind_some] at hinf
    cases ha : eval kE ℓ fuel ka (VEnv.mk flsρ vsρ) with | none => rw [ha] at hinf; cases hinf | some va =>
    rw [ha, Option.bind_some] at hinf
    obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hΓ hdβ hρ' hβ
    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ hda hρ' ha
    obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ hrβ hra hinf
    simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
    have ⟨_, _, β₁, _, a₁, _, _, hβ₁, _, ha₁, hres, hT_inv⟩ := Defeq.quotInd_prem hT0
    have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
    have ha₂ := ha₁.trans (hdefa _ ha₁.right)
    have ⟨_, hm⟩ := hβ₁.regular
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres₂ : E[Γ] ⊢ .app β₁ a₁ ≡ .app rβ ra : .prop :=
      .appDF hq hp hβ₂ ha₂ (hp.inst_congr ha₂)
    have h1 := hres₂.trans (hdefr _ hres₂.right)
    exact ⟨r, hr, (hT_inv.trans (.ofDefEq h1)).conv hT0⟩

/-! ### Additional helpers for Steps 6–8 -/

private theorem expr_wkFrom_inst_last {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ (n + 1)) :
    (e.wkFrom n).inst (.var (Fin.last n)) = e := by
  rw [Expr.wkFrom, Expr.inst, Expr.rename_subst]
  have hσ : Subst.precomp ((Subst.id : Subst ζ ℓ (n + 1) (n + 1)).extend (.var (Fin.last n))) (Ren.wkFrom n) =
      (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.precomp, Ren.wkFrom, Subst.id]
    | cast v => simp [Subst.precomp, Ren.wkFrom, Subst.id, v.isLt]
  rw [hσ, Expr.subst_id]

private theorem envRep_lift_var {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {D rD : Expr ζ ℓ n} {vd : Val}
    (hρ : EnvRep E Γ ρ ls σ) (hrD : Val.Rep E Γ vd rD)
    (hD : E[Γ] ⊢ D ≡ rD typ) :
    EnvRep E (Γ.snoc D) (ρ.push (.neutral (.var n vd) [])) ls σ.lift := by
  have hx : Val.Rep E (Γ.snoc D) (.neutral (.var n vd) []) (.var (Fin.last n)) :=
    .neutral (sp' := []) (.var (Nat.lt_succ_self n) (hrD.wk D)
      (by
        have hw := TypeEq.wkLE (Nat.le_succ n) (.snoc .nil D) hD
        have hwk : ∀ x : Expr ζ ℓ n, Expr.wkLE (Nat.le_succ n) x = x.wk := fun x => by
          simpa using (Expr.wk_wkLE (Nat.le_refl n) x).symm
        have hlast : (⟨n, Nat.lt_succ_self n⟩ : Var (n + 1)) = Fin.last n := rfl
        rw [hlast, Ctx.get_last]
        simpa [hwk] using hw))
      rfl (fun _ hi => absurd hi (by simp))
  have h1 := (hρ.wk D).push hx
  have heq : Subst.extend (fun v => (σ v).wk) (.var (Fin.last n)) = σ.lift := by
    funext v; cases v using Fin.lastCases <;> simp [Subst.lift]
  rwa [heq] at h1

private theorem envTyped_wk {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} (D : Expr ζ ℓ n) (hσ : EnvTyped E Γ σ) :
    EnvTyped E (Γ.snoc D) (fun v => (σ v).wk) := fun v =>
  let ⟨T, ht⟩ := hσ v; ⟨T.wk, ht.wk D⟩

private theorem envTyped_lift {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} {D : Expr ζ ℓ n} (hΓ' : E[Γ.snoc D] ⊢ ok) (hσ : EnvTyped E Γ σ) :
    EnvTyped E (Γ.snoc D) σ.lift := by
  have hvar : E[Γ.snoc D] ⊢ .var (Fin.last n) : (Γ.snoc D).get (Fin.last n) := hΓ'.var (Fin.last n)
  have h1 := (envTyped_wk D hσ).extend hvar
  have heq : Subst.extend (fun v => (σ v).wk) (.var (Fin.last n)) = σ.lift := by
    funext v; cases v using Fin.lastCases <;> simp [Subst.lift]
  rwa [heq] at h1

private theorem getDefInfo_unfold_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {w w' : Val} {r T : Expr ζ ℓ n}
    {pos height : Nat} {fls : Array FLevel} {val : KExpr} {sp : List Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hr : Val.Rep E Γ w r) (ht : E[Γ] ⊢ r : T)
    (hinfo : getDefInfo kE w = some (pos, fls, val, height, sp))
    (hunf : (do
      let vb ← eval kE ℓ fuel val (VEnv.mk fls [])
      foldrSpineM (apply kE ℓ fuel) vb sp) = some w') :
    ∃ r' : Expr ζ ℓ n, Val.Rep E Γ w' r' ∧ E[Γ] ⊢ r ≡ r' : T := by
  cases w with
  | sort _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => simp [getDefInfo] at hinfo
  | neutral vh vsp =>
    cases vh with
    | const pos' fls' =>
      simp only [getDefInfo] at hinfo
      cases hget : kE[pos']? with
      | none => rw [hget] at hinfo; cases hinfo
      | some entry =>
        rw [hget] at hinfo
        cases entry with
        | «axiom» _ _ | «opaque» _ _ | «inductive» _ | quot _ => cases hinfo
        | «def» nlevels ty' val' height' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinfo
          obtain ⟨η', hlu', _, hvalDen⟩ := hkE.getDef hget
          cases hr with | neutral hhd hlen hsp =>
          cases hhd with | @const _ _ _ _ _ rls hlu hls hdls =>
          have hpair := Option.some.inj (hlu.symm.trans hlu')
          cases hpair
          simp only [Bind.bind] at hunf
          cases hev : eval kE ℓ fuel val' (VEnv.mk fls' []) with
          | none => rw [hev] at hunf; cases hunf
          | some vb =>
            rw [hev, Option.bind_some] at hunf
            have hρ : EnvRep E Γ (VEnv.mk fls' []) rls Fin.elim0 :=
              .mk hls hdls rfl (fun _ hi => absurd hi (by omega))
            obtain ⟨rb, hrb, hdefb⟩ := ih.eval hΓ hvalDen hρ hev
            obtain ⟨r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hΓ hrb hlen hsp hunf
            have hwf := hE.constEntryWF η'
            have ⟨_, hct⟩ := hwf.constType (Γ := Γ) (fun j => ⟦rls j⟧)
            have hdv := hwf.defValue (Γ := Γ) (fun j => ⟦rls j⟧)
            have hdelta : E[Γ] ⊢ .const η' (fun j => ⟦rls j⟧) ≡
                ((E.get η').defValue.instL fun j => ⟦rls j⟧).wkClosed :
                ((E.get η').constType.instL fun j => ⟦rls j⟧).wkClosed :=
              Defeq.delta hct hdv
            have hsub : ((E.get η').defValue.instL fun j => ⟦rls j⟧).subst (Fin.elim0 : Subst ζ ℓ 0 n) =
                ((E.get η').defValue.instL fun j => ⟦rls j⟧).wkClosed :=
              Expr.subst_closed (n := n) _ Fin.elim0
            have hhead : E[Γ] ⊢ .const η' (fun j => ⟦rls j⟧) ≡ rb :
                ((E.get η').constType.instL fun j => ⟦rls j⟧).wkClosed :=
              hdelta.trans (hsub ▸ hdefb _ (hsub.symm ▸ hdv))
            have h1 : E[Γ] ⊢ applySpine (.const η' fun j => ⟦rls j⟧) _ ≡ applySpine rb _ : T :=
              applySpine_head_defeq hE hΓ (fun h => Defeq.retype hE hΓ hhead h) ht
            exact ⟨r', hr', h1.trans (hdefr' T h1.right)⟩
    | _ => simp [getDefInfo] at hinfo

/-! ### Step 6: `conv_step` -/

private theorem getDefInfo_eq_some {kE : KEnv} {w : Val} {pos h : Nat} {fls : Array FLevel}
    {val : KExpr} {sp : List Val}
    (hinfo : getDefInfo kE w = some (pos, fls, val, h, sp)) :
    w = .neutral (.const pos fls) sp ∧ ∃ nl ty, kE[pos]? = some (.def nl ty val h) := by
  cases w with
  | neutral vh vsp =>
    cases vh with
    | const p fs =>
      simp only [getDefInfo] at hinfo
      cases hg : kE[p]? with
      | none => simp [hg] at hinfo
      | some ent =>
        cases ent with
        | «def» nl ty v ht =>
          simp only [hg, Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinfo
          exact ⟨rfl, nl, ty, hg⟩
        | _ => simp [hg] at hinfo
    | _ => simp [getDefInfo] at hinfo
  | _ => simp [getDefInfo] at hinfo

private theorem conv_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v₁ e₁ →
      Val.Rep E Γ v₂ e₂ →
      E[Γ] ⊢ e₁ : T₁ →
      E[Γ] ⊢ e₂ : T₂ →
      conv kE ℓ (fuel + 1) n v₁ v₂ = true →
      E[Γ] ⊢ e₁ ≡ e₂ : T₁ := by
  intro n Γ v₁ v₂ e₁ e₂ T₁ T₂ hΓ hv₁ hv₂ ht₁ ht₂ hconv
  unfold conv at hconv
  by_cases hbeq1 : (v₁ == v₂) = true
  · obtain rfl := Val.eq_of_beq hbeq1
    exact Val.Rep.coherent hE hΓ hv₁ hv₂ ht₁ ht₂
  · simp only [Bool.not_eq_true] at hbeq1
    simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hconv
    cases hw₁ : whnf kE ℓ fuel false n v₁ with
    | none => simp [hw₁] at hconv
    | some w₁ =>
      cases hw₂ : whnf kE ℓ fuel false n v₂ with
      | none => simp [hw₁, hw₂] at hconv
      | some w₂ =>
        simp only [hw₁, hw₂] at hconv
        obtain ⟨r₁, hr₁, hdef₁⟩ := ih.whnf hΓ hv₁ ⟨T₁, ht₁⟩ hw₁
        obtain ⟨r₂, hr₂, hdef₂⟩ := ih.whnf hΓ hv₂ ⟨T₂, ht₂⟩ hw₂
        have he₁ : E[Γ] ⊢ e₁ ≡ r₁ : T₁ := hdef₁ T₁ ht₁
        have he₂ : E[Γ] ⊢ e₂ ≡ r₂ : T₂ := hdef₂ T₂ ht₂
        have ht₁' : E[Γ] ⊢ r₁ : T₁ := he₁.right
        have ht₂' : E[Γ] ⊢ r₂ : T₂ := he₂.right
        suffices hr12 : E[Γ] ⊢ r₁ ≡ r₂ : T₁ by
          exact he₁.trans (hr12.trans (Defeq.retype hE hΓ he₂.symm hr12.right))
        by_cases hbeq2 : (w₁ == w₂) = true
        · obtain rfl := Val.eq_of_beq hbeq2
          exact Val.Rep.coherent hE hΓ hr₁ hr₂ ht₁' ht₂'
        · simp only [Bool.not_eq_true] at hbeq2
          simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hconv
          -- Proof irrelevance helper (used across lam/lam, lam/w₂, w₁/lam, and neutral/neutral)
          have hpi :
              convProofIrrel ℓ (inferVal kE ℓ fuel n) (whnf kE ℓ fuel true n)
                (conv kE ℓ fuel n) w₁ w₂ = true →
              E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
            intro h
            unfold convProofIrrel at h
            cases hi₁ : inferVal kE ℓ fuel n w₁ with
            | none => simp [hi₁] at h
            | some t₁ =>
              simp only [hi₁] at h
              cases hi₁s : inferVal kE ℓ fuel n t₁ with
              | none => simp [hi₁s] at h
              | some s₁ =>
                simp only [hi₁s] at h
                cases hws : whnf kE ℓ fuel true n s₁ with
                | none => simp [hws] at h
                | some ws =>
                  simp only [hws] at h
                  cases ws with
                  | sort u₁ =>
                    by_cases huz : kLevelEq ℓ u₁ .zero = true
                    · simp only [huz, ↓reduceIte] at h
                      cases hi₂ : inferVal kE ℓ fuel n w₂ with
                      | none => simp [hi₂] at h
                      | some t₂ =>
                        simp only [hi₂] at h
                        obtain ⟨T₁', ht₁'_rep, hr₁_T₁'⟩ := ih.inferVal hΓ hr₁ ⟨T₁, ht₁'⟩ hi₁
                        obtain ⟨S₁, hs₁_rep, hT₁'_S₁⟩ := ih.inferVal hΓ ht₁'_rep ⟨_, hr₁_T₁'.regular.choose_spec⟩ hi₁s
                        obtain ⟨rS₁, hrS₁, hdefS₁⟩ := ih.whnf hΓ hs₁_rep ⟨_, hT₁'_S₁.regular.choose_spec⟩ hws
                        cases hrS₁ with | @sort _ ru₁ hu₁ =>
                        have hu0 : (⟦ru₁⟧ : Level ℓ) = Level.zero := kLevelEq_sound huz hu₁ .zero
                        have ⟨_, hS₁_sort⟩ := hT₁'_S₁.regular
                        have hS₁_eq := hdefS₁ _ hS₁_sort
                        rw [hu0] at hS₁_eq
                        have hT₁'_prop : E[Γ] ⊢ T₁' : .prop := (TypeEq.ofDefEq hS₁_eq).conv hT₁'_S₁
                        obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hΓ hr₂ ⟨T₂, ht₂'⟩ hi₂
                        have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                        have hT₁₂ := ih.conv hΓ ht₁'_rep ht₂'_rep hT₁'_prop hT₂'_sort h
                        have hr₂_T₁' : E[Γ] ⊢ r₂ : T₁' := (TypeEq.ofDefEq hT₁₂.symm).conv hr₂_T₂'
                        exact Defeq.retype hE hΓ (Defeq.proofIrrel hT₁'_prop hr₁_T₁' hr₂_T₁') ht₁'
                    · simp only [Bool.not_eq_true] at huz
                      simp [huz] at h
                  | _ => simp at h
          -- Helper for Π / lamType combinations
          have hpi_comb : ∀ {D₁ D₂ : Expr ζ ℓ n} {B₁ B₂ : Expr ζ ℓ (n + 1)}
              {vd₁ vd₂ : Val} {rD₁ rD₂ : Expr ζ ℓ n} {u₁ v₁ : Level ℓ}
              (hD₁ : E[Γ] ⊢ D₁ : .sort u₁) (hB₁ : E[Γ.snoc D₁] ⊢ B₁ : .sort v₁)
              (hT₁ : E[Γ] ⊢ T₁ ≡ .sort (u₁.imax v₁) typ)
              (hrD₁ : Val.Rep E Γ vd₁ rD₁) (heD₁ : E[Γ] ⊢ D₁ ≡ rD₁ : .sort u₁)
              (hrD₂ : Val.Rep E Γ vd₂ rD₂) {u₂ v₂ : Level ℓ}
              (hD₂ : E[Γ] ⊢ D₂ : .sort u₂) (hB₂ : E[Γ.snoc D₂] ⊢ B₂ : .sort v₂)
              (heD₂ : E[Γ] ⊢ D₂ ≡ rD₂ : .sort u₂)
              (hconvD : conv kE ℓ fuel n vd₁ vd₂ = true)
              {vb₁ vb₂ : Val}
              (hb₁_ev : ∀ (hΓ' : E[Γ.snoc D₁] ⊢ ok),
                ∃ rB₁, Val.Rep E (Γ.snoc D₁) vb₁ rB₁ ∧ E[Γ.snoc D₁] ⊢ B₁ ≡ rB₁ : .sort v₁)
              (hb₂_ev : ∀ (hΓ' : E[Γ.snoc D₁] ⊢ ok) (hD₁₂ : E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁),
                ∃ rB₂, Val.Rep E (Γ.snoc D₁) vb₂ rB₂ ∧ E[Γ.snoc D₁] ⊢ B₂ ≡ rB₂ : .sort v₂)
              (hconvB : conv kE ℓ fuel (n + 1) vb₁ vb₂ = true),
              E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ : T₁ := by
            intro D₁ D₂ B₁ B₂ vd₁ vd₂ rD₁ rD₂ u₁ v₁ hD₁ hB₁ hT₁ hrD₁ heD₁ hrD₂ u₂ v₂ hD₂ hB₂ heD₂
              hconvD vb₁ vb₂ hb₁_ev hb₂_ev hconvB
            have hD12' := ih.conv hΓ hrD₁ hrD₂ heD₁.right heD₂.right hconvD
            have hD12 : E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁ :=
              heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
            have hΓ' : E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
            obtain ⟨rB₁, hrB₁, heB₁⟩ := hb₁_ev hΓ'
            obtain ⟨rB₂, hrB₂, heB₂⟩ := hb₂_ev hΓ' hD12
            have hB12' := ih.conv hΓ' hrB₁ hrB₂ heB₁.right heB₂.right hconvB
            have hB12 : E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : .sort v₁ :=
              heB₁.trans (hB12'.trans (Defeq.retype hE hΓ' heB₂.symm hB12'.right))
            exact hT₁.symm.conv (.forallEDF hD12 hB12 (Defeq.snocConv hD12 hB12))
          -- Helper for function η left (`.lam d₁ ρ₁ b₁` vs non-def `w₂`)
          have heta_left : ∀ {d₁ b₁ : KExpr} {ρ₁ : VEnv}
              (hw₁_eq : w₁ = .lam d₁ ρ₁ b₁),
              (match getDefInfo kE w₂ with
              | some (_, fls₂, val₂, _, sp₂) =>
                match (do
                  let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ [])
                  foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                | some w₂' => conv kE ℓ fuel n w₁ w₂'
                | none => false
              | none =>
                match eval kE ℓ fuel d₁ ρ₁, inferVal kE ℓ fuel n w₂ with
                | some vd₁, some t₂ =>
                  let dom₂? : Option Val :=
                    match whnf kE ℓ fuel true n t₂ with
                    | some (.pi d₂ ρ₂ _) => eval kE ℓ fuel d₂ ρ₂
                    | some (.lamType vd₂ _ _) => some vd₂
                    | _ => none
                  match dom₂? with
                  | some vd₂ =>
                    if conv kE ℓ fuel n vd₁ vd₂ then
                      let x := Val.neutral (.var n vd₁) []
                      match eval kE ℓ fuel b₁ (ρ₁.push x), apply kE ℓ fuel w₂ x with
                      | some vb₁, some vb₂ => conv kE ℓ fuel (n + 1) vb₁ vb₂
                      | _, _ => false
                    else false
                  | none => false
                | _, _ => false) = true →
              E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
            intro d₁ b₁ ρ₁ hw₁_eq h
            cases hdef₂_info : getDefInfo kE w₂ with
            | some info₂ =>
              rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
              simp only [hdef₂_info] at h
              cases hunf : (do let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ []); foldrSpineM (apply kE ℓ fuel) vb sp₂) with
              | none => simp [hunf] at h
              | some w₂' =>
                simp only [hunf] at h
                obtain ⟨r₂', hr₂', he₂'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₂ ht₂' hdef₂_info hunf
                have hc := ih.conv hΓ hr₁ hr₂' ht₁' he₂'.right h
                exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
            | none =>
              simp only [hdef₂_info] at h
              subst hw₁_eq
              cases hr₁ with | @lam _ _ _ _ _ ls₁ σ₁ d₁' _ hρ₁ hd₁ hb₁ =>
              let D₁ : Expr ζ ℓ n := (d₁'.instL fun j => ⟦ls₁ j⟧).subst σ₁
              cases hevd₁ : eval kE ℓ fuel d₁ ρ₁ with
              | none => simp [hevd₁] at h
              | some vd₁ =>
                cases hit₂ : inferVal kE ℓ fuel n w₂ with
                | none => simp [hevd₁, hit₂] at h
                | some t₂ =>
                  simp only [hevd₁, hit₂] at h
                  have ⟨B₁, hbody₁, hT₁⟩ := Defeq.lam_inv ht₁' hΓ
                  have ⟨_, hπ₁⟩ := hT₁.right
                  have ⟨⟨u₁, hD₁⟩, ⟨v₁, hB₁⟩⟩ := hπ₁.forallE_inv
                  obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hΓ hd₁ hρ₁ hevd₁
                  have heD₁ := hdefD₁ _ hD₁
                  obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hΓ hr₂ ⟨T₂, ht₂'⟩ hit₂
                  cases hwt₂ : whnf kE ℓ fuel true n t₂ with
                  | none => simp [hwt₂] at h
                  | some wt₂ =>
                    simp only [hwt₂] at h
                    obtain ⟨rT₂, hrT₂, hdefT₂⟩ := ih.whnf hΓ ht₂'_rep ⟨_, hr₂_T₂'.regular.choose_spec⟩ hwt₂
                    have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                    have hr₂_rT₂ : E[Γ] ⊢ r₂ : rT₂ :=
                      (TypeEq.ofDefEq (hdefT₂ _ hT₂'_sort)).conv hr₂_T₂'
                    -- Extract domain `D₂`, codomain `B₂`, and `vd₂` from `.pi` or `.lamType`
                    have hdom₂_ex : ∃ (D₂ : Expr ζ ℓ n) (B₂ : Expr ζ ℓ (n + 1)) (vd₂ : Val) (rD₂ : Expr ζ ℓ n)
                        (u₂ v₂ : Level ℓ),
                        rT₂ = .forallE D₂ B₂ ∧ E[Γ] ⊢ D₂ : .sort u₂ ∧ E[Γ.snoc D₂] ⊢ B₂ : .sort v₂ ∧
                        Val.Rep E Γ vd₂ rD₂ ∧ E[Γ] ⊢ D₂ ≡ rD₂ : .sort u₂ ∧
                        conv kE ℓ fuel n vd₁ vd₂ = true ∧
                        ∃ vb₁ vb₂,
                          eval kE ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) = some vb₁ ∧
                          apply kE ℓ fuel w₂ (.neutral (.var n vd₁) []) = some vb₂ ∧
                          conv kE ℓ fuel (n + 1) vb₁ vb₂ = true := by
                      cases wt₂ with
                      | pi d₂ ρ₂ b₂ =>
                        cases hrT₂ with | pi hρ₂ hd₂ hb₂ =>
                        cases hevd₂ : eval kE ℓ fuel d₂ ρ₂ with
                        | none => simp [hevd₂] at h
                        | some vd₂ =>
                          simp only [hevd₂] at h
                          by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
                          · simp only [hcd, ↓reduceIte] at h
                            cases hevb₁ : eval kE ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
                            | none => simp [hevb₁] at h
                            | some vb₁ =>
                              cases happ₂ : apply kE ℓ fuel w₂ (.neutral (.var n vd₁) []) with
                              | none => simp [hevb₁, happ₂] at h
                              | some vb₂ =>
                                simp only [hevb₁, happ₂] at h
                                have ⟨_, hπ₂⟩ := hr₂_rT₂.regular
                                have ⟨⟨u₂, hD₂⟩, ⟨v₂, hB₂⟩⟩ := hπ₂.forallE_inv
                                obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hΓ hd₂ hρ₂ hevd₂
                                exact ⟨_, _, vd₂, rD₂, u₂, v₂, rfl, hD₂, hB₂, hrD₂, hdefD₂ _ hD₂, hcd,
                                  vb₁, vb₂, rfl, rfl, h⟩
                          · simp only [Bool.not_eq_true] at hcd; simp [hcd] at h
                      | lamType vd₂ ρ₂ b₂ =>
                        cases hrT₂ with | lamType hdom₂ _ _ _ =>
                        by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
                        · simp only [hcd, ↓reduceIte] at h
                          cases hevb₁ : eval kE ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
                          | none => simp [hevb₁] at h
                          | some vb₁ =>
                            cases happ₂ : apply kE ℓ fuel w₂ (.neutral (.var n vd₁) []) with
                            | none => simp [hevb₁, happ₂] at h
                            | some vb₂ =>
                              simp only [hevb₁, happ₂] at h
                              have ⟨_, hπ₂⟩ := hr₂_rT₂.regular
                              have ⟨⟨u₂, hD₂⟩, ⟨v₂, hB₂⟩⟩ := hπ₂.forallE_inv
                              exact ⟨_, _, vd₂, _, u₂, v₂, rfl, hD₂, hB₂, hdom₂, hD₂, hcd,
                                vb₁, vb₂, rfl, rfl, h⟩
                        · simp only [Bool.not_eq_true] at hcd; simp [hcd] at h
                      | _ => simp at h
                    obtain ⟨D₂, B₂, vd₂, rD₂, u₂, v₂, hrT₂_eq, hD₂, hB₂, hrD₂, heD₂, hcd,
                      vb₁, vb₂, hevb₁, happ₂, hcb⟩ := hdom₂_ex
                    subst hrT₂_eq
                    have hD12' := ih.conv hΓ hrD₁ hrD₂ heD₁.right heD₂.right hcd
                    have hD12 : E[Γ] ⊢ _ ≡ D₂ : .sort u₁ :=
                      heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
                    have hB₂' : E[Γ.snoc _] ⊢ B₂ : .sort v₂ := Defeq.snocConv hD12.symm hB₂
                    have hπ_conv : E[Γ] ⊢ .forallE D₂ B₂ ≡ .forallE _ B₂ : .sort (u₁.imax v₂) :=
                      .forallEDF hD12.symm hB₂ hB₂'
                    have hr₂_pi1 : E[Γ] ⊢ r₂ : .forallE D₁ B₂ := (TypeEq.ofDefEq hπ_conv).conv hr₂_rT₂
                    have hΓ' : E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
                    have hr₂_wk : E[Γ.snoc D₁] ⊢ r₂.wk : .forallE D₁.wk (B₂.wkFrom n) := by
                      simpa [Expr.wk] using hr₂_pi1.wk D₁
                    have heta : E[Γ] ⊢ .lam D₁ (.app r₂.wk (.var (Fin.last n))) ≡ r₂ : .forallE D₁ B₂ :=
                      Defeq.eta hD₁ hB₂' (hD₁.wk D₁) hr₂_wk hr₂_pi1
                    have hvar : E[Γ.snoc D₁] ⊢ .var (Fin.last n) : D₁.wk := by
                      simpa [Ctx.get_last] using hΓ'.var (Fin.last n)
                    have happ_ty : E[Γ.snoc D₁] ⊢ .app r₂.wk (.var (Fin.last n)) : B₂ := by
                      have hB₂_wk : E[(Γ.snoc D₁).snoc D₁.wk] ⊢ B₂.wkFrom n : .sort v₂ := by
                        have ⟨_, hπw⟩ := hr₂_wk.regular
                        have ⟨_, ⟨v₂', h⟩⟩ := hπw.forallE_inv
                        have hsub := h.inst_congr hvar
                        rw [expr_wkFrom_inst_last] at hsub
                        have hv : v₂' = v₂ := (Defeq.uniqTy hE hΓ' hsub hB₂').sort_inj hE hΓ'
                        subst hv; exact h
                      have hinst_eq : (B₂.wkFrom n).inst (.var (Fin.last n)) = B₂ := expr_wkFrom_inst_last B₂
                      have hres := Defeq.appDF (hD₁.wk _) hB₂_wk hr₂_wk hvar (hB₂_wk.inst_congr hvar)
                      rwa [hinst_eq] at hres
                    have hρ₁' := envRep_lift_var hρ₁ hrD₁ (.ofDefEq heD₁)
                    have hx : Val.Rep E (Γ.snoc D₁) (.neutral (.var n vd₁) []) (.var (Fin.last n)) :=
                      .neutral (sp' := []) (.var (Nat.lt_succ_self n) (hrD₁.wk D₁)
                        (by
                          have hw := TypeEq.wkLE (Nat.le_succ n) (.snoc .nil D₁) (.ofDefEq heD₁)
                          have hwk : ∀ x : Expr ζ ℓ n, Expr.wkLE (Nat.le_succ n) x = x.wk := fun x => by
                            simpa using (Expr.wk_wkLE (Nat.le_refl n) x).symm
                          have hlast : (⟨n, Nat.lt_succ_self n⟩ : Var (n + 1)) = Fin.last n := rfl
                          rw [hlast, Ctx.get_last]
                          simpa [hwk] using hw))
                        rfl (fun _ hi => absurd hi (by simp))
                    obtain ⟨rb₁, hrb₁, hdefb₁⟩ := ih.eval hΓ' hb₁ hρ₁' hevb₁
                    obtain ⟨rb₂, hrb₂, hdefb₂⟩ := ih.apply hΓ' (hr₂.wk D₁) hx happ₂
                    have heb₁ := hdefb₁ B₁ hbody₁
                    have heb₂ := hdefb₂ B₂ happ_ty
                    have hcb' := ih.conv hΓ' hrb₁ hrb₂ heb₁.right heb₂.right hcb
                    have hb12 : E[Γ.snoc D₁] ⊢ _ ≡ .app r₂.wk (.var (Fin.last n)) : B₁ :=
                      heb₁.trans (hcb'.trans (Defeq.retype hE hΓ' heb₂.symm hcb'.right))
                    have hlam := Defeq.lamDF hD₁ hB₁ hB₁ hb12 hb12
                    exact hT₁.symm.conv (hlam.trans (Defeq.retype hE hΓ heta hlam.right))
          -- Discharge `tryProofIrrel = true` once for all branches!
          cases hpi_val :
              convProofIrrel ℓ (inferVal kE ℓ fuel n) (whnf kE ℓ fuel true n)
                (conv kE ℓ fuel n) w₁ w₂ with
          | true => exact hpi hpi_val
          | false =>
          simp only [hpi_val, Bool.false_eq_true, ↓reduceIte] at hconv
          -- Now split on weak-head forms `w₁, w₂`!
          have hwild : convWildcard kE ℓ (eval kE ℓ fuel) (apply kE ℓ fuel)
              (whnf kE ℓ fuel true n) (inferVal kE ℓ fuel n)
              (conv kE ℓ fuel n) w₁ w₂ = true →
              E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
            intro hconv
            unfold convWildcard at hconv
            cases hdef₁_info : getDefInfo kE w₁ with
              | some info₁ =>
                rcases info₁ with ⟨pos₁, fls₁, val₁, h₁, sp₁⟩
                cases hdef₂_info : getDefInfo kE w₂ with
                | some info₂ =>
                  rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
                  simp only [hdef₁_info, hdef₂_info] at hconv
                  by_cases hsame : (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂ &&
                      all2List (conv kE ℓ fuel n) sp₁ sp₂) = true
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hsame
                    obtain ⟨⟨rfl, hlvEq⟩, hspEq⟩ := hsame
                    obtain ⟨rfl, _, _, _⟩ := getDefInfo_eq_some hdef₁_info
                    obtain ⟨rfl, _, _, _⟩ := getDefInfo_eq_some hdef₂_info
                    cases hr₁ with | neutral hhd₁ hlen₁ hsp₁ =>
                    cases hhd₁ with | const hlu₁ hls₁ hdls₁ =>
                    cases hr₂ with | neutral hhd₂ hlen₂ hsp₂ =>
                    cases hhd₂ with | const hlu₂ hls₂ hdls₂ =>
                    have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                    cases hpair
                    have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                    obtain ⟨hspLen, hspConv⟩ := all2List_eq_true hspEq
                    exact applySpine_congr hE hΓ (by omega)
                      (fun h₁t _ => by rw [hlv] at h₁t ⊢; exact h₁t)
                      (fun i hi₁ hi₂ {_ _} h₁t h₂t =>
                        ih.conv hΓ (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t
                          (hspConv i (by omega) (by omega)))
                      ht₁' ht₂'
                  · simp only [Bool.not_eq_true] at hsame
                    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hconv
                    by_cases hgt1 : h₁ > h₂
                    · simp only [hgt1, ↓reduceIte] at hconv
                      cases hunf : (do let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ []); foldrSpineM (apply kE ℓ fuel) vb sp₁) with
                      | none => simp [hunf] at hconv
                      | some w₁' =>
                        simp only [hunf] at hconv
                        obtain ⟨r₁', hr₁', he₁'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₁ ht₁' hdef₁_info hunf
                        exact he₁'.trans (ih.conv hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
                    · simp only [hgt1, ↓reduceIte] at hconv
                      by_cases hgt2 : h₂ > h₁
                      · simp only [hgt2, ↓reduceIte] at hconv
                        cases hunf : (do let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ []); foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                        | none => simp [hunf] at hconv
                        | some w₂' =>
                          simp only [hunf] at hconv
                          obtain ⟨r₂', hr₂', he₂'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₂ ht₂' hdef₂_info hunf
                          have hc := ih.conv hΓ hr₁ hr₂' ht₁' he₂'.right hconv
                          exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
                      · simp only [hgt2, ↓reduceIte] at hconv
                        cases hunf1 : (do let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ []); foldrSpineM (apply kE ℓ fuel) vb sp₁) with
                        | none =>
                          simp only [Bind.bind] at hunf1 hconv
                          cases hev1 : eval kE ℓ fuel val₁ (VEnv.mk fls₁ []) with
                          | none => simp [hev1] at hconv
                          | some vb1 =>
                            simp only [hev1, Option.bind_some] at hunf1 hconv
                            simp [hunf1] at hconv
                        | some w₁' =>
                          cases hunf2 : (do let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ []); foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                          | none =>
                            simp only [Bind.bind] at hunf1 hunf2 hconv
                            cases hev1 : eval kE ℓ fuel val₁ (VEnv.mk fls₁ []) with
                            | none => simp [hev1] at hunf1
                            | some vb1 =>
                              simp only [hev1, Option.bind_some] at hunf1 hconv
                              rw [hunf1, Option.bind_some] at hconv
                              cases hev2 : eval kE ℓ fuel val₂ (VEnv.mk fls₂ []) with
                              | none => simp [hev2] at hconv
                              | some vb2 =>
                                simp only [hev2, Option.bind_some] at hunf2 hconv
                                simp [hunf2] at hconv
                          | some w₂' =>
                            have hconv' : conv kE ℓ fuel n w₁' w₂' = true := by
                              simp only [Bind.bind] at hunf1 hunf2 hconv
                              cases hev1 : eval kE ℓ fuel val₁ (VEnv.mk fls₁ []) with
                              | none => simp [hev1] at hunf1
                              | some vb1 =>
                                simp only [hev1, Option.bind_some] at hunf1 hconv
                                rw [hunf1, Option.bind_some] at hconv
                                cases hev2 : eval kE ℓ fuel val₂ (VEnv.mk fls₂ []) with
                                | none => simp [hev2] at hunf2
                                | some vb2 =>
                                  simp only [hev2, Option.bind_some] at hunf2 hconv
                                  rw [hunf2, Option.bind_some] at hconv
                                  exact hconv
                            obtain ⟨r₁', hr₁', he₁'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₁ ht₁' hdef₁_info hunf1
                            obtain ⟨r₂', hr₂', he₂'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₂ ht₂' hdef₂_info hunf2
                            have hc := ih.conv hΓ hr₁' hr₂' he₁'.right he₂'.right hconv'
                            exact he₁'.trans (hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right))
                | none =>
                  simp only [hdef₁_info, hdef₂_info] at hconv
                  cases hunf : (do let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ []); foldrSpineM (apply kE ℓ fuel) vb sp₁) with
                  | none => simp [hunf] at hconv
                  | some w₁' =>
                    simp only [hunf] at hconv
                    obtain ⟨r₁', hr₁', he₁'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₁ ht₁' hdef₁_info hunf
                    exact he₁'.trans (ih.conv hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
              | none =>
                cases hdef₂_info : getDefInfo kE w₂ with
                | some info₂ =>
                  rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
                  simp only [hdef₁_info, hdef₂_info] at hconv
                  cases hunf : (do let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ []); foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                  | none => simp [hunf] at hconv
                  | some w₂' =>
                    simp only [hunf] at hconv
                    obtain ⟨r₂', hr₂', he₂'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₂ ht₂' hdef₂_info hunf
                    have hc := ih.conv hΓ hr₁ hr₂' ht₁' he₂'.right hconv
                    exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
                | none =>
                  simp only [hdef₁_info, hdef₂_info] at hconv
                  -- Rigid neutral head + spine congruence, or structure / unit η
                  by_cases hhdEq : convHeadEq ℓ (conv kE ℓ fuel n) w₁ w₂ = true
                  · -- Rigid neutral head + spine congruence
                    cases w₁ <;> cases w₂ <;> try (simp [convHeadEq] at hhdEq)
                    rename_i vh₁ vsp₁ vh₂ vsp₂
                    obtain ⟨hhOk, hspEq⟩ := hhdEq
                    obtain ⟨hspLen, hspConv⟩ := all2List_eq_true hspEq
                    cases hr₁ with | neutral hhd₁ hlen₁ hsp₁ =>
                    cases hr₂ with | neutral hhd₂ hlen₂ hsp₂ =>
                    refine applySpine_congr hE hΓ (by omega) (fun {Th₁ Th₂} hht₁ hht₂ => ?_)
                      (fun i hi₁ hi₂ {_ _} h₁t h₂t =>
                        ih.conv hΓ (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t
                          (hspConv i (by omega) (by omega)))
                      ht₁' ht₂'
                    cases hhd₁ with
                    | var hlt₁ _ _ =>
                      cases hhd₂ with
                      | var hlt₂ _ _ =>
                        simp only [beq_iff_eq] at hhOk; subst hhOk; exact hht₁
                      | _ => simp at hhOk
                    | const hlu₁ hls₁ hdls₁ =>
                      cases hhd₂ with
                      | const hlu₂ hls₂ hdls₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨rfl, hlvEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                        rw [hlv] at hht₁ ⊢; exact hht₁
                      | _ => simp at hhOk
                    | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ his₁ hdis₁ =>
                      cases hhd₂ with
                      | ind hs₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ his₂ hdis₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨rfl, rfl⟩, hlvEq⟩, hpsEq⟩, hisEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                        obtain ⟨_, hpsConv⟩ := all2Arr_eq_true hpsEq
                        obtain ⟨_, hisConv⟩ := all2Arr_eq_true hisEq
                        rw [hlv] at hht₁ ⊢
                        have ⟨ps₁', is₁', hps₁', his₁', hT₁⟩ := Defeq.ind_inv hht₁
                        have ⟨_, _, hps₂', his₂', _⟩ := Defeq.ind_inv hht₂
                        have hps' := fun p => (hps₁' p).trans
                          (ih.conv hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right
                            (hpsConv p.val (by omega) (by omega)))
                        have his' := fun i => (his₁' i).trans
                          (ih.conv hΓ (hdis₁ i) (hdis₂ i) (his₁' i).right (his₂' i).right
                            (hisConv i.val (by omega) (by omega)))
                        exact hT₁.symm.conv ((Defeq.indDF hps₁' his₁').symm.trans (Defeq.indDF hps' his'))
                      | _ => simp at hhOk
                    | @ctor _ _ _ ι η _ _ _ _ _ _ hs₁ hc₁ _ _ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ =>
                      cases hhd₂ with
                      | ctor hs₂ hc₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hlvEq⟩, hpsEq⟩, hfdsEq⟩, hrecEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                        obtain ⟨_, hpsConv⟩ := all2Arr_eq_true hpsEq
                        obtain ⟨_, hfdsConv⟩ := all2Arr_eq_true hfdsEq
                        obtain ⟨_, hrecConv⟩ := all2Arr_eq_true hrecEq
                        rw [hlv] at hht₁ ⊢
                        have hB := hE.inductiveWF η
                        have ⟨ps₁', fds₁', rec₁', hps₁', hfds₁', hrec₁', _, hT₁⟩ := Defeq.ctor_inv hht₁
                        have ⟨_, _, _, hps₂', hfds₂', hrec₂', _, _⟩ := Defeq.ctor_inv hht₂
                        have hps' := fun p => (hps₁' p).trans
                          (ih.conv hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right
                            (hpsConv p.val (by omega) (by omega)))
                        have hfds' := fun f => (hfds₁' f).trans
                          (ih.conv hΓ (hdfds₁ f) (hdfds₂ f) (hfds₁' f).right (hfds₂' f).right
                            (hfdsConv f.val (by omega) (by omega)))
                        have hrec' := fun f => (hrec₁' f).trans
                          (ih.conv hΓ (hdrec₁ f) (hdrec₂ f) (hrec₁' f).right (hrec₂' f).right
                            (hrecConv f.val (by omega) (by omega)))
                        have hleft := Defeq.ctorDF hps₁' hfds₁' hrec₁'
                          (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁' (fun g _ => hfds₁' g))
                          (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁' hfds₁').choose_spec)
                          (Defeq.indDF hps₁' fun i => hB.targetIndex_congr _ _ i hps₁' hfds₁')
                        have hright := Defeq.ctorDF hps' hfds' hrec'
                          (fun f => hB.ordinaryFieldExpr_congr _ _ f hps' (fun g _ => hfds' g))
                          (fun f => (hB.recursiveFieldExpr_congr _ _ f hps' hfds').choose_spec)
                          (Defeq.indDF hps' fun i => hB.targetIndex_congr _ _ i hps' hfds')
                        exact hT₁.symm.conv (hleft.symm.trans hright)
                      | _ => simp at hhOk
                    | @recr _ _ ι η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu₁ hs₁ hls₁ hdls₁ hdl₁
                        hps₁ hdps₁ hms₁ hdms₁ hmins₁ hdmins₁ his₁ hdis₁ hdmaj₁ =>
                      cases hhd₂ with
                      | recr hlu₂ hs₂ hls₂ hdls₂ hdl₂ hps₂ hdps₂ hms₂ hdms₂ hmins₂ hdmins₂ his₂ hdis₂ hdmaj₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hlvEq⟩, hlEq⟩, hpsEq⟩, hmsEq⟩, hminsEq⟩, hisEq⟩, hmajEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hseq := IndSig.sortIdxToSum_inj (hs₁.symm.trans hs₂)
                        subst hseq
                        have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                        have hl := kLevelEq_sound hlEq hdl₁ hdl₂
                        obtain ⟨_, hpsConv⟩ := all2Arr_eq_true hpsEq
                        obtain ⟨_, hmsConv⟩ := all2Arr_eq_true hmsEq
                        obtain ⟨_, hminsConv⟩ := all2Arr_eq_true hminsEq
                        obtain ⟨_, hisConv⟩ := all2Arr_eq_true hisEq
                        rw [hlv, hl] at hht₁ ⊢
                        have hB := hE.inductiveWF η
                        have ⟨ps₁', ms₁', mins₁', is₁', maj₁', hallowed, hps₁', hms₁', hmins₁', his₁', hmaj₁', hres₁', hT₁⟩ :=
                          Defeq.recr_inv hht₁
                        have ⟨_, _, _, _, _, _, hps₂', hms₂', hmins₂', his₂', hmaj₂', _, _⟩ :=
                          Defeq.recr_inv hht₂
                        have hps' := fun p => (hps₁' p).trans
                          (ih.conv hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right
                            (hpsConv p.val (by omega) (by omega)))
                        have hms' := fun t => (hms₁' t).trans
                          (ih.conv hΓ (hdms₁ t) (hdms₂ t) (hms₁' t).right (hms₂' t).right
                            (hmsConv (ι.motiveIdx t) (by have := ι.motiveIdx_lt t; omega) (by have := ι.motiveIdx_lt t; omega)))
                        have hmins' := fun t c => (hmins₁' t c).trans
                          (ih.conv hΓ (hdmins₁ t c) (hdmins₂ t c) (hmins₁' t c).right (hmins₂' t c).right
                            (hminsConv (ι.minorIdx t c) (by have := ι.minorIdx_lt t c; omega) (by have := ι.minorIdx_lt t c; omega)))
                        have his' := fun i => (his₁' i).trans
                          (ih.conv hΓ (hdis₁ i) (hdis₂ i) (his₁' i).right (his₂' i).right
                            (hisConv i.val (by omega) (by omega)))
                        have hmaj' := hmaj₁'.trans (ih.conv hΓ hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmajEq)
                        have hres' := hB.motiveResult_congr _ hΓ hps' (hms' _) his' hmaj'
                        exact hT₁.symm.conv
                          ((Defeq.recrDF hallowed hps₁' hms₁' hmins₁' his₁' hmaj₁' hres₁').symm.trans
                            (Defeq.recrDF hallowed hps' hms' hmins' his' hmaj' hres'))
                      | _ => simp at hhOk
                    | structProj hs₁ hst₁ hf₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hdmaj₁ =>
                      cases hhd₂ with
                      | structProj hs₂ hst₂ hf₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hdmaj₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hlvEq⟩, hpsEq⟩, hmajEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        obtain rfl := hst₁.ctor_unique ‹Fin _›
                        have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                        obtain ⟨_, hpsConv⟩ := all2Arr_eq_true hpsEq
                        rw [hlv] at hht₁ ⊢
                        rw [hst₁.projTerm_eq_recr] at hht₁
                        rw [hst₂.projTerm_eq_recr] at hht₂
                        have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
                        have ⟨_, _, _, _, _, _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
                        have hps' := fun p => (hps₁' p).trans
                          (ih.conv hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right
                            (hpsConv p.val (by omega) (by omega)))
                        have hind : is₁' = hst₁.indices := funext hst₁.no_indices.elim
                        rw [Inductive.sortType_inl, hind] at hmaj₁'
                        have hmaj' := hmaj₁'.trans (ih.conv hΓ hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmajEq)
                        have hleft := hst₁.projTerm_congr (hE.inductiveWF _) ⟨_, hf₁⟩ hps₁' hmaj₁'
                        have hright := hst₁.projTerm_congr (hE.inductiveWF _) ⟨_, hf₁⟩ hps' hmaj'
                        rw [← hst₁.projTerm_eq_recr] at hht₁
                        exact Defeq.retype hE hΓ (hleft.symm.trans hright) hht₁
                      | _ => simp at hhOk
                    | quot hlu₁ hl₁ hα₁ hr₁' =>
                      cases hhd₂ with
                      | quot hlu₂ hl₂ hα₂ hr₂' =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨rfl, hlEq⟩, hαEq⟩, hrEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hl := kLevelEq_sound hlEq hl₁ hl₂
                        rw [hl] at hht₁ ⊢
                        have ⟨hαt₁, hrt₁⟩ := Defeq.quot_formation_inv hht₁
                        have ⟨hαt₂, hrt₂⟩ := Defeq.quot_formation_inv hht₂
                        exact hht₁.quot_inv.symm.conv
                          (.quotDF (ih.conv hΓ hα₁ hα₂ hαt₁ hαt₂ hαEq)
                            (ih.conv hΓ hr₁' hr₂' hrt₁ hrt₂ hrEq))
                      | _ => simp at hhOk
                    | quotMk hlu₁ hl₁ hα₁ hr₁' ha₁ =>
                      cases hhd₂ with
                      | quotMk hlu₂ hl₂ hα₂ hr₂' ha₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨rfl, hlEq⟩, hαEq⟩, hrEq⟩, haEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hl := kLevelEq_sound hlEq hl₁ hl₂
                        rw [hl] at hht₁ ⊢
                        have ⟨α₁', r₁', a₁', hα₁', hr₁'', ha₁', hT₁⟩ := Defeq.quotMk_prem hht₁
                        have ⟨_, _, _, hα₂', hr₂'', ha₂', _⟩ := Defeq.quotMk_prem hht₂
                        have hα' := hα₁'.trans (ih.conv hΓ hα₁ hα₂ hα₁'.right hα₂'.right hαEq)
                        have hr' := hr₁''.trans (ih.conv hΓ hr₁' hr₂' hr₁''.right hr₂''.right hrEq)
                        have ha' := ha₁'.trans (ih.conv hΓ ha₁ ha₂ ha₁'.right ha₂'.right haEq)
                        exact hT₁.symm.conv ((Defeq.quotMkDF hα₁' hr₁'' ha₁').symm.trans (Defeq.quotMkDF hα' hr' ha'))
                      | _ => simp at hhOk
                    | quotLift hlu₁ hl₁₁ hl₁₂ hα₁ hr₁' hβ₁ hf₁ hh₁ ha₁ =>
                      cases hhd₂ with
                      | quotLift hlu₂ hl₂₁ hl₂₂ hα₂ hr₂' hβ₂ hf₂ hh₂ ha₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hl₁Eq⟩, hl₂Eq⟩, hαEq⟩, hrEq⟩, hβEq⟩, hfEq⟩, hhEq⟩, haEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hl₁ := kLevelEq_sound hl₁Eq hl₁₁ hl₂₁
                        have hl₂ := kLevelEq_sound hl₂Eq hl₁₂ hl₂₂
                        rw [hl₁, hl₂] at hht₁ ⊢
                        have ⟨α₁', r₁', β₁', f₁', h₁', a₁', hα₁', hr₁'', hβ₁', hf₁', hh₁', ha₁', hT₁⟩ :=
                          Defeq.quotLift_prem hht₁
                        have ⟨_, _, _, _, _, _, hα₂', hr₂'', hβ₂', hf₂', hh₂', ha₂', _⟩ :=
                          Defeq.quotLift_prem hht₂
                        have hα' := hα₁'.trans (ih.conv hΓ hα₁ hα₂ hα₁'.right hα₂'.right hαEq)
                        have hr' := hr₁''.trans (ih.conv hΓ hr₁' hr₂' hr₁''.right hr₂''.right hrEq)
                        have hβ' := hβ₁'.trans (ih.conv hΓ hβ₁ hβ₂ hβ₁'.right hβ₂'.right hβEq)
                        have hf' := hf₁'.trans (ih.conv hΓ hf₁ hf₂ hf₁'.right hf₂'.right hfEq)
                        have hh' := hh₁'.trans (ih.conv hΓ hh₁ hh₂ hh₁'.right hh₂'.right hhEq)
                        have ha' := ha₁'.trans (ih.conv hΓ ha₁ ha₂ ha₁'.right ha₂'.right haEq)
                        exact hT₁.symm.conv
                          ((Defeq.quotLiftDF hα₁' hr₁'' hβ₁' hf₁' hh₁' ha₁').symm.trans
                            (Defeq.quotLiftDF hα' hr' hβ' hf' hh' ha'))
                      | _ => simp at hhOk
                    | quotInd hlu₁ hl₁ hα₁ hr₁' hβ₁ hf₁ ha₁ =>
                      cases hhd₂ with
                      | quotInd hlu₂ hl₂ hα₂ hr₂' hβ₂ hf₂ ha₂ =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hhOk
                        obtain ⟨⟨⟨⟨⟨⟨rfl, hlEq⟩, hαEq⟩, hrEq⟩, hβEq⟩, hfEq⟩, haEq⟩ := hhOk
                        have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                        cases hpair
                        have hl := kLevelEq_sound hlEq hl₁ hl₂
                        rw [hl] at hht₁ ⊢
                        have ⟨α₁', r₁', β₁', f₁', a₁', hα₁', hr₁'', hβ₁', hf₁', ha₁', hres₁', hT₁⟩ :=
                          Defeq.quotInd_prem hht₁
                        have ⟨_, _, _, _, _, hα₂', hr₂'', hβ₂', hf₂', ha₂', _, _⟩ :=
                          Defeq.quotInd_prem hht₂
                        have hα' := hα₁'.trans (ih.conv hΓ hα₁ hα₂ hα₁'.right hα₂'.right hαEq)
                        have hr' := hr₁''.trans (ih.conv hΓ hr₁' hr₂' hr₁''.right hr₂''.right hrEq)
                        have hβ' := hβ₁'.trans (ih.conv hΓ hβ₁ hβ₂ hβ₁'.right hβ₂'.right hβEq)
                        have hf' := hf₁'.trans (ih.conv hΓ hf₁ hf₂ hf₁'.right hf₂'.right hfEq)
                        have ha' := ha₁'.trans (ih.conv hΓ ha₁ ha₂ ha₁'.right ha₂'.right haEq)
                        have ⟨_, hm⟩ := hβ₁'.regular
                        have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
                        have hres' : E[Γ] ⊢ .app β₁' a₁' ≡ .app _ _ : .prop :=
                          .appDF hq hp hβ' ha' (hp.inst_congr ha')
                        exact hT₁.symm.conv
                          ((Defeq.quotIndDF hα₁' hr₁'' hβ₁' hf₁' ha₁' hres₁').symm.trans
                            (Defeq.quotIndDF hα' hr' hβ' hf' ha' hres'))
                      | _ => simp at hhOk
                  · -- Structure / unit η (removable check #10)
                    simp only [Bool.not_eq_true] at hhdEq
                    simp only [hhdEq, Bool.false_eq_true, ↓reduceIte] at hconv
                    cases hi₁ : inferVal kE ℓ fuel n w₁ with
                    | none => simp [hi₁] at hconv
                    | some t₁ =>
                      cases hi₂ : inferVal kE ℓ fuel n w₂ with
                      | none => simp [hi₁, hi₂] at hconv
                      | some t₂ =>
                        simp only [hi₁, hi₂] at hconv
                        cases hwt₁ : whnf kE ℓ fuel true n t₁ with
                        | none => simp [hwt₁] at hconv
                        | some wt₁ =>
                          simp only [hwt₁] at hconv
                          cases wt₁ with
                          | neutral vh sp =>
                            cases sp with
                            | cons _ _ => simp at hconv
                            | nil =>
                              cases vh with
                              | ind pos s fls vps vis =>
                                by_cases hs0_b : (s == 0) = true
                                · simp only [hs0_b, ↓reduceIte] at hconv
                                  simp only [beq_iff_eq] at hs0_b; subst hs0_b
                                  cases hkI : kE[pos]? with
                                  | none => simp [hkI] at hconv
                                  | some ent =>
                                    simp only [hkI] at hconv
                                    cases ent with
                                    | «inductive» kI =>
                                      by_cases hst_b : kI.isStructure = true
                                      · simp only [hst_b, ↓reduceIte] at hconv
                                        by_cases hct₂ : conv kE ℓ fuel n (.neutral (.ind pos 0 fls vps #[]) []) t₂ = true
                                        · simp only [hct₂, ↓reduceIte] at hconv
                                          obtain ⟨T₁', ht₁'_rep, hr₁_T₁'⟩ := ih.inferVal hΓ hr₁ ⟨T₁, ht₁'⟩ hi₁
                                          obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hΓ hr₂ ⟨T₂, ht₂'⟩ hi₂
                                          obtain ⟨rT₁, hrT₁, hdefT₁⟩ := ih.whnf hΓ ht₁'_rep ⟨_, hr₁_T₁'.regular.choose_spec⟩ hwt₁
                                          cases hrT₁ with | @neutral _ _ _ sp' hhd hlen _ =>
                                          cases sp' with
                                          | cons _ _ => simp at hlen
                                          | nil =>
                                          dsimp only [applySpine] at hdefT₁
                                          cases hhd with | @ind _ _ ι η _ _ _ rls ps' hs0 is' hlu hls hdls hps hdps _ _ =>
                                          obtain ⟨_, _, hlu', hden⟩ := hkE.getInd hkI
                                          have hpair := Option.some.inj (hlu.symm.trans hlu')
                                          cases hpair
                                          obtain ⟨hs0', hc0, hst⟩ := KInductive.isStructure_sound hden hst_b
                                          have hcs0 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0'
                                          have hc0' : 0 < kI.ctors[0].size := by rw [hden.ctorsRow ⟨0, hs0'⟩]; exact hc0
                                          simp only [Array.getElem?_eq_getElem hcs0, Option.bind_some,
                                            Array.getElem?_eq_getElem hc0', List.all_eq_true, List.mem_range] at hconv
                                          have ⟨_, hT₁'_sort⟩ := hr₁_T₁'.regular
                                          have hr₁_ind0 : E[Γ] ⊢ r₁ : .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' is' :=
                                            (TypeEq.ofDefEq (hdefT₁ _ hT₁'_sort)).conv hr₁_T₁'
                                          have his_eq : is' = hst.indices := funext hst.no_indices.elim
                                          rw [his_eq] at hr₁_ind0
                                          have hni0 : ι.nindices ⟨0, hs0⟩ = 0 := by
                                            by_contra hne
                                            exact hst.no_indices.elim ⟨0, Nat.pos_of_ne_zero hne⟩
                                          have hindRep : Val.Rep E Γ (.neutral (.ind pos 0 fls vps #[]) [])
                                              (.ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hst.indices) :=
                                            .neutral (sp' := []) (.ind hs0 hlu hls hdls hps hdps (by simp [hni0])
                                              (fun i => hst.no_indices.elim i)) rfl (fun _ hi => absurd hi (by simp))
                                          have ⟨_, hind_sort⟩ := hr₁_ind0.regular
                                          have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                                          have hT12 := ih.conv hΓ hindRep ht₂'_rep hind_sort hT₂'_sort hct₂
                                          have hr₂_ind0 : E[Γ] ⊢ r₂ : .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hst.indices :=
                                            (TypeEq.ofDefEq hT12.symm).conv hr₂_T₂'
                                          have hB := hE.inductiveWF η
                                          have ⟨ps₁', _, hps₁', _, _⟩ := Defeq.ind_inv hind_sort
                                          have hpsu : ∀ p, E[Γ] ⊢ ps' p : (E.get η).block.paramType (fun j => ⟦rls j⟧) ps' p :=
                                            fun p => hB.paramType_conv p hps₁'
                                          have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
                                          have hfds_eq : ∀ f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields,
                                              E[Γ] ⊢ hst.projTerm η (fun j => ⟦rls j⟧) ps' f r₁ ≡
                                                hst.projTerm η (fun j => ⟦rls j⟧) ps' f r₂ :
                                                ((((E.get η).block.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).ordinary f).type.instL fun j => ⟦rls j⟧).subst
                                                  (Fin.append ps' fun prev : Fin f.val =>
                                                    hst.projTerm η (fun j => ⟦rls j⟧) ps' (prev.castLE f.isLt.le) r₁) := by
                                            intro f
                                            have hp1 := hst.projTerm_hasType hB f hΓ hpsu hr₁_ind0
                                            have hp2 := hst.projTerm_hasType hB f hΓ hpsu hr₂_ind0
                                            have hrep1 : Val.Rep E Γ (.neutral (.structProj pos 0 f.val fls vps w₁) [])
                                                (hst.projTerm η (fun j => ⟦rls j⟧) ps' f r₁) :=
                                              .neutral (sp' := [])
                                                (.structProj hs0 hst f.isLt hlu hls hdls hps hdps hr₁)
                                                rfl (fun _ hi => absurd hi (by simp))
                                            have hrep2 : Val.Rep E Γ (.neutral (.structProj pos 0 f.val fls vps w₂) [])
                                                (hst.projTerm η (fun j => ⟦rls j⟧) ps' f r₂) :=
                                              .neutral (sp' := [])
                                                (.structProj hs0 hst f.isLt hlu hls hdls hps hdps hr₂)
                                                rfl (fun _ hi => absurd hi (by simp))
                                            have hcf := hconv f.val (by rw [hcden.ordinarySize]; exact f.isLt)
                                            have hpeq := ih.conv hΓ hrep1 hrep2 hp1 hp2 hcf
                                            rwa [hst.projType_eq] at hpeq
                                          have hreb₁ := hst.rebuildTerm_hasType hB hst.indices hΓ hpsu hr₁_ind0
                                          have hreb₂ := hst.rebuildTerm_hasType hB hst.indices hΓ hpsu hr₂_ind0
                                          have heta₁ := Defeq.etaStruct hst hpsu hr₁_ind0 hreb₁
                                          have heta₂ := Defeq.etaStruct hst hpsu hr₂_ind0 hreb₂
                                          have hrebEq : E[Γ] ⊢ hst.rebuildTerm η (fun j => ⟦rls j⟧) ps' r₁ ≡
                                              hst.rebuildTerm η (fun j => ⟦rls j⟧) ps' r₂ :
                                              .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hst.indices := by
                                            have hctor := Defeq.ctorDF
                                              (recFds₁ := hst.recursive) (recFds₂ := hst.recursive)
                                              (recFieldLevels := hst.no_recursive.elim)
                                              hpsu hfds_eq hst.no_recursive.elim
                                              (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsu (fun g _ => hfds_eq g))
                                              hst.no_recursive.elim
                                              (Defeq.indDF hpsu hst.no_indices.elim)
                                            have hindEq : ((E.get η).block.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).targetIndex
                                                (fun j => ⟦rls j⟧) ps' (hst.projTerm η (fun j => ⟦rls j⟧) ps' · r₁) =
                                                hst.indices := funext hst.no_indices.elim
                                            rwa [hindEq] at hctor
                                          exact Defeq.retype hE hΓ (heta₁.symm.trans (hrebEq.trans heta₂)) ht₁'
                                        · simp only [Bool.not_eq_true] at hct₂; simp [hct₂] at hconv
                                      · simp only [Bool.not_eq_true] at hst_b; simp [hst_b] at hconv
                                    | _ => simp at hconv
                                · simp only [Bool.not_eq_true] at hs0_b; simp [hs0_b] at hconv
                              | _ => simp at hconv
                          | _ => simp at hconv

          match hw₁_c : w₁, hw₂_c : w₂ with
          | .sort l₁, .sort l₂ =>
            subst hw₁_c hw₂_c
            cases hr₁ with | sort hl₁ =>
            cases hr₂ with | sort hl₂ =>
            have heq := kLevelEq_sound hconv hl₁ hl₂
            rw [← heq]; exact ht₁'
          | .pi d₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c
            cases hr₁ with | pi hρ₁ hd₁ hb₁ =>
            cases hr₂ with | pi hρ₂ hd₂ hb₂ =>
            cases hevd₁ : eval kE ℓ fuel d₁ ρ₁ with
            | none => simp [hevd₁] at hconv
            | some vd₁ =>
              cases hevd₂ : eval kE ℓ fuel d₂ ρ₂ with
              | none => simp [hevd₁, hevd₂] at hconv
              | some vd₂ =>
                simp only [hevd₁, hevd₂] at hconv
                by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
                · simp only [hcd, ↓reduceIte] at hconv
                  cases hevb₁ : eval kE ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
                  | none => simp [hevb₁] at hconv
                  | some vb₁ =>
                    cases hevb₂ : eval kE ℓ fuel b₂ (ρ₂.push (.neutral (.var n vd₁) [])) with
                    | none => simp [hevb₁, hevb₂] at hconv
                    | some vb₂ =>
                      simp only [hevb₁, hevb₂] at hconv
                      have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                      have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                      obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hΓ hd₁ hρ₁ hevd₁
                      obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hΓ hd₂ hρ₂ hevd₂
                      exact hpi_comb hD₁ hB₁ hT₁ hrD₁ (hdefD₁ _ hD₁) hrD₂ hD₂ hB₂ (hdefD₂ _ hD₂) hcd
                        (fun hΓ' =>
                          let ⟨rB₁, hrB₁, hdefB₁⟩ := ih.eval hΓ' hb₁ (envRep_lift_var hρ₁ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) hevb₁
                          ⟨rB₁, hrB₁, hdefB₁ _ hB₁⟩)
                        (fun hΓ' hD12 =>
                          let ⟨rB₂, hrB₂, hdefB₂⟩ := ih.eval hΓ' hb₂ (envRep_lift_var hρ₂ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) hevb₂
                          ⟨rB₂, hrB₂, hdefB₂ _ (Defeq.snocConv hD12.symm hB₂)⟩)
                        hconv
                · simp only [Bool.not_eq_true] at hcd; simp [hcd] at hconv
          | .pi d₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c
            cases hr₁ with | pi hρ₁ hd₁ hb₁ =>
            cases hr₂ with | lamType hdom₂ hρ₂ hb₂ hty₂ =>
            cases hevd₁ : eval kE ℓ fuel d₁ ρ₁ with
            | none => simp [hevd₁] at hconv
            | some vd₁ =>
              simp only [hevd₁] at hconv
              by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
              · simp only [hcd, ↓reduceIte] at hconv
                cases hevb₁ : eval kE ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
                | none => simp [hevb₁] at hconv
                | some vb₁ =>
                  cases hinf₂ : inferOnly kE ℓ fuel (n + 1) b₂ (ρ₂.push (.neutral (.var n vd₁) [])) with
                  | none => simp [hevb₁, hinf₂] at hconv
                  | some vb₂ =>
                    simp only [hevb₁, hinf₂] at hconv
                    have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                    have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                    obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hΓ hd₁ hρ₁ hevd₁
                    exact hpi_comb hD₁ hB₁ hT₁ hrD₁ (hdefD₁ _ hD₁) hdom₂ hD₂ hB₂ hD₂ hcd
                      (fun hΓ' =>
                        let ⟨rB₁, hrB₁, hdefB₁⟩ := ih.eval hΓ' hb₁ (envRep_lift_var hρ₁ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) hevb₁
                        ⟨rB₁, hrB₁, hdefB₁ _ hB₁⟩)
                      (fun hΓ' hD12 =>
                        have hty₂' := Defeq.snocConv hD12.symm hty₂
                        let ⟨rB₂, hrB₂, hty_rB₂⟩ := ih.inferOnly hΓ' hb₂ (envRep_lift_var hρ₂ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) ⟨_, hty₂'⟩ hinf₂
                        ⟨rB₂, hrB₂, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₂' hty_rB₂) (Defeq.snocConv hD12.symm hB₂)⟩)
                      hconv
              · simp only [Bool.not_eq_true] at hcd; simp [hcd] at hconv
          | .lamType vd₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c
            cases hr₁ with | lamType hdom₁ hρ₁ hb₁ hty₁ =>
            cases hr₂ with | pi hρ₂ hd₂ hb₂ =>
            cases hevd₂ : eval kE ℓ fuel d₂ ρ₂ with
            | none => simp [hevd₂] at hconv
            | some vd₂ =>
              simp only [hevd₂] at hconv
              by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
              · simp only [hcd, ↓reduceIte] at hconv
                cases hinf₁ : inferOnly kE ℓ fuel (n + 1) b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
                | none => simp [hinf₁] at hconv
                | some vb₁ =>
                  cases hevb₂ : eval kE ℓ fuel b₂ (ρ₂.push (.neutral (.var n vd₁) [])) with
                  | none => simp [hinf₁, hevb₂] at hconv
                  | some vb₂ =>
                    simp only [hinf₁, hevb₂] at hconv
                    have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                    have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                    obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hΓ hd₂ hρ₂ hevd₂
                    exact hpi_comb hD₁ hB₁ hT₁ hdom₁ hD₁ hrD₂ hD₂ hB₂ (hdefD₂ _ hD₂) hcd
                      (fun hΓ' =>
                        let ⟨rB₁, hrB₁, hty_rB₁⟩ := ih.inferOnly hΓ' hb₁ (envRep_lift_var hρ₁ hdom₁ (.ofDefEq hD₁)) ⟨_, hty₁⟩ hinf₁
                        ⟨rB₁, hrB₁, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₁ hty_rB₁) hB₁⟩)
                      (fun hΓ' hD12 =>
                        let ⟨rB₂, hrB₂, hdefB₂⟩ := ih.eval hΓ' hb₂ (envRep_lift_var hρ₂ hdom₁ (.ofDefEq hD₁)) hevb₂
                        ⟨rB₂, hrB₂, hdefB₂ _ (Defeq.snocConv hD12.symm hB₂)⟩)
                      hconv
              · simp only [Bool.not_eq_true] at hcd; simp [hcd] at hconv
          | .lamType vd₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c
            cases hr₁ with | lamType hdom₁ hρ₁ hb₁ hty₁ =>
            cases hr₂ with | lamType hdom₂ hρ₂ hb₂ hty₂ =>
            by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
            · simp only [hcd, ↓reduceIte] at hconv
              cases hinf₁ : inferOnly kE ℓ fuel (n + 1) b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
              | none => simp [hinf₁] at hconv
              | some vb₁ =>
                cases hinf₂ : inferOnly kE ℓ fuel (n + 1) b₂ (ρ₂.push (.neutral (.var n vd₁) [])) with
                | none => simp [hinf₁, hinf₂] at hconv
                | some vb₂ =>
                  simp only [hinf₁, hinf₂] at hconv
                  have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                  have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                  exact hpi_comb hD₁ hB₁ hT₁ hdom₁ hD₁ hdom₂ hD₂ hB₂ hD₂ hcd
                    (fun hΓ' =>
                      let ⟨rB₁, hrB₁, hty_rB₁⟩ := ih.inferOnly hΓ' hb₁ (envRep_lift_var hρ₁ hdom₁ (.ofDefEq hD₁)) ⟨_, hty₁⟩ hinf₁
                      ⟨rB₁, hrB₁, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₁ hty_rB₁) hB₁⟩)
                    (fun hΓ' hD12 =>
                      have hty₂' := Defeq.snocConv hD12.symm hty₂
                      let ⟨rB₂, hrB₂, hty_rB₂⟩ := ih.inferOnly hΓ' hb₂ (envRep_lift_var hρ₂ hdom₁ (.ofDefEq hD₁)) ⟨_, hty₂'⟩ hinf₂
                      ⟨rB₂, hrB₂, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₂' hty_rB₂) (Defeq.snocConv hD12.symm hB₂)⟩)
                    hconv
            · simp only [Bool.not_eq_true] at hcd; simp [hcd] at hconv
          | .lam d₁ ρ₁ b₁, .lam d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c
            cases hr₁ with | lam hρ₁ hd₁ hb₁ =>
            cases hr₂ with | lam hρ₂ hd₂ hb₂ =>
            cases hevd₁ : eval kE ℓ fuel d₁ ρ₁ with
            | none => simp [hevd₁] at hconv
            | some vd₁ =>
              cases hevd₂ : eval kE ℓ fuel d₂ ρ₂ with
              | none => simp [hevd₁, hevd₂] at hconv
              | some vd₂ =>
                simp only [hevd₁, hevd₂] at hconv
                by_cases hcd : conv kE ℓ fuel n vd₁ vd₂ = true
                · simp only [hcd, ↓reduceIte] at hconv
                  cases hevb₁ : eval kE ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) with
                  | none => simp [hevb₁] at hconv
                  | some vb₁ =>
                    cases hevb₂ : eval kE ℓ fuel b₂ (ρ₂.push (.neutral (.var n vd₁) [])) with
                    | none => simp [hevb₁, hevb₂] at hconv
                    | some vb₂ =>
                      simp only [hevb₁, hevb₂] at hconv
                      have ⟨B₁, hbody₁, hT₁⟩ := Defeq.lam_inv ht₁' hΓ
                      have ⟨B₂, hbody₂, hT₂⟩ := Defeq.lam_inv ht₂' hΓ
                      have ⟨_, hπ₁⟩ := hT₁.right
                      have ⟨_, hπ₂⟩ := hT₂.right
                      have ⟨⟨u₁, hD₁⟩, ⟨v₁, hB₁⟩⟩ := hπ₁.forallE_inv
                      have ⟨⟨u₂, hD₂⟩, _⟩ := hπ₂.forallE_inv
                      obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hΓ hd₁ hρ₁ hevd₁
                      obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hΓ hd₂ hρ₂ hevd₂
                      have heD₁ := hdefD₁ _ hD₁
                      have heD₂ := hdefD₂ _ hD₂
                      have hD12' := ih.conv hΓ hrD₁ hrD₂ heD₁.right heD₂.right hcd
                      have hD12 : E[Γ] ⊢ _ ≡ _ : .sort u₁ :=
                        heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
                      have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
                      obtain ⟨rb₁, hrb₁, hdefb₁⟩ := ih.eval hΓ' hb₁ (envRep_lift_var hρ₁ hrD₁ (.ofDefEq heD₁)) hevb₁
                      obtain ⟨rb₂, hrb₂, hdefb₂⟩ := ih.eval hΓ' hb₂ (envRep_lift_var hρ₂ hrD₁ (.ofDefEq heD₁)) hevb₂
                      have heb₁ := hdefb₁ B₁ hbody₁
                      have heb₂ := hdefb₂ B₂ (Defeq.snocConv hD12.symm hbody₂)
                      have hcb' := ih.conv hΓ' hrb₁ hrb₂ heb₁.right heb₂.right hconv
                      have hb12 : E[Γ.snoc _] ⊢ _ ≡ _ : B₁ :=
                        heb₁.trans (hcb'.trans (Defeq.retype hE hΓ' heb₂.symm hcb'.right))
                      exact hT₁.symm.conv (.lamDF hD12 hB₁ (Defeq.snocConv hD12 hB₁) hb12 (Defeq.snocConv hD12 hb12))
                · simp only [Bool.not_eq_true] at hcd; simp [hcd] at hconv
          | .lam d₁ ρ₁ b₁, .sort _ | .lam d₁ ρ₁ b₁, .pi _ _ _
          | .lam d₁ ρ₁ b₁, .lamType _ _ _ | .lam d₁ ρ₁ b₁, .neutral _ _ =>
            subst hw₁_c hw₂_c
            exact heta_left rfl hconv
          | .sort _, .lam _ _ _ | .pi _ _ _, .lam _ _ _ | .lamType _ _ _, .lam _ _ _ =>
            subst hw₁_c hw₂_c
            dsimp only [getDefInfo] at hconv
            have h21 := ih.conv hΓ hr₂ hr₁ ht₂' ht₁' hconv
            exact Defeq.retype hE hΓ h21.symm ht₁'
          | .neutral h₁ sp₁, .lam d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c
            cases hdef₁_info : getDefInfo kE (.neutral h₁ sp₁) with
            | some info₁ =>
              rcases info₁ with ⟨pos₁, fls₁, val₁, ht₁, sp₁'⟩
              simp only [hdef₁_info] at hconv
              cases hunf : (do let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ []); foldrSpineM (apply kE ℓ fuel) vb sp₁') with
              | none => simp [hunf] at hconv
              | some w₁'' =>
                simp only [hunf] at hconv
                obtain ⟨r₁', hr₁', he₁'⟩ := getDefInfo_unfold_sound hE hkE ih hΓ hr₁ ht₁' hdef₁_info hunf
                exact he₁'.trans (ih.conv hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
            | none =>
              simp only [hdef₁_info] at hconv
              have h21 := ih.conv hΓ hr₂ hr₁ ht₂' ht₁' hconv
              exact Defeq.retype hE hΓ h21.symm ht₁'
          | .sort _, .pi _ _ _ | .sort _, .lamType _ _ _ | .sort _, .neutral _ _
          | .pi _ _ _, .sort _ | .pi _ _ _, .neutral _ _
          | .lamType _ _ _, .sort _ | .lamType _ _ _, .neutral _ _
          | .neutral _ _, .sort _ | .neutral _ _, .pi _ _ _
          | .neutral _ _, .lamType _ _ _ | .neutral _ _, .neutral _ _ =>
            subst hw₁_c hw₂_c
            exact hwild hconv

/-! ### Step 7: `quote_step` -/

private theorem quote_array_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vs : Array Val} {es : Fin m → Expr ζ ℓ n} {ks : Array KExpr}
    (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hsz : vs.size = m)
    (hrep : ∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hty : ∀ i : Fin m, ∃ T, E[Γ] ⊢ es i : T)
    (hmap : vs.mapM (quote kE ℓ fuel n) = some ks) :
    ks.size = m ∧
      ∃ rs : Fin m → Expr ζ ℓ n,
        (∀ i : Fin m, KExpr.Denotes E ℓ n (ks[i.val]'(by have := (array_mapM_eq_some hmap).1; omega)) (rs i)) ∧
        ∀ i : Fin m, ∀ T, E[Γ] ⊢ es i : T → E[Γ] ⊢ es i ≡ rs i : T := by
  obtain ⟨hksz, hget⟩ := array_mapM_eq_some hmap
  have hsz' : ks.size = m := hksz.trans hsz
  have hall : ∀ i : Fin m,
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n (ks[i.val]'(hsz'.symm ▸ i.isLt)) r ∧
        ∀ T, E[Γ] ⊢ es i : T → E[Γ] ⊢ es i ≡ r : T := fun i =>
    ih.quote hΓ (hrep i) (hty i) (hget i.val (hsz.symm ▸ i.isLt) (hsz'.symm ▸ i.isLt))
  choose rs hrs hdef using hall
  exact ⟨hsz', rs, hrs, hdef⟩

private theorem foldrSpineM_quote_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {qh ke : KExpr} {h' rh : Expr ζ ℓ n}
    {vsp : List Val} {sp' : List (Expr ζ ℓ n)} {T0 : Expr ζ ℓ n}
    (_hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hqh : KExpr.Denotes E ℓ n qh rh)
    (hdefh : ∀ Th, E[Γ] ⊢ h' : Th → E[Γ] ⊢ h' ≡ rh : Th)
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : E[Γ] ⊢ applySpine h' sp' : T0)
    (hfold : foldrSpineM (fun acc a => do
      let qa ← quote kE ℓ fuel n a
      some (.app acc qa)) qh vsp = some ke) :
    ∃ r : Expr ζ ℓ n,
      KExpr.Denotes E ℓ n ke r ∧
      ∀ T, E[Γ] ⊢ applySpine h' sp' : T → E[Γ] ⊢ applySpine h' sp' ≡ r : T := by
  induction vsp generalizing sp' ke T0 with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineM, Option.some.injEq] at hfold
      subst hfold
      exact ⟨rh, hqh, hdefh⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [applySpine_cons] at ht0 ⊢
      have ⟨_, _, hft0, hat0, _⟩ := Defeq.app_inv ht0
      simp only [foldrSpineM, Bind.bind] at hfold
      cases hf : foldrSpineM (fun acc a => (quote kE ℓ fuel n a).bind fun qa => some (acc.app qa)) qh vsp with
      | none => rw [hf] at hfold; cases hfold
      | some qmid =>
        rw [hf, Option.bind_some] at hfold
        cases hqa : quote kE ℓ fuel n va with
        | none => rw [hqa] at hfold; cases hfold
        | some qa =>
          rw [hqa, Option.bind_some, Option.some.injEq] at hfold
          subst hfold
          obtain ⟨rmid, hrmid, hdefmid⟩ := ihsp hlen
            (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hft0 hf
          obtain ⟨ra, hra, hdefa⟩ := ih.quote hΓ (hsp 0 (Nat.zero_lt_succ _)) ⟨_, hat0⟩ hqa
          refine ⟨.app rmid ra, .app hrmid hra, fun T ht => ?_⟩
          have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
          have ⟨_, hπ⟩ := hft.regular
          have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
          have hmf := hdefmid _ hft
          have hma := hdefa _ hat
          exact hres.symm.conv (.appDF ht₁ ht' hmf hma (ht'.inst_congr hma))

private theorem quote_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr},
      E[Γ] ⊢ ok →
      Val.Rep E Γ v e →
      (∃ T, E[Γ] ⊢ e : T) →
      quote kE ℓ (fuel + 1) n v = some ke →
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n ke r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T := by
  intro n Γ v e ke hΓ hv ⟨T0, hT0⟩ hq
  cases hv with
  | sort hl =>
    simp only [quote, Option.some.injEq] at hq; subst hq
    exact ⟨.sort ⟦_⟧, .sort hl, fun _ ht => ht⟩
  | lam hρ hdom hbody =>
    simp only [quote, Bind.bind] at hq
    cases hevd : eval kE ℓ fuel _ _ with | none => rw [hevd] at hq; cases hq | some vd =>
    rw [hevd, Option.bind_some] at hq
    cases hqd : quote kE ℓ fuel n vd with | none => rw [hqd] at hq; cases hq | some qd =>
    rw [hqd, Option.bind_some] at hq
    cases hevb : eval kE ℓ fuel _ _ with | none => rw [hevb] at hq; cases hq | some vb =>
    rw [hevb, Option.bind_some] at hq
    cases hqb : quote kE ℓ fuel (n + 1) vb with | none => rw [hqb] at hq; cases hq | some qb =>
    rw [hqb, Option.bind_some, Option.some.injEq] at hq; subst hq
    have ⟨B0, hbody0, hT0_inv⟩ := Defeq.lam_inv hT0 hΓ
    have ⟨_, hπ0⟩ := hT0_inv.right
    have ⟨⟨u0, hD0⟩, ⟨_, hB0⟩⟩ := hπ0.forallE_inv
    obtain ⟨rD, hrD, hdefD⟩ := ih.eval hΓ hdom hρ hevd
    have heD := hdefD _ hD0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hΓ hrD ⟨_, heD.right⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    obtain ⟨rB, hrB, hdefB⟩ := ih.eval hΓ' hbody (envRep_lift_var hρ hrD (.ofDefEq heD)) hevb
    have heB := hdefB _ hbody0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hΓ' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.lam qD qB, .lam hqD hqB, fun T hT => ?_⟩
    have ⟨B, hbodyT, hT_inv⟩ := Defeq.lam_inv hT hΓ
    have ⟨_, hπ⟩ := hT_inv.right
    have ⟨⟨_, hDT⟩, ⟨_, hBT⟩⟩ := hπ.forallE_inv
    have hD1 := hdefD _ hDT
    have hD2 := hD1.trans (hdefqD _ hD1.right)
    have hB1 := hdefB _ hbodyT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.lamDF hD2 hBT (Defeq.snocConv hD2 hBT) hB2 (Defeq.snocConv hD2 hB2))
  | pi hρ hdom hbody =>
    simp only [quote, Bind.bind] at hq
    cases hevd : eval kE ℓ fuel _ _ with | none => rw [hevd] at hq; cases hq | some vd =>
    rw [hevd, Option.bind_some] at hq
    cases hqd : quote kE ℓ fuel n vd with | none => rw [hqd] at hq; cases hq | some qd =>
    rw [hqd, Option.bind_some] at hq
    cases hevb : eval kE ℓ fuel _ _ with | none => rw [hevb] at hq; cases hq | some vb =>
    rw [hevb, Option.bind_some] at hq
    cases hqb : quote kE ℓ fuel (n + 1) vb with | none => rw [hqb] at hq; cases hq | some qb =>
    rw [hqb, Option.bind_some, Option.some.injEq] at hq; subst hq
    have ⟨u0, v0, hD0, hB0, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨rD, hrD, hdefD⟩ := ih.eval hΓ hdom hρ hevd
    have heD := hdefD _ hD0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hΓ hrD ⟨_, heD.right⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    obtain ⟨rB, hrB, hdefB⟩ := ih.eval hΓ' hbody (envRep_lift_var hρ hrD (.ofDefEq heD)) hevb
    have heB := hdefB _ hB0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hΓ' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.forallE qD qB, .forallE hqD hqB, fun T hT => ?_⟩
    have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
    have hD1 := hdefD _ hDT
    have hD2 := hD1.trans (hdefqD _ hD1.right)
    have hB1 := hdefB _ hBT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.forallEDF hD2 hB2 (Defeq.snocConv hD2 hB2))
  | lamType hdom hρ hbody hty =>
    simp only [quote, Bind.bind] at hq
    cases hqd : quote kE ℓ fuel n _ with | none => rw [hqd] at hq; cases hq | some qd =>
    rw [hqd, Option.bind_some] at hq
    cases hinf : inferOnly kE ℓ fuel (n + 1) _ _ with | none => rw [hinf] at hq; cases hq | some vb =>
    rw [hinf, Option.bind_some] at hq
    cases hqb : quote kE ℓ fuel (n + 1) vb with | none => rw [hqb] at hq; cases hq | some qb =>
    rw [hqb, Option.bind_some, Option.some.injEq] at hq; subst hq
    have ⟨u0, v0, hD0, hB0, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hΓ hdom ⟨_, hD0⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    obtain ⟨rB, hrB, hty_rB⟩ := ih.inferOnly hΓ' hbody (envRep_lift_var hρ hdom (.ofDefEq hD0)) ⟨_, hty⟩ hinf
    have heB := typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty hty_rB) hB0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hΓ' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.forallE qD qB, .forallE hqD hqB, fun T hT => ?_⟩
    have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
    have hD2 := hdefqD _ hDT
    have hB1 := typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty hty_rB) hBT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.forallEDF hD2 hB2 (Defeq.snocConv hD2 hB2))
  | neutral hhd hlen hsp =>
    have ⟨Th0, hheadTy0⟩ := applySpine_head_typed hT0
    simp only [quote, Bind.bind] at hq
    have hfinish : ∀ {qh : KExpr} {rh : Expr ζ ℓ n},
        KExpr.Denotes E ℓ n qh rh →
        (∀ Th, E[Γ] ⊢ _ : Th → E[Γ] ⊢ _ ≡ rh : Th) →
        foldrSpineM (fun acc a => (quote kE ℓ fuel n a).bind fun qa => some (acc.app qa)) qh _ = some ke →
        ∃ r : Expr ζ ℓ n,
          KExpr.Denotes E ℓ n ke r ∧
          ∀ T, E[Γ] ⊢ applySpine _ _ : T → E[Γ] ⊢ applySpine _ _ ≡ r : T :=
      fun hrh hdefh hfold => foldrSpineM_quote_sound hE ih hΓ hrh hdefh hlen hsp hT0 hfold
    cases hhd with
    | @var lvl hlt _ _ _ _ =>
      dsimp only at hq
      simp only [hlt, ↓reduceIte, Option.bind_some] at hq
      have hfin : (⟨n - 1 - (n - 1 - lvl), by omega⟩ : Var n) = ⟨lvl, hlt⟩ := Fin.ext (by dsimp; omega)
      exact hfinish (hfin ▸ KExpr.Denotes.bvar (by omega)) (fun _ ht => ht) hq
    | const hlu hls hdls =>
      dsimp only at hq
      simp only [Option.bind_some] at hq
      exact hfinish (.const hlu hls hdls) (fun _ ht => ht) hq
    | @ind _ _ _ _ _ vps vis _ _ hs _ hlu hls hdls hps hdps his hdis =>
      dsimp only at hq
      cases hqps : Array.mapM (quote kE ℓ fuel n) vps with | none => rw [hqps] at hq; cases hq | some qps =>
      rw [hqps, Option.bind_some] at hq
      cases hqis : Array.mapM (quote kE ℓ fuel n) vis with | none => rw [hqis] at hq; cases hq | some qis =>
      rw [hqis, Option.bind_some, Option.bind_some] at hq
      have ⟨_, _, hps0, his0, _⟩ := Defeq.ind_inv hheadTy0
      obtain ⟨hqpsSz, rps, hrps, hdefps⟩ := quote_array_sound ih hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨hqisSz, ris, hris, hdefis⟩ := quote_array_sound ih hΓ his hdis (fun i => ⟨_, (his0 i).right⟩) hqis
      refine hfinish (.ind hs hlu hls hdls hqpsSz hrps hqisSz hris) (fun Th hTh => ?_) hq
      have ⟨ps₁, is₁, hps₁, his₁, hTh_inv⟩ := Defeq.ind_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      exact hTh_inv.symm.conv ((Defeq.indDF hps₁ his₁).symm.trans (Defeq.indDF hps₂ his₂))
    | @ctor _ _ _ ι η _ vps vfds vrecFds _ _ hs hc _ _ hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      dsimp only at hq
      cases hqps : Array.mapM (quote kE ℓ fuel n) vps with | none => rw [hqps] at hq; cases hq | some qps =>
      rw [hqps, Option.bind_some] at hq
      cases hqfds : Array.mapM (quote kE ℓ fuel n) vfds with | none => rw [hqfds] at hq; cases hq | some qfds =>
      rw [hqfds, Option.bind_some] at hq
      cases hqrec : Array.mapM (quote kE ℓ fuel n) vrecFds with | none => rw [hqrec] at hq; cases hq | some qrec =>
      rw [hqrec, Option.bind_some, Option.bind_some] at hq
      have ⟨_, _, _, hps0, hfds0, hrec0, _, _⟩ := Defeq.ctor_inv hheadTy0
      obtain ⟨hqpsSz, rps, hrps, hdefps⟩ := quote_array_sound ih hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨hqfdsSz, rfds, hrfds, hdeffds⟩ := quote_array_sound ih hΓ hfds hdfds (fun f => ⟨_, (hfds0 f).right⟩) hqfds
      obtain ⟨hqrecSz, rrec, hrrec, hdefrec⟩ := quote_array_sound ih hΓ hrec hdrec (fun f => ⟨_, (hrec0 f).right⟩) hqrec
      refine hfinish (.ctor hs hc hlu hls hdls hqpsSz hrps hqfdsSz hrfds hqrecSz hrrec) (fun Th hTh => ?_) hq
      have hB := hE.inductiveWF η
      have ⟨ps₁, fds₁, rec₁, hps₁, hfds₁, hrec₁, _, hTh_inv⟩ := Defeq.ctor_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hfds₂ := fun f => (hfds₁ f).trans (hdeffds f _ (hfds₁ f).right)
      have hrec₂ := fun f => (hrec₁ f).trans (hdefrec f _ (hrec₁ f).right)
      have hleft := Defeq.ctorDF hps₁ hfds₁ hrec₁
        (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁ (fun g _ => hfds₁ g))
        (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁ hfds₁).choose_spec)
        (Defeq.indDF hps₁ fun i => hB.targetIndex_congr _ _ i hps₁ hfds₁)
      have hright := Defeq.ctorDF hps₂ hfds₂ hrec₂
        (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₂ (fun g _ => hfds₂ g))
        (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₂ hfds₂).choose_spec)
        (Defeq.indDF hps₂ fun i => hB.targetIndex_congr _ _ i hps₂ hfds₂)
      exact hTh_inv.symm.conv (hleft.symm.trans hright)
    | @recr _ _ ι η _ _ _ vps vms vmins vis vmaj _ _ _ ms' mins' _ _
        hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      dsimp only at hq
      cases hqps : Array.mapM (quote kE ℓ fuel n) vps with | none => rw [hqps] at hq; cases hq | some qps =>
      rw [hqps, Option.bind_some] at hq
      cases hqms : Array.mapM (quote kE ℓ fuel n) vms with | none => rw [hqms] at hq; cases hq | some qms =>
      rw [hqms, Option.bind_some] at hq
      cases hqmins : Array.mapM (quote kE ℓ fuel n) vmins with | none => rw [hqmins] at hq; cases hq | some qmins =>
      rw [hqmins, Option.bind_some] at hq
      cases hqis : Array.mapM (quote kE ℓ fuel n) vis with | none => rw [hqis] at hq; cases hq | some qis =>
      rw [hqis, Option.bind_some] at hq
      cases hqmaj : quote kE ℓ fuel n vmaj with | none => rw [hqmaj] at hq; cases hq | some qmaj =>
      rw [hqmaj, Option.bind_some, Option.bind_some] at hq
      have ⟨_, _, _, _, _, _, hps0, hms0, hmins0, his0, hmaj0, _, _⟩ := Defeq.recr_inv hheadTy0
      obtain ⟨hqpsSz, rps, hrps, hdefps⟩ := quote_array_sound ih hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨hqisSz, ris, hris, hdefis⟩ := quote_array_sound ih hΓ his hdis (fun i => ⟨_, (his0 i).right⟩) hqis
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hΓ hdmaj ⟨_, hmaj0.right⟩ hqmaj
      obtain ⟨hqmsSz, hqmsGet⟩ := array_mapM_eq_some hqms
      have hms_all : ∀ t : ι.SortIdx,
          ∃ r, KExpr.Denotes E ℓ n (qms[ι.motiveIdx t]'(by have := ι.motiveIdx_lt t; omega)) r ∧
            ∀ T, E[Γ] ⊢ ms' t : T → E[Γ] ⊢ ms' t ≡ r : T := fun t =>
        ih.quote hΓ (hdms t) ⟨_, (hms0 t).right⟩
          (hqmsGet (ι.motiveIdx t) (by have := ι.motiveIdx_lt t; omega) (by have := ι.motiveIdx_lt t; omega))
      choose rms hrms hdefms using hms_all
      obtain ⟨hqminsSz, hqminsGet⟩ := array_mapM_eq_some hqmins
      have hmins_all : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
          ∃ r, KExpr.Denotes E ℓ n (qmins[ι.minorIdx t c]'(by have := ι.minorIdx_lt t c; omega)) r ∧
            ∀ T, E[Γ] ⊢ mins' t c : T → E[Γ] ⊢ mins' t c ≡ r : T := fun t c =>
        ih.quote hΓ (hdmins t c) ⟨_, (hmins0 t c).right⟩
          (hqminsGet (ι.minorIdx t c) (by have := ι.minorIdx_lt t c; omega) (by have := ι.minorIdx_lt t c; omega))
      choose rmins hrmins hdefmins using hmins_all
      refine hfinish (.recr hlu hs hls hdls hdl hqpsSz hrps (hqmsSz.trans hms) hrms
          (hqminsSz.trans hmins) hrmins hqisSz hris hrmaj) (fun Th hTh => ?_) hq
      have hB := hE.inductiveWF η
      have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hTh_inv⟩ :=
        Defeq.recr_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hms₂ := fun t => (hms₁ t).trans (hdefms t _ (hms₁ t).right)
      have hmins₂ := fun t c => (hmins₁ t c).trans (hdefmins t c _ (hmins₁ t c).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hres₂ := hB.motiveResult_congr _ hΓ hps₂ (hms₂ _) his₂ hmaj₂
      exact hTh_inv.symm.conv
        ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
          (Defeq.recrDF hallowed hps₂ hms₂ hmins₂ his₂ hmaj₂ hres₂))
    | @structProj _ s _ ι η hs c hst hf _ vps vmaj _ _ _ hlu hls hdls hps hdps hdmaj =>
      dsimp only at hq
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      simp only [hkI] at hq
      cases hqps : Array.mapM (quote kE ℓ fuel n) vps with | none => rw [hqps] at hq; cases hq | some qps =>
      rw [hqps, Option.bind_some] at hq
      cases hqmaj : quote kE ℓ fuel n vmaj with | none => rw [hqmaj] at hq; cases hq | some qmaj =>
      rw [hqmaj, Option.bind_some, Option.bind_some] at hq
      have hsz_s : s = 0 := congrArg Fin.val (hst.sort_unique ⟨0, by omega⟩).symm
      subst hsz_s
      have hnc : 0 < ι.nctors ⟨0, hs⟩ := Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
      have hc0 : c = ⟨0, hnc⟩ := (hst.ctor_unique ⟨0, hnc⟩).symm
      subst hc0
      rw [hst.projTerm_eq_recr] at hheadTy0
      have ⟨_, _, _, _, _, _, hps0, _, _, _, hmaj0, _, _⟩ := Defeq.recr_inv hheadTy0
      obtain ⟨hqpsSz, rps, hrps, hdefps⟩ := quote_array_sound ih hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hΓ hdmaj ⟨_, hmaj0.right⟩ hqmaj
      refine hfinish (kQuoteStructProj_denotes hlu hden hst hls hdls hqpsSz hrps ⟨_, hf⟩ hrmaj) (fun Th hTh => ?_) hq
      rw [hst.projTerm_eq_recr] at hTh
      have ⟨ps₁, _, _, is₁, maj₁, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hind : is₁ = hst.indices := funext hst.no_indices.elim
      rw [Inductive.sortType_inl, hind] at hmaj₁
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hleft := hst.projTerm_congr (hE.inductiveWF η) ⟨_, hf⟩ hps₁ hmaj₁
      have hright := hst.projTerm_congr (hE.inductiveWF η) ⟨_, hf⟩ hps₂ hmaj₂
      rw [← hst.projTerm_eq_recr] at hTh
      exact Defeq.retype hE hΓ (hleft.symm.trans hright) hTh
    | @quot _ _ _ _ vα vr _ _ hlu hl hα hr =>
      dsimp only at hq
      cases hqα : quote kE ℓ fuel n vα with | none => rw [hqα] at hq; cases hq | some qα =>
      rw [hqα, Option.bind_some] at hq
      cases hqr : quote kE ℓ fuel n vr with | none => rw [hqr] at hq; cases hq | some qr =>
      rw [hqr, Option.bind_some, Option.bind_some] at hq
      have ⟨hα0, hr0⟩ := Defeq.quot_formation_inv hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hΓ hα ⟨_, hα0⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hΓ hr ⟨_, hr0⟩ hqr
      refine hfinish (.quot hlu hl hrα hrr) (fun Th hTh => ?_) hq
      have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv hTh
      exact hTh.quot_inv.symm.conv (.quotDF (hdefα _ hαt) (hdefr _ hrt))
    | @quotMk _ _ _ _ vα vr va _ _ _ hlu hl hα hr ha =>
      dsimp only at hq
      cases hqα : quote kE ℓ fuel n vα with | none => rw [hqα] at hq; cases hq | some qα =>
      rw [hqα, Option.bind_some] at hq
      cases hqr : quote kE ℓ fuel n vr with | none => rw [hqr] at hq; cases hq | some qr =>
      rw [hqr, Option.bind_some] at hq
      cases hqa : quote kE ℓ fuel n va with | none => rw [hqa] at hq; cases hq | some qa =>
      rw [hqa, Option.bind_some, Option.bind_some] at hq
      have ⟨_, _, _, hα0, hr0, ha0, _⟩ := Defeq.quotMk_prem hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hΓ hα ⟨_, hα0.right⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hΓ hr ⟨_, hr0.right⟩ hqr
      obtain ⟨ra, hra, hdefa⟩ := ih.quote hΓ ha ⟨_, ha0.right⟩ hqa
      refine hfinish (.quotMk hlu hl hrα hrr hra) (fun Th hTh => ?_) hq
      have ⟨_, _, _, hα₁, hr₁, ha₁, hTh_inv⟩ := Defeq.quotMk_prem hTh
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      exact hTh_inv.symm.conv ((Defeq.quotMkDF hα₁ hr₁ ha₁).symm.trans (Defeq.quotMkDF hα₂ hr₂ ha₂))
    | @quotLift _ _ _ _ _ _ vα vr vβ vf vh va _ _ _ _ _ _
        hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      dsimp only at hq
      cases hqα : quote kE ℓ fuel n vα with | none => rw [hqα] at hq; cases hq | some qα =>
      rw [hqα, Option.bind_some] at hq
      cases hqr : quote kE ℓ fuel n vr with | none => rw [hqr] at hq; cases hq | some qr =>
      rw [hqr, Option.bind_some] at hq
      cases hqβ : quote kE ℓ fuel n vβ with | none => rw [hqβ] at hq; cases hq | some qβ =>
      rw [hqβ, Option.bind_some] at hq
      cases hqf : quote kE ℓ fuel n vf with | none => rw [hqf] at hq; cases hq | some qf =>
      rw [hqf, Option.bind_some] at hq
      cases hqh' : quote kE ℓ fuel n vh with | none => rw [hqh'] at hq; cases hq | some qh' =>
      rw [hqh', Option.bind_some] at hq
      cases hqa : quote kE ℓ fuel n va with | none => rw [hqa] at hq; cases hq | some qa =>
      rw [hqa, Option.bind_some, Option.bind_some] at hq
      have ⟨_, _, _, _, _, _, hα0, hr0, hβ0, hf0, hh0, ha0, _⟩ := Defeq.quotLift_prem hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hΓ hα ⟨_, hα0.right⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hΓ hr ⟨_, hr0.right⟩ hqr
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.quote hΓ hβ ⟨_, hβ0.right⟩ hqβ
      obtain ⟨rf, hrf, hdeff⟩ := ih.quote hΓ hf ⟨_, hf0.right⟩ hqf
      obtain ⟨rh', hrh', hdefh'⟩ := ih.quote hΓ hh ⟨_, hh0.right⟩ hqh'
      obtain ⟨ra, hra, hdefa⟩ := ih.quote hΓ ha ⟨_, ha0.right⟩ hqa
      refine hfinish (.quotLift hlu hl₁ hl₂ hrα hrr hrβ hrf hrh' hra) (fun Th hTh => ?_) hq
      have ⟨_, _, _, _, _, _, hα₁, hr₁, hβ₁, hf₁, hh₁, ha₁, hTh_inv⟩ := Defeq.quotLift_prem hTh
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
      have hf₂ := hf₁.trans (hdeff _ hf₁.right)
      have hh₂ := hh₁.trans (hdefh' _ hh₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      exact hTh_inv.symm.conv
        ((Defeq.quotLiftDF hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁).symm.trans
          (Defeq.quotLiftDF hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂))
    | @quotInd _ _ _ _ vα vr vβ vf va _ _ _ _ _
        hlu hl hα hr hβ hf ha =>
      dsimp only at hq
      cases hqα : quote kE ℓ fuel n vα with | none => rw [hqα] at hq; cases hq | some qα =>
      rw [hqα, Option.bind_some] at hq
      cases hqr : quote kE ℓ fuel n vr with | none => rw [hqr] at hq; cases hq | some qr =>
      rw [hqr, Option.bind_some] at hq
      cases hqβ : quote kE ℓ fuel n vβ with | none => rw [hqβ] at hq; cases hq | some qβ =>
      rw [hqβ, Option.bind_some] at hq
      cases hqf : quote kE ℓ fuel n vf with | none => rw [hqf] at hq; cases hq | some qf =>
      rw [hqf, Option.bind_some] at hq
      cases hqa : quote kE ℓ fuel n va with | none => rw [hqa] at hq; cases hq | some qa =>
      rw [hqa, Option.bind_some, Option.bind_some] at hq
      have ⟨_, _, _, _, _, hα0, hr0, hβ0, hf0, ha0, _, _⟩ := Defeq.quotInd_prem hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hΓ hα ⟨_, hα0.right⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hΓ hr ⟨_, hr0.right⟩ hqr
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.quote hΓ hβ ⟨_, hβ0.right⟩ hqβ
      obtain ⟨rf, hrf, hdeff⟩ := ih.quote hΓ hf ⟨_, hf0.right⟩ hqf
      obtain ⟨ra, hra, hdefa⟩ := ih.quote hΓ ha ⟨_, ha0.right⟩ hqa
      refine hfinish (.quotInd hlu hl hrα hrr hrβ hrf hra) (fun Th hTh => ?_) hq
      have ⟨_, _, _, _, _, hα₁, hr₁, hβ₁, hf₁, ha₁, hres₁, hTh_inv⟩ := Defeq.quotInd_prem hTh
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
      have hf₂ := hf₁.trans (hdeff _ hf₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      have ⟨_, hm⟩ := hβ₁.regular
      have ⟨⟨_, hq'⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
      have hres₂ : E[Γ] ⊢ .app _ _ ≡ .app rβ ra : .prop :=
        .appDF hq' hp hβ₂ ha₂ (hp.inst_congr ha₂)
      exact hTh_inv.symm.conv
        ((Defeq.quotIndDF hα₁ hr₁ hβ₁ hf₁ ha₁ hres₁).symm.trans
          (Defeq.quotIndDF hα₂ hr₂ hβ₂ hf₂ ha₂ hres₂))

/-! ### Step 8: `checkTele_sound` and `infer_step` -/

private theorem ctx_entry_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b p : Nat}
    (Δ : Ctx ζ ℓ₁ a b) (ls : Param ℓ₁ → Level ℓ₂) (ha : a ≤ p) (hb : p < b) :
    Ctx.entry (InstLevel.inst ls Δ) ha hb = (Δ.entry ha hb).instL ls := by
  induction Δ with
  | nil => omega
  | @snoc m Δ t ih =>
    change Ctx.entry (Tele.snoc (InstLevel.inst ls Δ) (t.instL ls)) ha hb = _
    simp only [Ctx.entry]
    by_cases hp : p = m
    · subst hp; simp
    · simp only [hp, ↓reduceDIte]
      exact ih (by omega)

private theorem ordinaryTeleAux_entry {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (ctor : Ctor ζ ι s csig)
    (count : Nat) (hcount : count ≤ csig.nfields) (j : Nat) (hj : j < count) :
    (ctor.ordinaryTeleAux count hcount).entry (Nat.le_add_right ι.nparams j) (by omega) =
      (ctor.ordinary ⟨j, by omega⟩).type := by
  induction count with
  | zero => omega
  | succ k ih =>
    simp only [Ctor.ordinaryTeleAux, Ctx.entry]
    by_cases hjk : ι.nparams + j = ι.nparams + k
    · have hjeq : j = k := by omega
      subst hjeq
      simp
    · have hne : ι.nparams + j ≠ ι.nparams + k := hjk
      simp only [hne, ↓reduceDIte]
      exact ih (by omega) (by omega)

private theorem envRep_append_prefix {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ a m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {initVals : List Val} {out : Array Val}
    {rls : Fin ℓ₀ → RawLevel ℓ} {σ₀ : Subst ζ ℓ a n} {rs : Fin m → Expr ζ ℓ n}
    (hinit : EnvRep E Γ (VEnv.mk fls initVals) rls σ₀)
    (houtSz : out.size = m)
    (hrs : ∀ i : Fin m, Val.Rep E Γ (out[i.val]'(houtSz.symm ▸ i.isLt)) (rs i))
    (k : Nat) (hk : k ≤ m) :
    EnvRep E Γ (VEnv.mk fls ((out.extract 0 k).toList.reverse ++ initVals)) rls
      (Fin.append σ₀ fun j : Fin k => rs ⟨j.val, by omega⟩) := by
  cases hinit with | mk hls hdls hvs hdvs =>
  have hextSz : (out.extract 0 k).size = k := by
    simp [houtSz, Nat.min_eq_left hk]
  have hrevLen : (out.extract 0 k).toList.reverse.length = k := by
    simp only [List.length_reverse, Array.length_toList, hextSz]
  refine .mk hls hdls (by simp only [List.length_append, hrevLen, hvs]; omega) fun idx hidx => ?_
  by_cases hlt : idx < k
  · have hleft : ((out.extract 0 k).toList.reverse ++ initVals)[idx]'(by simp only [List.length_append, hrevLen, hvs]; omega) =
        (out.extract 0 k).toList.reverse[idx]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hleft, List.getElem_reverse]
    simp only [Array.length_toList, hextSz, Array.getElem_toList, Array.getElem_extract, Nat.zero_add]
    have hfin : (⟨a + k - 1 - idx, by omega⟩ : Var (a + k)) =
        Fin.natAdd a ⟨k - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin, Fin.append_right]
    exact hrs ⟨k - 1 - idx, by omega⟩
  · have hright : ((out.extract 0 k).toList.reverse ++ initVals)[idx]'(by simp only [List.length_append, hrevLen, hvs]; omega) =
        initVals[idx - k]'(by omega) := by
      have h1 := List.getElem_append_right (as := (out.extract 0 k).toList.reverse) (bs := initVals)
        (i := idx) (h₁ := by omega) (h₂ := by simp only [List.length_append, hrevLen, hvs]; omega)
      simpa only [hrevLen] using h1
    rw [hright]
    have hfin : (⟨a + k - 1 - idx, by omega⟩ : Var (a + k)) =
        Fin.castAdd k ⟨a - 1 - (idx - k), by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin, Fin.append_left]
    exact hdvs (idx - k) (by omega)

private theorem checkTele_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n ℓρ kρ ℓ₀ a m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {lsρ : Fin ℓρ → RawLevel ℓ} {σρ : Subst ζ ℓ kρ n}
    {Δ₀ : Ctx ζ ℓ₀ 0 a} {Δ : Ctx ζ ℓ₀ a (a + m)} {P : Level ℓ₀ → Prop}
    {fls : Array FLevel} {initVals : List Val} {rls : Fin ℓ₀ → RawLevel ℓ} {σ₀ : Subst ζ ℓ a n}
    {tele args : Array KExpr} {out : Array Val}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ lsρ σρ) (hσρ : EnvTyped E Γ σρ)
    (hΔ : TeleWF E P Δ₀ Δ)
    (hinit : EnvRep E Γ (VEnv.mk fls initVals) rls σ₀)
    (hσ₀wf : E[Γ] ⊢ σ₀ ⊣ Ctx.instL (fun j => ⟦rls j⟧) Δ₀)
    (htele : KTele.Denotes E ℓ₀ a (a + m) tele Δ)
    (hcheck : checkTeleM (infer kE ℓ fuel n · ρ) (eval kE ℓ fuel · ρ)
      (eval kE ℓ fuel) (conv kE ℓ fuel n) fls initVals tele args = some out) :
    args.size = m ∧ out.size = m ∧
      ∃ (es' : Fin m → Expr ζ ℓρ kρ) (rs : Fin m → Expr ζ ℓ n),
        (∀ i : Fin m, KExpr.Denotes E ℓρ kρ (args[i.val]'(by have := (checkTeleM_eq_some hcheck).1; have := htele.size; omega)) (es' i)) ∧
        (∀ i : Fin m, Val.Rep E Γ (out[i.val]'(by have := (checkTeleM_eq_some hcheck).2.1; have := htele.size; omega)) (rs i)) ∧
        ∀ i : Fin m,
          E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
            ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
              (Fin.append σ₀ fun prev : Fin i.val =>
                ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) := by
  obtain ⟨hteleArgs, houtTele, hstep⟩ := checkTeleM_eq_some hcheck
  have hteleSz : tele.size = m := by have := htele.size; omega
  have hargsSz : args.size = m := by omega
  have houtSz : out.size = m := by omega
  -- Extract raw inference & evaluation for every slot `i : Fin m`
  have hraw : ∀ i : Fin m,
      ∃ (e' : Expr ζ ℓρ kρ) (r : Expr ζ ℓ n) (Targ : Expr ζ ℓ n) (tArg tExp : Val),
        KExpr.Denotes E ℓρ kρ (args[i.val]'(hargsSz.symm ▸ i.isLt)) e' ∧
        Val.Rep E Γ (out[i.val]'(houtSz.symm ▸ i.isLt)) r ∧
        Val.Rep E Γ tArg Targ ∧
        E[Γ] ⊢ (e'.instL fun j => ⟦lsρ j⟧).subst σρ : Targ ∧
        (∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦lsρ j⟧).subst σρ : T →
          E[Γ] ⊢ (e'.instL fun j => ⟦lsρ j⟧).subst σρ ≡ r : T) ∧
        eval kE ℓ fuel (tele[i.val]'(hteleSz.symm ▸ i.isLt))
          (VEnv.mk fls ((out.extract 0 i.val).toList.reverse ++ initVals)) = some tExp ∧
        conv kE ℓ fuel n tArg tExp = true := by
    intro i
    obtain ⟨tArg, tExp, hinf_i, hevExp_i, hconv_i, hevArg_i⟩ :=
      hstep i.val (hteleSz.symm ▸ i.isLt) (hargsSz.symm ▸ i.isLt) (houtSz.symm ▸ i.isLt)
    obtain ⟨e', Targ, hden_i, htArg_rep, hargTy⟩ := ih.infer hΓ hρ hσρ hinf_i
    obtain ⟨r, hr, hdef_i⟩ := ih.eval hΓ hden_i hρ hevArg_i
    exact ⟨e', r, Targ, tArg, tExp, hden_i, hr, htArg_rep, hargTy, hdef_i, hevExp_i, hconv_i⟩
  choose es' rs Targs tArgs tExps hden hrs htArgRep hargTy hargDef hevExp hconv using hraw
  have hΔ' : TeleWF E (fun _ : Level ℓ => True) (Δ₀{fun j => ⟦rls j⟧}) (Δ{fun j => ⟦rls j⟧}) :=
    hΔ.instLevel (Q := fun _ => True) (fun j => ⟦rls j⟧) fun _ => trivial
  suffices hind : ∀ (k : Nat) (_ : k ≤ m) (i : Fin m), i.val < k →
      E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
        ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
          (Fin.append σ₀ fun prev : Fin i.val =>
            ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) by
    exact ⟨hargsSz, houtSz, es', rs, hden, hrs, fun i => hind m (Nat.le_refl m) i i.isLt⟩
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ihk =>
    intro hk i hi
    by_cases hik : i.val < k
    · exact ihk (by omega) i hik
    · have hieq : i.val = k := by omega
      have hprev : ∀ q : Fin m, q < i →
          E[Γ] ⊢ ((es' q).instL fun j => ⟦lsρ j⟧).subst σρ :
            (Ctx.entry (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) Δ) (Nat.le_add_right a q.val) (Nat.add_lt_add_left q.isLt a)).subst
              (Fin.append σ₀ fun prev : Fin q.val =>
                ((es' (prev.castLE q.isLt.le)).instL fun j => ⟦lsρ j⟧).subst σρ) := by
        intro q hq
        rw [ctx_entry_instL]
        exact (ihk (by omega) q (Nat.lt_of_lt_of_eq (Fin.lt_def.mp hq) hieq)).left
      have ⟨u, hΔi_ty⟩ := TeleWF.entry_isType hΔ' i hσ₀wf hprev
      rw [ctx_entry_instL] at hΔi_ty
      have hsubCongr : E[Γ] ⊢
          ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
            (Fin.append σ₀ fun prev : Fin i.val =>
              ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) ≡
          ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
            (Fin.append σ₀ fun prev : Fin i.val => rs ⟨prev.val, by omega⟩) : .sort u := by
        apply Defeq.subst_congr_or_eq hE hΓ _ hΔi_ty
        intro v
        cases v using Fin.addCases with
        | left p => exact .inl (by simp)
        | right q =>
          have hqlt : q.val < i.val := q.isLt
          exact .inr ⟨_, by simpa [Fin.castLE] using ihk (by omega) ⟨q.val, by omega⟩ (by dsimp; omega)⟩
      have hteleEnv := envRep_append_prefix hinit houtSz hrs i.val (Nat.le_of_lt i.isLt)
      have hteleDen := htele.entries i.val (by omega)
      obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hΓ hteleDen hteleEnv (hevExp i)
      have hExpEq := hdefExp (.sort u) hsubCongr.right
      have ⟨_, hTargSort⟩ := (hargTy i).regular
      have hconvEq := ih.conv hΓ (htArgRep i) hrExp hTargSort hExpEq.right (hconv i)
      have hargTy_Δ : E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ :
          ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
            (Fin.append σ₀ fun prev : Fin i.val =>
              ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) :=
        ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans (.ofDefEq hsubCongr.symm))).conv (hargTy i)
      exact hargDef i _ hargTy_Δ

private theorem checkTele_sound_zero {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n ℓρ kρ ℓ₀ m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {lsρ : Fin ℓρ → RawLevel ℓ} {σρ : Subst ζ ℓ kρ n}
    {Δ : Ctx ζ ℓ₀ 0 m} {P : Level ℓ₀ → Prop}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {tele args : Array KExpr} {out : Array Val}
    (hE : EnvWF E) (ih : FuelSound kE E ℓ fuel) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ lsρ σρ) (hσρ : EnvTyped E Γ σρ)
    (hΔ : TeleWF E P .nil Δ)
    (hinit : EnvRep E Γ (VEnv.mk fls []) rls Fin.elim0)
    (htele : KTele.Denotes E ℓ₀ 0 m tele Δ)
    (hcheck : checkTeleM (infer kE ℓ fuel n · ρ) (eval kE ℓ fuel · ρ)
      (eval kE ℓ fuel) (conv kE ℓ fuel n) fls [] tele args = some out) :
    args.size = m ∧ out.size = m ∧
      ∃ (es' : Fin m → Expr ζ ℓρ kρ) (rs : Fin m → Expr ζ ℓ n),
        (∀ i : Fin m, KExpr.Denotes E ℓρ kρ (args[i.val]'(by have := (checkTeleM_eq_some hcheck).1; have := htele.size; omega)) (es' i)) ∧
        (∀ i : Fin m, Val.Rep E Γ (out[i.val]'(by have := (checkTeleM_eq_some hcheck).2.1; have := htele.size; omega)) (rs i)) ∧
        ∀ i : Fin m,
          E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
            ((Δ.entry (Nat.zero_le i.val) i.isLt).instL fun j => ⟦rls j⟧).subst
              (fun prev : Fin i.val =>
                ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) := by
  have haux : ∀ (b : Nat) (hb : 0 + m = b) (Δ : Ctx ζ ℓ₀ 0 b)
      (hΔ : TeleWF E P .nil Δ) (htele' : KTele.Denotes E ℓ₀ 0 b tele Δ),
      args.size = m ∧ out.size = m ∧
        ∃ (es' : Fin m → Expr ζ ℓρ kρ) (rs : Fin m → Expr ζ ℓ n),
          (∀ i : Fin m, KExpr.Denotes E ℓρ kρ (args[i.val]'(by have := (checkTeleM_eq_some hcheck).1; have := htele'.size; omega)) (es' i)) ∧
          (∀ i : Fin m, Val.Rep E Γ (out[i.val]'(by have := (checkTeleM_eq_some hcheck).2.1; have := htele'.size; omega)) (rs i)) ∧
          ∀ i : Fin m,
            E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
              ((Δ.entry (Nat.zero_le i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
                (fun prev : Fin i.val =>
                  ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) := by
    rintro _ rfl Δ hΔ htele'
    have hσ₀ : E[Γ] ⊢ (Fin.elim0 : Subst ζ ℓ 0 n) ⊣ Ctx.instL (fun j => ⟦rls j⟧) (.nil : Ctx ζ ℓ₀ 0 0) :=
      fun v => v.elim0
    obtain ⟨h1, h2, es', rs, hd, hr, heq⟩ := checkTele_sound hE ih hΓ hρ hσρ hΔ hinit hσ₀ htele' hcheck
    refine ⟨h1, h2, es', rs, hd, hr, fun i => ?_⟩
    have hi := heq i
    have hcast : ∀ {a b : Nat} (hab : a = b) (e₁ : Expr ζ ℓ a) (e₂ : Expr ζ ℓ b)
        (σ₁ : Subst ζ ℓ a n) (σ₂ : Subst ζ ℓ b n),
        e₁ ≍ e₂ → (∀ (v₁ : Fin a) (v₂ : Fin b), v₁.val = v₂.val → σ₁ v₁ = σ₂ v₂) →
        e₁.subst σ₁ = e₂.subst σ₂ := by
      rintro _ _ rfl e₁ e₂ σ₁ σ₂ he hσ
      cases eq_of_heq he
      congr 1; funext v; exact hσ v v rfl
    have hEntryHeq : ∀ (p₁ p₂ : Nat) (hp : p₁ = p₂) (h1 : 0 ≤ p₁) (h2 : p₁ < 0 + m)
        (h3 : 0 ≤ p₂) (h4 : p₂ < 0 + m),
        ((Δ.entry h1 h2).instL fun j => ⟦rls j⟧) ≍ ((Δ.entry h3 h4).instL fun j => ⟦rls j⟧) := by
      rintro _ _ rfl _ _ _ _; rfl
    have heqTy :
        ((Δ.entry (Nat.le_add_right 0 i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
          (Fin.append Fin.elim0 fun prev : Fin i.val =>
            ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) =
        ((Δ.entry (Nat.zero_le i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
          (fun prev : Fin i.val =>
            ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) :=
      hcast (Nat.zero_add i.val) _ _ _ _
        (hEntryHeq (0 + i.val) i.val (Nat.zero_add i.val) _ _ _ _)
        (fun v₁ v₂ hv => by
          cases v₁ using Fin.addCases with
          | left z => exact z.elim0
          | right q =>
            have hq : q.val = v₂.val := by simpa using hv
            simp [hq])
    rw [heqTy] at hi
    exact hi
  exact haux m (Nat.zero_add m) Δ hΔ htele

private theorem ctx_entry_eq_proj {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (i : Fin k) :
    Δ.entry (Nat.le_add_right a i.val) (Nat.add_lt_add_left i.isLt a) = Δ.proj i := by
  induction i using Fin.lastInduction with
  | last => cases Δ with | snoc _ _ => simp [Ctx.entry_snoc_self, Ctx.proj_last]
  | cast f ih =>
    cases Δ with
    | snoc _ _ =>
      simp [Ctx.entry_snoc_of_lt _ _ _ _ (Nat.add_lt_add_left f.isLt a), Ctx.proj_castSucc, ih]

private theorem envRep_init_params {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {vps : Array Val}
    {rls : Fin ℓ₀ → RawLevel ℓ} {rps : Fin m → Expr ζ ℓ n}
    (hinit0 : EnvRep E Γ (VEnv.mk fls []) rls Fin.elim0)
    (hvpsSz : vps.size = m)
    (hrps : ∀ p : Fin m, Val.Rep E Γ (vps[p.val]'(hvpsSz.symm ▸ p.isLt)) (rps p)) :
    EnvRep E Γ (VEnv.mk fls vps.toList.reverse) rls rps := by
  cases hinit0 with | mk hls hdls _ _ =>
  refine .mk hls hdls (by simp [hvpsSz]) fun idx hidx => ?_
  rw [List.getElem_reverse]
  simp only [Array.length_toList, hvpsSz, Array.getElem_toList]
  exact hrps ⟨m - 1 - idx, by omega⟩

set_option maxHeartbeats 800000 in
private theorem infer_step {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE E ℓ fuel) :
    ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
      {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val},
      E[Γ] ⊢ ok →
      EnvRep E Γ ρ ls σ →
      EnvTyped E Γ σ →
      infer kE ℓ (fuel + 1) n e ρ = some vt →
      ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
        KExpr.Denotes E ℓ₀ k e e' ∧
        Val.Rep E Γ vt T ∧
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
  intro n ℓ₀ k Γ e ρ ls σ vt hΓ hρ hσ hinf
  cases hρ with | @mk flsρ vsρ _ _ _ _ hρls hdρls hρvs hdρvs =>
  have hρ' : EnvRep E Γ (VEnv.mk flsρ vsρ) ls σ := .mk hρls hdρls hρvs hdρvs
  cases e with
  | bvar idx =>
    simp only [infer, VEnv.values, Bind.bind] at hinf
    cases hv : vsρ[idx]? with
    | none => rw [hv] at hinf; cases hinf
    | some v =>
      rw [hv, Option.bind_some] at hinf
      have hlt : idx < k := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hv; cases hv
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv
      subst hv
      have hrep := hdρvs idx hlt
      obtain ⟨T, hT, hty⟩ := ih.inferVal hΓ hrep (hσ ⟨k - 1 - idx, by omega⟩) hinf
      exact ⟨.var ⟨k - 1 - idx, by omega⟩, T, .bvar hlt, hT, by simpa [Expr.instL, Expr.subst] using hty⟩
  | sort fl =>
    simp only [infer, VEnv.levels, Bind.bind, guard, pure] at hinf
    by_cases hv : checkLevelValid flsρ.size fl = true
    · simp only [hv, ↓reduceIte, Option.bind_some, Option.some.injEq] at hinf
      subst hinf
      rw [hρls] at hv
      obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
      refine ⟨.sort ⟦rl⟧, .sort ⟦(rl.inst ls).succ⟧, .sort hrl,
        .sort (.succ (hrl.inst hρls hdρls)), ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk]
      exact Defeq.sortDF
    · simp only [Bool.not_eq_true] at hv; simp [hv] at hinf
  | const pos fls =>
    simp only [infer, VEnv.levels, Bind.bind] at hinf
    cases hgc : getConstType kE pos with
    | none => rw [hgc] at hinf; cases hinf
    | some p =>
      cases p with | mk nlevels ty =>
      rw [hgc, Option.bind_some] at hinf
      by_cases hv : (fls.size == nlevels && checkLevelsValid flsρ.size fls) = true
      · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨hflsSz, hflsVal⟩ := hv
        rw [hρls] at hflsVal
        obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
        obtain ⟨kind, η, hlu, htyDen⟩ := hkE.getConst hgc
        have hρc : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
          .mk (by simp [hflsSz]) (envRep_inst_levels hflsSz hdrls hρls hdρls) rfl (fun _ hi => absurd hi (by omega))
        obtain ⟨r, hr, hdefr⟩ := ih.eval hΓ htyDen hρc hinf
        have hwf := hE.constEntryWF η
        have ⟨u, hct⟩ := hwf.constType (Γ := Γ) (fun j => ⟦(rls j).inst ls⟧)
        have hsub : ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.elim0 : Subst ζ ℓ 0 n) =
            ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧).wkClosed :=
          Expr.subst_closed (n := n) _ (Fin.elim0 : Subst ζ ℓ 0 n)
        have hct_eq := hsub ▸ hdefr _ (hsub.symm ▸ hct)
        refine ⟨.const η (fun j => ⟦rls j⟧), r, .const hlu hflsSz hdrls, hr, ?_⟩
        simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
        exact (TypeEq.ofDefEq hct_eq).conv (Defeq.constDF hct)
      · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
  | ind pos s fls ps is =>
    simp only [infer, VEnv.levels] at hinf
    cases hkI : kE[pos]? with
    | none => simp [hkI] at hinf
    | some ent =>
      simp only [hkI] at hinf
      cases ent with
      | «inductive» kI =>
        simp only [Bind.bind] at hinf
        by_cases hv : (fls.size == kI.nlevels && checkLevelsValid flsρ.size fls) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          rw [hρls] at hflsVal
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
          have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hden.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          cases hidx : kI.indices[s]? with
          | none => rw [hidx] at hinf; cases hinf
          | some idxTele =>
            rw [hidx, Option.bind_some] at hinf
            have hs : s < ι.nsorts := by
              have : s < kI.indices.size := by
                by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
              rw [hden.indicesSize] at this; exact this
            rw [Array.getElem?_eq_getElem (by rw [hden.indicesSize]; exact hs), Option.some.injEq] at hidx
            subst hidx
            cases hvps : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) [] kI.params ps with
            | none => rw [hvps] at hinf; cases hinf
            | some vps =>
              rw [hvps, Option.bind_some] at hinf
              cases hvis : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                  (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) vps.toList.reverse
                  (kI.indices[s]'(by rw [hden.indicesSize]; exact hs)) is with
              | none => rw [hvis] at hinf; cases hinf
              | some vis =>
                rw [hvis, Option.bind_some, Option.some.injEq] at hinf; subst hinf
                have hB := hE.inductiveWF η
                have hls' : ∀ j : Fin ι.nlevels,
                    FLevel.Denotes ((fls.map (·.inst flsρ))[j.val]'(by simp [hflsSz'])) ((rls j).inst ls) :=
                  envRep_inst_levels hflsSz' hdrls hρls hdρls
                have hinit0 : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
                  .mk (by simp [hflsSz']) hls' rfl (fun _ hi => absurd hi (by omega))
                obtain ⟨hpsSz, hvpsSz, ps', rps, hdps, hrps, hpsEq⟩ :=
                  checkTele_sound_zero hE ih hΓ hρ' hσ hB.params hinit0 hden.params hvps
                have hps_arg : ∀ p : Fin ι.nparams,
                    E[Γ] ⊢ ((ps' p).instL fun j => ⟦ls j⟧).subst σ ≡ rps p :
                      (E.get η).block.paramType (fun j => ⟦(rls j).inst ls⟧)
                        (fun q => ((ps' q).instL fun j => ⟦ls j⟧).subst σ) p :=
                  fun p => hpsEq p
                have hrps_wf : E[Γ] ⊢ rps ⊣ (E.get η).block.params{fun j => ⟦(rls j).inst ls⟧} :=
                  (Inductive.paramSubstEq (fun p => hB.paramType_conv p hps_arg)).left
                have hinitPs : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)
                    (fun j => (rls j).inst ls) rps :=
                  envRep_init_params hinit0 hvpsSz hrps
                obtain ⟨hisSz, _, is', ris, hdis, _, hisEq⟩ :=
                  checkTele_sound hE ih hΓ hρ' hσ (hB.indices ⟨s, hs⟩) hinitPs hrps_wf (hden.indices ⟨s, hs⟩) hvis
                have his_arg : ∀ i : Fin (ι.nindices ⟨s, hs⟩),
                    E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ :
                      (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩
                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                        (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i := by
                  intro i
                  have hi := (hisEq i).left
                  have ⟨u, hty⟩ := hi.regular
                  have hcongr : E[Γ] ⊢
                      ((((E.get η).block.indices ⟨s, hs⟩).entry (Nat.le_add_right ι.nparams i.val) (by omega)).instL fun j => ⟦(rls j).inst ls⟧).subst
                        (Fin.append rps fun prev : Fin i.val =>
                          ((is' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                      (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩
                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                        (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i : .sort u := by
                    unfold Inductive.indexType
                    rw [← ctx_entry_eq_proj ((E.get η).block.indices ⟨s, hs⟩) i]
                    refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
                    intro v
                    cases v using Fin.addCases with
                    | left p => exact .inr ⟨_, by simpa [Fin.append_left] using (hps_arg p).symm⟩
                    | right q => exact .inl (by simp [Fin.append_right, Fin.castLE])
                  exact (TypeEq.ofDefEq hcongr).conv hi
                obtain ⟨rlI, hrlI, heqI⟩ := hden.level
                have hrlI_inst : FLevel.Denotes (kI.level.inst (fls.map (·.inst flsρ))) (rlI.inst fun j => (rls j).inst ls) :=
                  hrlI.inst (by simp [hflsSz']) hls'
                refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
                  .sort ⟦rlI.inst fun j => (rls j).inst ls⟧,
                  .ind hs hlu hflsSz' hdrls hpsSz hdps hisSz hdis,
                  .sort hrlI_inst, ?_⟩
                simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
                have hlvEq : (E.get η).block.level{fun j => (⟦(rls j).inst ls⟧ : Level ℓ)} =
                    (⟦rlI.inst fun j => (rls j).inst ls⟧ : Level ℓ) := by
                  rw [← heqI]; exact level_inst_mk _ rlI
                rw [← hlvEq]
                exact Defeq.indDF (fun p => (hps_arg p).left) his_arg
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
      | _ => simp at hinf
  | ctor pos s c fls ps fds recFds =>
    simp only [infer, VEnv.levels] at hinf
    cases hkI : kE[pos]? with
    | none => simp [hkI] at hinf
    | some ent =>
      simp only [hkI] at hinf
      cases ent with
      | «inductive» kI =>
        simp only [Bind.bind] at hinf
        by_cases hv : (fls.size == kI.nlevels && checkLevelsValid flsρ.size fls) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          rw [hρls] at hflsVal
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
          have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hden.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          cases hkc : kI.ctors[s]?.bind (·[c]?) with
          | none => rw [hkc] at hinf; cases hinf
          | some kc =>
            rw [hkc, Option.bind_some] at hinf
            have hs : s < ι.nsorts := by
              by_contra hge
              have hnone : kI.ctors[s]? = none := Array.getElem?_eq_none (by rw [hden.ctorsSize]; omega)
              simp [hnone] at hkc
            have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
            rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some] at hkc
            have hc : c < ι.nctors ⟨s, hs⟩ := by
              by_contra hge
              have hnone : kI.ctors[s][c]? = none := Array.getElem?_eq_none (by rw [hden.ctorsRow ⟨s, hs⟩]; omega)
              simp [hnone] at hkc
            have hc_lt : c < kI.ctors[s].size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
            rw [Array.getElem?_eq_getElem hc_lt, Option.some.injEq] at hkc
            subst hkc
            have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
            cases hvps : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) [] kI.params ps with
            | none => rw [hvps] at hinf; cases hinf
            | some vps =>
              rw [hvps, Option.bind_some] at hinf
              cases hvfds : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                  (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) vps.toList.reverse
                  (kI.ctors[s][c].ordinary.map (·.type)) fds with
              | none => rw [hvfds] at hinf; cases hinf
              | some vfds =>
                rw [hvfds, Option.bind_some] at hinf
                by_cases hrecSz_b : (recFds.size == kI.ctors[s][c].recursive.size) = true
                · simp only [hrecSz_b, ↓reduceIte, Option.bind_some] at hinf
                  simp only [beq_iff_eq] at hrecSz_b
                  have hrecSz : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hrecSz_b.trans hcden.recursiveSize
                  rw [Option.bind_eq_some_iff] at hinf; obtain ⟨_, hcheckRec, hinf⟩ := hinf
                  cases hvis : kI.ctors[s][c].targetIndices.mapM
                      (eval kE ℓ fuel · (VEnv.mk (fls.map (·.inst flsρ)) (vfds.toList.reverse ++ vps.toList.reverse))) with
                  | none => rw [hvis] at hinf; cases hinf
                  | some vis =>
                      rw [hvis, Option.bind_some, Option.some.injEq] at hinf; subst hinf
                      have hB := hE.inductiveWF η
                      have hls' : ∀ j : Fin ι.nlevels,
                          FLevel.Denotes ((fls.map (·.inst flsρ))[j.val]'(by simp [hflsSz'])) ((rls j).inst ls) :=
                        envRep_inst_levels hflsSz' hdrls hρls hdρls
                      have hinit0 : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
                        .mk (by simp [hflsSz']) hls' rfl (fun _ hi => absurd hi (by omega))
                      obtain ⟨hpsSz, hvpsSz, ps', rps, hdps, hrps, hpsEq⟩ :=
                        checkTele_sound_zero hE ih hΓ hρ' hσ hB.params hinit0 hden.params hvps
                      have hps_arg : ∀ p : Fin ι.nparams,
                          E[Γ] ⊢ ((ps' p).instL fun j => ⟦ls j⟧).subst σ ≡ rps p :
                            (E.get η).block.paramType (fun j => ⟦(rls j).inst ls⟧)
                              (fun q => ((ps' q).instL fun j => ⟦ls j⟧).subst σ) p :=
                        fun p => hpsEq p
                      have hrps_wf : E[Γ] ⊢ rps ⊣ (E.get η).block.params{fun j => ⟦(rls j).inst ls⟧} :=
                        (Inductive.paramSubstEq (fun p => hB.paramType_conv p hps_arg)).left
                      have hinitPs : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)
                          (fun j => (rls j).inst ls) rps :=
                        envRep_init_params hinit0 hvpsSz hrps
                      have hordDen : KTele.Denotes E ι.nlevels ι.nparams (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
                          (kI.ctors[s][c].ordinary.map (·.type))
                          (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryTeleAux (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields le_rfl) :=
                        ⟨by simp [hcden.ordinarySize], fun j hj => by
                          simp only [Array.getElem_map]
                          rw [ordinaryTeleAux_entry _ _ _ j (by omega)]
                          exact (hcden.ordinary ⟨j, by omega⟩).type⟩
                      obtain ⟨hfdsSz, hvfdsSz, fds', rfds, hdfds, hrfds, hfdsEq⟩ :=
                        checkTele_sound hE ih hΓ hρ' hσ
                          (hB.ordinaryTeleAux ⟨s, hs⟩ ⟨c, hc⟩ (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields le_rfl)
                          hinitPs hrps_wf hordDen hvfds
                      have hfds_arg : ∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields,
                          E[Γ] ⊢ ((fds' f).instL fun j => ⟦ls j⟧).subst σ ≡ rfds f :
                            ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary f).type.instL fun j => ⟦(rls j).inst ls⟧).subst
                              (Fin.append (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) fun prev : Fin f.val =>
                                ((fds' (prev.castLE f.isLt.le)).instL fun j => ⟦ls j⟧).subst σ) := by
                        intro f
                        have hf := hfdsEq f
                        rw [ordinaryTeleAux_entry _ _ _ f.val f.isLt] at hf
                        have ⟨u, hty⟩ := hf.regular
                        have hcongr : E[Γ] ⊢
                            ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary f).type.instL fun j => ⟦(rls j).inst ls⟧).subst
                              (Fin.append rps fun prev : Fin f.val =>
                                ((fds' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                            ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary f).type.instL fun j => ⟦(rls j).inst ls⟧).subst
                              (Fin.append (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) fun prev : Fin f.val =>
                                ((fds' (prev.castLE f.isLt.le)).instL fun j => ⟦ls j⟧).subst σ) : .sort u := by
                          refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
                          intro v
                          cases v using Fin.addCases with
                          | left p => exact .inr ⟨_, by simpa [Fin.append_left] using (hps_arg p).symm⟩
                          | right q => exact .inl (by simp [Fin.append_right, Fin.castLE])
                        exact (TypeEq.ofDefEq hcongr).conv hf
                      have hrfEnv : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) (vfds.toList.reverse ++ vps.toList.reverse))
                          (fun j => (rls j).inst ls) (Fin.append rps rfds) := by
                        have h1 := envRep_append_prefix hinitPs hvfdsSz hrfds _ (Nat.le_refl _)
                        have heq : vfds.extract 0 (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields = vfds := by
                          apply Array.ext
                          · simp [hvfdsSz]
                          · intro j _ _; simp
                        simpa [heq] using h1
                      -- Check all recursive fields
                      obtain ⟨hrecOutSz, hrecGet⟩ := array_mapM_eq_some hcheckRec
                      have hallRec : ∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields,
                          ∃ e' : Expr ζ ℓ₀ k,
                            KExpr.Denotes E ℓ₀ k (recFds[f.val]'(hrecSz.symm ▸ f.isLt)) e' ∧
                            E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ :
                              (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                                (E.get η).block η (fun j => ⟦(rls j).inst ls⟧)
                                (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                (Fin.append (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                  (fun g => ((fds' g).instL fun j => ⟦ls j⟧).subst σ)) := by
                        intro f
                        have hf_lt : f.val < kI.ctors[s][c].recursive.size := by rw [hcden.recursiveSize]; exact f.isLt
                        have hstep_f := hrecGet f.val (by rw [Array.size_ofFn]; exact hf_lt)
                          (by rw [hrecOutSz, Array.size_ofFn]; exact hf_lt)
                        simp only [Array.getElem_ofFn,
                          Array.getElem?_eq_getElem (show f.val < recFds.size by rw [hrecSz]; exact f.isLt),
                          Option.bind_some] at hstep_f
                        cases htArg : infer kE ℓ fuel n (recFds[f.val]'(hrecSz.symm ▸ f.isLt)) (VEnv.mk flsρ vsρ) with
                        | none => rw [htArg] at hstep_f; cases hstep_f
                        | some tArg =>
                          rw [htArg, Option.bind_some] at hstep_f
                          rw [Option.bind_eq_some_iff] at hstep_f
                          obtain ⟨tExp, htExp, hstep_f⟩ := hstep_f
                          by_cases hcf : conv kE ℓ fuel n tArg tExp = true
                          · obtain ⟨rfE', hrfDen, hrfEq⟩ := kRecFieldTypeExpr_spec hlu hden f
                              (fun j => ⟦(rls j).inst ls⟧) rps rfds
                            have hrfDen' : KExpr.Denotes E ι.nlevels _
                                (kRecFieldTypeExpr pos kI kI.ctors[s][c].ordinary.size kI.ctors[s][c].recursive[f.val]) rfE' := by
                              simpa [hcden.ordinarySize] using hrfDen
                            obtain ⟨e', Targ, heDen, htArgRep, heTy⟩ := ih.infer hΓ hρ' hσ htArg
                            obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hΓ hrfDen' hrfEnv htExp
                            have ⟨u, hrfCongr⟩ := hB.recursiveFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f hps_arg hfds_arg
                            have hExpEq := hdefExp (.sort u) (hrfEq.symm ▸ hrfCongr.right)
                            have ⟨_, hTargSort⟩ := heTy.regular
                            have hconvEq := ih.conv hΓ htArgRep hrExp hTargSort hExpEq.right hcf
                            refine ⟨e', heDen, ?_⟩
                            have hty := ((TypeEq.ofDefEq hconvEq).trans
                              ((TypeEq.ofDefEq hExpEq.symm).trans (.ofDefEq (hrfEq ▸ hrfCongr.symm)))).conv heTy
                            rwa [Ctor.recursiveFieldExpr_eq] at hty
                          · simp only [Bool.not_eq_true] at hcf; simp [hcf] at hstep_f
                      choose recFds' hdrec hrecTy using hallRec
                      obtain ⟨hvisSz, ris, hris, hdefis⟩ := eval_array_sound ih hΓ hcden.targetSize
                        hcden.targetIndices hrfEnv hvis
                      have hctorTy : E[Γ] ⊢ .ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦(rls j).inst ls⟧)
                          (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                          (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)
                          (fun f => ((recFds' f).instL fun j => ⟦ls j⟧).subst σ) :
                          .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧)
                            (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                            (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                              (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                              (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)) :=
                        Defeq.ctorDF (fun p => (hps_arg p).left) (fun f => (hfds_arg f).left) hrecTy
                          (fun f => hB.ordinaryFieldExpr ⟨s, hs⟩ ⟨c, hc⟩ f (fun p => (hps_arg p).left) (fun g => (hfds_arg g).left))
                          (fun f => (hB.recursiveFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f (fun p => (hps_arg p).left) (fun g => (hfds_arg g).left)).choose_spec)
                          (Defeq.indDF (fun p => (hps_arg p).left) fun i => hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i (fun p => (hps_arg p).left) (fun g => (hfds_arg g).left))
                      have htiEq : ∀ i : Fin (ι.nindices ⟨s, hs⟩),
                          E[Γ] ⊢ ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                              (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                              (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ) i ≡ ris i :
                            (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩
                              (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                              (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                                (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)) i := by
                        intro i
                        have hti1 := hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hps_arg hfds_arg
                        exact hti1.trans (hdefis i _ hti1.right)
                      have hindEq : E[Γ] ⊢
                          .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧)
                            (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                            (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                              (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                              (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)) ≡
                          .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris :
                          .sort (E.get η).block.level{fun j => ⟦(rls j).inst ls⟧} :=
                        Defeq.indDF hps_arg htiEq
                      refine ⟨.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
                        .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
                        .ctor hs hc hlu hflsSz' hdrls hpsSz hdps hfdsSz hdfds hrecSz hdrec,
                        .neutral (sp' := []) (.ind hs hlu (by simp [hflsSz']) hls' hvpsSz hrps hvisSz hris)
                          rfl (fun _ hi => absurd hi (by simp)), ?_⟩
                      simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
                      exact (TypeEq.ofDefEq hindEq).conv hctorTy
                · simp only [Bool.not_eq_true] at hrecSz_b; simp [hrecSz_b] at hinf
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
      | _ => simp at hinf
  | recr pos sNat fls fl ps ms mins is maj =>
    simp only [infer, VEnv.levels] at hinf
    cases hkI : kE[pos]? with
    | none => simp [hkI] at hinf
    | some ent =>
      simp only [hkI] at hinf
      cases ent with
      | «inductive» kI =>
        simp only [Bind.bind] at hinf
        by_cases hv : (fls.size == kI.nlevels && checkLevelsValid flsρ.size fls && checkLevelValid flsρ.size fl) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨⟨hflsSz, hflsVal⟩, hflVal⟩ := hv
          rw [hρls] at hflsVal hflVal
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
          have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hden.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          obtain ⟨rl, hdrl⟩ := checkLevelValid_sound hflVal
          by_cases hal_b : kI.recAllowed ℓ (fls.map (·.inst flsρ)) (fl.inst flsρ) = true
          · simp only [hal_b, ↓reduceIte, Option.bind_some] at hinf
            have hls' : ∀ j : Fin ι.nlevels,
                FLevel.Denotes ((fls.map (·.inst flsρ))[j.val]'(by simp [hflsSz'])) ((rls j).inst ls) :=
              envRep_inst_levels hflsSz' hdrls hρls hdρls
            have hl' : FLevel.Denotes (fl.inst flsρ) (rl.inst ls) := hdrl.inst hρls hdρls
            have hal : (E.get η).block.RecAllowed (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ :=
              KInductive.recAllowed_sound hden (by simp [hflsSz']) hls' hl' hal_b
            cases hvps : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) [] kI.params ps with
            | none => rw [hvps] at hinf; cases hinf
            | some vps =>
              rw [hvps, Option.bind_some] at hinf
              by_cases hmsSz_b : (ms.size == kI.motiveCount) = true
              · simp only [hmsSz_b, ↓reduceIte, Option.bind_some] at hinf
                simp only [beq_iff_eq] at hmsSz_b
                have hmsSz : ms.size = ι.motiveCount := hmsSz_b.trans hden.motiveCount_eq
                rw [Option.bind_eq_some_iff] at hinf; obtain ⟨_, hchkPM, hinf⟩ := hinf
                rw [Option.bind_eq_some_iff] at hinf; obtain ⟨_, hchkAM, hinf⟩ := hinf
                cases hvms : ms.mapM (eval kE ℓ fuel · (VEnv.mk flsρ vsρ)) with
                | none => rw [hvms] at hinf; cases hinf
                | some vms =>
                  rw [hvms, Option.bind_some] at hinf
                  by_cases hminsSz_b : (mins.size == kI.minorCount) = true
                  · simp only [hminsSz_b, ↓reduceIte, Option.bind_some] at hinf
                    simp only [beq_iff_eq] at hminsSz_b
                    have hminsSz : mins.size = ι.minorCount := hminsSz_b.trans hden.minorCount_eq
                    rw [Option.bind_eq_some_iff] at hinf; obtain ⟨_, hchkPMin, hinf⟩ := hinf
                    rw [Option.bind_eq_some_iff] at hinf; obtain ⟨_, hchkAMin, hinf⟩ := hinf
                    have hsplit : ∃ vis expectedMajTy,
                        (match sNat with
                        | .inl s₀ => do
                          let idxTele ← kI.indices[s₀]?
                          let vis ← checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                            (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) vps.toList.reverse idxTele is
                          pure (vis, Val.neutral (.ind pos s₀ (fls.map (·.inst flsρ)) vps vis) [])
                        | .inr a => do
                          let kaux ← kI.auxSorts[a]?
                          let some (KEntry.inductive kIa) := kE[kaux.containerPos]? | none
                          let idxTele ← kIa.indices[kaux.sort]?
                          let auxLs := kaux.levels.map (·.inst (fls.map (·.inst flsρ)))
                          let vauxPs ← kaux.params.mapM (eval kE ℓ fuel · (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse))
                          let vis ← checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                            (eval kE ℓ fuel) (conv kE ℓ fuel n) auxLs vauxPs.toList.reverse idxTele is
                          pure (vis, Val.neutral (.ind kaux.containerPos kaux.sort auxLs vauxPs vis) [])) = some (vis, expectedMajTy) ∧
                        ((infer kE ℓ fuel n maj (VEnv.mk flsρ vsρ)).bind fun tmaj =>
                          (if conv kE ℓ fuel n tmaj expectedMajTy = true then some () else failure).bind fun _ =>
                            (eval kE ℓ fuel maj (VEnv.mk flsρ vsρ)).bind fun vmaj =>
                              vms[kI.motiveIdx sNat]?.bind fun motive =>
                                (vis.foldlM (apply kE ℓ fuel) motive).bind fun r1 =>
                                  apply kE ℓ fuel r1 vmaj) = some vt := by
                      cases sNat with
                      | inl s₀ =>
                        rw [Option.bind_eq_some_iff] at hinf; obtain ⟨idxTele, h1, hinf⟩ := hinf
                        rw [Option.bind_eq_some_iff] at hinf; obtain ⟨vis, h2, hinf⟩ := hinf
                        exact ⟨vis, _, by simp [h1, h2], hinf⟩
                      | inr a =>
                        rw [Option.bind_eq_some_iff] at hinf; obtain ⟨kaux, h1, hinf⟩ := hinf
                        cases hkIa : kE[kaux.containerPos]? with | none => simp [hkIa] at hinf | some ent =>
                        cases ent with
                        | «inductive» kIa =>
                          simp only [hkIa] at hinf
                          rw [Option.bind_eq_some_iff] at hinf; obtain ⟨idxTele, h2, hinf⟩ := hinf
                          rw [Option.bind_eq_some_iff] at hinf; obtain ⟨vauxPs, h3, hinf⟩ := hinf
                          rw [Option.bind_eq_some_iff] at hinf; obtain ⟨vis, h4, hinf⟩ := hinf
                          exact ⟨vis, _, by simp [h1, hkIa, h2, h3, h4], hinf⟩
                        | _ => simp [hkIa] at hinf
                    obtain ⟨vis, expectedMajTy, htarget, hinf⟩ := hsplit
                    cases htmaj : infer kE ℓ fuel n maj (VEnv.mk flsρ vsρ) with
                    | none => rw [htmaj] at hinf; cases hinf
                    | some tmaj =>
                      rw [htmaj, Option.bind_some] at hinf
                      by_cases hcmaj : conv kE ℓ fuel n tmaj expectedMajTy = true
                      · simp only [hcmaj, ↓reduceIte, Option.bind_some] at hinf
                        cases hvmaj : eval kE ℓ fuel maj (VEnv.mk flsρ vsρ) with
                        | none => rw [hvmaj] at hinf; cases hinf
                        | some vmaj =>
                          rw [hvmaj, Option.bind_some] at hinf
                          cases hmot : vms[kI.motiveIdx sNat]? with
                          | none => rw [hmot] at hinf; cases hinf
                          | some motive =>
                            rw [hmot, Option.bind_some] at hinf
                            cases hr1 : vis.foldlM (apply kE ℓ fuel) motive with
                            | none => rw [hr1] at hinf; cases hinf
                            | some r1 =>
                                        rw [hr1, Option.bind_some] at hinf
                                        have hB := hE.inductiveWF η
                                        -- 1. Parameters
                                        have hinit0 : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
                                          .mk (by simp [hflsSz']) hls' rfl (fun _ hi => absurd hi (by omega))
                                        obtain ⟨hpsSz, hvpsSz, ps', rps, hdps, hrps, hpsEq⟩ :=
                                          checkTele_sound_zero hE ih hΓ hρ' hσ hB.params hinit0 hden.params hvps
                                        have hps_arg : ∀ p : Fin ι.nparams,
                                            E[Γ] ⊢ ((ps' p).instL fun j => ⟦ls j⟧).subst σ ≡ rps p :
                                              (E.get η).block.paramType (fun j => ⟦(rls j).inst ls⟧)
                                                (fun q => ((ps' q).instL fun j => ⟦ls j⟧).subst σ) p :=
                                          fun p => hpsEq p
                                        have hrps_wf : E[Γ] ⊢ rps ⊣ (E.get η).block.params{fun j => ⟦(rls j).inst ls⟧} :=
                                          (Inductive.paramSubstEq (fun p => hB.paramType_conv p hps_arg)).left
                                        have hinitPs : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)
                                            (fun j => (rls j).inst ls) rps :=
                                          envRep_init_params hinit0 hvpsSz hrps
                                        -- 2. Motives (primary + auxiliary)
                                        obtain ⟨hPMsz, hPMget⟩ := array_mapM_eq_some hchkPM
                                        obtain ⟨hAMsz, hAMget⟩ := array_mapM_eq_some hchkAM
                                        have hallMs : ∀ t : ι.SortIdx,
                                            ∃ m' : Expr ζ ℓ₀ k,
                                              KExpr.Denotes E ℓ₀ k (ms[ι.motiveIdx t]'(hmsSz.symm ▸ ι.motiveIdx_lt t)) m' ∧
                                              E[Γ] ⊢ (m'.instL fun j => ⟦ls j⟧).subst σ :
                                                E.allMotiveType η (fun j => ⟦(rls j).inst ls⟧)
                                                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) ⟦rl.inst ls⟧ t := by
                                          intro t
                                          cases t with
                                          | inl s₀ =>
                                            have hs₀_lt : s₀.val < kI.nsorts := by rw [hden.nsorts_eq]; exact s₀.isLt
                                            have hstep_m := hPMget s₀.val (by simp [hs₀_lt]) (by rw [hPMsz]; simp [hs₀_lt])
                                            simp only [Array.getElem_ofFn,
                                              Array.getElem?_eq_getElem (show s₀.val < kI.indices.size by rw [hden.indicesSize]; exact s₀.isLt),
                                              Array.getElem?_eq_getElem (show s₀.val < ms.size by rw [hmsSz]; exact ι.motiveIdx_lt (.inl s₀)),
                                              Option.bind_some] at hstep_m
                                            cases htm : infer kE ℓ fuel n _ (VEnv.mk flsρ vsρ) with
                                            | none => rw [htm] at hstep_m; cases hstep_m
                                            | some tm =>
                                              rw [htm, Option.bind_some] at hstep_m
                                              cases hexp : eval kE ℓ fuel _ (VEnv.mk ((fls.map (·.inst flsρ)).push (fl.inst flsρ)) vps.toList.reverse) with
                                              | none => rw [hexp] at hstep_m; cases hstep_m
                                              | some exp =>
                                                rw [hexp, Option.bind_some] at hstep_m
                                                by_cases hcm : conv kE ℓ fuel n tm exp = true
                                                · obtain ⟨m', Tm, hmDen, htmRep, hmTy⟩ := ih.infer hΓ hρ' hσ htm
                                                  obtain ⟨mE', hmEDen, hmEEq⟩ := kMotiveTypeExpr_spec hlu hden s₀
                                                    (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ rps
                                                  have hmEnv : EnvRep E Γ
                                                      (VEnv.mk ((fls.map (·.inst flsρ)).push (fl.inst flsρ)) vps.toList.reverse)
                                                      (snocFn (fun j => (rls j).inst ls) (rl.inst ls)) rps := by
                                                    cases hinitPs with | mk h1 h2 h3 h4 =>
                                                    exact .mk (by simp [h1]) (denotes_push_level h1 h2 hl') h3 h4
                                                  obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hΓ hmEDen hmEnv hexp
                                                  have hmCongr := hB.allMotiveType_congr (.inl s₀) hΓ hps_arg (l := ⟦rl.inst ls⟧)
                                                  have ⟨u, hmSort⟩ := hmCongr.right
                                                  have hs1 : (fun j => (⟦snocFn (fun i => (rls i).inst ls) (rl.inst ls) j⟧ : Level ℓ)) =
                                                      snocFn (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ := by
                                                    funext j; cases j using Fin.lastCases <;> simp [snocFn]
                                                  rw [hs1, hmEEq] at hdefExp
                                                  have hExpEq := hdefExp (.sort u) (by simpa [Env.allMotiveType_inl] using hmSort)
                                                  have ⟨_, hTmSort⟩ := hmTy.regular
                                                  have hconvEq := ih.conv hΓ htmRep hrExp hTmSort hExpEq.right hcm
                                                  exact ⟨m', hmDen,
                                                    ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hmCongr.symm)).conv hmTy⟩
                                                · simp only [Bool.not_eq_true] at hcm; simp [hcm] at hstep_m
                                          | inr a =>
                                            have ha_lt : a.val < kI.nnested := by rw [hden.nnested_eq]; exact a.isLt
                                            have hstep_m := hAMget a.val (by simp [ha_lt]) (by rw [hAMsz]; simp [ha_lt])
                                            simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_m
                                            have hauxden := hden.auxSorts a
                                            obtain ⟨kIa, hkIa, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
                                            simp only [hkIa] at hstep_m
                                            have hsA_lt : (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).sort < kIa.indices.size := by
                                              rw [hkIa_den.indicesSize, hauxden.sortEq]; exact ((E.get η).block.auxSorts a).sort.isLt
                                            have hmIdx_lt : kI.nsorts + a.val < ms.size := by
                                              rw [hmsSz, hden.nsorts_eq]; exact ι.motiveIdx_lt (.inr a)
                                            simp only [Array.getElem?_eq_getElem hsA_lt, Option.bind_some] at hstep_m
                                            cases hvauxPs : (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).params.mapM
                                                (eval kE ℓ fuel · (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)) with
                                            | none => rw [hvauxPs] at hstep_m; cases hstep_m
                                            | some vauxPs =>
                                              rw [hvauxPs, Option.bind_some] at hstep_m
                                              simp only [Array.getElem?_eq_getElem hmIdx_lt, Option.bind_some] at hstep_m
                                              cases htm : infer kE ℓ fuel n _ (VEnv.mk flsρ vsρ) with
                                              | none => rw [htm] at hstep_m; cases hstep_m
                                              | some tm =>
                                                rw [htm, Option.bind_some] at hstep_m
                                                cases hexp : eval kE ℓ fuel _ _ with
                                                | none => rw [hexp] at hstep_m; cases hstep_m
                                                | some exp =>
                                                  rw [hexp, Option.bind_some] at hstep_m
                                                  by_cases hcm : conv kE ℓ fuel n tm exp = true
                                                  · obtain ⟨m', Tm, hmDen, htmRep, hmTy⟩ := ih.infer hΓ hρ' hσ htm
                                                    have hmDen' : KExpr.Denotes E ℓ₀ k (ms[ι.motiveIdx (.inr a)]'(hmsSz.symm ▸ ι.motiveIdx_lt (.inr a))) m' := by
                                                      simpa [IndSig.motiveIdx, hden.nsorts_eq] using hmDen
                                                    -- Evaluate aux levels & aux params
                                                    choose auxRls hauxRls hauxRlsEq using hauxden.levels
                                                    have hauxLsDen : ∀ j : Fin ((E.get η).block.auxSorts a).containerSig.nlevels,
                                                        FLevel.Denotes (((kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).levels.map
                                                          (·.inst (fls.map (·.inst flsρ))))[j.val]'(by simp [hauxden.levelsSize]))
                                                          ((auxRls j).inst fun i => (rls i).inst ls) :=
                                                      envRep_inst_levels hauxden.levelsSize hauxRls (by simp [hflsSz']) hls'
                                                    have hauxLsEq : (fun j => (⟦(auxRls j).inst fun i => (rls i).inst ls⟧ : Level ℓ)) =
                                                        (E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧) := by
                                                      funext j; dsimp only [Inductive.auxLevels]; rw [← hauxRlsEq j]; exact (level_inst_mk _ (auxRls j)).symm
                                                    obtain ⟨hvauxPsSz, rauxPs, hrauxPs, hdefAuxPs⟩ :=
                                                      eval_array_sound ih hΓ hauxden.paramsSize hauxden.params hinitPs hvauxPs
                                                    have hauxPs_eq : ∀ q : Fin ((E.get η).block.auxSorts a).containerSig.nparams,
                                                        E[Γ] ⊢ (E.get η).block.auxParams η a (fun i => ⟦(rls i).inst ls⟧) rps q ≡ rauxPs q :
                                                          (E.get ((E.get η).block.auxSorts a).head).block.paramType
                                                            ((E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧))
                                                            ((E.get η).block.auxParams η a (fun i => ⟦(rls i).inst ls⟧) rps) q := by
                                                      intro q
                                                      have hty := hB.auxParams_typed a q (fun p => (hB.paramType_conv p hps_arg))
                                                      exact hdefAuxPs q _ hty
                                                    obtain ⟨mE', hmEDen, hmEEq⟩ := kMotiveTypeExpr_spec hauxden.containerLookup hkIa_den
                                                      ((E.get η).block.auxSorts a).sort
                                                      ((E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧)) ⟦rl.inst ls⟧ rauxPs
                                                    have hmEDen' : KExpr.Denotes E (((E.get η).block.auxSorts a).containerSig.nlevels + 1) _
                                                        (kMotiveTypeExpr (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).containerPos
                                                          (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).sort
                                                          kIa.nlevels kIa.params.size kIa.indices[(kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).sort]) mE' := by
                                                      simpa [hauxden.sortEq] using hmEDen
                                                    have hmEnv : EnvRep E Γ
                                                        (VEnv.mk (((kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).levels.map
                                                          (·.inst (fls.map (·.inst flsρ)))).push (fl.inst flsρ)) vauxPs.toList.reverse)
                                                        (snocFn (fun j => (auxRls j).inst fun i => (rls i).inst ls) (rl.inst ls)) rauxPs := by
                                                      have h0 : EnvRep E Γ (VEnv.mk (((kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).levels.map
                                                          (·.inst (fls.map (·.inst flsρ)))).push (fl.inst flsρ)) [])
                                                          (snocFn (fun j => (auxRls j).inst fun i => (rls i).inst ls) (rl.inst ls)) Fin.elim0 :=
                                                        .mk (by simp [hauxden.levelsSize])
                                                          (denotes_push_level (by simp [hauxden.levelsSize]) hauxLsDen hl')
                                                          rfl (fun _ hi => absurd hi (by omega))
                                                      exact envRep_init_params h0 hvauxPsSz hrauxPs
                                                    obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hΓ hmEDen' hmEnv hexp
                                                    have hs1 : (fun j => (⟦snocFn (fun k => (auxRls k).inst fun i => (rls i).inst ls) (rl.inst ls) j⟧ : Level ℓ)) =
                                                        snocFn ((E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧)) ⟦rl.inst ls⟧ := by
                                                      funext j; cases j using Fin.lastCases with
                                                      | last => simp [snocFn]
                                                      | cast k => simp only [snocFn_castSucc]; exact congrFun hauxLsEq k
                                                    rw [hs1, hmEEq] at hdefExp
                                                    have hmCongr1 := hB.allMotiveType_congr (.inr a) hΓ hps_arg (l := ⟦rl.inst ls⟧)
                                                    have hmCongr2 := by
                                                      simpa [Env.allMotiveType_inl] using
                                                        (hB.auxInductiveWF a).allMotiveType_congr
                                                          (.inl ((E.get η).block.auxSorts a).sort) hΓ hauxPs_eq (l := ⟦rl.inst ls⟧)
                                                    simp only [allMotiveType_inr_eq_motiveType] at hmCongr1
                                                    have hmCongr := hmCongr1.trans hmCongr2
                                                    have ⟨u, hmSort⟩ := hmCongr.right
                                                    have hExpEq := hdefExp (.sort u) hmSort
                                                    have ⟨_, hTmSort⟩ := hmTy.regular
                                                    have hconvEq := ih.conv hΓ htmRep hrExp hTmSort hExpEq.right hcm
                                                    refine ⟨m', hmDen', ?_⟩
                                                    have hres := ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hmCongr.symm)).conv hmTy
                                                    rwa [← allMotiveType_inr_eq_motiveType] at hres
                                                  · simp only [Bool.not_eq_true] at hcm; simp [hcm] at hstep_m
                                        choose ms' hdms hmsTy using hallMs
                                        -- Evaluate motives `ms` → `vms`, `rms`
                                        obtain ⟨hvmsSz, hvmsGet⟩ := array_mapM_eq_some hvms
                                        have hvmsSz' : vms.size = ι.motiveCount := hvmsSz.trans hmsSz
                                        have hallEvalMs : ∀ t : ι.SortIdx,
                                            ∃ r : Expr ζ ℓ n,
                                              Val.Rep E Γ (vms[ι.motiveIdx t]'(hvmsSz'.symm ▸ ι.motiveIdx_lt t)) r ∧
                                              E[Γ] ⊢ ((ms' t).instL fun j => ⟦ls j⟧).subst σ ≡ r :
                                                E.allMotiveType η (fun j => ⟦(rls j).inst ls⟧)
                                                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) ⟦rl.inst ls⟧ t := by
                                          intro t
                                          obtain ⟨r, hr, hdef⟩ := ih.eval hΓ (hdms t) hρ'
                                            (hvmsGet (ι.motiveIdx t) (hmsSz.symm ▸ ι.motiveIdx_lt t) (hvmsSz'.symm ▸ ι.motiveIdx_lt t))
                                          exact ⟨r, hr, hdef _ (hmsTy t)⟩
                                        choose rms hrms hmsEq using hallEvalMs
                                        -- Build `caseEnv` representing `Fin.append (flattenMotives rms) rps`
                                        have hcaseEnv : EnvRep E Γ
                                            (VEnv.mk (fls.map (·.inst flsρ)) (vps.toList.reverse ++ vms.toList.reverse))
                                            (fun j => (rls j).inst ls) (Fin.append (flattenMotives rms) rps) := by
                                          refine .mk (by simp [hflsSz']) hls' (by simp [hvpsSz, hvmsSz']; omega) fun idx hidx => ?_
                                          by_cases hlt : idx < ι.nparams
                                          · rw [List.getElem_append_left (by simp only [List.length_reverse, Array.length_toList, hvpsSz]; exact hlt),
                                              List.getElem_reverse]
                                            simp only [Array.length_toList, hvpsSz, Array.getElem_toList]
                                            have hfin : (⟨ι.motiveCount + ι.nparams - 1 - idx, by omega⟩ : Var (ι.motiveCount + ι.nparams)) =
                                                Fin.natAdd ι.motiveCount ⟨ι.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
                                            rw [hfin, Fin.append_right]
                                            exact hrps ⟨ι.nparams - 1 - idx, by omega⟩
                                          · rw [List.getElem_append_right (by simp only [List.length_reverse, Array.length_toList, hvpsSz]; omega),
                                              List.getElem_reverse]
                                            simp only [List.length_reverse, Array.length_toList, hvpsSz, hvmsSz', Array.getElem_toList]
                                            have hfin : (⟨ι.motiveCount + ι.nparams - 1 - idx, by omega⟩ : Var (ι.motiveCount + ι.nparams)) =
                                                Fin.castAdd ι.nparams ⟨ι.motiveCount - 1 - (idx - ι.nparams), by omega⟩ := Fin.ext (by simp; omega)
                                            rw [hfin, Fin.append_left]
                                            have hmc : ι.motiveCount = ι.nsorts + ι.nnested := rfl
                                            let mIdx := ι.motiveCount - 1 - (idx - ι.nparams)
                                            by_cases hm : mIdx < ι.nsorts
                                            · have hfl : flattenMotives rms ⟨mIdx, by omega⟩ = rms (.inl ⟨mIdx, hm⟩) := by
                                                simp [flattenMotives, hm]
                                              rw [hfl]
                                              exact hrms (.inl ⟨mIdx, hm⟩)
                                            · have hfl : flattenMotives rms ⟨mIdx, by omega⟩ = rms (.inr ⟨mIdx - ι.nsorts, by omega⟩) := by
                                                simp [flattenMotives, hm]
                                              rw [hfl]
                                              have hidxEq : ι.motiveIdx (.inr ⟨mIdx - ι.nsorts, by omega⟩) = mIdx := by
                                                simp [IndSig.motiveIdx]; omega
                                              simpa [hidxEq] using hrms (.inr ⟨mIdx - ι.nsorts, by omega⟩)
                                        -- 3. Minors (primary + auxiliary)
                                        obtain ⟨hPMinSz, hPMinGet⟩ := array_mapM_eq_some hchkPMin
                                        obtain ⟨hAMinSz, hAMinGet⟩ := array_mapM_eq_some hchkAMin
                                        have hallMins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
                                            ∃ min' : Expr ζ ℓ₀ k,
                                              KExpr.Denotes E ℓ₀ k (mins[ι.minorIdx t c]'(hminsSz.symm ▸ ι.minorIdx_lt t c)) min' ∧
                                              E[Γ] ⊢ (min'.instL fun j => ⟦ls j⟧).subst σ :
                                                E.allCaseFnType η (fun j => ⟦(rls j).inst ls⟧)
                                                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                  (fun u => ((ms' u).instL fun j => ⟦ls j⟧).subst σ) t c := by
                                          intro t c
                                          cases t with
                                          | inl s₀ =>
                                            have hs₀_lt : s₀.val < kI.nsorts := by rw [hden.nsorts_eq]; exact s₀.isLt
                                            have hrow := hPMinGet s₀.val (by simp [hs₀_lt]) (by rw [hPMinSz]; simp [hs₀_lt])
                                            simp only [Array.getElem_ofFn, Fin.getElem_fin] at hrow
                                            obtain ⟨hcolSz, hcolGet⟩ := array_mapM_eq_some hrow
                                            have hc_lt : c.val < (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt)).size := by
                                              rw [hden.ctorsRow s₀]; exact c.isLt
                                            have hstep_c := hcolGet c.val (by simp [hc_lt]) (by rw [hcolSz]; simp [hc_lt])
                                            have hmi_eq : kI.minorIdx (.inl s₀.val) c.val = ι.minorIdx (.inl s₀) c :=
                                              hden.minorIdx_eq (.inl s₀) c
                                            have hmi_lt : kI.minorIdx (.inl s₀.val) c.val < mins.size := by
                                              rw [hmi_eq, hminsSz]; exact ι.minorIdx_lt (.inl s₀) c
                                            simp only [Array.getElem_ofFn, Array.getElem?_eq_getElem hmi_lt,
                                              Option.bind_some] at hstep_c
                                            cases htmin : infer kE ℓ fuel n _ (VEnv.mk flsρ vsρ) with
                                            | none => rw [htmin] at hstep_c; cases hstep_c
                                            | some tmin =>
                                              rw [htmin, Option.bind_some] at hstep_c
                                              cases hexp : eval kE ℓ fuel _ _ with
                                              | none => rw [hexp] at hstep_c; cases hstep_c
                                              | some exp =>
                                                rw [hexp, Option.bind_some] at hstep_c
                                                by_cases hcm : conv kE ℓ fuel n tmin exp = true
                                                · obtain ⟨min', Tmin, hminDen, htminRep, hminTy⟩ := ih.infer hΓ hρ' hσ htmin
                                                  have hminDen' : KExpr.Denotes E ℓ₀ k
                                                      (mins[ι.minorIdx (.inl s₀) c]'(hminsSz.symm ▸ ι.minorIdx_lt (.inl s₀) c)) min' := by
                                                    simpa [hmi_eq] using hminDen
                                                  obtain ⟨cE', hcEDen, hcEEq⟩ := kPrimaryCaseFnTypeExpr_spec hlu hden s₀ c
                                                    (fun j => ⟦(rls j).inst ls⟧) rps rms
                                                  obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hΓ hcEDen hcaseEnv hexp
                                                  have hcEEq' : (cE'.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.append (flattenMotives rms) rps) =
                                                      E.allCaseFnType η (fun j => ⟦(rls j).inst ls⟧) rps rms (.inl s₀) c := hcEEq
                                                  rw [hcEEq'] at hdefExp
                                                  have hcCongr := hB.allCaseFnType_congr (.inl s₀) c hΓ hps_arg hmsEq
                                                  have ⟨u, hcSort⟩ := hcCongr.right
                                                  have hExpEq := hdefExp (.sort u) hcSort
                                                  have ⟨_, hTminSort⟩ := hminTy.regular
                                                  have hconvEq := ih.conv hΓ htminRep hrExp hTminSort hExpEq.right hcm
                                                  exact ⟨min', hminDen',
                                                    ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hcCongr.symm)).conv hminTy⟩
                                                · simp only [Bool.not_eq_true] at hcm; simp [hcm] at hstep_c
                                          | inr a =>
                                            have ha_lt : a.val < kI.nnested := by rw [hden.nnested_eq]; exact a.isLt
                                            have hrow := hAMinGet a.val (by simp [ha_lt]) (by rw [hAMinSz]; simp [ha_lt])
                                            simp only [Array.getElem_ofFn, Fin.getElem_fin] at hrow
                                            obtain ⟨hcolSz, hcolGet⟩ := array_mapM_eq_some hrow
                                            have hc_lt : c.val < (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).ctors.size := by
                                              rw [(hden.auxSorts a).ctorsSize]; exact c.isLt
                                            have hstep_c := hcolGet c.val (by simp [hc_lt]) (by rw [hcolSz]; simp [hc_lt])
                                            have hmi_eq : kI.minorIdx (.inr a.val) c.val = ι.minorIdx (.inr a) c :=
                                              hden.minorIdx_eq (.inr a) c
                                            have hmi_lt : kI.minorIdx (.inr a.val) c.val < mins.size := by
                                              rw [hmi_eq, hminsSz]; exact ι.minorIdx_lt (.inr a) c
                                            simp only [Array.getElem_ofFn, Array.getElem?_eq_getElem hmi_lt,
                                              Option.bind_some] at hstep_c
                                            cases htmin : infer kE ℓ fuel n _ (VEnv.mk flsρ vsρ) with
                                            | none => rw [htmin] at hstep_c; cases hstep_c
                                            | some tmin =>
                                              rw [htmin, Option.bind_some] at hstep_c
                                              cases hexp : eval kE ℓ fuel _ _ with
                                              | none => rw [hexp] at hstep_c; cases hstep_c
                                              | some exp =>
                                                rw [hexp, Option.bind_some] at hstep_c
                                                by_cases hcm : conv kE ℓ fuel n tmin exp = true
                                                · obtain ⟨min', Tmin, hminDen, htminRep, hminTy⟩ := ih.infer hΓ hρ' hσ htmin
                                                  have hminDen' : KExpr.Denotes E ℓ₀ k
                                                      (mins[ι.minorIdx (.inr a) c]'(hminsSz.symm ▸ ι.minorIdx_lt (.inr a) c)) min' := by
                                                    simpa [hmi_eq] using hminDen
                                                  obtain ⟨cE', hcEDen, hcEEq⟩ := kAuxCaseFnTypeExpr_spec hkE hden a c
                                                    (fun j => ⟦(rls j).inst ls⟧) rps rms
                                                  obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hΓ hcEDen hcaseEnv hexp
                                                  have hcEEq' : (cE'.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.append (flattenMotives rms) rps) =
                                                      E.allCaseFnType η (fun j => ⟦(rls j).inst ls⟧) rps rms (.inr a) c := hcEEq
                                                  rw [hcEEq'] at hdefExp
                                                  have hcCongr := hB.allCaseFnType_congr (.inr a) c hΓ hps_arg hmsEq
                                                  have ⟨u, hcSort⟩ := hcCongr.right
                                                  have hExpEq := hdefExp (.sort u) hcSort
                                                  have ⟨_, hTminSort⟩ := hminTy.regular
                                                  have hconvEq := ih.conv hΓ htminRep hrExp hTminSort hExpEq.right hcm
                                                  exact ⟨min', hminDen',
                                                    ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hcCongr.symm)).conv hminTy⟩
                                                · simp only [Bool.not_eq_true] at hcm; simp [hcm] at hstep_c
                                        choose mins' hdmins hminsTy using hallMins
                                        -- 4. Target sort `s : ι.SortIdx`, target indices `is'`, `ris`, and `expectedMajTy`
                                        have htarget_res : ∃ (s : ι.SortIdx)
                                            (hsNatEq : sNat = IndSig.sortIdxToSum s)
                                            (hisSz : is.size = ι.allNindices s)
                                            (hvisSz : vis.size = ι.allNindices s)
                                            (is' : Fin (ι.allNindices s) → Expr ζ ℓ₀ k)
                                            (ris : Fin (ι.allNindices s) → Expr ζ ℓ n)
                                            (expMajExpr : Expr ζ ℓ n),
                                              (∀ i : Fin (ι.allNindices s), KExpr.Denotes E ℓ₀ k (is[i.val]'(hisSz.symm ▸ i.isLt)) (is' i)) ∧
                                              (∀ i : Fin (ι.allNindices s), Val.Rep E Γ (vis[i.val]'(hvisSz.symm ▸ i.isLt)) (ris i)) ∧
                                              (∀ i : Fin (ι.allNindices s),
                                                E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ ≡ ris i :
                                                  E.allIndexType η (fun j => ⟦(rls j).inst ls⟧) s
                                                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                    (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i) ∧
                                              Val.Rep E Γ expectedMajTy expMajExpr ∧
                                              E[Γ] ⊢ (E.get η).block.sortType η s (fun j => ⟦(rls j).inst ls⟧)
                                                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                  (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) ≡ expMajExpr typ := by
                                          cases sNat with
                                          | inl s₀ =>
                                            simp only [Bind.bind] at htarget
                                            cases hidx : kI.indices[s₀]? with
                                            | none => rw [hidx] at htarget; cases htarget
                                            | some idxTele =>
                                              rw [hidx, Option.bind_some] at htarget
                                              have hs : s₀ < ι.nsorts := by
                                                have : s₀ < kI.indices.size := by
                                                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
                                                rw [hden.indicesSize] at this; exact this
                                              rw [Array.getElem?_eq_getElem (by rw [hden.indicesSize]; exact hs), Option.some.injEq] at hidx
                                              subst hidx
                                              cases hvis_c : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                                                  (eval kE ℓ fuel) (conv kE ℓ fuel n) (fls.map (·.inst flsρ)) vps.toList.reverse
                                                  (kI.indices[s₀]'(by rw [hden.indicesSize]; exact hs)) is with
                                              | none => rw [hvis_c] at htarget; cases htarget
                                              | some vis' =>
                                                simp only [hvis_c, Option.bind_some, Pure.pure, Option.some.injEq, Prod.mk.injEq] at htarget
                                                obtain ⟨rfl, rfl⟩ := htarget
                                                obtain ⟨hisSz, hvisSz, is', ris, hdis, hris, hisEq⟩ :=
                                                  checkTele_sound hE ih hΓ hρ' hσ (hB.indices ⟨s₀, hs⟩) hinitPs hrps_wf (hden.indices ⟨s₀, hs⟩) hvis_c
                                                have his_arg : ∀ i : Fin (ι.nindices ⟨s₀, hs⟩),
                                                    E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ ≡ ris i :
                                                      (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s₀, hs⟩
                                                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                        (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i := by
                                                  intro i
                                                  have hi := hisEq i
                                                  have ⟨u, hty⟩ := hi.regular
                                                  have hcongr : E[Γ] ⊢
                                                      ((((E.get η).block.indices ⟨s₀, hs⟩).entry (Nat.le_add_right ι.nparams i.val) (by omega)).instL fun j => ⟦(rls j).inst ls⟧).subst
                                                        (Fin.append rps fun prev : Fin i.val =>
                                                          ((is' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                                                      (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s₀, hs⟩
                                                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                        (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i : .sort u := by
                                                    unfold Inductive.indexType
                                                    rw [← ctx_entry_eq_proj ((E.get η).block.indices ⟨s₀, hs⟩) i]
                                                    refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
                                                    intro v
                                                    cases v using Fin.addCases with
                                                    | left p => exact .inr ⟨_, by simpa [Fin.append_left] using (hps_arg p).symm⟩
                                                    | right q => exact .inl (by simp [Fin.append_right, Fin.castLE])
                                                  exact (TypeEq.ofDefEq hcongr).conv hi
                                                exact ⟨.inl ⟨s₀, hs⟩, rfl, hisSz, hvisSz, is', ris,
                                                  .ind η ⟨s₀, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
                                                  hdis, hris, his_arg,
                                                  .neutral (sp' := []) (.ind hs hlu (by simp [hflsSz']) hls' hvpsSz hrps hvisSz hris)
                                                    rfl (fun _ hi => absurd hi (by simp)),
                                                  .ofDefEq (Defeq.indDF hps_arg his_arg)⟩
                                          | inr a =>
                                            simp only [Bind.bind] at htarget
                                            cases hkaux : kI.auxSorts[a]? with
                                            | none => rw [hkaux] at htarget; cases htarget
                                            | some kaux =>
                                              rw [hkaux, Option.bind_some] at htarget
                                              have ha : a < ι.nnested := by
                                                have : a < kI.auxSorts.size := by
                                                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hkaux; cases hkaux
                                                rw [hden.auxSize] at this; exact this
                                              rw [Array.getElem?_eq_getElem (by rw [hden.auxSize]; exact ha), Option.some.injEq] at hkaux
                                              subst hkaux
                                              have hauxden := hden.auxSorts ⟨a, ha⟩
                                              obtain ⟨kIa, hkIa, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
                                              simp only [hkIa] at htarget
                                              have hsA_lt : (kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).sort < kIa.indices.size := by
                                                rw [hkIa_den.indicesSize, hauxden.sortEq]; exact ((E.get η).block.auxSorts ⟨a, ha⟩).sort.isLt
                                              simp only [Array.getElem?_eq_getElem hsA_lt, Option.bind_some] at htarget
                                              cases hvauxPs : (kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).params.mapM
                                                  (eval kE ℓ fuel · (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)) with
                                              | none => rw [hvauxPs] at htarget; cases htarget
                                              | some vauxPs =>
                                                rw [hvauxPs, Option.bind_some] at htarget
                                                cases hvis_c : checkTeleM (infer kE ℓ fuel n · (VEnv.mk flsρ vsρ)) (eval kE ℓ fuel · (VEnv.mk flsρ vsρ))
                                                    (eval kE ℓ fuel) (conv kE ℓ fuel n)
                                                    ((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map (·.inst (fls.map (·.inst flsρ))))
                                                    vauxPs.toList.reverse (kIa.indices[(kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).sort]'hsA_lt) is with
                                                | none => rw [hvis_c] at htarget; cases htarget
                                                | some vis' =>
                                                  simp only [hvis_c, Option.bind_some, Pure.pure, Option.some.injEq, Prod.mk.injEq] at htarget
                                                  obtain ⟨rfl, rfl⟩ := htarget
                                                  choose auxRls hauxRls hauxRlsEq using hauxden.levels
                                                  have hauxLsDen : ∀ j : Fin ((E.get η).block.auxSorts ⟨a, ha⟩).containerSig.nlevels,
                                                      FLevel.Denotes (((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map
                                                        (·.inst (fls.map (·.inst flsρ))))[j.val]'(by simp [hauxden.levelsSize]))
                                                        ((auxRls j).inst fun i => (rls i).inst ls) :=
                                                    envRep_inst_levels hauxden.levelsSize hauxRls (by simp [hflsSz']) hls'
                                                  have hauxLsEq : (fun j => (⟦(auxRls j).inst fun i => (rls i).inst ls⟧ : Level ℓ)) =
                                                      (E.get η).block.auxLevels ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧) := by
                                                    funext j; dsimp only [Inductive.auxLevels]; rw [← hauxRlsEq j]; exact (level_inst_mk _ (auxRls j)).symm
                                                  obtain ⟨hvauxPsSz, rauxPs, hrauxPs, hdefAuxPs⟩ :=
                                                    eval_array_sound ih hΓ hauxden.paramsSize hauxden.params hinitPs hvauxPs
                                                  have hauxPs_arg : ∀ q : Fin ((E.get η).block.auxSorts ⟨a, ha⟩).containerSig.nparams,
                                                      E[Γ] ⊢ (E.get η).block.auxParams η ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧)
                                                          (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) q ≡ rauxPs q :
                                                        (E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.paramType
                                                          ((E.get η).block.auxLevels ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧))
                                                          ((E.get η).block.auxParams η ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧)
                                                            (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)) q := by
                                                    intro q
                                                    have h1 := hB.auxParams_congr ⟨a, ha⟩ q hps_arg
                                                    exact h1.trans (hdefAuxPs q _ h1.right)
                                                  have hrauxPs_wf : E[Γ] ⊢ rauxPs ⊣
                                                      (E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.params{fun j => (⟦(auxRls j).inst fun i => (rls i).inst ls⟧ : Level ℓ)} := by
                                                    rw [hauxLsEq]
                                                    exact (Inductive.paramSubstEq (fun q => (hB.auxInductiveWF ⟨a, ha⟩).paramType_conv q hauxPs_arg)).left
                                                  have hinitAuxPs : EnvRep E Γ
                                                      (VEnv.mk ((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map (·.inst (fls.map (·.inst flsρ))))
                                                        vauxPs.toList.reverse)
                                                      (fun j => (auxRls j).inst fun i => (rls i).inst ls) rauxPs := by
                                                    have h0 : EnvRep E Γ
                                                        (VEnv.mk ((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map (·.inst (fls.map (·.inst flsρ)))) [])
                                                        (fun j => (auxRls j).inst fun i => (rls i).inst ls) Fin.elim0 :=
                                                      .mk (by simp [hauxden.levelsSize]) hauxLsDen rfl (fun _ hi => absurd hi (by omega))
                                                    exact envRep_init_params h0 hvauxPsSz hrauxPs
                                                  have hidxDenA : KTele.Denotes E _ _ _
                                                      (kIa.indices[(kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).sort]'hsA_lt)
                                                      ((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indices ((E.get η).block.auxSorts ⟨a, ha⟩).sort) := by
                                                    simpa [hauxden.sortEq] using hkIa_den.indices ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                                                  obtain ⟨hisSz, hvisSz, isA', risA, hdisA, hrisA, hisEqA⟩ :=
                                                    checkTele_sound hE ih hΓ hρ' hσ
                                                      ((hB.auxInductiveWF ⟨a, ha⟩).indices ((E.get η).block.auxSorts ⟨a, ha⟩).sort)
                                                      hinitAuxPs hrauxPs_wf hidxDenA hvis_c
                                                  have hni := ((E.get η).block.auxSorts ⟨a, ha⟩).nindices_eq
                                                  let is' : Fin (ι.auxNindices ⟨a, ha⟩) → Expr ζ ℓ₀ k := fun i => isA' (i.cast hni.symm)
                                                  let ris : Fin (ι.auxNindices ⟨a, ha⟩) → Expr ζ ℓ n := fun i => risA (i.cast hni.symm)
                                                  have his_arg : ∀ i : Fin (ι.auxNindices ⟨a, ha⟩),
                                                      E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ ≡ ris i :
                                                        E.allIndexType η (fun j => ⟦(rls j).inst ls⟧) (.inr ⟨a, ha⟩)
                                                          (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                          (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i := by
                                                    intro i
                                                    have hi := hisEqA (i.cast hni.symm)
                                                    rw [hauxLsEq] at hi
                                                    have ⟨u, hty⟩ := hi.regular
                                                    have hcongr : E[Γ] ⊢
                                                        ((((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indices
                                                          ((E.get η).block.auxSorts ⟨a, ha⟩).sort).entry
                                                          (Nat.le_add_right _ i.val) (by omega)).instL
                                                          ((E.get η).block.auxLevels ⟨a, ha⟩ (fun j => ⟦(rls j).inst ls⟧))).subst
                                                          (Fin.append rauxPs fun prev : Fin i.val =>
                                                            ((isA' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                                                        (E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indexType
                                                          ((E.get η).block.auxLevels ⟨a, ha⟩ (fun j => ⟦(rls j).inst ls⟧))
                                                          ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                                                          ((E.get η).block.auxParams η ⟨a, ha⟩ (fun j => ⟦(rls j).inst ls⟧)
                                                            (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ))
                                                          (fun j => ((isA' j).instL fun j => ⟦ls j⟧).subst σ) (i.cast hni.symm) : .sort u := by
                                                      unfold Inductive.indexType
                                                      rw [← ctx_entry_eq_proj ((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indices
                                                        ((E.get η).block.auxSorts ⟨a, ha⟩).sort) (i.cast hni.symm)]
                                                      refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
                                                      intro v
                                                      cases v using Fin.addCases with
                                                      | left q => exact .inr ⟨_, by simpa [Fin.append_left] using (hauxPs_arg q).symm⟩
                                                      | right r => exact .inl (by simp [Fin.append_right, Fin.castLE])
                                                    have h1 := (TypeEq.ofDefEq hcongr).conv hi
                                                    simpa [Env.allIndexType, is', ris] using h1
                                                  have hsortEq : E[Γ] ⊢
                                                      (E.get η).block.sortType η (.inr ⟨a, ha⟩) (fun j => ⟦(rls j).inst ls⟧)
                                                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                                        (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) ≡
                                                      .ind ((E.get η).block.auxSorts ⟨a, ha⟩).head ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                                                        (fun j => ⟦(auxRls j).inst fun i => (rls i).inst ls⟧) rauxPs risA :
                                                      .sort ((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.level{
                                                        (E.get η).block.auxLevels ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧)}) := by
                                                    rw [hauxLsEq]
                                                    simp only [Inductive.sortType_inr]
                                                    refine Defeq.indDF hauxPs_arg fun i => ?_
                                                    have h1 := his_arg (i.cast hni)
                                                    simpa [Env.allIndexType, is', ris] using h1
                                                  refine ⟨.inr ⟨a, ha⟩, rfl, hisSz.trans hni, hvisSz.trans hni, is', ris,
                                                    .ind ((E.get η).block.auxSorts ⟨a, ha⟩).head ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                                                      (fun j => ⟦(auxRls j).inst fun i => (rls i).inst ls⟧) rauxPs risA,
                                                    fun i => by simpa [is'] using hdisA (i.cast hni.symm),
                                                    fun i => by simpa [ris] using hrisA (i.cast hni.symm),
                                                    his_arg,
                                                    (by
                                                      rw [hauxden.sortEq]
                                                      exact .neutral (sp' := [])
                                                        (.ind ((E.get η).block.auxSorts ⟨a, ha⟩).sort.isLt
                                                          hauxden.containerLookup (by simp [hauxden.levelsSize]) hauxLsDen
                                                          hvauxPsSz hrauxPs hvisSz hrisA)
                                                        rfl (fun _ hi => absurd hi (by simp))),
                                                    .ofDefEq hsortEq⟩
                                        obtain ⟨s, hsNatEq, hisSz, hvisSz, is', ris, expMajExpr, hdis, hris, his_arg, hexpRep, hexpEq⟩ := htarget_res
                                        -- 5. Major premise + motive application
                                        obtain ⟨maj', Tmaj, hmajDen, htmajRep, hmajTy⟩ := ih.infer hΓ hρ' hσ htmaj
                                        have ⟨_, hTmajSort⟩ := hmajTy.regular
                                        have ⟨_, hexpSort⟩ := hexpEq.right
                                        have hmajConv := ih.conv hΓ htmajRep hexpRep hTmajSort hexpSort hcmaj
                                        have hmajTy' : E[Γ] ⊢ (maj'.instL fun j => ⟦ls j⟧).subst σ :
                                            (E.get η).block.sortType η s (fun j => ⟦(rls j).inst ls⟧)
                                              (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                                              (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) :=
                                          ((TypeEq.ofDefEq hmajConv).trans hexpEq.symm).conv hmajTy
                                        obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.eval hΓ hmajDen hρ' hvmaj
                                        have hmajEq := hdefmaj _ hmajTy'
                                        have hmi_eq : kI.motiveIdx sNat = ι.motiveIdx s := by
                                          rw [hsNatEq]; exact hden.motiveIdx_eq s
                                        have hmi_lt : kI.motiveIdx sNat < vms.size := by
                                          rw [hmi_eq, hvmsSz']; exact ι.motiveIdx_lt s
                                        rw [Array.getElem?_eq_getElem hmi_lt, Option.some.injEq] at hmot
                                        subst hmot
                                        have hmotRep : Val.Rep E Γ (vms[kI.motiveIdx sNat]'hmi_lt) (rms s) := by
                                          simpa [hmi_eq] using hrms s
                                        obtain ⟨e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hΓ hmotRep hvisSz hris hr1
                                        obtain ⟨r, hr, hdefr⟩ := ih.apply hΓ he1 hrmaj hinf
                                        have hresCongr := hB.motiveResult_congr s hΓ hps_arg (hmsEq s) his_arg hmajEq
                                        have hresApp1 : E[Γ] ⊢ .app ((rms s).apps ris) rmaj ≡ .app e1 rmaj : .sort ⟦rl.inst ls⟧ :=
                                          (Frame.app rmaj).plug_defeq hE hΓ (fun h => hdef1 _ h) hresCongr.right
                                        have hresApp2 := hresApp1.trans (hdefr _ hresApp1.right)
                                        have hrecTy := Defeq.recrDF hal (fun p => (hps_arg p).left) hmsTy hminsTy
                                          (fun i => (his_arg i).left) hmajTy' hresCongr.left
                                        refine ⟨.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj', r,
                                          .recr hlu hsNatEq hflsSz' hdrls hdrl hpsSz hdps hmsSz hdms hminsSz hdmins hisSz hdis hmajDen,
                                          hr, ?_⟩
                                        simp only [Expr.instL, Expr.subst, level_inst_mk]
                                        exact ((TypeEq.ofDefEq hresCongr).trans (.ofDefEq hresApp2)).conv hrecTy
                      · simp only [Bool.not_eq_true] at hcmaj; simp [hcmaj] at hinf
                  · simp only [Bool.not_eq_true] at hminsSz_b; simp [hminsSz_b] at hinf
              · simp only [Bool.not_eq_true] at hmsSz_b; simp [hmsSz_b] at hinf
          · simp only [Bool.not_eq_true] at hal_b; simp [hal_b] at hinf
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
      | _ => simp at hinf
  | quot pos fl α r =>
    simp only [infer, VEnv.levels] at hinf
    cases hq : kE[pos]? with
    | none => simp [hq] at hinf
    | some ent =>
      simp only [hq] at hinf
      cases ent with
      | quot eqPos =>
        simp only [Bind.bind] at hinf
        by_cases hv : checkLevelValid flsρ.size fl = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          rw [hρls] at hv
          obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
          obtain ⟨η, hlu, _⟩ := hkE.getQuot hq
          cases htα : infer kE ℓ fuel n α (VEnv.mk flsρ vsρ) with | none => rw [htα] at hinf; cases hinf | some tα =>
          rw [htα, Option.bind_some] at hinf
          by_cases hcα : conv kE ℓ fuel n tα (.sort (fl.inst flsρ)) = true
          · simp only [hcα, ↓reduceIte, Option.bind_some] at hinf
            cases hvα : eval kE ℓ fuel α (VEnv.mk flsρ vsρ) with | none => rw [hvα] at hinf; cases hinf | some vα =>
            rw [hvα, Option.bind_some] at hinf
            cases htr : infer kE ℓ fuel n r (VEnv.mk flsρ vsρ) with | none => rw [htr] at hinf; cases hinf | some tr =>
            rw [htr, Option.bind_some] at hinf
            cases hrel : eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[fl.inst flsρ] [vα]) with
            | none => rw [hrel] at hinf; cases hinf
            | some relTy =>
              rw [hrel, Option.bind_some] at hinf
              by_cases hcr : conv kE ℓ fuel n tr relTy = true
              · simp only [hcr, ↓reduceIte, Option.bind_some, Option.some.injEq] at hinf
                subst hinf
                have hl' := hrl.inst hρls hdρls
                obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hΓ hρ' hσ htα
                have ⟨_, hTαSort⟩ := hαTy.regular
                have hαConv := ih.conv hΓ htαRep (.sort hl') hTαSort Defeq.sortDF hcα
                have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl.inst ls⟧ :=
                  (TypeEq.ofDefEq hαConv).conv hαTy
                obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hαDen hρ' hvα
                have hαEq := hdefα _ hαSort
                obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hΓ hρ' hσ htr
                have hrelEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vα]) (fun _ => rl.inst ls) (fun _ => rα) :=
                  .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
                    rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
                obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
                have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
                    .sort (Level.imax ⟦rl.inst ls⟧ (Level.imax ⟦rl.inst ls⟧ .one)) :=
                  .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
                    (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
                have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl.inst ls) j⟧).subst (fun _ => rα) =
                    Quot.relType rα := by
                  simp [Quot.relType, Expr.instL, Expr.subst]
                have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
                have ⟨_, hTrSort⟩ := hrTy.regular
                have hrConv := ih.conv hΓ htrRep hrRel hTrSort hRelEq.right hcr
                have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
                  ((TypeEq.ofDefEq hrConv).trans ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
                refine ⟨.quot η ⟦rl⟧ α' r', .sort ⟦rl.inst ls⟧, .quot hlu hrl hαDen hrDen, .sort hl', ?_⟩
                simp only [Expr.instL, Expr.subst, level_inst_mk]
                exact Defeq.quotDF hαSort hrTy'
              · simp only [Bool.not_eq_true] at hcr; simp [hcr] at hinf
          · simp only [Bool.not_eq_true] at hcα; simp [hcα] at hinf
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
      | _ => simp at hinf
  | quotMk pos fl α r a =>
    simp only [infer, VEnv.levels] at hinf
    cases hq : kE[pos]? with
    | none => simp [hq] at hinf
    | some ent =>
      simp only [hq] at hinf
      cases ent with
      | quot eqPos =>
        simp only [Bind.bind] at hinf
        by_cases hv : checkLevelValid flsρ.size fl = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          rw [hρls] at hv
          obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
          obtain ⟨η, hlu, _⟩ := hkE.getQuot hq
          cases htα : infer kE ℓ fuel n α (VEnv.mk flsρ vsρ) with | none => rw [htα] at hinf; cases hinf | some tα =>
          rw [htα, Option.bind_some] at hinf
          by_cases hcα : conv kE ℓ fuel n tα (.sort (fl.inst flsρ)) = true
          · simp only [hcα, ↓reduceIte, Option.bind_some] at hinf
            cases hvα : eval kE ℓ fuel α (VEnv.mk flsρ vsρ) with | none => rw [hvα] at hinf; cases hinf | some vα =>
            rw [hvα, Option.bind_some] at hinf
            cases htr : infer kE ℓ fuel n r (VEnv.mk flsρ vsρ) with | none => rw [htr] at hinf; cases hinf | some tr =>
            rw [htr, Option.bind_some] at hinf
            cases hrel : eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[fl.inst flsρ] [vα]) with
            | none => rw [hrel] at hinf; cases hinf
            | some relTy =>
              rw [hrel, Option.bind_some] at hinf
              by_cases hcr : conv kE ℓ fuel n tr relTy = true
              · simp only [hcr, ↓reduceIte, Option.bind_some] at hinf
                cases hvr : eval kE ℓ fuel r (VEnv.mk flsρ vsρ) with | none => rw [hvr] at hinf; cases hinf | some vr =>
                rw [hvr, Option.bind_some] at hinf
                cases hta : infer kE ℓ fuel n a (VEnv.mk flsρ vsρ) with | none => rw [hta] at hinf; cases hinf | some ta =>
                rw [hta, Option.bind_some] at hinf
                by_cases hca : conv kE ℓ fuel n ta vα = true
                · simp only [hca, ↓reduceIte, Option.bind_some, Option.some.injEq] at hinf
                  subst hinf
                  have hl' := hrl.inst hρls hdρls
                  obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hΓ hρ' hσ htα
                  have ⟨_, hTαSort⟩ := hαTy.regular
                  have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl.inst ls⟧ :=
                    (TypeEq.ofDefEq (ih.conv hΓ htαRep (.sort hl') hTαSort Defeq.sortDF hcα)).conv hαTy
                  obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hαDen hρ' hvα
                  have hαEq := hdefα _ hαSort
                  obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hΓ hρ' hσ htr
                  have hrelEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vα]) (fun _ => rl.inst ls) (fun _ => rα) :=
                    .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
                      rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
                  obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
                  have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
                      .sort (Level.imax ⟦rl.inst ls⟧ (Level.imax ⟦rl.inst ls⟧ .one)) :=
                    .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
                      (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
                  have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl.inst ls) j⟧).subst (fun _ => rα) =
                      Quot.relType rα := by
                    simp [Quot.relType, Expr.instL, Expr.subst]
                  have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
                  have ⟨_, hTrSort⟩ := hrTy.regular
                  have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
                    ((TypeEq.ofDefEq (ih.conv hΓ htrRep hrRel hTrSort hRelEq.right hcr)).trans
                      ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
                  obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hrDen hρ' hvr
                  have hrEq := hdefr _ hrTy'
                  obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hΓ hρ' hσ hta
                  have ⟨_, hTaSort⟩ := haTy.regular
                  have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : (α'.instL fun j => ⟦ls j⟧).subst σ :=
                    ((TypeEq.ofDefEq (ih.conv hΓ htaRep hrα hTaSort hαEq.right hca)).trans (.ofDefEq hαEq.symm)).conv haTy
                  have hqEq := Defeq.quotDF (η := η) hαEq hrEq
                  refine ⟨.quotMk η ⟦rl⟧ α' r' a', .quot η ⟦rl.inst ls⟧ rα rr,
                    .quotMk hlu hrl hαDen hrDen haDen,
                    .neutral (sp' := []) (.quot hlu hl' hrα hrr) rfl (fun _ hi => absurd hi (by simp)), ?_⟩
                  simp only [Expr.instL, Expr.subst, level_inst_mk]
                  exact (TypeEq.ofDefEq hqEq).conv (Defeq.quotMkDF hαSort hrTy' haTy')
                · simp only [Bool.not_eq_true] at hca; simp [hca] at hinf
              · simp only [Bool.not_eq_true] at hcr; simp [hcr] at hinf
          · simp only [Bool.not_eq_true] at hcα; simp [hcα] at hinf
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
      | _ => simp at hinf
  | quotLift pos fl₁ fl₂ α r β f h a =>
    simp only [infer, VEnv.levels] at hinf
    cases hq : kE[pos]? with
    | none => simp [hq] at hinf
    | some ent =>
      simp only [hq] at hinf
      cases ent with
      | quot eqPos =>
        simp only [Bind.bind] at hinf
        by_cases hv : (checkLevelValid flsρ.size fl₁ && checkLevelValid flsρ.size fl₂) = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          simp only [Bool.and_eq_true] at hv
          rw [hρls] at hv
          obtain ⟨rl₁, hrl₁⟩ := checkLevelValid_sound hv.1
          obtain ⟨rl₂, hrl₂⟩ := checkLevelValid_sound hv.2
          obtain ⟨η, hlu, heqLu⟩ := hkE.getQuot hq
          cases htα : infer kE ℓ fuel n α (VEnv.mk flsρ vsρ) with | none => rw [htα] at hinf; cases hinf | some tα =>
          rw [htα, Option.bind_some] at hinf
          by_cases hcα : conv kE ℓ fuel n tα (.sort (fl₁.inst flsρ)) = true
          · simp only [hcα, ↓reduceIte, Option.bind_some] at hinf
            cases hvα : eval kE ℓ fuel α (VEnv.mk flsρ vsρ) with | none => rw [hvα] at hinf; cases hinf | some vα =>
            rw [hvα, Option.bind_some] at hinf
            cases htr : infer kE ℓ fuel n r (VEnv.mk flsρ vsρ) with | none => rw [htr] at hinf; cases hinf | some tr =>
            rw [htr, Option.bind_some] at hinf
            cases hrel : eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[fl₁.inst flsρ] [vα]) with
            | none => rw [hrel] at hinf; cases hinf | some relTy =>
            rw [hrel, Option.bind_some] at hinf
            by_cases hcr : conv kE ℓ fuel n tr relTy = true
            · simp only [hcr, ↓reduceIte, Option.bind_some] at hinf
              cases hvr : eval kE ℓ fuel r (VEnv.mk flsρ vsρ) with | none => rw [hvr] at hinf; cases hinf | some vr =>
              rw [hvr, Option.bind_some] at hinf
              cases htβ : infer kE ℓ fuel n β (VEnv.mk flsρ vsρ) with | none => rw [htβ] at hinf; cases hinf | some tβ =>
              rw [htβ, Option.bind_some] at hinf
              by_cases hcβ : conv kE ℓ fuel n tβ (.sort (fl₂.inst flsρ)) = true
              · simp only [hcβ, ↓reduceIte, Option.bind_some] at hinf
                cases hvβ : eval kE ℓ fuel β (VEnv.mk flsρ vsρ) with | none => rw [hvβ] at hinf; cases hinf | some vβ =>
                rw [hvβ, Option.bind_some] at hinf
                cases htf : infer kE ℓ fuel n f (VEnv.mk flsρ vsρ) with | none => rw [htf] at hinf; cases hinf | some tf =>
                rw [htf, Option.bind_some] at hinf
                cases harr : eval kE ℓ fuel kArrowExpr (VEnv.mk #[] [vβ, vα]) with
                | none => rw [harr] at hinf; cases hinf | some arrTy =>
                rw [harr, Option.bind_some] at hinf
                by_cases hcf : conv kE ℓ fuel n tf arrTy = true
                · simp only [hcf, ↓reduceIte, Option.bind_some] at hinf
                  cases hvf : eval kE ℓ fuel f (VEnv.mk flsρ vsρ) with | none => rw [hvf] at hinf; cases hinf | some vf =>
                  rw [hvf, Option.bind_some] at hinf
                  cases hth : infer kE ℓ fuel n h (VEnv.mk flsρ vsρ) with | none => rw [hth] at hinf; cases hinf | some th =>
                  rw [hth, Option.bind_some] at hinf
                  cases hcompat : eval kE ℓ fuel (kQuotCompatTypeExpr eqPos)
                      (VEnv.mk #[fl₁.inst flsρ, fl₂.inst flsρ] [vf, vβ, vr, vα]) with
                  | none => rw [hcompat] at hinf; cases hinf | some compatTy =>
                  rw [hcompat, Option.bind_some] at hinf
                  by_cases hch : conv kE ℓ fuel n th compatTy = true
                  · simp only [hch, ↓reduceIte, Option.bind_some] at hinf
                    cases hta : infer kE ℓ fuel n a (VEnv.mk flsρ vsρ) with | none => rw [hta] at hinf; cases hinf | some ta =>
                    rw [hta, Option.bind_some] at hinf
                    by_cases hca : conv kE ℓ fuel n ta (.neutral (.quot pos (fl₁.inst flsρ) vα vr) []) = true
                    · simp only [hca, ↓reduceIte, Option.bind_some, Option.some.injEq] at hinf
                      subst hinf
                      have hl₁' := hrl₁.inst hρls hdρls
                      have hl₂' := hrl₂.inst hρls hdρls
                      -- α
                      obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hΓ hρ' hσ htα
                      have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl₁.inst ls⟧ :=
                        (TypeEq.ofDefEq (ih.conv hΓ htαRep (.sort hl₁') hαTy.regular.choose_spec Defeq.sortDF hcα)).conv hαTy
                      obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hαDen hρ' hvα
                      have hαEq := hdefα _ hαSort
                      -- r
                      obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hΓ hρ' hσ htr
                      have hrelEnv : EnvRep E Γ (VEnv.mk #[fl₁.inst flsρ] [vα]) (fun _ => rl₁.inst ls) (fun _ => rα) :=
                        .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl₁')
                          rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
                      obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
                      have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
                          .sort (Level.imax ⟦rl₁.inst ls⟧ (Level.imax ⟦rl₁.inst ls⟧ .one)) :=
                        .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
                          (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
                      have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl₁.inst ls) j⟧).subst (fun _ => rα) =
                          Quot.relType rα := by simp [Quot.relType, Expr.instL, Expr.subst]
                      have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
                      have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
                        ((TypeEq.ofDefEq (ih.conv hΓ htrRep hrRel hrTy.regular.choose_spec hRelEq.right hcr)).trans
                          ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
                      obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hrDen hρ' hvr
                      have hrEq := hdefr _ hrTy'
                      -- β
                      obtain ⟨β', Tβ, hβDen, htβRep, hβTy⟩ := ih.infer hΓ hρ' hσ htβ
                      have hβSort : E[Γ] ⊢ (β'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl₂.inst ls⟧ :=
                        (TypeEq.ofDefEq (ih.conv hΓ htβRep (.sort hl₂') hβTy.regular.choose_spec Defeq.sortDF hcβ)).conv hβTy
                      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hΓ hβDen hρ' hvβ
                      have hβEq := hdefβ _ hβSort
                      -- f
                      obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hΓ hρ' hσ htf
                      have harrEnv : EnvRep E Γ (VEnv.mk #[] [vβ, vα]) Fin.elim0 ![rα, rβ] :=
                        .mk rfl (fun j => j.elim0) rfl (fun idx hidx => by
                          match idx, hidx with | 0, _ => exact hrβ | 1, _ => exact hrα)
                      obtain ⟨rArr, hrArr, hdefArr⟩ := ih.eval hΓ kArrowExpr_denotes harrEnv harr
                      have harrCongr : E[Γ] ⊢ .forallE ((α'.instL fun j => ⟦ls j⟧).subst σ) (((β'.instL fun j => ⟦ls j⟧).subst σ).wk) ≡
                          .forallE rα rβ.wk : .sort (Level.imax ⟦rl₁.inst ls⟧ ⟦rl₂.inst ls⟧) :=
                        .forallEDF hαEq (hβEq.wk _) (.snocConv hαEq (hβEq.wk _))
                      have harrSub : ((.forallE (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) : Expr ζ 0 2).instL fun j => ⟦Fin.elim0 j⟧).subst ![rα, rβ] =
                          .forallE rα rβ.wk := by simp [Expr.instL, Expr.subst]
                      have hArrEq := hdefArr _ (harrSub.symm ▸ harrCongr.right)
                      have hfTy' : E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ :
                          .forallE ((α'.instL fun j => ⟦ls j⟧).subst σ) (((β'.instL fun j => ⟦ls j⟧).subst σ).wk) :=
                        ((TypeEq.ofDefEq (ih.conv hΓ htfRep hrArr hfTy.regular.choose_spec hArrEq.right hcf)).trans
                          ((TypeEq.ofDefEq hArrEq.symm).trans (.ofDefEq (harrSub ▸ harrCongr.symm)))).conv hfTy
                      obtain ⟨rf, hrf, hdeff⟩ := ih.eval hΓ hfDen hρ' hvf
                      have hfEq := hdeff _ hfTy'
                      -- h (compatibility proof)
                      obtain ⟨h', Th, hhDen, hthRep, hhTy⟩ := ih.infer hΓ hρ' hσ hth
                      have hcompatEnv : EnvRep E Γ (VEnv.mk #[fl₁.inst flsρ, fl₂.inst flsρ] [vf, vβ, vr, vα])
                          ![rl₁.inst ls, rl₂.inst ls] ![rα, rr, rβ, rf] :=
                        .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl₁' | 1, _ => exact hl₂')
                          rfl (fun idx hidx => by
                            match idx, hidx with
                            | 0, _ => exact hrf | 1, _ => exact hrβ | 2, _ => exact hrr | 3, _ => exact hrα)
                      obtain ⟨rCompat, hrCompat, hdefCompat⟩ := ih.eval hΓ (kQuotCompatTypeExpr_denotes heqLu) hcompatEnv hcompat
                      have hcompatSub : ∀ (αx rx βx fx : Expr ζ ℓ n),
                          ((Quot.compatType (ℓ := 2) (E.get η).eqHead (.param ⟨1, by omega⟩)
                            (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩)).instL
                            fun j => ⟦(![rl₁.inst ls, rl₂.inst ls] : Fin 2 → RawLevel ℓ) j⟧).subst ![αx, rx, βx, fx] =
                          Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧ αx rx βx fx := by
                        intro αx rx βx fx
                        unfold Quot.compatType Quot.eqApp
                        simp only [Expr.instL, Expr.subst, Level.inst_param, InstLevel.inst_tuple,
                          Expr.wk_wk, Expr.wk, Expr.wkFrom, Matrix.cons_val_zero, Matrix.cons_val_one]
                        congr 1; · rfl
                        congr 1; · rfl
                        congr 1
                        · simp [Subst.lift, Expr.wk]
                        · congr 1
                          · funext j; match j with | ⟨0, _⟩ => rfl
                          · funext p; match p with
                            | ⟨0, _⟩ => simp [Subst.lift, Expr.wk]
                            | ⟨1, _⟩ => simp [Subst.lift, Expr.wk]
                          · funext i; match i with | ⟨0, _⟩ => simp [Subst.lift, Expr.wk]
                      -- Well-typedness of `Quot.compatType` at `(α', r', β', f')` and transport to `(rα, rr, rβ, rf)`
                      have hcompatTy : E[Γ] ⊢ Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧
                          ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ)
                          ((β'.instL fun j => ⟦ls j⟧).subst σ) ((f'.instL fun j => ⟦ls j⟧).subst σ) : .prop := by
                        have hEqB := hE.eqBlock η
                        have hΓ1 : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨_, hαSort⟩
                        have hΓ2 : E[(Γ.snoc _).snoc (Expr.wk _)] ⊢ ok := hΓ1.snoc ⟨_, hαSort.wk _⟩
                        have ha1 : E[(Γ.snoc _).snoc (Expr.wk _)] ⊢ .var ⟨n, by omega⟩ : (Expr.wk _).wk := by
                          simpa [Ctx.get_snoc] using hΓ2.var ⟨n, by omega⟩
                        have ha2 : E[(Γ.snoc _).snoc (Expr.wk _)] ⊢ .var (Fin.last (n + 1)) : (Expr.wk _).wk := by
                          simpa [Ctx.get_last] using hΓ2.var (Fin.last (n + 1))
                        have hr2 := (hrTy'.wk _).wk _
                        have hrap1 := Defeq.appDF ((hαSort.wk _).wk _) (.forallEDF (((hαSort.wk _).wk _).wk _) .sortDF (.snocConv (((hαSort.wk _).wk _).wk _) .sortDF))
                          hr2 ha1 (by simp; exact .forallEDF ((hαSort.wk _).wk _) .sortDF (.snocConv ((hαSort.wk _).wk _) .sortDF))
                        have hrap2 : E[(Γ.snoc _).snoc (Expr.wk _)] ⊢ .app (.app (((r'.instL fun j => ⟦ls j⟧).subst σ).wk.wk) (.var ⟨n, by omega⟩)) (.var (Fin.last (n + 1))) : .prop :=
                          Defeq.appDF ((hαSort.wk _).wk _) .sortDF (by simpa using hrap1) ha2 .sortDF
                        have hΓ3 : E[((Γ.snoc _).snoc (Expr.wk _)).snoc _] ⊢ ok := hΓ2.snoc ⟨_, hrap2⟩
                        have hβ3 := ((hβSort.wk _).wk _).wk _
                        have hf3 := ((hfTy'.wk _).wk _).wk _
                        have hfa1 : E[_] ⊢ .app (((f'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk) (.var ⟨n, by omega⟩) : ((β'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk := by
                          have hv1 : E[_] ⊢ .var ⟨n, by omega⟩ : (((α'.instL fun j => ⟦ls j⟧).subst σ).wk.wk).wk := by
                            simpa [Ctx.get_snoc] using hΓ3.var ⟨n, by omega⟩
                          simpa [Expr.wk_inst] using Defeq.appDF (((hαSort.wk _).wk _).wk _) (hβ3.wk _) hf3 hv1 (by simpa [Expr.wk_inst] using hβ3)
                        have hfa2 : E[_] ⊢ .app (((f'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk) (.var ⟨n + 1, by omega⟩) : ((β'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk := by
                          have hv2 : E[_] ⊢ .var ⟨n + 1, by omega⟩ : (((α'.instL fun j => ⟦ls j⟧).subst σ).wk.wk).wk := by
                            simpa [Ctx.get_snoc] using hΓ3.var ⟨n + 1, by omega⟩
                          simpa [Expr.wk_inst] using Defeq.appDF (((hαSort.wk _).wk _).wk _) (hβ3.wk _) hf3 hv2 (by simpa [Expr.wk_inst] using hβ3)
                        have heqTy : E[_] ⊢ Quot.eqApp (E.get η).eqHead ⟦rl₂.inst ls⟧
                            (((β'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk)
                            (.app (((f'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk) (.var ⟨n, by omega⟩))
                            (.app (((f'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk) (.var ⟨n + 1, by omega⟩)) : .prop := by
                          have h1 := Defeq.indDF (η := (E.get η).eqHead) (s := ⟨0, by decide⟩) (ls := ![⟦rl₂.inst ls⟧])
                            (ps₁ := ![((β'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk, .app (((f'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk) (.var ⟨n, by omega⟩)])
                            (is₁ := ![.app (((f'.instL fun j => ⟦ls j⟧).subst σ).wk.wk.wk) (.var ⟨n + 1, by omega⟩)])
                            (fun p => by
                              rw [Inductive.paramType, hEqB]
                              match p with
                              | ⟨0, _⟩ => simpa [Eq.block, Eq.params] using hβ3
                              | ⟨1, _⟩ => simpa [Eq.block, Eq.params] using hfa1)
                            (fun i => by
                              rw [Inductive.indexType, hEqB]
                              match i with
                              | ⟨0, _⟩ => simpa [Eq.block, Eq.indices] using hfa2)
                          simpa [Quot.eqApp, hEqB, Eq.block] using h1
                        have h3 := Defeq.forallEDF hrap2 heqTy heqTy
                        have h2 := Defeq.forallEDF (hαSort.wk _) h3 h3
                        simpa [Quot.compatType] using Defeq.forallEDF hαSort h2 h2
                      have hcompatCongr : E[Γ] ⊢
                          Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧
                            ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ)
                            ((β'.instL fun j => ⟦ls j⟧).subst σ) ((f'.instL fun j => ⟦ls j⟧).subst σ) ≡
                          Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧ rα rr rβ rf : .prop := by
                        rw [← hcompatSub, ← hcompatSub]
                        refine Defeq.subst_congr_or_eq hE hΓ ?_ (hcompatSub _ _ _ _ ▸ hcompatTy)
                        intro v
                        match v with
                        | ⟨0, _⟩ => exact .inr ⟨_, hαEq⟩
                        | ⟨1, _⟩ => exact .inr ⟨_, hrEq⟩
                        | ⟨2, _⟩ => exact .inr ⟨_, hβEq⟩
                        | ⟨3, _⟩ => exact .inr ⟨_, hfEq⟩
                      have hCompatEq := hdefCompat _ ((hcompatSub rα rr rβ rf).symm ▸ hcompatCongr.right)
                      have hhTy' : E[Γ] ⊢ (h'.instL fun j => ⟦ls j⟧).subst σ :
                          Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧
                            ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ)
                            ((β'.instL fun j => ⟦ls j⟧).subst σ) ((f'.instL fun j => ⟦ls j⟧).subst σ) :=
                        ((TypeEq.ofDefEq (ih.conv hΓ hthRep hrCompat hhTy.regular.choose_spec hCompatEq.right hch)).trans
                          ((TypeEq.ofDefEq hCompatEq.symm).trans (.ofDefEq (hcompatSub rα rr rβ rf ▸ hcompatCongr.symm)))).conv hhTy
                      -- a
                      obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hΓ hρ' hσ hta
                      have hqEq := Defeq.quotDF (η := η) hαEq hrEq
                      have hqRep : Val.Rep E Γ (.neutral (.quot pos (fl₁.inst flsρ) vα vr) []) (.quot η ⟦rl₁.inst ls⟧ rα rr) :=
                        .neutral (sp' := []) (.quot hlu hl₁' hrα hrr) rfl (fun _ hi => absurd hi (by simp))
                      have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ :
                          .quot η ⟦rl₁.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) :=
                        ((TypeEq.ofDefEq (ih.conv hΓ htaRep hqRep haTy.regular.choose_spec hqEq.right hca)).trans
                          (.ofDefEq hqEq.symm)).conv haTy
                      refine ⟨.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a', rβ,
                        .quotLift hlu hrl₁ hrl₂ hαDen hrDen hβDen hfDen hhDen haDen, hrβ, ?_⟩
                      simp only [Expr.instL, Expr.subst, level_inst_mk]
                      exact (TypeEq.ofDefEq hβEq).conv (Defeq.quotLiftDF hαSort hrTy' hβSort hfTy' hhTy' haTy')
                    · simp only [Bool.not_eq_true] at hca; simp [hca] at hinf
                  · simp only [Bool.not_eq_true] at hch; simp [hch] at hinf
                · simp only [Bool.not_eq_true] at hcf; simp [hcf] at hinf
              · simp only [Bool.not_eq_true] at hcβ; simp [hcβ] at hinf
            · simp only [Bool.not_eq_true] at hcr; simp [hcr] at hinf
          · simp only [Bool.not_eq_true] at hcα; simp [hcα] at hinf
        · simp only [Bool.not_eq_true] at hv; simp [hv, guard] at hinf
      | _ => simp at hinf
  | quotInd pos fl α r β f a =>
    simp only [infer, VEnv.levels] at hinf
    cases hq : kE[pos]? with
    | none => simp [hq] at hinf
    | some ent =>
      simp only [hq] at hinf
      cases ent with
      | quot eqPos =>
        simp only [Bind.bind] at hinf
        by_cases hv : checkLevelValid flsρ.size fl = true
        · simp only [hv, guard, pure, ↓reduceIte, Option.bind_some] at hinf
          rw [hρls] at hv
          obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
          obtain ⟨η, hlu, _⟩ := hkE.getQuot hq
          cases htα : infer kE ℓ fuel n α (VEnv.mk flsρ vsρ) with | none => rw [htα] at hinf; cases hinf | some tα =>
          rw [htα, Option.bind_some] at hinf
          by_cases hcα : conv kE ℓ fuel n tα (.sort (fl.inst flsρ)) = true
          · simp only [hcα, ↓reduceIte, Option.bind_some] at hinf
            cases hvα : eval kE ℓ fuel α (VEnv.mk flsρ vsρ) with | none => rw [hvα] at hinf; cases hinf | some vα =>
            rw [hvα, Option.bind_some] at hinf
            cases htr : infer kE ℓ fuel n r (VEnv.mk flsρ vsρ) with | none => rw [htr] at hinf; cases hinf | some tr =>
            rw [htr, Option.bind_some] at hinf
            cases hrel : eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[fl.inst flsρ] [vα]) with
            | none => rw [hrel] at hinf; cases hinf | some relTy =>
            rw [hrel, Option.bind_some] at hinf
            by_cases hcr : conv kE ℓ fuel n tr relTy = true
            · simp only [hcr, ↓reduceIte, Option.bind_some] at hinf
              cases hvr : eval kE ℓ fuel r (VEnv.mk flsρ vsρ) with | none => rw [hvr] at hinf; cases hinf | some vr =>
              rw [hvr, Option.bind_some] at hinf
              cases htβ : infer kE ℓ fuel n β (VEnv.mk flsρ vsρ) with | none => rw [htβ] at hinf; cases hinf | some tβ =>
              rw [htβ, Option.bind_some] at hinf
              cases hmot : eval kE ℓ fuel (kQuotMotiveTypeExpr pos) (VEnv.mk #[fl.inst flsρ] [vr, vα]) with
              | none => rw [hmot] at hinf; cases hinf | some motTy =>
              rw [hmot, Option.bind_some] at hinf
              by_cases hcβ : conv kE ℓ fuel n tβ motTy = true
              · simp only [hcβ, ↓reduceIte, Option.bind_some] at hinf
                cases hvβ : eval kE ℓ fuel β (VEnv.mk flsρ vsρ) with | none => rw [hvβ] at hinf; cases hinf | some vβ =>
                rw [hvβ, Option.bind_some] at hinf
                cases htf : infer kE ℓ fuel n f (VEnv.mk flsρ vsρ) with | none => rw [htf] at hinf; cases hinf | some tf =>
                rw [htf, Option.bind_some] at hinf
                cases hmin : eval kE ℓ fuel (kQuotMinorTypeExpr pos) (VEnv.mk #[fl.inst flsρ] [vβ, vr, vα]) with
                | none => rw [hmin] at hinf; cases hinf | some minTy =>
                rw [hmin, Option.bind_some] at hinf
                by_cases hcf : conv kE ℓ fuel n tf minTy = true
                · simp only [hcf, ↓reduceIte, Option.bind_some] at hinf
                  cases hta : infer kE ℓ fuel n a (VEnv.mk flsρ vsρ) with | none => rw [hta] at hinf; cases hinf | some ta =>
                  rw [hta, Option.bind_some] at hinf
                  by_cases hca : conv kE ℓ fuel n ta (.neutral (.quot pos (fl.inst flsρ) vα vr) []) = true
                  · simp only [hca, ↓reduceIte, Option.bind_some] at hinf
                    cases hva : eval kE ℓ fuel a (VEnv.mk flsρ vsρ) with | none => rw [hva] at hinf; cases hinf | some va =>
                    rw [hva, Option.bind_some] at hinf
                    have hl' := hrl.inst hρls hdρls
                    -- α
                    obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hΓ hρ' hσ htα
                    have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl.inst ls⟧ :=
                      (TypeEq.ofDefEq (ih.conv hΓ htαRep (.sort hl') hαTy.regular.choose_spec Defeq.sortDF hcα)).conv hαTy
                    obtain ⟨rα, hrα, hdefα⟩ := ih.eval hΓ hαDen hρ' hvα
                    have hαEq := hdefα _ hαSort
                    -- r
                    obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hΓ hρ' hσ htr
                    have hrelEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vα]) (fun _ => rl.inst ls) (fun _ => rα) :=
                      .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
                        rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
                    obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
                    have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
                        .sort (Level.imax ⟦rl.inst ls⟧ (Level.imax ⟦rl.inst ls⟧ .one)) :=
                      .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
                        (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
                    have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl.inst ls) j⟧).subst (fun _ => rα) =
                        Quot.relType rα := by simp [Quot.relType, Expr.instL, Expr.subst]
                    have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
                    have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
                      ((TypeEq.ofDefEq (ih.conv hΓ htrRep hrRel hrTy.regular.choose_spec hRelEq.right hcr)).trans
                        ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
                    obtain ⟨rr, hrr, hdefr⟩ := ih.eval hΓ hrDen hρ' hvr
                    have hrEq := hdefr _ hrTy'
                    have hqEq := Defeq.quotDF (η := η) hαEq hrEq
                    -- β
                    obtain ⟨β', Tβ, hβDen, htβRep, hβTy⟩ := ih.infer hΓ hρ' hσ htβ
                    have hmotEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vr, vα]) (fun _ => rl.inst ls) ![rα, rr] :=
                      .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
                        rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrr | 1, _ => exact hrα)
                    obtain ⟨rMot, hrMot, hdefMot⟩ := ih.eval hΓ (kQuotMotiveTypeExpr_denotes hlu) hmotEnv hmot
                    have hmotCongr : E[Γ] ⊢ Quot.motiveType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ≡
                        Quot.motiveType η ⟦rl.inst ls⟧ rα rr : .sort (Level.imax ⟦rl.inst ls⟧ .one) :=
                      .forallEDF hqEq .sortDF (.snocConv hqEq .sortDF)
                    have hmotSub : ((Quot.motiveType (ℓ := 1) η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)).instL
                        fun j => ⟦(fun _ => rl.inst ls) j⟧).subst ![rα, rr] =
                        Quot.motiveType η ⟦rl.inst ls⟧ rα rr := by
                      simp [Quot.motiveType, Expr.instL, Expr.subst, Level.inst_param]
                    have hMotEq := hdefMot _ (hmotSub.symm ▸ hmotCongr.right)
                    have hβTy' : E[Γ] ⊢ (β'.instL fun j => ⟦ls j⟧).subst σ :
                        Quot.motiveType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) :=
                      ((TypeEq.ofDefEq (ih.conv hΓ htβRep hrMot hβTy.regular.choose_spec hMotEq.right hcβ)).trans
                        ((TypeEq.ofDefEq hMotEq.symm).trans (.ofDefEq (hmotSub ▸ hmotCongr.symm)))).conv hβTy
                    obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hΓ hβDen hρ' hvβ
                    have hβEq := hdefβ _ hβTy'
                    -- f
                    obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hΓ hρ' hσ htf
                    have hminEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vβ, vr, vα]) (fun _ => rl.inst ls) ![rα, rr, rβ] :=
                      .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
                        rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrβ | 1, _ => exact hrr | 2, _ => exact hrα)
                    obtain ⟨rMin, hrMin, hdefMin⟩ := ih.eval hΓ (kQuotMinorTypeExpr_denotes hlu) hminEnv hmin
                    have hminSub : ∀ (αx rx βx : Expr ζ ℓ n),
                        ((Quot.minorType (ℓ := 1) η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)).instL
                          fun j => ⟦(fun _ => rl.inst ls) j⟧).subst ![αx, rx, βx] =
                        Quot.minorType η ⟦rl.inst ls⟧ αx rx βx := by
                      intro αx rx βx
                      simp [Quot.minorType, Expr.instL, Expr.subst, Level.inst_param, Subst.lift, Expr.wk]
                    have hminTy : E[Γ] ⊢ Quot.minorType η ⟦rl.inst ls⟧
                        ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ((β'.instL fun j => ⟦ls j⟧).subst σ) :
                        .sort (Level.imax ⟦rl.inst ls⟧ .zero) := by
                      have hΓ1 : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨_, hαSort⟩
                      have hv0 : E[Γ.snoc _] ⊢ .var (Fin.last n) : ((α'.instL fun j => ⟦ls j⟧).subst σ).wk := by
                        simpa [Ctx.get_last] using hΓ1.var (Fin.last n)
                      have hmk : E[Γ.snoc _] ⊢ .quotMk η ⟦rl.inst ls⟧ _ _ (.var (Fin.last n)) : .quot η ⟦rl.inst ls⟧ _ _ :=
                        Defeq.quotMkDF (hαSort.wk _) (hrTy'.wk _) hv0
                      have happ : E[Γ.snoc _] ⊢ .app (((β'.instL fun j => ⟦ls j⟧).subst σ).wk) (.quotMk η ⟦rl.inst ls⟧ _ _ (.var (Fin.last n))) : .prop :=
                        Defeq.appDF (hqEq.left.wk _) .sortDF (hβTy'.wk _) hmk .sortDF
                      simpa [Quot.minorType] using Defeq.forallEDF hαSort happ happ
                    have hminCongr : E[Γ] ⊢
                        Quot.minorType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ((β'.instL fun j => ⟦ls j⟧).subst σ) ≡
                        Quot.minorType η ⟦rl.inst ls⟧ rα rr rβ : .sort (Level.imax ⟦rl.inst ls⟧ .zero) := by
                      rw [← hminSub, ← hminSub]
                      refine Defeq.subst_congr_or_eq hE hΓ ?_ (hminSub _ _ _ ▸ hminTy)
                      intro v; match v with
                      | ⟨0, _⟩ => exact .inr ⟨_, hαEq⟩
                      | ⟨1, _⟩ => exact .inr ⟨_, hrEq⟩
                      | ⟨2, _⟩ => exact .inr ⟨_, hβEq⟩
                    have hMinEq := hdefMin _ ((hminSub rα rr rβ).symm ▸ hminCongr.right)
                    have hfTy' : E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ :
                        Quot.minorType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ((β'.instL fun j => ⟦ls j⟧).subst σ) :=
                      ((TypeEq.ofDefEq (ih.conv hΓ htfRep hrMin hfTy.regular.choose_spec hMinEq.right hcf)).trans
                        ((TypeEq.ofDefEq hMinEq.symm).trans (.ofDefEq (hminSub rα rr rβ ▸ hminCongr.symm)))).conv hfTy
                    -- a + apply
                    obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hΓ hρ' hσ hta
                    have hqRep : Val.Rep E Γ (.neutral (.quot pos (fl.inst flsρ) vα vr) []) (.quot η ⟦rl.inst ls⟧ rα rr) :=
                      .neutral (sp' := []) (.quot hlu hl' hrα hrr) rfl (fun _ hi => absurd hi (by simp))
                    have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ :
                        .quot η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) :=
                      ((TypeEq.ofDefEq (ih.conv hΓ htaRep hqRep haTy.regular.choose_spec hqEq.right hca)).trans
                        (.ofDefEq hqEq.symm)).conv haTy
                    obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ haDen hρ' hva
                    have haEq := hdefa _ haTy'
                    obtain ⟨rRes, hrRes, hdefRes⟩ := ih.apply hΓ hrβ hra hinf
                    have hresCongr : E[Γ] ⊢ .app ((β'.instL fun j => ⟦ls j⟧).subst σ) ((a'.instL fun j => ⟦ls j⟧).subst σ) ≡
                        .app rβ ra : .prop :=
                      Defeq.appDF hqEq.left .sortDF hβEq haEq .sortDF
                    have hResEq := hresCongr.trans (hdefRes _ hresCongr.right)
                    refine ⟨.quotInd η ⟦rl⟧ α' r' β' f' a', rRes,
                      .quotInd hlu hrl hαDen hrDen hβDen hfDen haDen, hrRes, ?_⟩
                    simp only [Expr.instL, Expr.subst, level_inst_mk]
                    exact (TypeEq.ofDefEq hResEq).conv (Defeq.quotIndDF hαSort hrTy' hβTy' hfTy' haTy' hresCongr.left)
                  · simp only [Bool.not_eq_true] at hca; simp [hca] at hinf
                · simp only [Bool.not_eq_true] at hcf; simp [hcf] at hinf
              · simp only [Bool.not_eq_true] at hcβ; simp [hcβ] at hinf
            · simp only [Bool.not_eq_true] at hcr; simp [hcr] at hinf
          · simp only [Bool.not_eq_true] at hcα; simp [hcα] at hinf
        · simp only [Bool.not_eq_true] at hv
          simp only [hv, Bool.false_eq_true, ↓reduceIte, guard, failure, Option.bind_none] at hinf
          cases hinf
      | _ => simp at hinf
  | app f a =>
    simp only [infer, Bind.bind] at hinf
    cases htf : infer kE ℓ fuel n f (VEnv.mk flsρ vsρ) with | none => rw [htf] at hinf; cases hinf | some tf =>
    rw [htf, Option.bind_some] at hinf
    cases hta : infer kE ℓ fuel n a (VEnv.mk flsρ vsρ) with | none => rw [hta] at hinf; cases hinf | some ta =>
    rw [hta, Option.bind_some] at hinf
    obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hΓ hρ' hσ htf
    obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hΓ hρ' hσ hta
    -- Handle both fast `lamType` path and general `whnf` → `.pi`/`.lamType` path
    have hlamTypeCase : ∀ {vd : Val} {ρc : VEnv} {bodyc : KExpr} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
        {T' : Expr ζ ℓ n},
        Val.Rep E Γ (.lamType vd ρc bodyc) (.forallE D B) →
        E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ : .forallE D B →
        (do
          guard (conv kE ℓ fuel n ta vd)
          let va ← eval kE ℓ fuel a (VEnv.mk flsρ vsρ)
          inferOnly kE ℓ fuel n bodyc (ρc.push va)) = some vt →
        ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
          KExpr.Denotes E ℓ₀ k (.app f a) e' ∧
          Val.Rep E Γ vt T ∧
          E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
      intro vd ρc bodyc D B T' hltRep hfPi hstep
      cases hltRep with | @lamType _ _ _ _ _ _ _ ls_c σ_c bodyc' hdom hρc hbodyc htyc =>
      simp only [Bind.bind] at hstep
      by_cases hca : conv kE ℓ fuel n ta vd = true
      · simp only [hca, guard, pure, ↓reduceIte, Option.bind_some] at hstep
        cases hva : eval kE ℓ fuel a (VEnv.mk flsρ vsρ) with | none => rw [hva] at hstep; cases hstep | some va =>
        rw [hva, Option.bind_some] at hstep
        have ⟨_, hπ⟩ := hfPi.regular
        have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hπ.forallE_inv
        have ⟨_, hTaSort⟩ := haTy.regular
        have hconvEq := ih.conv hΓ htaRep hdom hTaSort hD hca
        have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : D := (TypeEq.ofDefEq hconvEq).conv haTy
        obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ haDen hρ' hva
        have haEq := hdefa _ haTy'
        have hbodyInst : E[Γ] ⊢ (bodyc'.instL fun j => ⟦ls_c j⟧).subst (Subst.extend σ_c ra) : B.inst ra := by
          rw [← Expr.inst_subst_lift]
          exact htyc.inst_congr haEq.right
        obtain ⟨R, hRrep, hRty⟩ := ih.inferOnly hΓ hbodyc (hρc.push hra) ⟨B.inst ra, hbodyInst⟩ hstep
        have hBR : E[Γ] ⊢ B.inst ra ≡ R typ := Defeq.uniqTy hE hΓ hbodyInst hRty
        have happ : E[Γ] ⊢ .app ((f'.instL fun j => ⟦ls j⟧).subst σ) ((a'.instL fun j => ⟦ls j⟧).subst σ) :
            B.inst ((a'.instL fun j => ⟦ls j⟧).subst σ) :=
          Defeq.appDF hD hB hfPi haTy' (hB.inst_congr haTy')
        have hBcongr := hB.inst_congr haEq
        refine ⟨.app f' a', R, .app hfDen haDen, hRrep, ?_⟩
        simp only [Expr.instL, Expr.subst]
        exact ((TypeEq.ofDefEq hBcongr).trans hBR).conv happ
      · simp only [Bool.not_eq_true] at hca; simp [hca, guard] at hstep
    match (generalizing := false) tf, htfRep, hinf with
    | .lamType vd ρc bodyc, htfRep, hinf =>
      cases htfRep with | lamType hdom hρc hbodyc htyc =>
      exact hlamTypeCase (.lamType hdom hρc hbodyc htyc) hfTy hinf (T' := _)
    | .sort _, htfRep, hinf | .lam _ _ _, htfRep, hinf | .pi _ _ _, htfRep, hinf | .neutral _ _, htfRep, hinf =>
      cases hwtf : whnf kE ℓ fuel true n _ with
      | none => rw [hwtf] at hinf; cases hinf
      | some wtf =>
        rw [hwtf, Option.bind_some] at hinf
        obtain ⟨rTf, hrTf, hdefTf⟩ := ih.whnf hΓ htfRep ⟨_, hfTy.regular.choose_spec⟩ hwtf
        have ⟨_, hTfSort⟩ := hfTy.regular
        have hfTy' : E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ : rTf :=
          (TypeEq.ofDefEq (hdefTf _ hTfSort)).conv hfTy
        cases wtf with
        | lamType vd ρc bodyc =>
          cases hrTf with | lamType hdom hρc hbodyc htyc =>
          exact hlamTypeCase (.lamType hdom hρc hbodyc htyc) hfTy' hinf (T' := _)
        | pi domc ρc bodyc =>
          cases hrTf with | @pi _ _ _ _ _ ls_c σ_c _ bodyc' hρc hdomc hbodyc =>
          rw [Option.bind_eq_some_iff] at hinf
          obtain ⟨vd, hvd, hinf⟩ := hinf
          by_cases hca : conv kE ℓ fuel n ta vd = true
          · simp only [hca, guard, pure, ↓reduceIte, Option.bind_some] at hinf
            cases hva : eval kE ℓ fuel a (VEnv.mk flsρ vsρ) with | none => rw [hva] at hinf; cases hinf | some va =>
            rw [hva, Option.bind_some] at hinf
            have ⟨_, hπ⟩ := hfTy'.regular
            have ⟨⟨uD, hD⟩, ⟨uB, hB⟩⟩ := hπ.forallE_inv
            obtain ⟨rD, hrD, hdefD⟩ := ih.eval hΓ hdomc hρc hvd
            have hDEq := hdefD _ hD
            have ⟨_, hTaSort⟩ := haTy.regular
            have hconvEq := ih.conv hΓ htaRep hrD hTaSort hDEq.right hca
            have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : _ :=
              ((TypeEq.ofDefEq hconvEq).trans (.ofDefEq hDEq.symm)).conv haTy
            obtain ⟨ra, hra, hdefa⟩ := ih.eval hΓ haDen hρ' hva
            have haEq := hdefa _ haTy'
            obtain ⟨R, hRrep, hdefR⟩ := ih.eval hΓ hbodyc (hρc.push hra) hinf
            have hBcongr := hB.inst_congr haEq
            have hBsub : (bodyc'.instL fun j => ⟦ls_c j⟧).subst (Subst.extend σ_c ra) =
                ((bodyc'.instL fun j => ⟦ls_c j⟧).subst σ_c.lift).inst ra :=
              (Expr.inst_subst_lift _ _ _).symm
            have hREq := hdefR (.sort uB) (hBsub.symm ▸ hBcongr.right)
            have happ : E[Γ] ⊢ .app ((f'.instL fun j => ⟦ls j⟧).subst σ) ((a'.instL fun j => ⟦ls j⟧).subst σ) : _ :=
              Defeq.appDF hD hB hfTy' haTy' (hB.inst_congr haTy')
            refine ⟨.app f' a', R, .app hfDen haDen, hRrep, ?_⟩
            simp only [Expr.instL, Expr.subst]
            exact ((TypeEq.ofDefEq hBcongr).trans (.ofDefEq (hBsub ▸ hREq))).conv happ
          · simp only [Bool.not_eq_true] at hca; simp [hca, guard] at hinf
        | _ => cases hinf
  | lam dom body =>
    simp only [infer, Bind.bind] at hinf
    cases htd : infer kE ℓ fuel n dom (VEnv.mk flsρ vsρ) with | none => rw [htd] at hinf; cases hinf | some td =>
    rw [htd, Option.bind_some] at hinf
    cases hwtd : whnf kE ℓ fuel true n td with | none => rw [hwtd] at hinf; cases hinf | some wtd =>
    rw [hwtd, Option.bind_some] at hinf
    cases wtd with
    | sort u =>
      dsimp only at hinf
      cases hvd : eval kE ℓ fuel dom (VEnv.mk flsρ vsρ) with | none => rw [hvd] at hinf; cases hinf | some vd =>
      rw [hvd, Option.bind_some] at hinf
      cases htb : infer kE ℓ fuel (n + 1) body ((VEnv.mk flsρ vsρ).push (.neutral (.var n vd) [])) with
      | none => rw [htb] at hinf; cases hinf | some tb =>
      rw [htb, Option.bind_some, Option.some.injEq] at hinf; subst hinf
      obtain ⟨dom', Td, hdomDen, htdRep, hdomTy⟩ := ih.infer hΓ hρ' hσ htd
      obtain ⟨rTd, hrTd, hdefTd⟩ := ih.whnf hΓ htdRep ⟨_, hdomTy.regular.choose_spec⟩ hwtd
      cases hrTd with | sort hu =>
      have hdomSort : E[Γ] ⊢ (dom'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
        (TypeEq.ofDefEq (hdefTd _ hdomTy.regular.choose_spec)).conv hdomTy
      obtain ⟨rD, hrD, hdefD⟩ := ih.eval hΓ hdomDen hρ' hvd
      have hDEq := hdefD _ hdomSort
      have hΓ' : E[Γ.snoc rD] ⊢ ok := hΓ.snoc ⟨_, hDEq.right⟩
      have hρ_lift := envRep_lift_var hρ' hrD (.ofDefEq hDEq.right)
      have hσ_lift := envTyped_lift hΓ' hσ
      obtain ⟨body', B, hbodyDen, _, hbodyTy⟩ := ih.infer hΓ' hρ_lift hσ_lift htb
      have hbodyTy' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢
          (body'.instL fun j => ⟦ls j⟧).subst σ.lift : B :=
        Defeq.snocConv hDEq.symm hbodyTy
      have ⟨uB, hBsort⟩ := hbodyTy.regular
      have hBsort' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢ B : .sort uB :=
        Defeq.snocConv hDEq.symm hBsort
      have hlamTy := Defeq.lamDF hDEq hBsort' hBsort hbodyTy' hbodyTy
      have hπEq := Defeq.forallEDF hDEq hBsort' hBsort
      refine ⟨.lam dom' body', .forallE rD B, .lam hdomDen hbodyDen,
        .lamType hrD hρ' hbodyDen hbodyTy, ?_⟩
      simp only [Expr.instL, Expr.subst]
      exact (TypeEq.ofDefEq hπEq).conv hlamTy.left
    | _ => cases hinf
  | forallE dom body =>
    simp only [infer, Bind.bind] at hinf
    cases htd : infer kE ℓ fuel n dom (VEnv.mk flsρ vsρ) with | none => rw [htd] at hinf; cases hinf | some td =>
    rw [htd, Option.bind_some] at hinf
    cases hwtd : whnf kE ℓ fuel true n td with | none => rw [hwtd] at hinf; cases hinf | some wtd =>
    rw [hwtd, Option.bind_some] at hinf
    cases wtd with
    | sort u =>
      dsimp only at hinf
      cases hvd : eval kE ℓ fuel dom (VEnv.mk flsρ vsρ) with | none => rw [hvd] at hinf; cases hinf | some vd =>
      rw [hvd, Option.bind_some] at hinf
      cases htb : infer kE ℓ fuel (n + 1) body ((VEnv.mk flsρ vsρ).push (.neutral (.var n vd) [])) with
      | none => rw [htb] at hinf; cases hinf | some tb =>
      rw [htb, Option.bind_some] at hinf
      cases hwtb : whnf kE ℓ fuel true (n + 1) tb with | none => rw [hwtb] at hinf; cases hinf | some wtb =>
      rw [hwtb, Option.bind_some] at hinf
      cases wtb with
      | sort w =>
        simp only [Option.some.injEq] at hinf; subst hinf
        obtain ⟨dom', Td, hdomDen, htdRep, hdomTy⟩ := ih.infer hΓ hρ' hσ htd
        obtain ⟨rTd, hrTd, hdefTd⟩ := ih.whnf hΓ htdRep ⟨_, hdomTy.regular.choose_spec⟩ hwtd
        cases hrTd with | sort hu =>
        have hdomSort : E[Γ] ⊢ (dom'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTd _ hdomTy.regular.choose_spec)).conv hdomTy
        obtain ⟨rD, hrD, hdefD⟩ := ih.eval hΓ hdomDen hρ' hvd
        have hDEq := hdefD _ hdomSort
        have hΓ' : E[Γ.snoc rD] ⊢ ok := hΓ.snoc ⟨_, hDEq.right⟩
        obtain ⟨body', Tb, hbodyDen, htbRep, hbodyTy⟩ := ih.infer hΓ' (envRep_lift_var hρ' hrD (.ofDefEq hDEq.right)) (envTyped_lift hΓ' hσ) htb
        obtain ⟨rTb, hrTb, hdefTb⟩ := ih.whnf hΓ' htbRep ⟨_, hbodyTy.regular.choose_spec⟩ hwtb
        cases hrTb with | sort hw =>
        have hbodySort : E[Γ.snoc rD] ⊢ (body'.instL fun j => ⟦ls j⟧).subst σ.lift : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTb _ hbodyTy.regular.choose_spec)).conv hbodyTy
        have hbodySort' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢
            (body'.instL fun j => ⟦ls j⟧).subst σ.lift : .sort ⟦_⟧ :=
          Defeq.snocConv hDEq.symm hbodySort
        refine ⟨.forallE dom' body', .sort ⟦RawLevel.imax _ _⟧, .forallE hdomDen hbodyDen,
          .sort (.imax hu hw), ?_⟩
        simp only [Expr.instL, Expr.subst]
        exact Defeq.forallEDF hdomSort hbodySort' hbodySort'
      | _ => cases hinf
    | _ => cases hinf
  | letE ty val body =>
    simp only [infer, Bind.bind] at hinf
    cases htty : infer kE ℓ fuel n ty (VEnv.mk flsρ vsρ) with | none => rw [htty] at hinf; cases hinf | some tty =>
    rw [htty, Option.bind_some] at hinf
    cases hwtty : whnf kE ℓ fuel true n tty with | none => rw [hwtty] at hinf; cases hinf | some wtty =>
    rw [hwtty, Option.bind_some] at hinf
    cases wtty with
    | sort _ =>
      dsimp only at hinf
      cases hvty : eval kE ℓ fuel ty (VEnv.mk flsρ vsρ) with | none => rw [hvty] at hinf; cases hinf | some vty =>
      rw [hvty, Option.bind_some] at hinf
      cases htval : infer kE ℓ fuel n val (VEnv.mk flsρ vsρ) with | none => rw [htval] at hinf; cases hinf | some tval =>
      rw [htval, Option.bind_some] at hinf
      by_cases hcval : conv kE ℓ fuel n tval vty = true
      · simp only [hcval, guard, pure, ↓reduceIte, Option.bind_some] at hinf
        cases hvval : eval kE ℓ fuel val (VEnv.mk flsρ vsρ) with | none => rw [hvval] at hinf; cases hinf | some vval =>
        rw [hvval, Option.bind_some] at hinf
        obtain ⟨ty', Tty, htyDen, httyRep, htyTy⟩ := ih.infer hΓ hρ' hσ htty
        obtain ⟨rTty, hrTty, hdefTty⟩ := ih.whnf hΓ httyRep ⟨_, htyTy.regular.choose_spec⟩ hwtty
        cases hrTty with | sort _ =>
        have htySort : E[Γ] ⊢ (ty'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTty _ htyTy.regular.choose_spec)).conv htyTy
        obtain ⟨rTy, hrTy, hdefTy⟩ := ih.eval hΓ htyDen hρ' hvty
        have hTyEq := hdefTy _ htySort
        obtain ⟨val', Tval, hvalDen, htvalRep, hvalTy⟩ := ih.infer hΓ hρ' hσ htval
        have hvalTy' : E[Γ] ⊢ (val'.instL fun j => ⟦ls j⟧).subst σ : (ty'.instL fun j => ⟦ls j⟧).subst σ :=
          ((TypeEq.ofDefEq (ih.conv hΓ htvalRep hrTy hvalTy.regular.choose_spec hTyEq.right hcval)).trans
            (.ofDefEq hTyEq.symm)).conv hvalTy
        obtain ⟨rVal, hrVal, hdefVal⟩ := ih.eval hΓ hvalDen hρ' hvval
        have hValEq := hdefVal _ hvalTy'
        obtain ⟨body', R, hbodyDen, hvtRep, hbodyTy⟩ :=
          ih.infer hΓ (hρ'.push hrVal) (hσ.extend hValEq.right) hinf
        have hbodyV : E[Γ] ⊢ ((body'.instL fun j => ⟦ls j⟧).subst σ.lift).inst ((val'.instL fun j => ⟦ls j⟧).subst σ) : R := by
          rw [Expr.inst_subst_lift]
          have hcongr : E[Γ] ⊢ (body'.instL fun j => ⟦ls j⟧).subst (σ.extend rVal) ≡
              (body'.instL fun j => ⟦ls j⟧).subst (σ.extend ((val'.instL fun j => ⟦ls j⟧).subst σ)) : R := by
            refine Defeq.subst_congr_or_eq hE hΓ ?_ hbodyTy
            intro w
            cases w using Fin.lastCases with
            | last => exact .inr ⟨_, by simpa using hValEq.symm⟩
            | cast v => exact .inl (by simp)
          exact hcongr.right
        have ⟨_, hRsort⟩ := hbodyV.regular
        refine ⟨.letE ty' val' body', R, .letE htyDen hvalDen hbodyDen, hvtRep, ?_⟩
        simp only [Expr.instL, Expr.subst]
        exact (Defeq.zeta htySort hvalTy' hRsort hbodyV).left
      · simp only [Bool.not_eq_true] at hcval; simp [hcval, guard] at hinf
    | _ => cases hinf

/-! ### Mutual Fuel Induction & Public Stage 1 Soundness Theorems -/

private theorem fuelSound_ind {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) :
    ∀ fuel : Nat, FuelSound kE E ℓ fuel
  | 0 =>
    { eval := fun _ _ _ h => by simp [eval] at h
      apply := fun _ _ _ h => by simp [apply] at h
      whnf := fun _ _ _ h => by simp [whnf] at h
      inferVal := fun _ _ _ h => by simp [inferVal] at h
      inferOnly := fun _ _ _ _ h => by simp [inferOnly] at h
      conv := fun _ _ _ _ _ h => by simp [conv] at h
      quote := fun _ _ _ h => by simp [quote] at h
      infer := fun _ _ _ h => by simp [infer] at h }
  | fuel + 1 =>
    have ih := fuelSound_ind hE hkE fuel
    { eval := eval_step hE ih
      apply := apply_step hE ih
      whnf := whnf_step hE hkE ih
      inferVal := inferVal_step hE hkE ih
      inferOnly := inferOnly_step hE hkE ih
      conv := conv_step hE hkE ih
      quote := quote_step hE hkE ih
      infer := infer_step hE hkE ih }

/-- Soundness of value evaluation (`eval`). -/
theorem eval_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (hev : eval kE ℓ fuel e ρ = some v) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ v r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T :=
  (fuelSound_ind hE hkE fuel).eval hΓ he hρ hev

/-- Soundness of value application (`apply`). -/
theorem apply_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (happ : apply kE ℓ fuel vf va = some vr) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T :=
  (fuelSound_ind hE hkE fuel).apply hΓ hf ha happ

/-- Soundness of weak-head normalization (`whnf`). -/
theorem whnf_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat} {unfoldDelta : Bool}
    {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hw : whnf kE ℓ fuel unfoldDelta n v = some w) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  (fuelSound_ind hE hkE fuel).whnf hΓ hv ht hw

/-- Soundness of value type inference (`inferVal`). -/
theorem inferVal_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hinf : inferVal kE ℓ fuel n v = some vt) :
    ∃ T : Expr ζ ℓ n,
      Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T :=
  (fuelSound_ind hE hkE fuel).inferVal hΓ hv ht hinf

/-- Soundness of unchecked type inference on well-typed expressions (`inferOnly`). -/
theorem inferOnly_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (hinf : inferOnly kE ℓ fuel n e ρ = some vt) :
    ∃ T : Expr ζ ℓ n,
      Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  (fuelSound_ind hE hkE fuel).inferOnly hΓ he hρ ht hinf

/-- Soundness of strong definitional equality on values (`conv`). -/
theorem conv_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hv₁ : Val.Rep E Γ v₁ e₁) (hv₂ : Val.Rep E Γ v₂ e₂)
    (ht₁ : E[Γ] ⊢ e₁ : T₁) (ht₂ : E[Γ] ⊢ e₂ : T₂)
    (hconv : conv kE ℓ fuel n v₁ v₂ = true) :
    E[Γ] ⊢ e₁ ≡ e₂ : T₁ :=
  (fuelSound_ind hE hkE fuel).conv hΓ hv₁ hv₂ ht₁ ht₂ hconv

/-- Soundness of type conversion on values (`convTypes`, `TypeEqSpec`). -/
theorem convTypes_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {A B : Expr ζ ℓ n} {u₁ u₂ : Level ℓ}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hv₁ : Val.Rep E Γ v₁ A) (hv₂ : Val.Rep E Γ v₂ B)
    (hA : E[Γ] ⊢ A : .sort u₁) (hB : E[Γ] ⊢ B : .sort u₂)
    (hconv : convTypes kE ℓ fuel n v₁ v₂ = true) :
    E[Γ] ⊢ A ≡ B typ :=
  .ofDefEq (conv_sound hE hkE hΓ hv₁ hv₂ hA hB hconv)

/-- Soundness of value readback (`quote`). -/
theorem quote_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hq : quote kE ℓ fuel n v = some ke) :
    ∃ r : Expr ζ ℓ n,
      KExpr.Denotes E ℓ n ke r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  (fuelSound_ind hE hkE fuel).quote hΓ hv ht hq

/-- Soundness of full type inference (`infer`) under `EnvTyped`. -/
theorem infer_sound {ζ : Sigs} {kE : KEnv} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hinf : infer kE ℓ fuel n e ρ = some vt) :
    ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧
      Val.Rep E Γ vt T ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  (fuelSound_ind hE hkE fuel).infer hΓ hρ hσ hinf

end Metalean.Checker.Value
