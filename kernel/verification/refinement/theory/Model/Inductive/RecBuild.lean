/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.RecRows

/-!
# Recursor telescope builders, G1–G5, and `blockOf_recursor_rowReadsT` (milestone 1c §3 / IT §9)

Builds the restored recursor prefix, types, and reduction rules for every generated recursor row
(primary and auxiliary) of `blockOf P b syn bev`:
- Section 1: Generic `Reads`/`TeleReads` renaming (`reads_rename_closedAt`, `reads_rename_ofCtx`,
  `TeleReads.rename`), `CtxEquiv` helpers, and `teleReads_ofTypes_ctxEquiv`.
- Section 2: Shared recursor-prefix builders (`restore_genP_tele`, `restore_indices_tele`,
  `restore_major_term`, `restore_M_tele`, `restore_ctor_fields_tele`, `restore_minor_term`,
  `restore_m_tele`, `restore_prefix_tele`).
- Section 3: Recursor type reading and conversion (**G1 + G5** `genRec_type_reads`) and rule
  reading, typing, and redex conversion (**G2 + G4 + G5** `genRec_rules_reads`).
- Section 4: Assembling `blockOf_recursor_rowReadsT`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (head_map_trans CtxEquivNoRec ctx_lam_wkClosed_apps_beta_R)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)

/-! ### 1. Generic `Reads`/`TeleReads` renaming and `CtxEquiv` helpers -/

section ReadsRename

/-- Renaming a `Reads` judgment on a `ClosedAt d` term along an arbitrary `r : Ren a b` via
`LocalTeleSubst` (generalizing `reads_wk_closedAt`). -/
theorem reads_rename_closedAt {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a b : Nat} (r : Ren a b) {φ₁ : Nat → Option (Var a)} {φ₂ : Nat → Option (Var b)}
    (hφ : ∀ y v, φ₁ y = some v → φ₂ y = some (r v)) :
    ∀ {t : Term} {d m₁ m₂ : Nat}
      {Ξ₁ : LocalTele ζ ps.length (a + d) m₁}
      {Ξ₂ : LocalTele ζ ps.length (b + d) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {e : Expr ζ ps.length (a + d)} {T : Expr ζ ps.length m₁},
      t.toOpen.ClosedAt d →
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂
        (fun v : Var (a + d) => .var (Ren.liftN r d v)) τ →
      Reads E .all ρ ps hnd Ξ₁ (fun y => (φ₁ y).map (Fin.castAdd d)) t e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads E .all ρ ps hnd Ξ₂ (fun y => (φ₂ y).map (Fin.castAdd d)) t
        (e.rename (Ren.liftN r d)) := by
  have hRenSubst : ∀ {p q : Nat} (ρ' : Ren p q) (x : Expr ζ ps.length p),
      x.subst (fun v => .var (ρ' v)) = x.rename ρ' := fun ρ' x => by
    rw [← Expr.subst_id (e := x.rename ρ'), Expr.rename_subst]; rfl
  have hLiftRen : ∀ (d : Nat),
      (Subst.lift fun v : Var (a + d) =>
        (Expr.var (Ren.liftN r d v) : Expr ζ ps.length (b + d))) =
      (fun v : Var (a + (d + 1)) => .var (Ren.liftN r (d + 1) v)) := by
    intro d; funext v; cases v using Fin.lastCases with
    | last =>
      simp only [Subst.lift_last]
      exact congrArg Expr.var (Fin.ext (by simp [Ren.liftN, Ren.lift]))
    | cast v =>
      simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename]
      exact congrArg Expr.var (Fin.ext (by
        simp [Ren.liftN, Ren.lift, Ren.wkFrom, (Ren.liftN r d v).isLt]))
  have hRenLiftCast : ∀ {p q : Nat} (ρ' : Ren p q) (k : Nat) (v : Fin p),
      Ren.liftN ρ' k (v.castAdd k) = (ρ' v).castAdd k := by
    intro p q ρ' k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      change (Ren.liftN ρ' k).lift (v.castAdd k).castSucc = _
      rw [Ren.lift_castSucc, ih v]; rfl
  have hRenLiftNat : ∀ {p q : Nat} (ρ' : Ren p q) (k : Nat) (j : Fin k),
      Ren.liftN ρ' k (Fin.natAdd p j) = Fin.natAdd q j := by
    intro p q ρ' k; induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j; cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.natAdd p (Fin.last k) = Fin.last (p + k) := Fin.ext (by simp)
        have h2 : Fin.natAdd q (Fin.last k) = Fin.last (q + k) := Fin.ext (by simp)
        change (Ren.liftN ρ' k).lift (Fin.natAdd p (Fin.last k)) = _
        rw [h1, h2, Ren.lift_last]
      | cast j =>
        have h1 : Fin.natAdd p j.castSucc = (Fin.natAdd p j).castSucc := Fin.ext (by simp)
        change (Ren.liftN ρ' k).lift (Fin.natAdd p j.castSucc) = _
        rw [h1, Ren.lift_castSucc, ih j]; exact Fin.ext (by simp)
  intro t
  induction t with
  | bound i =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T hcl _ _ hrd _
    simp only [Term.toOpen, OpenTermH.ClosedAt] at hcl
    cases hrd with
    | bound hlt =>
      have hv : (⟨a + d - 1 - i, by omega⟩ : Var (a + d)) =
          Fin.natAdd a ⟨d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
      simp only [Expr.rename, hv, hRenLiftNat]
      have hv2 : Fin.natAdd b (⟨d - 1 - i, by omega⟩ : Fin d) =
          ⟨b + d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
      rw [hv2]
      exact .bound (by omega)
  | free y =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T _ _ _ hrd _
    cases hrd with
    | free hφ₁ =>
      cases hy : φ₁ y with
      | none => simp [hy] at hφ₁
      | some v =>
        simp only [hy, Option.map_some, Option.some.injEq] at hφ₁
        subst hφ₁
        simp only [Expr.rename, hRenLiftCast]
        exact .free (by simp [hφ y v hy])
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | sort hu => exact .sort hu
  | const c us =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | const hls hhd => rw [Expr.wkClosed_rename]; exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | natLit hl => rw [Expr.wkClosed_rename]; exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | strLit hl => rw [Expr.wkClosed_rename]; exact .strLit hl
  | app f arg ihf iha =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨hfCl, haCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hfCl hΓ₁ hsub hf hfTy) (iha haCl hΓ₁ hsub ha haTy)
  | lam ty bd iht ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ₁ y).map (Fin.castAdd d)) =
          (fun y => (φ₁ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ₂ y).map (Fin.castAdd d)) =
          (fun y => (φ₂ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .lam (iht htCl hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') hbCl (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbTy
  | pi ty bd iht ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ₁ y).map (Fin.castAdd d)) =
          (fun y => (φ₁ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ₂ y).map (Fin.castAdd d)) =
          (fun y => (φ₂ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .pi (iht htCl hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') hbCl (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbSort
  | letE ty v bd iht ihv ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hvCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨ret, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : ret := by
        simpa [LocalTele.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      rw [hLiftRen, hRenSubst, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ₁ y).map (Fin.castAdd d)) =
          (fun y => (φ₁ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ₂ y).map (Fin.castAdd d)) =
          (fun y => (φ₂ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .letE (iht htCl hΓ₁ hsub ht htSort) (ihv hvCl hΓ₁ hsub hv hvTy) ?_
      rw [hlift2]
      exact ihb (d := d + 1) hbCl hΓ₁ hsub' hb hbSub
  | proj o i s ihs =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T hsCl hΓ₁ hsub hrd hty
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [← hRenSubst, canonicalProjTerm_subst]
      rw [canonicalProjTerm_subst] at hty
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
      have hsty2 := hsty.substitution hsub.ctx_wf
      have hcomm : ∀ x : Expr ζ ps.length (a + d),
          (x.subst Ξ₁.letSubst).subst τ = (x.rename (Ren.liftN r d)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · x) (funext hsub.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).rename (Ren.liftN r d)).subst Ξ₂.letSubst) hi.elim := by
        simp only [Expr.subst]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      have hhs := ihs hsCl hΓ₁ hsub hs hsTy
      simpa only [hRenSubst] using
        Reads.proj hco hdec huniq hlt hfi hhs hsty2 (fun _ => trivial) hgp

/-- Direct `LocalTele.ofCtx` specialization of `reads_rename_closedAt` (`d = 0`). -/
theorem reads_rename_ofCtx {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a b : Nat} (r : Ren a b)
    {Γ₁ : Ctx ζ ps.length 0 a} {Γ₂ : Ctx ζ ps.length 0 b}
    {φ₁ : Nat → Option (Var a)} {φ₂ : Nat → Option (Var b)}
    {t : Term} {e T : Expr ζ ps.length a}
    (hcl : t.toOpen.ClosedAt 0)
    (hΓ₁ : E[Γ₁] ⊢ ok)
    (hr : E[Γ₂] ⊢ (fun v => .var (r v)) ⊣ Γ₁)
    (hφ : ∀ y v, φ₁ y = some v → φ₂ y = some (r v))
    (hrd : Reads E .all ρ ps hnd (LocalTele.ofCtx Γ₁) φ₁ t e)
    (hty : E[Γ₁] ⊢ e : T) :
    Reads E .all ρ ps hnd (LocalTele.ofCtx Γ₂) φ₂ t (e.rename r) := by
  have hsub : LocalTeleSubst E (LocalTele.ofCtx Γ₁) (LocalTele.ofCtx Γ₂)
      (fun v : Var (a + 0) => .var (Ren.liftN r 0 v)) (fun v => .var (r v)) := by
    refine ⟨?_, fun v => ?_⟩
    · simpa [localTele_ofCtx_toCtx] using hr
    · simp only [localTele_ofCtx_letSubst, Ren.liftN]
      rw [Expr.subst_id]; rfl
  have hφ1 : (fun y => (φ₁ y).map (Fin.castAdd 0)) = φ₁ := by
    funext y; cases φ₁ y <;> rfl
  have hφ2 : (fun y => (φ₂ y).map (Fin.castAdd 0)) = φ₂ := by
    funext y; cases φ₂ y <;> rfl
  have h1 := reads_rename_closedAt hE r hφ (d := 0) (Ξ₁ := LocalTele.ofCtx Γ₁)
    (Ξ₂ := LocalTele.ofCtx Γ₂) (τ := fun v => .var (r v))
    hcl (by simpa [localTele_ofCtx_toCtx] using hΓ₁) hsub
    (by rw [hφ1]; exact hrd)
    (by simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hty)
  simpa only [hφ2, Ren.liftN] using h1

/-- Identity substitution `fun v => .var v` is well-formed across `CtxEquiv`. -/
theorem ctxEquiv_id_substWF {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂) (hΓ₁ : E[Γ₁] ⊢ ok) :
    E[Γ₂] ⊢ (fun v : Var n => .var v) ⊣ Γ₁ := by
  have hΓ₂ : E[Γ₂] ⊢ ok := ctxEquiv_wf_right hEq hΓ₁
  intro v
  have hv := hΓ₂.var v
  have hget : E[Γ₂] ⊢ Γ₂.get v ≡ Γ₁.get v typ :=
    typeEq_map_ctx (ctxEquiv_toRight hEq) (ctxEquiv_get_eq hEq v).symm
  have hv' := hget.conv hv
  have hid : (Γ₁.get v).subst (fun w => .var w) = Γ₁.get v := Expr.subst_id _
  rwa [hid]

/-- Transport `Reads` across `CtxEquiv` on a `ClosedAt 0` term. -/
theorem reads_of_ctxEquiv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n : Nat} {Γ₁ Γ₂ : Ctx ζ ps.length 0 n} {φ : Nat → Option (Var n)}
    {t : Term} {e T : Expr ζ ps.length n}
    (hcl : t.toOpen.ClosedAt 0) (hEq : CtxEquiv E Γ₁ Γ₂) (hΓ₁ : E[Γ₁] ⊢ ok)
    (hrd : Reads E .all ρ ps hnd (LocalTele.ofCtx Γ₁) φ t e) (hty : E[Γ₁] ⊢ e : T) :
    Reads E .all ρ ps hnd (LocalTele.ofCtx Γ₂) φ t e := by
  have h := reads_rename_ofCtx hE Ren.id hcl hΓ₁ (ctxEquiv_id_substWF hEq hΓ₁)
    (fun _ _ hv => hv) hrd hty
  rwa [Expr.rename_id] at h

/-- Prefix of a well-formed appended context is well-formed. -/
private theorem ctxWF_prefix_rb {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} (h : E[Γ ++ Δ] ⊢ ok) : E[Γ] ⊢ ok := by
  induction Δ with
  | nil => exact h
  | snoc _ _ ih => cases h with | snoc h' _ => exact ih h'

/-- Lift `SubstWF` across an appended substituted telescope. -/
private theorem substWF_liftN_rb {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ] ⊢ σ ⊣ Γ₀) (hwf : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) :
    E[Γ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ (Γ₀ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc m' Δ' A ih =>
    cases hwf with
    | snoc hwf' hA =>
      have hprev := ih hwf'
      intro v; cases v using Fin.lastCases with
      | last =>
        change E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift (Fin.last (a + m')) :
          (((Γ₀ ++ Δ').snoc A).get (Fin.last (a + m'))).subst (σ.liftN m').lift
        rw [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
        have hwfNext : E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢ ok := hwf'.snoc hA
        have hv := hwfNext.var (Fin.last (b + m'))
        simpa [Ctx.get_last, Ctx.substN, Tele.append_snoc] using hv
      | cast w =>
        change E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift w.castSucc :
          (((Γ₀ ++ Δ').snoc A).get w.castSucc).subst (σ.liftN m').lift
        rw [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
        exact (hprev w).wk (A.subst (σ.liftN m'))

/-- Lifting a variable-renaming substitution by one binder. -/
theorem substWF_lift_var {ζ : Sigs} {E : Env ζ} {ℓ n₁ n₂ : Nat}
    {Γ₁ : Ctx ζ ℓ 0 n₁} {Γ₂ : Ctx ζ ℓ 0 n₂} {r : Ren n₁ n₂} {A : Expr ζ ℓ n₁}
    (hr : E[Γ₂] ⊢ (fun v => .var (r v)) ⊣ Γ₁)
    (hA : E[Γ₁] ⊢ A typ) (hΓ₂ : E[Γ₂] ⊢ ok) :
    E[Γ₂.snoc (A.rename r)] ⊢ (fun v => .var (r.lift v)) ⊣ (Γ₁.snoc A) := by
  obtain ⟨uA, hAt⟩ := hA
  have hAr : E[Γ₂] ⊢ A.rename r : .sort uA := by
    have h1 := hAt.substitution hr
    rwa [Expr.subst_vars] at h1
  have hΓ₂' : E[Γ₂.snoc (A.rename r)] ⊢ ok := hΓ₂.snoc ⟨uA, hAr⟩
  intro v
  cases v using Fin.lastCases with
  | last =>
    have hvar := hΓ₂'.var (Fin.last n₂)
    have hget1 : (Γ₂.snoc (A.rename r)).get (Fin.last n₂) = (A.rename r).wk := by simp [Ctx.get_last]
    have hget2 : ((Γ₁.snoc A).get (Fin.last n₁)).subst (fun w => .var (r.lift w)) = (A.rename r).wk := by
      rw [Ctx.get_last, Expr.subst_vars, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
        Expr.rename_rename, Expr.rename_rename]
      congr 1; funext w
      simp [Ren.comp, Ren.lift, Ren.wkFrom, w.isLt, (r w).isLt]
    rw [hget1] at hvar; rw [hget2]
    simpa [Ren.lift_last] using hvar
  | cast w =>
    have hw := (hr w).wk (A.rename r)
    have hget : ((Γ₁.snoc A).get w.castSucc).subst (fun u => .var (r.lift u)) =
        ((Γ₁.get w).subst (fun u => .var (r u))).wk := by
      rw [Ctx.get_castSucc, Expr.subst_vars, Expr.subst_vars, Expr.wk, Expr.wkFrom,
        Expr.wk, Expr.wkFrom, Expr.rename_rename, Expr.rename_rename]
      congr 1; funext u
      simp [Ren.comp, Ren.lift, Ren.wkFrom, u.isLt, (r u).isLt]
    rw [hget]
    simpa only [Ren.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (r w).isLt, ↓reduceDIte] using hw

/-- `Ctx.renameN r` distributes over `Tele.snoc .nil A ++ Δ`. -/
private theorem ctx_renameN_snoc_nil {ζ : Sigs} {ℓ a b k : Nat}
    (r : Ren a b) (A : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) (a + 1 + k)) :
    Ctx.renameN r ((Tele.snoc .nil A ++ Δ).castEnd (show a + 1 + k = a + (k + 1) by omega)) =
      (Tele.snoc .nil (A.rename r) ++ Ctx.renameN r.lift Δ).castEnd (show b + 1 + k = b + (k + 1) by omega) := by
  have hcastSnoc : ∀ {c m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ c m₁) (B : Expr ζ ℓ m₁),
      (Θ.castEnd hm).snoc (B.rename (Fin.cast hm)) = (Θ.snoc B).castEnd (congrArg (· + 1) hm) := by
    intro _ _ _ hm Θ B; subst hm
    change Θ.snoc (B.rename Ren.id) = _; rw [Expr.rename_id]; rfl
  have hcastRen : ∀ {m : Nat} (hm : a + 1 + m = a + (m + 1)) (u : Fin (a + 1 + m)),
      (Ren.liftN r (m + 1) (u.cast hm)).val = (Ren.liftN r.lift m u).val := by
    intro m; induction m with
    | zero => intro _ u; rfl
    | succ m ihm =>
      intro hm u; cases u using Fin.lastCases with
      | last =>
        have h1 : (Fin.last (a + 1 + m)).cast hm = Fin.last (a + (m + 1)) := Fin.ext (by simp; omega)
        change (Ren.liftN r (m + 1 + 1) ((Fin.last (a + 1 + m)).cast hm)).val =
          (Ren.liftN r.lift (m + 1) (Fin.last (a + 1 + m))).val
        rw [h1]
        have h2 : (Ren.liftN r (m + 1 + 1) (Fin.last (a + (m + 1)))).val = b + (m + 1) := by
          change ((Ren.liftN r (m + 1)).lift (Fin.last (a + (m + 1)))).val = _
          rw [Ren.lift_last]; simp
        have h3 : (Ren.liftN r.lift (m + 1) (Fin.last (a + 1 + m))).val = b + 1 + m := by
          change ((Ren.liftN r.lift m).lift (Fin.last (a + 1 + m))).val = _
          rw [Ren.lift_last]; simp
        rw [h2, h3]; omega
      | cast u' =>
        have hm' : a + 1 + m = a + (m + 1) := by omega
        have h1 : u'.castSucc.cast hm = (u'.cast hm').castSucc := Fin.ext (by simp)
        change (Ren.liftN r (m + 1 + 1) (u'.castSucc.cast hm)).val =
          (Ren.liftN r.lift (m + 1) u'.castSucc).val
        rw [h1]
        change ((Ren.liftN r (m + 1)).lift (u'.cast hm').castSucc).val =
          ((Ren.liftN r.lift m).lift u'.castSucc).val
        rw [Ren.lift_castSucc, Ren.lift_castSucc]
        simp only [Fin.val_castSucc]
        exact ihm hm' u'
  induction Δ using Tele.addInduction with
  | nil =>
    change (Ctx.renameN r .nil).snoc (A.rename (r.liftN 0)) = _
    rfl
  | snoc m Δ' B ih =>
    have hm1 : a + 1 + m = a + (m + 1) := by omega
    have hm2 : b + 1 + m = b + (m + 1) := by omega
    have hL : (Tele.snoc .nil A ++ Δ'.snoc B).castEnd (show a + 1 + (m + 1) = a + (m + 1 + 1) by omega) =
        ((Tele.snoc .nil A ++ Δ').castEnd hm1).snoc (B.rename (Fin.cast hm1)) :=
      (hcastSnoc hm1 (Tele.snoc .nil A ++ Δ') B).symm
    have hR : Tele.castEnd (show b + 1 + (m + 1) = b + (m + 1 + 1) by omega)
          (Tele.snoc .nil (A.rename r) ++ (Ctx.renameN r.lift Δ').snoc (B.rename (r.lift.liftN m))) =
        ((Tele.snoc .nil (A.rename r) ++ Ctx.renameN r.lift Δ').castEnd hm2).snoc
          ((B.rename (r.lift.liftN m)).rename (Fin.cast hm2)) :=
      (hcastSnoc hm2 (Tele.snoc .nil (A.rename r) ++ Ctx.renameN r.lift Δ') (B.rename (r.lift.liftN m))).symm
    change Ctx.renameN r (Tele.castEnd (show a + 1 + (m + 1) = a + (m + 1 + 1) by omega) (Tele.snoc .nil A ++ Δ'.snoc B)) =
      Tele.castEnd (show b + 1 + (m + 1) = b + (m + 1 + 1) by omega)
        (Tele.snoc .nil (A.rename r) ++ (Ctx.renameN r.lift Δ').snoc (B.rename (r.lift.liftN m)))
    rw [hL, hR]
    change (Ctx.renameN r ((Tele.snoc .nil A ++ Δ').castEnd hm1)).snoc
        ((B.rename (Fin.cast hm1)).rename (Ren.liftN r (m + 1))) = _
    rw [ih, Expr.rename_rename, Expr.rename_rename]
    congr 1; congr 1; funext u
    exact Fin.ext (by simpa [Ren.comp] using hcastRen hm1 u)

/-- `GenTerm.toTerm?` preserves `ClosedAt d`. -/
private theorem genTerm_toTerm?_closedAt_rb :
    ∀ {g : GenTerm} {t : Term} {d : Nat},
      GenTerm.toTerm? g = some t → g.ClosedAt d → t.toOpen.ClosedAt d := by
  intro g; induction g with
  | bound i => intro t d ht hcl; cases ht; exact hcl
  | free _ | sort _ | natLit _ | strLit _ => intro t d ht _; cases ht; trivial
  | const hd us =>
    cases hd with
    | name _ => intro t d ht _; cases ht; trivial
    | privFam _ | privCtor _ _ | privRec _ => intro _ _ ht _; cases ht
  | app f a ihf iha =>
    intro t d ht ⟨hf, ha⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨tf, htf, ta, hta, rfl⟩ := ht
    exact ⟨ihf htf hf, iha hta ha⟩
  | lam a b iha ihb =>
    intro t d ht ⟨ha, hb⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
    exact ⟨iha hta ha, ihb htb hb⟩
  | pi a b iha ihb =>
    intro t d ht ⟨ha, hb⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
    exact ⟨iha hta ha, ihb htb hb⟩
  | letE a v b iha ihv ihb =>
    intro t d ht ⟨ha, hv, hb⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨ta, hta, tv, htv, tb, htb, rfl⟩ := ht
    exact ⟨iha hta ha, ihv htv hv, ihb htb hb⟩
  | proj hd i s ihs =>
    cases hd with
    | name _ =>
      intro t d ht hs
      cases hts : GenTerm.toTerm? s with
      | none => simp [GenTerm.toTerm?, hts] at ht
      | some ts =>
        simp only [GenTerm.toTerm?, hts, Bind.bind, Option.bind_some, pure, Option.some.injEq] at ht
        subst ht; exact ihs (t := ts) hts hs
    | privFam _ | privCtor _ _ | privRec _ => intro _ _ ht _; cases ht

/-- Renaming a `TeleReads` judgment along any well-formed variable renaming `r : Ren n₁ n₂`. -/
theorem TeleReads.rename {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n₁ m₁ : Nat} {pref₁ : List Nat} {hlen₁ : pref₁.length = n₁}
    {Γ₁ : Ctx ζ ps.length 0 n₁} {bs : List (OpenBinderH GenHead)} {Δ : Ctx ζ ps.length n₁ m₁}
    (h : TeleReads E .all ρ ps hnd pref₁ hlen₁ Γ₁ bs Δ) :
    ∀ {n₂ : Nat} (r : Ren n₁ n₂) {pref₂ : List Nat} (hlen₂ : pref₂.length = n₂)
      {Γ₂ : Ctx ζ ps.length 0 n₂},
      (E[Γ₁ ++ Δ] ⊢ ok) →
      (E[Γ₂] ⊢ ok) →
      (E[Γ₂] ⊢ (fun v => .var (r v)) ⊣ Γ₁) →
      (∀ x v, localMapT pref₁ n₁ x = some v → localMapT pref₂ n₂ x = some (r v)) →
      (∀ b ∈ bs, b.1 ∉ pref₂) →
      TeleReads E .all ρ ps hnd pref₂ hlen₂ Γ₂ bs (Ctx.renameN r (Δ.castEnd h.length_eq)) := by
  have hcastTR : ∀ {a₀ m₁' m₂' : Nat} (hm : m₁' = m₂') {p₀ : List Nat} {hl₀ : p₀.length = a₀}
      {G₀ : Ctx ζ ps.length 0 a₀} {l₀ : List (OpenBinderH GenHead)} {D₀ : Ctx ζ ps.length a₀ m₁'},
      TeleReads E .all ρ ps hnd p₀ hl₀ G₀ l₀ D₀ →
      TeleReads E .all ρ ps hnd p₀ hl₀ G₀ l₀ (D₀.castEnd hm) := by
    intro _ _ _ hm _ _ _ _ _ ht; subst hm; exact ht
  induction h with
  | nil pref₁ hlen₁ Γ₁ =>
    intro n₂ r pref₂ hlen₂ Γ₂ _ _ _ _ _
    exact TeleReads.nil (n := n₂) pref₂ hlen₂ Γ₂
  | @cons n₁ pref₁ hlen₁ Γ₁ x A bs m₁ A' Δ' hx hclA tA htA hrA hrest ih =>
    intro n₂ r pref₂ hlen₂ Γ₂ hΓ₁Full hΓ₂ hr hφ hfresh
    have hΓeq : Γ₁ ++ (Tele.snoc .nil A' ++ Δ') = Γ₁.snoc A' ++ Δ' := by
      rw [← Tele.append_assoc]; rfl
    rw [hΓeq] at hΓ₁Full
    have hΓ₁Snoc : E[Γ₁.snoc A'] ⊢ ok := ctxWF_prefix_rb hΓ₁Full
    cases hΓ₁Snoc with
    | snoc hΓ₁ hA =>
      obtain ⟨uA, hA'Ty⟩ := hA
      have htACl : tA.toOpen.ClosedAt 0 := genTerm_toTerm?_closedAt_rb htA hclA
      have hrA' : Reads E .all ρ ps hnd (LocalTele.ofCtx Γ₂) (localMapT pref₂ n₂) tA (A'.rename r) :=
        reads_rename_ofCtx hE r htACl hΓ₁ hr hφ hrA hA'Ty
      have hArTy : E[Γ₂] ⊢ A'.rename r : .sort uA := by
        have h1 := hA'Ty.substitution hr; rwa [Expr.subst_vars] at h1
      have hΓ₂Snoc : E[Γ₂.snoc (A'.rename r)] ⊢ ok := hΓ₂.snoc ⟨uA, hArTy⟩
      have hrLift : E[Γ₂.snoc (A'.rename r)] ⊢ (fun v => .var (r.lift v)) ⊣ (Γ₁.snoc A') :=
        substWF_lift_var hr ⟨uA, hA'Ty⟩ hΓ₂
      have hx₂ : x ∉ pref₂ := hfresh (x, A) List.mem_cons_self
      have hφLift : ∀ y v, localMapT (pref₁ ++ [x]) (n₁ + 1) y = some v →
          localMapT (pref₂ ++ [x]) (n₂ + 1) y = some (r.lift v) := by
        intro y v hy
        subst hlen₁ hlen₂
        rw [localMapT_append_singleton hx] at hy
        rw [localMapT_append_singleton hx₂]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, Option.some.injEq] at hy ⊢
          subst hy; exact (Ren.lift_last r).symm
        · simp only [hyx, ↓reduceIte, liftFree, Option.map_eq_some_iff] at hy ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hy
          exact ⟨r v₀, hφ y v₀ hv₀, (Ren.lift_castSucc r v₀).symm⟩
      have hfresh' : ∀ b ∈ bs, b.1 ∉ pref₂ ++ [x] := by
        intro b hb hmem
        rcases List.mem_append.mp hmem with h1 | h1
        · exact hfresh b (List.mem_cons_of_mem _ hb) h1
        · simp only [List.mem_singleton] at h1
          have hnot : ∀ {n₀ m₀ : Nat} {p₀ : List Nat} {hl₀ : p₀.length = n₀}
              {G₀ : Ctx ζ ps.length 0 n₀} {l₀ : List (OpenBinderH GenHead)} {D₀ : Ctx ζ ps.length n₀ m₀},
              TeleReads E .all ρ ps hnd p₀ hl₀ G₀ l₀ D₀ → ∀ b' ∈ l₀, b'.1 ∉ p₀ := by
            intro _ _ _ _ _ _ _ ht; induction ht with
            | nil _ _ _ => intro _ hb'; cases hb'
            | cons _ _ _ y _ _ _ hy _ _ _ _ iht =>
              intro b' hb'
              rcases List.mem_cons.mp hb' with rfl | hb''
              · exact hy
              · intro hm; exact iht b' hb'' (List.mem_append_left _ hm)
          exact hnot hrest b hb (by rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
      have hrest' := ih r.lift (by simp [hlen₂]) hΓ₁Full hΓ₂Snoc hrLift hφLift hfresh'
      have hcons := TeleReads.cons pref₂ hlen₂ Γ₂ x A bs (A'.rename r) hx₂ hclA htA hrA' hrest'
      have hstep : Ctx.renameN r ((Tele.snoc .nil A' ++ Δ').castEnd
            (show m₁ = n₁ + ((x, A) :: bs).length by have := hrest.length_eq; simp; omega)) =
          ((Tele.snoc .nil (A'.rename r) ++ Ctx.renameN r.lift (Δ'.castEnd hrest.length_eq)).castEnd
            (by simp; omega)) := by
        have hlen1 : m₁ = n₁ + 1 + bs.length := hrest.length_eq
        have hcastApp : (Tele.snoc .nil A' ++ Δ').castEnd (show m₁ = n₁ + (bs.length + 1) by omega) =
            (Tele.snoc .nil A' ++ Δ'.castEnd hlen1).castEnd (by omega) := by
          subst hlen1; rfl
        have hEq1 : Ctx.renameN r ((Tele.snoc .nil A' ++ Δ').castEnd (show m₁ = n₁ + (bs.length + 1) by omega)) =
            (Tele.snoc .nil (A'.rename r) ++ Ctx.renameN r.lift (Δ'.castEnd hlen1)).castEnd (by omega) := by
          rw [hcastApp]; exact ctx_renameN_snoc_nil r A' (Δ'.castEnd hlen1)
        exact hEq1
      rw [hstep]
      exact hcastTR _ hcons

/-- Substituting a well-formed substitution preserves `CtxEquiv` on the tail telescope. -/
theorem ctxEquiv_substN {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b}
    {Δ₁ Δ₂ : Ctx ζ ℓ a (a + k)}
    (hΓ₂ : E[Γ₂] ⊢ ok) (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁)
    (hEq : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₁ ++ Δ₂))
    (hwf : E[Γ₂ ++ Ctx.substN σ k Δ₁] ⊢ ok) :
    CtxEquiv E (Γ₂ ++ Ctx.substN σ k Δ₁) (Γ₂ ++ Ctx.substN σ k Δ₂) := by
  have hteleLe : ∀ {α : Nat → Type _} {x y : Nat}, Tele α x y → x ≤ y := by
    intro _ _ _ t; induction t with | nil => exact Nat.le_refl _ | snoc _ _ ih => exact Nat.le_succ_of_le ih
  induction Δ₁ using Tele.addInduction with
  | nil =>
    cases Δ₂ with
    | nil => exact ctxEquiv_refl hΓ₂
    | snoc Δ₂' _ => exact absurd (hteleLe Δ₂') (Nat.not_le_of_gt (Nat.lt_succ_self _))
  | snoc m Δ₁' A₁ ih =>
    cases Δ₂ with
    | snoc Δ₂' A₂ =>
      cases hEq with | snoc hEq' hA =>
      cases hwf with | snoc hwf' _ =>
      have hprev := ih hEq' hwf'
      have hσLift : E[Γ₂ ++ Ctx.substN σ m Δ₁'] ⊢ σ.liftN m ⊣ (Γ₁ ++ Δ₁') :=
        substWF_liftN_rb hσ hwf'
      have hAs : E[Γ₂ ++ Ctx.substN σ m Δ₁'] ⊢ A₁.subst (σ.liftN m) ≡ A₂.subst (σ.liftN m) typ := by
        induction hA with
        | single hd => obtain ⟨u, hd⟩ := hd; exact .single ⟨u, hd.substitution hσLift⟩
        | tail _ hd ih2 => obtain ⟨u, hd⟩ := hd; exact .tail ih2 ⟨u, hd.substitution hσLift⟩
      exact .snoc hprev hAs

private theorem ctxWF_substN_rb {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b} {Δ : Ctx ζ ℓ a (a + k)}
    (hΓ₂ : E[Γ₂] ⊢ ok) (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) (hΔ : E[Γ₁ ++ Δ] ⊢ ok) :
    E[Γ₂ ++ Ctx.substN σ k Δ] ⊢ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact hΓ₂
  | snoc m Δ' A ih =>
    cases hΔ with | snoc hΔ' hA =>
    have hp := ih hΔ'
    obtain ⟨uA, hA⟩ := hA
    exact hp.snoc ⟨uA, hA.substitution (substWF_liftN_rb hσ hp)⟩

private theorem ctxEquiv_append_same_right {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hwf : E[Γ₁ ++ Δ] ⊢ ok) :
    CtxEquiv E (Γ₁ ++ Δ) (Γ₂ ++ Δ) := by
  induction Δ with
  | nil => exact hEq
  | snoc Δ' A ih =>
    cases hwf with | snoc hwf' hA =>
    obtain ⟨uA, hA⟩ := hA
    exact .snoc (ih hwf') (.single ⟨uA, hA⟩)

/-- `Ctx.substN (fun v => .var (r v)) k Δ = Ctx.renameN r Δ`. -/
theorem ctx_substN_var_eq_renameN {ζ : Sigs} {ℓ a b k : Nat}
    (r : Ren a b) (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => (.var (r v) : Expr ζ ℓ b)) k Δ = Ctx.renameN r Δ := by
  have hrenCast : ∀ (m : Nat) (q : Fin a), Ren.liftN r m (q.castAdd m) = (r q).castAdd m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro q; change (Ren.liftN r m).lift (q.castAdd m).castSucc = _; rw [Ren.lift_castSucc, ih q]; rfl
  have hrenNat : ∀ (m : Nat) (j : Fin m), Ren.liftN r m (Fin.natAdd a j) = Fin.natAdd b j := by
    intro m; induction m with
    | zero => intro j; exact Fin.elim0 j
    | succ m ih =>
      intro j; cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.natAdd a (Fin.last m) = Fin.last (a + m) := Fin.ext (by simp)
        have h2 : Fin.natAdd b (Fin.last m) = Fin.last (b + m) := Fin.ext (by simp)
        change (Ren.liftN r m).lift (Fin.natAdd a (Fin.last m)) = _
        rw [h1, h2, Ren.lift_last]
      | cast j =>
        have h1 : Fin.natAdd a j.castSucc = (Fin.natAdd a j).castSucc := Fin.ext (by simp)
        change (Ren.liftN r m).lift (Fin.natAdd a j.castSucc) = _
        rw [h1, Ren.lift_castSucc, ih j]; exact Fin.ext (by simp)
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.substN (fun v => .var (r v)) m Δ').snoc
        (A.subst (Subst.liftN (fun v => (.var (r v) : Expr ζ ℓ b)) m)) =
      (Ctx.renameN r Δ').snoc (A.rename (r.liftN m))
    rw [ih, ← Expr.subst_vars]
    congr 1; congr 1
    funext v; cases v using Fin.addCases with
    | left q => rw [Subst.liftN_castAdd, hrenCast, Expr.wkN_eq_rename, Expr.rename]; rfl
    | right j => rw [Subst.liftN_var, hrenNat]

/-- Generic `Ctx.ofTypes` telescope builder: if `bs.length = K` and each binder `k : Fin K` has
domain reading in any context `CtxEquiv` to `Γ_tgt ++ teleTake (Ctx.ofTypes f) k` as `A_k ≡ (f k).wkN k`,
then `bs` reads via `TeleReads` as `Δ` with `CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes f)`. -/
theorem teleReads_ofTypes_ctxEquiv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n K : Nat} {pref : List Nat} {hlen : pref.length = n}
    {Γ Γ_tgt : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {f : Fin K → Expr ζ ps.length n}
    (hbsLen : bs.length = K)
    (hndAll : (pref ++ bs.map Prod.fst).Nodup)
    (hEq0 : CtxEquiv E Γ Γ_tgt)
    (hstep : ∀ (k : Fin K) (Δ_k : Ctx ζ ps.length n (n + k.val)),
      CtxEquiv E (Γ ++ Δ_k) (Γ_tgt ++ Ctx.ofTypes (fun j : Fin k.val => f ⟨j.val, by omega⟩)) →
      ∃ (tA : Term) (A' : Expr ζ ps.length (n + k.val)),
        (bs[k.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (bs[k.val]'(by omega)).2 = some tA ∧
        Reads E .all ρ ps hnd (LocalTele.ofCtx (Γ ++ Δ_k))
          (localMapT (pref ++ (bs.take k.val).map Prod.fst) (n + k.val)) tA A' ∧
        (E[Γ ++ Δ_k] ⊢ A' ≡ (f k).wkN k.val typ)) :
    ∃ Δ : Ctx ζ ps.length n (n + K),
      TeleReads E .all ρ ps hnd pref hlen Γ bs Δ ∧
      CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes f) := by
  have hgo : ∀ (m : Nat) (hm : m ≤ K),
      ∃ Δ : Ctx ζ ps.length n (n + m),
        TeleReads E .all ρ ps hnd pref hlen Γ (bs.take m) Δ ∧
        CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes (fun j : Fin m => f ⟨j.val, by omega⟩)) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := n) pref hlen Γ, ?_⟩
      simpa [Ctx.ofTypes] using hEq0
    | succ m ihm =>
      intro hm
      obtain ⟨Δ_m, htr_m, hEq_m⟩ := ihm (Nat.le_of_succ_le hm)
      obtain ⟨tA, A', hclA, htA, hrA, hAeq⟩ := hstep ⟨m, hm⟩ Δ_m hEq_m
      have hxNot : (bs[m]'(by omega)).1 ∉ pref ++ (bs.take m).map Prod.fst := by
        have htake : bs.take (m + 1) = bs.take m ++ [bs[m]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
        have hsub : ((pref ++ (bs.take m).map Prod.fst) ++ [(bs[m]'(by omega)).1]).Sublist (pref ++ bs.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htake]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _))
        have hnd' := hndAll.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hmem
        exact hnd'.2.2 _ hmem _ List.mem_cons_self rfl
      have htakeSucc : bs.take (m + 1) = bs.take m ++ [bs[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_m.snoc A', ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_m.snoc hxNot hclA htA hrA
      · exact .snoc hEq_m hAeq
  obtain ⟨Δ, htr, hEq⟩ := hgo K (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr
  exact ⟨Δ, htr, hEq⟩

/-- On a `genTermNoPriv` term, `GenTerm.toTerm? g = some (GenTerm.close priv g)`. -/
theorem genTerm_toTerm?_eq_close_of_noPriv (priv : Nat → Name) :
    ∀ {g : GenTerm}, genTermNoPriv g → GenTerm.toTerm? g = some (GenTerm.close priv g) := by
  intro g; induction g with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => intro _; rfl
  | const hd us =>
    cases hd with
    | name _ => intro _; rfl
    | privFam _ | privCtor _ _ | privRec _ => intro h; cases h
  | app f a ihf iha =>
    intro ⟨hf, ha⟩
    change (GenTerm.toTerm? f).bind (fun f' => (GenTerm.toTerm? a).bind fun a' => some (Term.app f' a')) = _
    rw [ihf hf, iha ha]; rfl
  | lam t b iht ihb =>
    intro ⟨ht, hb⟩
    change (GenTerm.toTerm? t).bind (fun t' => (GenTerm.toTerm? b).bind fun b' => some (Term.lam t' b')) = _
    rw [iht ht, ihb hb]; rfl
  | pi t b iht ihb =>
    intro ⟨ht, hb⟩
    change (GenTerm.toTerm? t).bind (fun t' => (GenTerm.toTerm? b).bind fun b' => some (Term.pi t' b')) = _
    rw [iht ht, ihb hb]; rfl
  | letE t v b iht ihv ihb =>
    intro ⟨ht, hv, hb⟩
    change (GenTerm.toTerm? t).bind (fun t' => (GenTerm.toTerm? v).bind fun v' =>
      (GenTerm.toTerm? b).bind fun b' => some (Term.letE t' v' b')) = _
    rw [iht ht, ihv hv, ihb hb]; rfl
  | proj hd i s ihs =>
    cases hd with
    | name nm =>
      intro hs
      change (GenTerm.toTerm? s).bind (fun s' => some (Term.proj nm i s')) = _
      rw [ihs hs]; rfl
    | privFam _ | privCtor _ _ | privRec _ => intro h; cases h

end ReadsRename

/-! ### 2. Shared recursor-prefix builders (`P`, `indices`, `major`, `M`, `fields`, `minor`, `m`) -/

section PrefixBuilders

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

/-- Prefix of `Γ ++ Φ` truncated by `teleTake` is well-formed. -/
private theorem ctxWF_teleTake_rb {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Φ : Ctx ζ ℓ a (a + n)}
    (h : E[Γ ++ Φ] ⊢ ok) (k : Nat) (hk : k ≤ n) : E[Γ ++ teleTake Φ k hk] ⊢ ok := by
  have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Δ : Ctx ζ ℓ a m₁),
      (E[Γ ++ Δ] ⊢ ok) → (E[Γ ++ Δ.castEnd hm] ⊢ ok) := by
    intro _ _ hm _ h'; subst hm; exact h'
  have hsp : (Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega : a + n = a + k + (n - k)))).1 ++
      (Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega : a + n = a + k + (n - k)))).2 =
      Φ.castEnd (by omega : a + n = a + k + (n - k)) :=
    Tele.append_split (Nat.le_add_right a k) (Φ.castEnd (by omega : a + n = a + k + (n - k)))
  have h1 : E[Γ ++ ((Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega))).1 ++
      (Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega))).2)] ⊢ ok := by
    rw [hsp]; exact hcast _ Φ h
  rw [← Tele.append_assoc] at h1
  exact ctxWF_prefix_rb h1

/-- `teleTake` commutes with `Ctx.map` and `Ctx.instL`. -/
private theorem teleTake_map_instL_rb {ζ₁ ζ₂ : Sigs} {ℓ₁ ℓ₂ a n : Nat}
    (pre : ζ₁ ⟶ ζ₂) (ls : Param ℓ₁ → Level ℓ₂) (Φ : Ctx ζ₁ ℓ₁ a (a + n))
    (k : Nat) (hk : k ≤ n) :
    ((teleTake Φ k hk).map pre){ls} = teleTake ((Φ.map pre){ls}) k hk := by
  induction k with
  | zero => rw [teleTake_zero, teleTake_zero]; rfl
  | succ k ihk =>
    rw [teleTake_succ Φ ⟨k, hk⟩, teleTake_succ ((Φ.map pre){ls}) ⟨k, hk⟩]
    change (((teleTake Φ k (Nat.le_of_succ_le hk)).map pre){ls}).snoc (((teleAt Φ ⟨k, hk⟩).map pre){ls}) = _
    rw [ihk (Nat.le_of_succ_le hk)]
    congr 1
    rw [teleTake_entry, teleTake_entry, ← Ctx.entry_instL, ← Ctx.entry_map]

/-- **Parameters telescope (`restore_genP_tele`):** `syn.genP` reads in `E₁` at `syn.recUniverses`
as a context `Γ_P` with `CtxEquiv E₁ Γ_P ((E₁.get .here).block.params{rLs})`. -/
theorem restore_genP_tele {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    ∃ Γ_P : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 bev.fe.np,
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil syn.genP Γ_P ∧
      CtxEquiv E₁ Γ_P ((E₁.get .here).block.params{rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hext := blockRoles_extends P b syn bev
  let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (entry := .inductive I) .refl
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hstepPre : stepE.sigs = stepSig := sigsPrefix_eq _ _
  have ⟨hPlen, hPreads⟩ := bev.reads.2.2.2.2.2.2.1
  have hPnp := (genSort_noPriv P b syn bev hlay).1
  have hgen : GenRestoreOK P.rows b syn rs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hgen, _, _, _⟩ := hlay
    exact hgen
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hPnd : (syn.genP.map Prod.fst).Nodup :=
    hgenWF.1.sublist (List.sublist_append_left _ _)
  have hPcl : ∀ x ∈ syn.genP, x.2.ClosedAt 0 := binderScopeG_closedAt hgenWF.2.1
  have hFullWF : E₁[(.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 0) ++
      ((Ctx.map stepSig (closedTele bev.fe.params)){rLs})] ⊢ ok := by
    have h0 := (bev.fe.params_wf.map stepE).instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hstepPre] at h0
    have h1 : E₁[(Ctx.map stepSig bev.fe.params){rLs}] ⊢ ok := by simpa using h0.appendCtxWF .nil
    have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Δ : Ctx P.ζ syn.universes.length 0 m₁),
        (E₁[(Ctx.map stepSig Δ){rLs}] ⊢ ok) →
        (E₁[(.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 0) ++
          ((Ctx.map stepSig (Δ.castEnd hm)){rLs})] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; simpa using h
    exact hcast (Nat.zero_add _).symm bev.fe.params h1
  have hgo : ∀ (k : Nat) (hk : k ≤ bev.fe.np),
      ∃ Γ_k : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 (0 + k),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil (syn.genP.take k) Γ_k ∧
        CtxEquiv E₁ Γ_k (((teleTake (closedTele bev.fe.params) k hk).map stepSig){rLs}) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := 0) List.nil rfl .nil, ?_⟩
      rw [teleTake_zero]; exact .nil
    | succ k ihk =>
      intro hk
      obtain ⟨Γ_k, htr_k, hEq_k⟩ := ihk (Nat.le_of_succ_le hk)
      obtain ⟨D, u, hDread, hDeq⟩ := hPreads ⟨k, hk⟩
      have hmem : syn.genP[k]'(by omega) ∈ syn.genP := List.getElem_mem _
      have htD : GenTerm.toTerm? (syn.genP[k]'(by omega)).2 =
          some (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) :=
        genTerm_toTerm?_eq_close_of_noPriv bev.priv (hPnp _ hmem)
      have hDmap : Reads E₁ .all ρ₁ syn.universes bev.universes_nodup
          (LocalTele.ofCtx ((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig))
          (localMapT ((syn.genP.take k).map Prod.fst) (0 + k))
          (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) (D.map stepSig) := by
        have h1 := hDread.1.map hext
        rw [hstepPre, localTeleMap_ofCtx] at h1
        exact h1
      have hDinst : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalTele.ofCtx (((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig){rLs}))
          (localMapT ((syn.genP.take k).map Prod.fst) (0 + k))
          (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) ((D.map stepSig){rLs}) := by
        have h1 := reads_instL_rec P b syn bev hlay hDmap
        rwa [localTeleInstL_ofCtx] at h1
      have hDeq1 : E₁[((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢
          (D.map stepSig){rLs} ≡ ((teleAt (closedTele bev.fe.params) ⟨k, hk⟩).map stepSig){rLs} : .sort u{rLs} := by
        have h1 := (hDeq.map stepE).instLevel rLs
        rwa [hstepPre] at h1
      have hTkWF : E₁[((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢ ok := by
        have h1 := ctxWF_teleTake_rb hFullWF k (Nat.le_of_succ_le hk)
        rw [Tele.nil_append, ← teleTake_map_instL_rb] at h1
        exact h1
      have htDCl : (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2).toOpen.ClosedAt 0 :=
        genTerm_toTerm?_closedAt_rb htD (hPcl _ hmem)
      have hDreadΓ : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalTele.ofCtx ((Ctx.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 0) ++ Γ_k))
          (localMapT ([] ++ (syn.genP.take k).map Prod.fst) (0 + k))
          (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) ((D.map stepSig){rLs}) := by
        have h := reads_of_ctxEquiv hE₁ htDCl (ctxEquiv_symm hEq_k) hTkWF hDinst hDeq1.left
        simpa only [List.nil_append, Tele.nil_append] using h
      have hxNot : (syn.genP[k]'(by omega)).1 ∉ [] ++ (syn.genP.take k).map Prod.fst := by
        simp only [List.nil_append]
        have htake : syn.genP.take (k + 1) = syn.genP.take k ++ [syn.genP[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : ((syn.genP.take k).map Prod.fst ++ [(syn.genP[k]'(by omega)).1]).Sublist (syn.genP.map Prod.fst) := by
          rw [← List.map_singleton, ← List.map_append, ← htake]
          exact List.Sublist.map _ (List.take_sublist _ _)
        have hnd' := hPnd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
      have htakeSucc : syn.genP.take (k + 1) = syn.genP.take k ++ [syn.genP[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Γ_k.snoc ((D.map stepSig){rLs}), ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_k.snoc hxNot (hPcl _ hmem) htD hDreadΓ
      · rw [teleTake_succ (closedTele bev.fe.params) ⟨k, hk⟩]
        exact .snoc hEq_k (.ofDefEq (ctxEquiv_toLeft hEq_k hDeq1))
  obtain ⟨Γ_P0, htr0, hEq0⟩ := hgo bev.fe.np (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr0
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (G : Ctx _ syn.recUniverses.length 0 m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil syn.genP G →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil syn.genP (G.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  have hcastCE : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (G₁ G₂ : Ctx _ syn.recUniverses.length 0 m₁),
      CtxEquiv E₁ G₁ G₂ → CtxEquiv E₁ (G₁.castEnd hm) (G₂.castEnd hm) := by
    intro _ _ hm _ _ h; subst hm; exact h
  have hfull : (((teleTake (closedTele bev.fe.params) bev.fe.np (Nat.le_refl _)).map stepSig){rLs}).castEnd (Nat.zero_add _) =
      (E₁.get .here).block.params{rLs} := by
    rw [teleTake_full]
    unfold closedTele
    have h1 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Δ : Ctx P.ζ syn.universes.length 0 m₁),
        ((Ctx.map stepSig (Δ.castEnd hm)){rLs}).castEnd hm.symm = (Ctx.map stepSig Δ){rLs} := by
      intro _ _ hm _; subst hm; rfl
    exact h1 _ bev.fe.params
  refine ⟨Γ_P0.castEnd (Nat.zero_add _), hcastTR _ Γ_P0 htr0, ?_⟩
  rw [← hfull]
  exact hcastCE (Nat.zero_add _) _ _ hEq0

/-- **Indices telescope at parameter base (`restore_indices_tele_base`):** for any sort `j`
(`sSort = toSortIdx p r j`), `(syn.genSorts j).indices` reads over `(E₁.get .here).block.params{rLs}`
as `Δ_idx` with `CtxEquiv` to `params{rLs} ++ E₁.allIndexTele .here rLs sSort .var`. -/
theorem restore_indices_tele_base {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort := toSortIdx b.types.length syn.registry.length j
    have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
      simp [bev.reads.2.2.2.2.2.2.1.1]
    ∃ Δ_idx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        bev.fe.np (bev.fe.np + (blockSig P b syn bev).allNindices sSort),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) (syn.genSorts j).indices Δ_idx ∧
      CtxEquiv E₁
        ((E₁.get .here).block.params{rLs} ++ Δ_idx)
        ((E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sSort .var) := by
  intro I E₁ ρ₁ rLs hnd_rec sSort hPlen
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hext := blockRoles_extends P b syn bev
  let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (entry := .inductive I) .refl
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hstepPre : stepE.sigs = stepSig := sigsPrefix_eq _ _
  have ⟨hIlen, hIreads⟩ := bev.reads.2.2.2.2.2.2.2 j
  have hInp := (genSort_noPriv P b syn bev hlay).2 j
  have hgen : GenRestoreOK P.rows b syn rs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hgen, _, _, _⟩ := hlay
    exact hgen
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hPIndNd : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst).Nodup := by
    have hsubFlat : ∀ {α β : Type} (f : α → List β) {l : List α} {a : α}, a ∈ l → (f a).Sublist (l.flatMap f) := by
      intro _ _ f l a hm; induction l with
      | nil => cases hm
      | cons x xs ih =>
        simp only [List.flatMap_cons]
        rcases List.mem_cons.mp hm with rfl | hr
        · exact List.sublist_append_left _ _
        · exact (ih hr).trans (List.sublist_append_right _ _)
    have hsub : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst).Sublist
        (genBinderIdsG syn.genP syn.genSorts) := by
      unfold genBinderIdsG
      apply List.Sublist.append (List.Sublist.refl _)
      have h1 := hsubFlat (fun j' =>
        (syn.genSorts j').indices.map Prod.fst ++ [(syn.genSorts j').majorId, (syn.genSorts j').motiveId] ++
        (syn.genSorts j').ctors.flatMap fun c => c.fields.map Prod.fst ++
          (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]) (List.mem_finRange j)
      exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans h1
    exact hgenWF.1.sublist hsub
  have hIcl : ∀ x ∈ (syn.genSorts j).indices, x.2.ClosedAt 0 :=
    binderScopeG_closedAt (hgenWF.2.2 j).2.1
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map stepSig := rfl
  have hFullWF : E₁[(E₁.get .here).block.params{rLs} ++ ((bev.fe.indices j).map stepSig){rLs}] ⊢ ok := by
    have h1 := (bev.fe.params_wf.map stepE).instLevel (Q := fun _ => True) rLs fun _ => trivial
    have h2 := ((bev.fe.indices_wf j).map stepE).instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hstepPre] at h1 h2
    exact h2.appendCtxWF (by simpa [hParamsEq] using h1.appendCtxWF .nil)
  have hgo : ∀ (k : Nat) (hk : k ≤ bev.fe.nidx j),
      ∃ Δ_k : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
          ((E₁.get .here).block.params{rLs}) ((syn.genSorts j).indices.take k) Δ_k ∧
        CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_k)
          ((E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k hk).map stepSig){rLs}) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := bev.fe.np) (syn.genP.map Prod.fst) hPlen _, ?_⟩
      rw [teleTake_zero]
      exact ctxEquiv_refl (ctxWF_prefix_rb hFullWF)
    | succ k ihk =>
      intro hk
      obtain ⟨Δ_k, htr_k, hEq_k⟩ := ihk (Nat.le_of_succ_le hk)
      obtain ⟨D, u, hDread, hDeq⟩ := hIreads ⟨k, hk⟩
      have hmem : (syn.genSorts j).indices[k]'(by omega) ∈ (syn.genSorts j).indices := List.getElem_mem _
      have htD : GenTerm.toTerm? ((syn.genSorts j).indices[k]'(by omega)).2 =
          some (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) :=
        genTerm_toTerm?_eq_close_of_noPriv bev.priv (hInp _ hmem)
      have hDmap : Reads E₁ .all ρ₁ syn.universes bev.universes_nodup
          (LocalTele.ofCtx ((E₁.get .here).block.params ++ (teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig))
          (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) (bev.fe.np + k))
          (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) (D.map stepSig) := by
        have h1 := hDread.1.map hext
        rw [hstepPre, localTeleMap_ofCtx, Ctx.map_append] at h1
        exact h1
      have hDinst : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalTele.ofCtx ((E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig){rLs}))
          (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) (bev.fe.np + k))
          (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) ((D.map stepSig){rLs}) := by
        have h1 := reads_instL_rec P b syn bev hlay hDmap
        rw [localTeleInstL_ofCtx, Ctx.instL_append] at h1
        exact h1
      have hDeq1 : E₁[(E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢
          (D.map stepSig){rLs} ≡ ((teleAt (bev.fe.indices j) ⟨k, hk⟩).map stepSig){rLs} : .sort u{rLs} := by
        have h1 := (hDeq.map stepE).instLevel rLs
        rw [hstepPre, Ctx.map_append, Ctx.instL_append] at h1
        exact h1
      have hTkWF : E₁[(E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢ ok := by
        have h1 := ctxWF_teleTake_rb hFullWF k (Nat.le_of_succ_le hk)
        rwa [← teleTake_map_instL_rb] at h1
      have htDCl : (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2).toOpen.ClosedAt 0 :=
        genTerm_toTerm?_closedAt_rb htD (hIcl _ hmem)
      have hDreadΓ : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalTele.ofCtx ((E₁.get .here).block.params{rLs} ++ Δ_k))
          (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) (bev.fe.np + k))
          (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) ((D.map stepSig){rLs}) :=
        reads_of_ctxEquiv hE₁ htDCl (ctxEquiv_symm hEq_k) hTkWF hDinst hDeq1.left
      have hxNot : ((syn.genSorts j).indices[k]'(by omega)).1 ∉
          syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst := by
        have htake : (syn.genSorts j).indices.take (k + 1) =
            (syn.genSorts j).indices.take k ++ [(syn.genSorts j).indices[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : ((syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) ++
            [((syn.genSorts j).indices[k]'(by omega)).1]).Sublist
            (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htake]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _))
        have hnd' := hPIndNd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
      have htakeSucc : (syn.genSorts j).indices.take (k + 1) =
          (syn.genSorts j).indices.take k ++ [(syn.genSorts j).indices[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_k.snoc ((D.map stepSig){rLs}), ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_k.snoc hxNot (hIcl _ hmem) htD hDreadΓ
      · rw [teleTake_succ (bev.fe.indices j) ⟨k, hk⟩]
        exact .snoc hEq_k (.ofDefEq (ctxEquiv_toLeft hEq_k hDeq1))
  obtain ⟨Δ_raw, htr_raw, hEq_raw⟩ := hgo (bev.fe.nidx j) (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr_raw
  rw [teleTake_full] at hEq_raw
  -- Align `((bev.fe.indices j).map stepSig){rLs}` with `E₁.allIndexTele .here rLs sSort .var`:
  have hnidx : bev.fe.nidx j = (blockSig P b syn bev).allNindices sSort :=
    (blockSig_allNindices_toSortIdx P b syn bev j).symm
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (D : Ctx _ syn.recUniverses.length bev.fe.np m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) (syn.genSorts j).indices D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) (syn.genSorts j).indices (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  have hcastCE : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D₁ D₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁) ((E₁.get .here).block.params{rLs} ++ D₂) →
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁.castEnd hm) ((E₁.get .here).block.params{rLs} ++ D₂.castEnd hm) := by
    intro _ _ hm _ _ h; subst hm; exact h
  refine ⟨Δ_raw.castEnd (congrArg (bev.fe.np + ·) hnidx), hcastTR _ Δ_raw htr_raw, ?_⟩
  have hEq_cast := hcastCE (congrArg (bev.fe.np + ·) hnidx) _ _ hEq_raw
  have hIdxAlignAux : ∀ (sS : Fin b.types.length ⊕ Fin syn.registry.length)
      (hjFrom : j = fromSortIdx b.types.length syn.registry.length sS)
      (hn : bev.fe.nidx j = (blockSig P b syn bev).allNindices sS),
      CtxEquiv E₁
        ((E₁.get .here).block.params{rLs} ++ (((bev.fe.indices j).map stepSig){rLs}).castEnd (congrArg (bev.fe.np + ·) hn))
        ((E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sS .var) := by
    intro sS hjFrom hn
    cases sS with
    | inl s =>
      have hjEq : j = Fin.castAdd syn.registry.length s := hjFrom
      subst hjEq
      have hsubId : ∀ {k : Nat} (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k)),
          Ctx.substN (fun v => .var v) k Θ = Θ := by
        intro k Θ; induction Θ using Tele.addInduction with
        | nil => rfl
        | snoc m Θ' A ih =>
          change (Ctx.substN (fun v => .var v) m Θ').snoc (A.subst (Subst.liftN Subst.id m)) = Θ'.snoc A
          rw [ih, Subst.liftN_id, Expr.subst_id]
      have hEqTele : E₁.allIndexTele .here rLs (.inl s) .var =
          (((bev.fe.indices (Fin.castAdd syn.registry.length s)).map stepSig){rLs}) := by
        change Ctx.substN (fun v => .var v) _ (((bev.fe.indices (Fin.castAdd syn.registry.length s)).map stepSig){rLs}) = _
        exact hsubId _
      rw [hEqTele]
      exact ctxEquiv_refl hFullWF
    | inr a =>
      have hjEq : j = Fin.natAdd b.types.length a := hjFrom
      subst hjEq
      let e := bev.entry a
      have h0 := primMap_ctxEquiv P b syn bev (auxIdxEq_pub_ctxEquiv P b syn bev hlay a)
      have hNoRecToAll : ∀ {m : Nat} {G₁ G₂ : Ctx _ syn.universes.length 0 m},
          CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
        intro m G₁ G₂ h; induction h with
        | nil => exact .nil
        | snoc _ hA ih => exact .snoc ih (hA.mono (K₂ := .all) (fun _ _ _ => trivial))
      have h1 := ctxEquiv_instL rLs (hNoRecToAll h0)
      have hL1 : (primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++
            (bev.fe.indices (Fin.natAdd b.types.length a)).map
              (famAxPrefix P.ζ syn.universes.length b.types.length))){rLs} =
          (E₁.get .here).block.params{rLs} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){rLs} := by
        rw [primMapCtx, axMapCtx_append, Ctx.instL_append]
        congr 1
        · exact congrArg (InstLevel.inst rLs) (axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params)
        · exact congrArg (InstLevel.inst rLs) (axMapCtx_of_prefix stepSig (primTerm P b syn bev) _)
      have hR1 : (primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++
            (((((P.E.get e.η).block.indices e.sort).map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).substN e.d (e.J.nindices e.sort)
              |>.castEnd (by rw [e.nidx_eq])))){rLs} =
          (E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs (.inr a) .var := by
        have hcastAx : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np m₁),
            axMapCtx stepSig (primTerm P b syn bev) (Θ.castEnd hm) =
              (axMapCtx stepSig (primTerm P b syn bev) Θ).castEnd hm := by
          intro _ _ hm _; subst hm; rfl
        have hcastInst : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np m₁),
            (Θ.castEnd hm){rLs} = (Θ{rLs}).castEnd hm := by
          intro _ _ hm _; subst hm; rfl
        have hAxSubstN : ∀ {a₁ b₁ k : Nat} (σ : Subst (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₁ b₁)
            (Θ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₁ (a₁ + k)),
            axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN σ k Θ) =
              Ctx.substN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) k
                (axMapCtx stepSig (primTerm P b syn bev) Θ) := by
          intro a₁ b₁ k σ Θ; induction Θ using Tele.addInduction with
          | nil => rfl
          | snoc m Θ' A ih =>
            change (axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN σ m Θ')).snoc
                (axMap stepSig (primTerm P b syn bev) (A.subst (σ.liftN m))) =
              (Ctx.substN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) m
                (axMapCtx stepSig (primTerm P b syn bev) Θ')).snoc
                ((axMap stepSig (primTerm P b syn bev) A).subst
                  (Subst.liftN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) m))
            rw [ih, ← axMap_subst]; congr 1; congr 1; funext v
            cases v using Fin.addCases with
            | left u => rw [Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, axMap_rename]
            | right r => rw [Subst.liftN_var, Subst.liftN_var]; rfl
        have hLiftNInstL : ∀ {a₁ b₁ : Nat} (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₁ b₁) (m : Nat) (v : Var (a₁ + m)),
            (Subst.liftN σ m v){rLs} = Subst.liftN (fun u => (σ u){rLs}) m v := by
          intro a₁ b₁ σ m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro v; cases v using Fin.lastCases with
            | last => simp [Subst.liftN, Subst.lift_last]
            | cast v => simp only [Subst.liftN, Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.instL_rename, ihm]
        have hSubstNInstL : ∀ {a₁ b₁ k : Nat} (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₁ b₁)
            (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₁ (a₁ + k)),
            (Ctx.substN σ k Θ){rLs} = Ctx.substN (fun v => (σ v){rLs}) k Θ{rLs} := by
          intro a₁ b₁ k σ Θ; induction Θ using Tele.addInduction with
          | nil => rfl
          | snoc m Θ' A ih =>
            change (Ctx.substN σ m Θ'){rLs}.snoc ((A.subst (σ.liftN m)){rLs}) =
              (Ctx.substN (fun v => (σ v){rLs}) m Θ'{rLs}).snoc (A{rLs}.subst (Subst.liftN (fun v => (σ v){rLs}) m))
            rw [ih, Expr.instL_subst]; congr 1; congr 1; funext v; exact hLiftNInstL σ m v
        rw [primMapCtx, axMapCtx_append, Ctx.instL_append]
        congr 1
        · exact congrArg (InstLevel.inst rLs) (axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params)
        · rw [hcastAx, hcastInst]
          have hAuxP : (E₁.get .here).block.auxParams .here a rLs .var =
              fun q => (auxParams P b syn bev a q){rLs} := by
            funext q
            have h := Layered.Check.auxParams_here_var P.E I a rLs Subst.id q
            rwa [Expr.subst_id] at h
          change Tele.castEnd _
              ((axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN e.d (e.J.nindices e.sort)
                ((((P.E.get e.η).block.indices e.sort).map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}))){rLs}) =
            Tele.castEnd _
              (Ctx.substN ((E₁.get .here).block.auxParams .here a rLs .var) (e.J.nindices e.sort)
                (((E₁.get (.there e.η)).block.indices e.sort){fun k : Fin e.J.nlevels => (e.us k){rLs}}))
          congr 1
          rw [hAxSubstN, hSubstNInstL, hAuxP, ← Ctx.map_instL, axMapCtx_of_prefix, Ctx.map_instL, Ctx.instL_instL]
          congr 1
          change (((P.E.get e.η).block.indices e.sort).map stepSig){fun k : Fin e.J.nlevels => (e.us k){rLs}} =
            (((P.E.get e.η).map stepSig).block.indices e.sort){fun k : Fin e.J.nlevels => (e.us k){rLs}}
          rw [Entry.block_map]; rfl
      rw [hL1, hR1] at h1
      exact h1
  exact ctxEquiv_trans hEq_cast (hIdxAlignAux sSort (fromSortIdx_toSortIdx b.types.length syn.registry.length j).symm hnidx)

/-! ### 2a. `blockRoles` lookups and `localMapT`/`Reads` utilities -/

theorem blockRoles_indDecor_here (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (blockRoles P b syn bev).indDecor .here = some (blockDecor P b syn bev) := rfl

theorem blockRoles_coord_of_mem (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Name} {rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))}
    (hmem : (n, rc) ∈ blockCoords P b syn bev) :
    (blockRoles P b syn bev).coord n = some rc := by
  have hnd : ((blockCoords P b syn bev).map Prod.fst).Nodup := by
    rw [blockCoords_map_fst]; exact blockRowNames_nodup hlay
  have hlk : blockBind P b syn bev n = some rc := list_lookup_of_mem_nodup hnd hmem
  simp [blockRoles, Roles.snocInd, hlk, Option.orElse]

theorem blockRoles_coord_former (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (s : Fin b.types.length) :
    (blockRoles P b syn bev).coord (b.types[s]).sig.name = some (.ind .here s) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  simp only [blockCoords, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inl ⟨s, rfl⟩))

theorem blockRoles_coord_ctor (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    (blockRoles P b syn bev).coord ((b.types[s]).ctors[c]).sig.name = some (.ctor .here s c) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  simp only [blockCoords, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨s, c, rfl⟩))

theorem blockRoles_coord_primRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (s : Fin b.types.length) :
    (blockRoles P b syn bev).coord (.str (b.types[s]).sig.name "rec") = some (.recr .here (.inl s)) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  simp only [blockCoords, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨s, rfl⟩)

theorem blockRoles_coord_auxRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (h0 : 0 < b.types.length) (a : Fin syn.registry.length) :
    (blockRoles P b syn bev).coord (.str (b.types[0]'h0).sig.name s!"rec_{a.val + 1}") =
      some (.recr .here (.inr a)) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  have h0some : b.types[0]? = some (b.types[0]'h0) := List.getElem?_eq_getElem h0
  simp only [blockCoords, h0some, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨a, rfl⟩

private theorem headSpec_saturate_beta {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (H : HeadSpec ζ ℓ) (xs : Fin H.arity → Expr ζ ℓ n)
    (hTele : E[H.tele] ⊢ ok) (hBody : E[H.tele] ⊢ H.body : H.ret)
    (hxs : E[Γ] ⊢ xs ⊣ H.tele) :
    E[Γ] ⊢ H.term.wkClosed.apps xs ≡ H.body.subst xs : H.ret.subst xs := by
  have htwf : TeleWF E (fun _ => True) .nil H.tele := by
    have hgo : ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k), (E[Δ] ⊢ ok) → TeleWF E (fun _ => True) .nil Δ := by
      intro k Δ; induction Δ with
      | nil => intro _; exact .nil
      | snoc Δ' A ih =>
        intro h; cases h with | snoc h' hA =>
        obtain ⟨u, hA⟩ := hA; exact .snoc (ih h') ⟨u, trivial, by simpa using hA⟩
    exact hgo H.tele hTele
  obtain ⟨u, hRet⟩ := hBody.regular
  exact ctx_lam_wkClosed_apps_beta_R H.tele H.body H.ret xs htwf hRet hBody hxs

private theorem localMapT_prefix_le {xs₁ xs₂ : List Nat} {n₁ n₂ : Nat}
    (h₁ : xs₁.length = n₁) (h₂ : xs₂.length = n₂) (hle : n₁ ≤ n₂)
    (hpref : ∃ rest, xs₂ = xs₁ ++ rest) :
    ∀ x v, localMapT xs₁ n₁ x = some v → localMapT xs₂ n₂ x = some (Fin.castLE hle v) := by
  obtain ⟨rest, rfl⟩ := hpref
  intro x v hv
  simp only [localMapT] at hv ⊢
  cases hidx : xs₁.idxOf? x with
  | none => simp [hidx] at hv
  | some i =>
    simp only [hidx] at hv
    split at hv
    · rename_i hi
      cases hv
      obtain ⟨hi1, hget, hfirst⟩ := List.idxOf?_eq_some_iff.mp hidx
      have hidx2 : (xs₁ ++ rest).idxOf? x = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨by simp; omega, by rw [List.getElem_append_left hi1]; exact hget, fun j hj => ?_⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hi1)]
        exact hfirst j hj
      have hi2 : i < n₂ := Nat.lt_of_lt_of_le hi hle
      simp [hidx2, hi2]
    · cases hv

/-- Transport `TypeEq` across `CtxEquiv` from left to right. -/
private theorem ctxEquiv_typeEq_toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hEq : CtxEquiv E Γ₁ Γ₂) (h : E[Γ₁] ⊢ A ≡ B typ) : E[Γ₂] ⊢ A ≡ B typ := by
  have hgo : ∀ {X Y : Expr ζ ℓ n}, (E[Γ₁] ⊢ X ≡ Y typ) → E[Γ₂] ⊢ X ≡ Y typ := by
    intro X Y hXY; induction hXY with
    | single h1 => obtain ⟨u, hd⟩ := h1; exact .single ⟨u, ctxEquiv_toRight hEq hd⟩
    | tail _ h1 ih => obtain ⟨u, hd⟩ := h1; exact .tail ih ⟨u, ctxEquiv_toRight hEq hd⟩
  exact hgo h

/-- Transport `TypeEq` across `CtxEquiv` from right to left. -/
private theorem ctxEquiv_typeEq_toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hEq : CtxEquiv E Γ₁ Γ₂) (h : E[Γ₂] ⊢ A ≡ B typ) : E[Γ₁] ⊢ A ≡ B typ :=
  ctxEquiv_typeEq_toRight (ctxEquiv_symm hEq) h

/-- Specialization of `teleReads_ofTypes_ctxEquiv` when each binder `k : Fin K` already reads in
the base context `Γ` as `e_k ≡ f k` (weakening automatically across `Δ_k` via `reads_rename_ofCtx`). -/
theorem teleReads_ofTypes_ctxEquiv_wk {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n K : Nat} {pref : List Nat} (hlen : pref.length = n)
    {Γ Γ_tgt : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {f : Fin K → Expr ζ ps.length n}
    (hbsLen : bs.length = K)
    (hndAll : (pref ++ bs.map Prod.fst).Nodup)
    (hEq0 : CtxEquiv E Γ Γ_tgt)
    (hΓ : E[Γ] ⊢ ok)
    (hTgtWF : E[Γ_tgt ++ Ctx.ofTypes f] ⊢ ok)
    (hbase : ∀ k : Fin K,
      ∃ (tA : Term) (A' : Expr ζ ps.length n),
        (bs[k.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (bs[k.val]'(by omega)).2 = some tA ∧
        Reads E .all ρ ps hnd (LocalTele.ofCtx Γ) (localMapT pref n) tA A' ∧
        (E[Γ_tgt] ⊢ A' ≡ f k typ)) :
    ∃ Δ : Ctx ζ ps.length n (n + K),
      TeleReads E .all ρ ps hnd pref hlen Γ bs Δ ∧
      CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes f) := by
  have hOfTakeWF : ∀ (m : Nat) (hm : m ≤ K),
      E[Γ_tgt ++ Ctx.ofTypes (fun j : Fin m => f ⟨j.val, by omega⟩)] ⊢ ok := by
    have hgo : ∀ (d m : Nat) (hdm : m + d = K),
        E[Γ_tgt ++ Ctx.ofTypes (fun j : Fin m => f ⟨j.val, by omega⟩)] ⊢ ok := by
      intro d; induction d with
      | zero =>
        intro m hdm; subst hdm; simpa using hTgtWF
      | succ d ih =>
        intro m hdm
        have h1 := ih (m + 1) (by omega)
        cases h1 with
        | snoc h' _ => exact h'
    intro m hm; exact hgo (K - m) m (by omega)
  refine teleReads_ofTypes_ctxEquiv (hlen := hlen) hbsLen hndAll hEq0 (fun k Δ_k hEq_k => ?_)
  obtain ⟨tA, A', hcl, htA, hrd, hconv⟩ := hbase k
  have hΔkWF : E[Γ ++ Δ_k] ⊢ ok := ctxEquiv_wf_left hEq_k (hOfTakeWF k.val k.isLt.le)
  have hconvΓ : E[Γ] ⊢ A' ≡ f k typ := ctxEquiv_typeEq_toLeft hEq0 hconv
  have hA'Ty : ∃ u, E[Γ] ⊢ A' : .sort u := by
    have hgo : ∀ {X Y : Expr ζ ps.length n}, (E[Γ] ⊢ X ≡ Y typ) → ∃ u, E[Γ] ⊢ X : .sort u := by
      intro X Y hXY; induction hXY with
      | single h => obtain ⟨u, hd⟩ := h; exact ⟨u, hd.left⟩
      | tail _ _ ih => exact ih
    exact hgo hconvΓ
  obtain ⟨uA, hA'Ty⟩ := hA'Ty
  let r : Ren n (n + k.val) := Fin.castLE (Nat.le_add_right n k.val)
  have hrWF : E[Γ ++ Δ_k] ⊢ (fun v => .var (r v)) ⊣ Γ := by
    intro v
    have hv := hΔkWF.var (r v)
    have hget : (Γ ++ Δ_k).get (r v) = (Γ.get v).rename r := by
      have hL := Ctx.get_eq_entry_rename (Γ ++ Δ_k) (r v) v.val (by have := v.isLt; omega) rfl
      have hR := Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl
      rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) v.isLt, Expr.rename_rename]; congr 1
    rw [hget, ← Expr.subst_vars] at hv
    exact hv
  have hlenK : (pref ++ (bs.take k.val).map Prod.fst).length = n + k.val := by
    simp [hlen, List.length_take, hbsLen, k.isLt.le]
  have hrdWk : Reads E .all ρ ps hnd (LocalTele.ofCtx (Γ ++ Δ_k))
      (localMapT (pref ++ (bs.take k.val).map Prod.fst) (n + k.val)) tA (A'.rename r) :=
    reads_rename_ofCtx hE r (genTerm_toTerm?_closedAt_rb htA hcl) hΓ hrWF
      (localMapT_prefix_le hlen hlenK (Nat.le_add_right n k.val) ⟨(bs.take k.val).map Prod.fst, rfl⟩)
      hrd hA'Ty
  have hconvWk : E[Γ ++ Δ_k] ⊢ A'.rename r ≡ (f k).wkN k.val typ := by
    have hwkEq : (f k).wkN k.val = (f k).rename r := by
      rw [Expr.wkN_eq_rename]; congr 1
    rw [hwkEq]
    have hgo : ∀ {X Y : Expr ζ ps.length n}, (E[Γ] ⊢ X ≡ Y typ) →
        E[Γ ++ Δ_k] ⊢ X.rename r ≡ Y.rename r typ := by
      intro X Y hXY; induction hXY with
      | single h =>
        obtain ⟨u, hd⟩ := h
        have h1 := hd.substitution hrWF
        rw [Expr.subst_vars, Expr.subst_vars] at h1
        exact .single ⟨u, h1⟩
      | tail _ h ih =>
        obtain ⟨u, hd⟩ := h
        have h1 := hd.substitution hrWF
        rw [Expr.subst_vars, Expr.subst_vars] at h1
        exact .tail ih ⟨u, h1⟩
    exact hgo hconvΓ
  exact ⟨tA, A'.rename r, hcl, htA, hrdWk, hconvWk⟩

private theorem localMapT_getElem_nodup {xs : List Nat} {n : Nat} (hnd : xs.Nodup) (hlen : xs.length = n)
    (i : Fin n) :
    localMapT xs n (xs[i.val]'(by omega)) = some i := by
  have hi : i.val < xs.length := by omega
  have hidx : xs.idxOf? (xs[i.val]'hi) = some i.val := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hi, rfl, fun j hj hEq => ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp hEq
    omega
  simp [localMapT, hidx, i.isLt]

private theorem reads_apps_fin {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m k : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {tf : Term} {ef : Expr ζ ps.length n} {ts : List Term} {es : Fin k → Expr ζ ps.length n}
    (hts : ts.length = k)
    (hf : Reads E R ρ ps hnd Ξ φ tf ef)
    (hargs : ∀ i : Fin k, Reads E R ρ ps hnd Ξ φ (ts[i.val]'(by omega)) (es i)) :
    Reads E R ρ ps hnd Ξ φ (ts.foldl Term.app tf) (ef.apps es) := by
  induction k generalizing ts ef tf with
  | zero =>
    cases ts with
    | nil => simpa [Expr.apps_zero] using hf
    | cons _ _ => simp at hts
  | succ k ih =>
    have hne : ts ≠ [] := by intro h; subst h; simp at hts
    have hts' : ts = ts.dropLast ++ [ts.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hdlLen : ts.dropLast.length = k := by simp [hts]
    rw [hts', List.foldl_append, List.foldl_cons, List.foldl_nil, Expr.apps_last]
    refine .app (ih hdlLen hf (fun i => ?_)) ?_
    · have h1 := hargs i.castSucc
      have hget : ts.dropLast[i.val]'(by omega) = ts[i.val]'(by omega) :=
        List.getElem_dropLast (by omega)
      rwa [hget]
    · have h1 := hargs (Fin.last k)
      have hget : ts.getLast hne = ts[k]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rwa [hget]

private theorem openTerm_spine_apps_rb {Hd : Type} (hd : OpenTermH Hd)
    (hhd : hd.spine = (hd, List.nil)) :
    ∀ xs : List (OpenTermH Hd), (hd.apps xs).spine = (hd, xs) := by
  have hgo : ∀ (f : OpenTermH Hd) (xs : List (OpenTermH Hd)),
      (f.apps xs).spine = (f.spine.1, f.spine.2 ++ xs) := by
    intro f xs; induction xs generalizing f with
    | nil => simp [OpenTermH.apps]
    | cons x xs ih =>
      simp only [OpenTermH.apps, List.foldl_cons] at ih ⊢
      rw [ih]; simp [OpenTermH.spine, List.append_assoc]
  intro xs; rw [hgo, hhd]; rfl

private theorem genTerm_toTerm?_free_vars (bs : List (OpenBinderH GenHead)) :
    List.Forall₂ (fun g t => GenTerm.toTerm? g = some t)
      (OpenTermH.vars bs) (bs.map fun p => Term.free p.1) := by
  induction bs with
  | nil => exact .nil
  | cons p bs ih => exact .cons rfl ih

private theorem genTerm_toTerm?_mapM_free_vars (bs : List (OpenBinderH GenHead)) :
    (OpenTermH.vars bs).mapM GenTerm.toTerm? = some (bs.map fun p => Term.free p.1) := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    simp only [OpenTermH.vars, List.map_cons, List.mapM_cons, GenTerm.toTerm?, Bind.bind,
      Option.bind_some]
    rw [show List.map (fun b : OpenBinderH GenHead => OpenTermH.free b.1) bs = OpenTermH.vars bs from rfl, ih]
    rfl

private theorem restoreExprT_free_vars (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (bs : List (OpenBinderH GenHead)) :
    (OpenTermH.vars bs).mapM (restoreExprT P template recName) = some (OpenTermH.vars bs) := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    simp only [OpenTermH.vars, List.map_cons, List.mapM_cons, restoreExprT_free, Bind.bind,
      Option.bind_some]
    rw [show List.map (fun b : OpenBinderH GenHead => OpenTermH.free b.1) bs = OpenTermH.vars bs from rfl, ih]
    rfl

/-! ### 2b. `restore_indices_tele` and `restore_major_term` -/

/-- Restore `(syn.genSorts j).indices` in any well-formed context `Γ` whose first `np` binders
are equivalent to `params{rLs}`. -/
theorem restore_indices_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hfresh : ∀ x ∈ (syn.genSorts j).indices, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort := toSortIdx b.types.length syn.registry.length j
    ∃ Δ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx
        (n_ctx + (blockSig P b syn bev).allNindices sSort),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (syn.genSorts j).indices Δ ∧
      CtxEquiv E₁ (Γ ++ Δ)
        (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))) := by
  intro I E₁ ρ₁ rLs hnd_rec sSort
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  obtain ⟨Δ₀, htr₀, hEq₀⟩ := restore_indices_tele_base P b syn bev hlay j
  have hB := hE₁.inductiveWF .here
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hAllIdxWF : E₁[(E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sSort .var] ⊢ ok := by
    have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
      simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
    cases hs : sSort with
    | inl s =>
      have h1 := (hB.indices s).instLevel (Q := fun _ => True) rLs fun _ => trivial
      have hsubId : ∀ {k : Nat} (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k)),
          Ctx.substN (fun v => .var v) k Θ = Θ := by
        intro k Θ; induction Θ using Tele.addInduction with
        | nil => rfl
        | snoc m Θ' A ih =>
          change (Ctx.substN (fun v => .var v) m Θ').snoc (A.subst (Subst.liftN Subst.id m)) = Θ'.snoc A
          rw [ih, Subst.liftN_id, Expr.subst_id]
      change E₁[(E₁.get .here).block.params{rLs} ++
        Ctx.substN (fun v => .var v) _ (((E₁.get .here).block.indices s){rLs})] ⊢ ok
      rw [hsubId]; exact h1.appendCtxWF hPwf
    | inr a =>
      let e := bev.entry a
      let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
      have haux := hE₁.inductiveWF (.there e.η)
      have h2 := (haux.indices e.sort).instLevel (Q := fun _ => True) us' fun _ => trivial
      have hPaux : E₁[(E₁.get .here).block.params{rLs}] ⊢
          (E₁.get .here).block.auxParams .here a rLs .var ⊣
          (E₁.get (.there e.η)).block.params{us'} := by
        apply params_substWF
        intro q
        exact hB.auxParams_typed a q (fun p => by
          have hv := hPwf.var p
          have hget : ((E₁.get .here).block.params{rLs}).get p =
              (E₁.get .here).block.paramType rLs .var p := by
            unfold Inductive.paramType
            rw [Ctx.get_eq_entry_rename _ p p.val p.isLt rfl, Ctx.entry_instL, ← Expr.subst_vars]
          rwa [hget] at hv)
      have hIdxWF : E₁[(E₁.get (.there e.η)).block.params{us'} ++
          ((E₁.get (.there e.η)).block.indices e.sort){us'}] ⊢ ok :=
        h2.appendCtxWF (by simpa using (haux.params.instLevel (Q := fun _ => True) us' fun _ => trivial).appendCtxWF .nil)
      have hSubWF : E₁[(E₁.get .here).block.params{rLs} ++
          Ctx.substN ((E₁.get .here).block.auxParams .here a rLs .var) (e.J.nindices e.sort)
            (((E₁.get (.there e.η)).block.indices e.sort){us'})] ⊢ ok :=
        ctxWF_substN_rb hPwf hPaux hIdxWF
      have hcastWF : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (T : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
          (E₁[(E₁.get .here).block.params{rLs} ++ T] ⊢ ok) →
          (E₁[(E₁.get .here).block.params{rLs} ++ T.castEnd hm] ⊢ ok) := by
        intro _ _ hm _ h; subst hm; exact h
      exact hcastWF _ _ hSubWF
  have hΔ₀WF : E₁[(E₁.get .here).block.params{rLs} ++ Δ₀] ⊢ ok := ctxEquiv_wf_left hEq₀ hAllIdxWF
  let r : Ren bev.fe.np n_ctx := Fin.castLE hnp_le
  have hSubP_Γ : E₁[Γ] ⊢ (fun v => .var (r v)) ⊣ (E₁.get .here).block.params{rLs} := fun q =>
    ctxEquiv_toLeft hEq (hSubP q)
  have htr_ren := htr₀.rename hE₁ r hlen hΔ₀WF hΓ hSubP_Γ
    (localMapT_prefix_le hPlen hlen hnp_le hprefP) hfresh
  have hlenEq : (syn.genSorts j).indices.length = (blockSig P b syn bev).allNindices sSort := by
    have h1 := htr₀.length_eq; dsimp only [sSort]; omega
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (syn.genSorts j).indices D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (syn.genSorts j).indices (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  have hΔ_cast_eq : (Ctx.renameN r (Δ₀.castEnd htr₀.length_eq)).castEnd (congrArg (n_ctx + ·) hlenEq) =
      Ctx.renameN r Δ₀ := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hm2 : bev.fe.np + m₁ = bev.fe.np + m₂)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + m₂)),
        (Ctx.renameN r (D.castEnd hm2.symm)).castEnd (congrArg (n_ctx + ·) hm) = Ctx.renameN r D := by
      intro _ _ hm _ _; subst hm; rfl
    exact hgo hlenEq (congrArg (bev.fe.np + ·) hlenEq) Δ₀
  refine ⟨Ctx.renameN r Δ₀, hΔ_cast_eq ▸ hcastTR (congrArg (n_ctx + ·) hlenEq) _ htr_ren, ?_⟩
  have hWF1 : E₁[Γ ++ Ctx.substN (fun v => .var (r v)) _ Δ₀] ⊢ ok := ctxWF_substN_rb hΓ hSubP_Γ hΔ₀WF
  have hCE1 := ctxEquiv_substN hΓ hSubP_Γ hEq₀ hWF1
  have hCE := ctxEquiv_trans hCE1 (ctxEquiv_append_same_right hEq (ctxEquiv_wf_right hCE1 hWF1))
  rw [ctx_substN_var_eq_renameN, ctx_substN_var_eq_renameN] at hCE
  have hIdxRen : Ctx.renameN r (E₁.allIndexTele .here rLs sSort .var) =
      E₁.allIndexTele .here rLs sSort (fun q => .var (r q)) := by
    rw [← ctx_substN_var_eq_renameN]
    have h := Env.allIndexTele_subst (E := E₁) (η := .here) (ls := rLs) (s := sSort)
      (ps := .var) (σ := fun q => .var (r q))
    simpa only [Expr.subst] using h
  rwa [hIdxRen] at hCE

/-- Restore `majorTerm j = OpenTermH.apps (.const (syn.genSorts j).family blockLevels)
(OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices)` in any well-formed context `Γ`
with `CtxEquiv E₁ Γ Γ_tgt`, parameter variables at `0 .. np-1`, and index variables at `n_idx .. n_idx + ni - 1`. -/
theorem restore_major_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx n_idx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hnd_pref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) = (syn.genP[q.val]'(by
      have := bev.reads.2.2.2.2.2.2.1.1; omega)).1)
    (hidx_le : n_idx + (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j) ≤ n_ctx)
    (hprefIdx : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j)),
      pref[n_idx + i.val]'(by omega) = ((syn.genSorts j).indices[i.val]'(by
        have h1 := blockSig_allNindices_toSortIdx P b syn bev j
        have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay})
    (hIdxTy : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j)),
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        (.var ⟨n_idx + i.val, by omega⟩ : Expr _ syn.recUniverses.length n_ctx) :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).allIndexTele .here (recLs P b syn bev hlay)
          (toSortIdx b.types.length syn.registry.length j) (fun q => .var (Fin.castLE hnp_le q))
          |>.entry (p := n_ctx + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨n_idx + prev.val, by omega⟩)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let sSort := toSortIdx b.types.length syn.registry.length j
    let blockLs := syn.universes.map ULevel.param
    let majorG := OpenTermH.apps (.const (syn.genSorts j).family blockLs)
      (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices)
    let ps : Fin (blockSig P b syn bev).nparams → Expr _ syn.recUniverses.length n_ctx :=
      fun q => .var (Fin.castLE hnp_le q)
    let is : Fin ((blockSig P b syn bev).allNindices sSort) → Expr _ syn.recUniverses.length n_ctx :=
      fun i => .var ⟨n_idx + i.val, by have hi := i.isLt; dsimp [sSort] at hi; omega⟩
    ∃ (g_maj : GenTerm) (t_maj : Term)
      (e_maj : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName majorG = some g_maj ∧
      g_maj.ClosedAt 0 ∧
      GenTerm.toTerm? g_maj = some t_maj ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx) t_maj e_maj ∧
      (E₁[Γ_tgt] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sSort rLs ps is : .sort bev.fe.level{rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec M sSort blockLs majorG ps is
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hIdxLen : (syn.genSorts j).indices.length = (blockSig P b syn bev).allNindices sSort := by
    have h1 := blockSig_allNindices_toSortIdx P b syn bev j
    have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
    dsimp only [sSort]; omega
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ := hgen
  have hfam := (hgenSorts j).1
  have hpsRd : ∀ q : Fin bev.fe.np,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        ((syn.genP.map fun p => Term.free p.1)[q.val]'(by simp [hPlen])) (ps q) := by
    intro q
    simp only [List.getElem_map]
    have h1 := localMapT_getElem_nodup hnd_pref hlen (Fin.castLE hnp_le q)
    simp only [Fin.val_castLE] at h1
    rw [hprefP q] at h1
    exact .free h1
  have hisRd : ∀ i : Fin ((blockSig P b syn bev).allNindices sSort),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        (((syn.genSorts j).indices.map fun p => Term.free p.1)[i.val]'(by simp [hIdxLen])) (is i) := by
    intro i
    simp only [List.getElem_map]
    have hi : i.val < (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j) := i.isLt
    have h1 := localMapT_getElem_nodup hnd_pref hlen ⟨n_idx + i.val, by omega⟩
    rw [hprefIdx i] at h1
    exact .free h1
  have hpsTy : ∀ q : Fin (blockSig P b syn bev).nparams,
      E₁[Γ_tgt] ⊢ ps q : (E₁.get .here).block.paramType rLs ps q := by
    intro q
    have hv := hSubP q
    have hget : ((E₁.get .here).block.params{rLs}).get q =
        ((Ctx.entry (E₁.get .here).block.params (p := q.val) (Nat.zero_le _) q.isLt){rLs}).rename
          (Fin.castLE q.isLt.le) := by
      rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Ctx.entry_instL]
    rw [hget, Expr.rename_subst] at hv
    unfold Inductive.paramType
    convert hv using 2; funext u; simp [Subst.precomp]; rfl
  have hmajorCl : majorG.ClosedAt 0 := by
    have hgo : ∀ (f : GenTerm) (xs : List GenTerm), f.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) →
        (f.apps xs).ClosedAt 0 := by
      intro f xs; induction xs generalizing f with
      | nil => intro hf _; exact hf
      | cons x xs ih =>
        intro hf hxs
        exact ih (.app f x) ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    apply hgo (.const (syn.genSorts j).family blockLs) _ trivial
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1 <;>
    · simp only [OpenTermH.vars, List.mem_map] at h1
      obtain ⟨_, _, rfl⟩ := h1; trivial
  have hsp : majorG.spine = (.const (syn.genSorts j).family blockLs,
      OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices) :=
    openTerm_spine_apps_rb (.const (syn.genSorts j).family blockLs) rfl _
  have hgoS : ∀ (sS : Fin b.types.length ⊕ Fin syn.registry.length)
      (hjFrom : j = fromSortIdx b.types.length syn.registry.length sS)
      (hn : (blockSig P b syn bev).allNindices sSort = (blockSig P b syn bev).allNindices sS),
      ∃ (g_maj : GenTerm) (t_maj : Term)
        (e_maj : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
        restoreExprT syn.genP M.template M.recName majorG = some g_maj ∧
        g_maj.ClosedAt 0 ∧
        GenTerm.toTerm? g_maj = some t_maj ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx) t_maj e_maj ∧
        (E₁[Γ_tgt] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sS rLs ps
          (fun i => is (i.cast hn.symm)) : .sort bev.fe.level{rLs}) := by
    intro sS hjFrom hn
    cases sS with
    | inl s =>
      have hjEq : j = Fin.castAdd syn.registry.length s := hjFrom
      have hsSortEq : sSort = .inl s := by dsimp only [sSort]; rw [hjFrom, toSortIdx_fromSortIdx]
      have hfamS : (syn.genSorts j).family = .name (b.types[s]).sig.name := by
        have hfam1 := hfam
        rw [hjEq] at hfam1
        simp only [famHead, memberHeadT, s.isLt, ↓reduceDIte, Fin.val_castAdd, Option.map_some,
          SessionHead.toGen, Option.some.injEq] at hfam1
        rw [hjEq]; exact hfam1
      have hnoPriv : genTermNoPriv majorG := by
        dsimp only [majorG]
        rw [hfamS, genTermNoPriv_apps_iff]
        refine ⟨trivial, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with h1 | h1 <;>
        · simp only [OpenTermH.vars, List.mem_map] at h1
          obtain ⟨_, _, rfl⟩ := h1; trivial
      have hrestEq : restoreExprT syn.genP M.template M.recName majorG = some majorG :=
        restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) hnoPriv
      have hhdTerm : GenTerm.toTerm? (.const (syn.genSorts j).family blockLs) =
          some (.const (b.types[s]).sig.name blockLs) := by rw [hfamS]; rfl
      have hargsTerm : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).mapM GenTerm.toTerm? =
          some ((syn.genP.map fun p => Term.free p.1) ++ ((syn.genSorts j).indices.map fun p => Term.free p.1)) := by
        rw [list_mapM_append_iff]
        exact ⟨_, _, genTerm_toTerm?_mapM_free_vars syn.genP, genTerm_toTerm?_mapM_free_vars (syn.genSorts j).indices, rfl⟩
      have htoT : GenTerm.toTerm? majorG =
          some (((syn.genP.map fun p => Term.free p.1) ++ ((syn.genSorts j).indices.map fun p => Term.free p.1)).foldl
            Term.app (.const (b.types[s]).sig.name blockLs)) :=
        genTerm_toTerm?_apps hhdTerm hargsTerm
      let H := indHeadSpec E₁ .here s rLs
      have hco : ρ₁.coord (b.types[s]).sig.name = some (.ind .here s) :=
        blockRoles_coord_former P b syn bev hlay s
      have hhd : ρ₁.head (b.types[s]).sig.name (List.ofFn rLs) = some H.term := by
        simp only [Roles.head, Bind.bind, hco, Option.bind_some, Roles.denote, listToFinFun,
          List.length_ofFn, ↓reduceDIte, Option.map_some, Option.some.injEq]
        congr 1; congr 1; funext k; simp
      have hhdRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
          (.const (b.types[s]).sig.name blockLs) H.term.wkClosed :=
        .const (blockLevels_denotes P b syn bev hlay) hhd
      have hargsRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
          (((syn.genP.map fun p => Term.free p.1) ++ ((syn.genSorts j).indices.map fun p => Term.free p.1)).foldl
            Term.app (.const (b.types[s]).sig.name blockLs))
          (H.term.wkClosed.apps (Fin.append ps (fun i => is (i.cast hn.symm)))) := by
        rw [List.foldl_append, Expr.apps_append]
        have h1 := reads_apps_fin (by simp [hPlen]) hhdRd hpsRd
        refine reads_apps_fin (by simp [hIdxLen, hn]) h1 (fun i => ?_)
        have h2 := hisRd (i.cast hn.symm)
        simpa using h2
      have hHwf := indHeadSpec_wf (η := .here) (s := s) (ls := rLs) hE₁
      have hIdxSub : ∀ i : Fin ((blockSig P b syn bev).nindices s),
          E₁[Γ_tgt] ⊢ is (i.cast hn.symm) :
            (E₁.get .here).block.indexType rLs s ps (fun i' => is (i'.cast hn.symm)) i := by
        intro i
        have h1 := hIdxTy (i.cast hn.symm)
        have hIdxEnt : (E₁.allIndexTele .here rLs sSort ps).entry
              (p := n_ctx + (i.cast hn.symm).val) (Nat.le_add_right _ _)
              (Nat.add_lt_add_left (i.cast hn.symm).isLt _) =
            ((Ctx.entry ((E₁.get .here).block.indices s) (p := bev.fe.np + i.val)
              (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){rLs}).subst (Subst.liftN ps i.val) := by
          have hgo : ∀ (sX : (blockSig P b syn bev).SortIdx) (hsX : sX = .inl s)
              (hni : (blockSig P b syn bev).allNindices sX = (blockSig P b syn bev).nindices s),
              (E₁.allIndexTele .here rLs sX ps).entry
                (p := n_ctx + (i.cast hni.symm).val) (Nat.le_add_right _ _)
                (Nat.add_lt_add_left (i.cast hni.symm).isLt _) =
              ((Ctx.entry ((E₁.get .here).block.indices s) (p := bev.fe.np + i.val)
                (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){rLs}).subst (Subst.liftN ps i.val) := by
            intro sX hsX hni; subst hsX
            change (Ctx.substN ps _ (((E₁.get .here).block.indices s){rLs})).entry _ _ = _
            rw [Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _),
              Ctx.entry_instL]
          exact hgo sSort hsSortEq hn
        rw [hIdxEnt, Expr.subst_subst] at h1
        have hi_lt : i.val < (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j) := by
          have h1 := i.isLt; dsimp only [sSort] at hn; change _ = (blockSig P b syn bev).nindices s at hn; omega
        unfold Inductive.indexType
        convert h1 using 2
        · funext v; cases v using Fin.addCases with
          | left q =>
            simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, Fin.append_left]
            rw [show Subst.precomp _ (Ren.wkN i.val) = Subst.id from
              funext fun u => by simp [Subst.precomp, Ren.wkN, Fin.append_left, Subst.id], Expr.subst_id]
          | right r =>
            simp only [Subst.comp, Subst.liftN_var, Expr.subst, Fin.append_right]; rfl
        · exact congrArg (InstLevel.inst rLs) (Ctx.proj_eq_entry i _)
      have hargSub : E₁[Γ_tgt] ⊢ Fin.append ps (fun i => is (i.cast hn.symm)) ⊣ H.tele := by
        intro v; cases v using Fin.addCases with
        | left q =>
          simp only [Fin.append_left]
          have hv := hSubP q
          have hget : H.tele.get (Fin.castAdd ((blockSig P b syn bev).nindices s) q) =
              (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castAdd _) := by
            change ((E₁.get .here).block.params ++ (E₁.get .here).block.indices s){rLs}.get _ = _
            rw [Ctx.instL_append]
            have hL := Ctx.get_eq_entry_rename
              ((E₁.get .here).block.params{rLs} ++ ((E₁.get .here).block.indices s){rLs})
              (Fin.castAdd ((blockSig P b syn bev).nindices s) q) q.val (by have := q.isLt; omega) rfl
            have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
            rw [hL, hR, Expr.rename_rename, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt]
            congr 1
          change E₁[Γ_tgt] ⊢ ps q : (H.tele.get (Fin.castAdd ((blockSig P b syn bev).nindices s) q)).subst _
          rw [hget, Expr.rename_subst]
          convert hv using 2
          funext u; simp [Subst.precomp, Fin.append_left]; rfl
        | right i =>
          simp only [Fin.append_right]
          have hv := hIdxSub i
          have hget : H.tele.get (Fin.natAdd (blockSig P b syn bev).nparams i) =
              ((Ctx.entry ((E₁.get .here).block.indices s) (p := bev.fe.np + i.val)
                (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){rLs}).rename
                (Fin.castLE (Nat.add_le_add_left i.isLt.le _)) := by
            change ((E₁.get .here).block.params ++ (E₁.get .here).block.indices s){rLs}.get _ = _
            rw [Ctx.instL_append]
            conv_lhs => rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + i.val) (by have := i.isLt; change _ < bev.fe.np + (blockSig P b syn bev).nindices s; omega) rfl,
              Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
            rw [Ctx.entry_instL]
          change E₁[Γ_tgt] ⊢ is (i.cast hn.symm) : (H.tele.get (Fin.natAdd (blockSig P b syn bev).nparams i)).subst _
          rw [hget, Expr.rename_subst]
          unfold Inductive.indexType at hv
          convert hv using 2
          · funext w; cases w using Fin.addCases with
            | left q => simp [Subst.precomp, Fin.append_left]
            | right prev =>
              simp only [Subst.precomp, Fin.append_right]
              have h1 : Fin.castLE (Nat.add_le_add_left i.isLt.le bev.fe.np) (Fin.natAdd bev.fe.np prev) =
                  Fin.natAdd bev.fe.np (prev.castLE i.isLt.le) := Fin.ext (by simp)
              rw [h1, Fin.append_right]
          · exact congrArg (InstLevel.inst rLs) (Ctx.proj_eq_entry i _).symm
      have hsat := headSpec_saturate_beta H (Fin.append ps (fun i => is (i.cast hn.symm))) hHwf.1 hHwf.2 hargSub
      have hbodyEq : H.body.subst (Fin.append ps (fun i => is (i.cast hn.symm))) =
          (E₁.get .here).block.sortType .here (.inl s) rLs ps (fun i => is (i.cast hn.symm)) := by
        simp only [H, indHeadSpec, Inductive.sortType, Expr.subst]
        congr 1
        · funext v
          have hv : (⟨v.val, by have := v.isLt; omega⟩ : Fin (bev.fe.np + (blockSig P b syn bev).nindices s)) =
              Fin.castAdd ((blockSig P b syn bev).nindices s) v := Fin.ext rfl
          change Fin.append ps (fun i => is (i.cast hn.symm)) _ = _
          rw [hv, Fin.append_left]
        · funext v
          have hv : (⟨bev.fe.np + v.val, Nat.add_lt_add_left v.isLt bev.fe.np⟩ :
                Fin (bev.fe.np + (blockSig P b syn bev).nindices s)) =
              Fin.natAdd bev.fe.np v := Fin.ext rfl
          change Fin.append ps (fun i => is (i.cast hn.symm)) _ = _
          rw [hv, Fin.append_right]
      have hretEq : H.ret.subst (Fin.append ps (fun i => is (i.cast hn.symm))) = .sort bev.fe.level{rLs} := rfl
      have hsat' : E₁[Γ_tgt] ⊢ H.term.wkClosed.apps (Fin.append ps (fun i => is (i.cast hn.symm))) ≡
          (E₁.get .here).block.sortType .here (.inl s) rLs ps (fun i => is (i.cast hn.symm)) :
          .sort bev.fe.level{rLs} := by
        exact hbodyEq ▸ hretEq ▸ hsat
      exact ⟨majorG, _, _, hrestEq, hmajorCl, htoT, hargsRd, hsat'⟩
    | inr a =>
      have hjEq : j = Fin.natAdd b.types.length a := hjFrom
      have hsSortEq : sSort = .inr a := by dsimp only [sSort]; rw [hjFrom, toSortIdx_fromSortIdx]
      let e := bev.entry a
      have hfamA : (syn.genSorts j).family = .privFam a.val := by
        have hfam1 := hfam
        rw [hjEq] at hfam1
        have hnotlt : ¬ (b.types.length + a.val < b.types.length) := by omega
        simp only [famHead, memberHeadT, Fin.val_natAdd, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left,
          a.isLt, ↓reduceIte, Option.map_some, SessionHead.toGen, Option.some.injEq] at hfam1
        rw [hjEq]; exact hfam1
      have hPsub_Γ : E₁[(LocalTele.ofCtx Γ).toCtx] ⊢ (fun q => (ps q).subst (LocalTele.ofCtx Γ).letSubst) ⊣
          (E₁.get .here).block.params{rLs} := by
        rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst]
        intro q; simpa only [Expr.subst_id] using ctxEquiv_toLeft hEq (hSubP q)
      obtain ⟨g_hd, t_hd, hinst, ht_hd, hrd_hd⟩ := auxTemplate_reads_ind P b syn bev hlay a
        (Ξ := LocalTele.ofCtx Γ) (φ := localMapT pref n_ctx)
        (vs := OpenTermH.vars syn.genP) (ts := syn.genP.map fun p => Term.free p.1)
        (by simp [OpenTermH.vars, hPlen]) (genTerm_toTerm?_free_vars syn.genP)
        (by rwa [localTele_ofCtx_toCtx]) hpsRd hPsub_Γ
      have hrestEq : restoreExprT syn.genP M.template M.recName majorG =
          some (g_hd.apps (OpenTermH.vars (syn.genSorts j).indices)) := by
        have hsp' : majorG.spine = (.const (.privFam a.val) blockLs,
            OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices) := by
          rw [hsp, hfamA]
        rw [restoreExprT_const_spine syn.genP M.template M.recName hsp']
        have hmapM : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).mapM
            (restoreExprT syn.genP M.template M.recName) =
            some (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices) := by
          rw [list_mapM_append_iff]
          exact ⟨_, _, restoreExprT_free_vars .., restoreExprT_free_vars .., rfl⟩
        have hrecN : M.recName (.privFam a.val) = none := rfl
        have htplA : M.template (.privFam a.val) =
            some (auxTemplate syn.genP (syn.registry[a]).key (syn.registry[a]).key.containerOcc) := by
          simp [M, restoreMaps, a.isLt]
        rw [hrecN, htplA]
        simp only [OpenTermH.vars, List.length_append, List.length_map, Nat.le_add_right, ↓reduceIte]
        change Option.bind ((OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).mapM
          (restoreExprT syn.genP M.template M.recName)) _ = _
        rw [hmapM, Option.bind_some]
        have htake : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).take syn.genP.length =
            OpenTermH.vars syn.genP := by simp [OpenTermH.vars]
        have hdrop : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).drop syn.genP.length =
            OpenTermH.vars (syn.genSorts j).indices := by simp [OpenTermH.vars]
        rw [htake, hdrop, hinst]; rfl
      have hcl_res : (g_hd.apps (OpenTermH.vars (syn.genSorts j).indices)).ClosedAt 0 :=
        restoreExprT_closedAt syn.genP M.template M.recName
          (restoreMaps_template_props P b syn bev ctorNames)
          majorG.treeSize (Nat.le_refl _) hrestEq hmajorCl
      have htoT : GenTerm.toTerm? (g_hd.apps (OpenTermH.vars (syn.genSorts j).indices)) =
          some (((syn.genSorts j).indices.map fun p => Term.free p.1).foldl Term.app t_hd) :=
        genTerm_toTerm?_apps ht_hd (genTerm_toTerm?_mapM_free_vars (syn.genSorts j).indices)
      let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
      let auxPs : Fin e.J.nparams → Expr _ syn.recUniverses.length n_ctx :=
        fun q => ((auxParams P b syn bev a q){rLs}).subst ps
      let H := indHeadSpec E₁ (.there e.η) e.sort us'
      have hrd_all : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
          (((syn.genSorts j).indices.map fun p => Term.free p.1).foldl Term.app t_hd)
          ((H.term.wkClosed.apps auxPs).apps (fun i : Fin (e.J.nindices e.sort) =>
            is ((i.cast e.nidx_eq).cast hn.symm))) := by
        have hlenC : ((syn.genSorts j).indices.map fun p => Term.free p.1).length = e.J.nindices e.sort := by
          rw [List.length_map, hIdxLen, hn]; exact e.nidx_eq.symm
        refine reads_apps_fin hlenC hrd_hd (fun i => ?_)
        have h1 := hisRd ((i.cast e.nidx_eq).cast hn.symm)
        simpa using h1
      have hHwf := indHeadSpec_wf (η := .there e.η) (s := e.sort) (ls := us') hE₁
      have hauxPsEq : (E₁.get .here).block.auxParams .here a rLs ps = auxPs :=
        funext fun q => Layered.Check.auxParams_here_var P.E I a rLs ps q
      have hauxPsTy : ∀ q : Fin e.J.nparams,
          E₁[Γ_tgt] ⊢ auxPs q : (E₁.get (.there e.η)).block.paramType us' auxPs q := by
        intro q
        have h := hB.auxParams_typed a q hpsTy
        have hauxL : (E₁.get .here).block.auxLevels a rLs = us' := rfl
        rwa [hauxPsEq, hauxL] at h
      have hauxSub : E₁[Γ_tgt] ⊢ auxPs ⊣ (E₁.get (.there e.η)).block.params{us'} :=
        params_substWF hauxPsTy
      have hisAuxTy : ∀ i : Fin (e.J.nindices e.sort),
          E₁[Γ_tgt] ⊢ is ((i.cast e.nidx_eq).cast hn.symm) :
            (E₁.get (.there e.η)).block.indexType us' e.sort auxPs
              (fun i' => is ((i'.cast e.nidx_eq).cast hn.symm)) i := by
        intro i
        have h1 := hIdxTy ((i.cast e.nidx_eq).cast hn.symm)
        have hIdxEnt : (E₁.allIndexTele .here rLs sSort ps).entry
              (p := n_ctx + ((i.cast e.nidx_eq).cast hn.symm).val) (Nat.le_add_right _ _)
              (Nat.add_lt_add_left ((i.cast e.nidx_eq).cast hn.symm).isLt _) =
            ((Ctx.entry ((E₁.get (.there e.η)).block.indices e.sort) (p := e.J.nparams + i.val)
              (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){us'}).subst (Subst.liftN auxPs i.val) := by
          have hgo : ∀ (sX : (blockSig P b syn bev).SortIdx) (hsX : sX = .inr a)
              (hni : (blockSig P b syn bev).allNindices sX = (blockSig P b syn bev).allNindices (.inr a)),
              (E₁.allIndexTele .here rLs sX ps).entry
                (p := n_ctx + ((i.cast e.nidx_eq).cast hni.symm).val) (Nat.le_add_right _ _)
                (Nat.add_lt_add_left ((i.cast e.nidx_eq).cast hni.symm).isLt _) =
              ((Ctx.entry ((E₁.get (.there e.η)).block.indices e.sort) (p := e.J.nparams + i.val)
                (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){us'}).subst (Subst.liftN auxPs i.val) := by
            intro sX hsX hni; subst hsX
            have hcastEnt : ∀ {a₀ m₁ m₂ : Nat} (hm : m₁ = m₂)
                (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length a₀ m₁)
                {p : Nat} (ha : a₀ ≤ p) (hb : p < m₂),
                Ctx.entry (D.castEnd hm) ha hb = Ctx.entry D ha (hm ▸ hb) := by
              intro _ _ _ hm _ _ _ _; subst hm; rfl
            unfold Env.allIndexTele Inductive.indexTele
            dsimp only
            rw [hcastEnt]
            have hSub := Ctx.entry_substN (σ := auxPs) (k := e.J.nindices e.sort)
              (Γ := ((E₁.get (.there e.η)).block.indices e.sort){us'})
              (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left i.isLt _)
              (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _)
            rw [← Ctx.entry_instL] at hSub
            have hAuxEq : ((E₁.get .here).block.auxParams .here a rLs ps) = auxPs := hauxPsEq
            rw [hAuxEq]
            exact hSub
          exact hgo sSort hsSortEq hn
        rw [hIdxEnt, Expr.subst_subst] at h1
        unfold Inductive.indexType
        convert h1 using 2
        · funext v; cases v using Fin.addCases with
          | left q =>
            simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, Fin.append_left]
            rw [show Subst.precomp _ (Ren.wkN i.val) = Subst.id from
              funext fun u => by simp [Subst.precomp, Ren.wkN, Fin.append_left, Subst.id], Expr.subst_id]
          | right r =>
            simp only [Subst.comp, Subst.liftN_var, Expr.subst, Fin.append_right]; rfl
        · exact congrArg (InstLevel.inst us') (Ctx.proj_eq_entry i _)
      have hargSub : E₁[Γ_tgt] ⊢ Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm)) ⊣ H.tele := by
        intro v; cases v using Fin.addCases with
        | left q =>
          simp only [Fin.append_left]
          have hv := hauxSub q
          have hget : H.tele.get (Fin.castAdd (e.J.nindices e.sort) q) =
              (((E₁.get (.there e.η)).block.params{us'}).get q).rename (Fin.castAdd _) := by
            change ((E₁.get (.there e.η)).block.params ++ (E₁.get (.there e.η)).block.indices e.sort){us'}.get _ = _
            rw [Ctx.instL_append]
            have hL := Ctx.get_eq_entry_rename
              ((E₁.get (.there e.η)).block.params{us'} ++ ((E₁.get (.there e.η)).block.indices e.sort){us'})
              (Fin.castAdd (e.J.nindices e.sort) q) q.val (by have := q.isLt; omega) rfl
            have hR := Ctx.get_eq_entry_rename ((E₁.get (.there e.η)).block.params{us'}) q q.val q.isLt rfl
            rw [hL, hR, Expr.rename_rename, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt]
            congr 1
          change E₁[Γ_tgt] ⊢ auxPs q : (H.tele.get (Fin.castAdd (e.J.nindices e.sort) q)).subst _
          rw [hget, Expr.rename_subst]
          convert hv using 2
          funext u; simp [Subst.precomp, Fin.append_left]
        | right i =>
          simp only [Fin.append_right]
          have hv := hisAuxTy i
          have hget : H.tele.get (Fin.natAdd e.J.nparams i) =
              ((Ctx.entry ((E₁.get (.there e.η)).block.indices e.sort) (p := e.J.nparams + i.val)
                (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){us'}).rename
                (Fin.castLE (Nat.add_le_add_left i.isLt.le _)) := by
            change ((E₁.get (.there e.η)).block.params ++ (E₁.get (.there e.η)).block.indices e.sort){us'}.get _ = _
            rw [Ctx.instL_append]
            conv_lhs => rw [Ctx.get_eq_entry_rename _ _ (e.J.nparams + i.val) (by have := i.isLt; omega) rfl,
              Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
            rw [Ctx.entry_instL]
          change E₁[Γ_tgt] ⊢ is ((i.cast e.nidx_eq).cast hn.symm) : (H.tele.get (Fin.natAdd e.J.nparams i)).subst _
          rw [hget, Expr.rename_subst]
          unfold Inductive.indexType at hv
          convert hv using 2
          · funext w; cases w using Fin.addCases with
            | left q => simp [Subst.precomp, Fin.append_left]
            | right prev =>
              simp only [Subst.precomp, Fin.append_right]
              have h1 : Fin.castLE (Nat.add_le_add_left i.isLt.le e.J.nparams) (Fin.natAdd e.J.nparams prev) =
                  Fin.natAdd e.J.nparams (prev.castLE i.isLt.le) := Fin.ext (by simp)
              rw [h1, Fin.append_right]
          · exact congrArg (InstLevel.inst us') (Ctx.proj_eq_entry i _).symm
      have hsat := headSpec_saturate_beta H (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) hHwf.1 hHwf.2 hargSub
      have happsEq : H.term.wkClosed.apps (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) =
          (H.term.wkClosed.apps auxPs).apps (fun i => is ((i.cast e.nidx_eq).cast hn.symm)) :=
        Expr.apps_append H.term.wkClosed auxPs _
      have hbodyEq : H.body.subst (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) =
          (E₁.get .here).block.sortType .here (.inr a) rLs ps (fun i => is (i.cast hn.symm)) := by
        simp only [H, indHeadSpec, Inductive.sortType, Expr.subst, hauxPsEq]
        have hauxL : (E₁.get .here).block.auxLevels a rLs = us' := rfl
        rw [hauxL]
        congr 1
        · funext q
          have hq : (⟨q.val, _⟩ : Fin (e.J.nparams + e.J.nindices e.sort)) = Fin.castAdd _ q := Fin.ext rfl
          rw [hq, Fin.append_left]
        · funext i
          have hi : (⟨e.J.nparams + i.val, _⟩ : Fin (e.J.nparams + e.J.nindices e.sort)) = Fin.natAdd _ i := Fin.ext rfl
          rw [hi, Fin.append_right]; rfl
      have hretEq : H.ret.subst (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) =
          .sort bev.fe.level{rLs} := by
        simp only [H, indHeadSpec, Expr.subst, Expr.sort.injEq]
        have hblk : (E₁.get (.there e.η)).block.level = (P.E.get e.η).block.level := by
          change ((P.E.get e.η).map (.step .refl)).block.level = (P.E.get e.η).block.level
          rw [Entry.block_map]; rfl
        rw [hblk, ← Level.inst_inst, e.level_eq]
      have hsat' : E₁[Γ_tgt] ⊢ (H.term.wkClosed.apps auxPs).apps (fun i => is ((i.cast e.nidx_eq).cast hn.symm)) ≡
          (E₁.get .here).block.sortType .here (.inr a) rLs ps (fun i => is (i.cast hn.symm)) :
          .sort bev.fe.level{rLs} := by
        convert hsat using 1
        · exact happsEq.symm
        · exact hbodyEq.symm
        · exact hretEq.symm
      exact ⟨_, _, _, hrestEq, hcl_res, htoT, hrd_all, hsat'⟩
  obtain ⟨g_maj, t_maj, e_maj, hrest, hcl, htoT, hrd, hconv⟩ :=
    hgoS sSort (fromSortIdx_toSortIdx b.types.length syn.registry.length j).symm rfl
  exact ⟨g_maj, t_maj, e_maj, hrest, hcl, htoT, hrd, by simpa using hconv⟩

/-! ### 2c. Generator binder-id `Nodup` decompositions & `restore_M_tele` -/

private theorem flatMap_append_perm {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    have ih := flatMap_append_perm f g l
    refine List.Perm.append_left (f a) ?_
    refine (List.Perm.append_left (g a) ih).trans ?_
    have h1 : (g a ++ (l.flatMap f ++ l.flatMap g)).Perm ((g a ++ l.flatMap f) ++ l.flatMap g) := by
      simp [List.append_assoc]
    have h2 : ((g a ++ l.flatMap f) ++ l.flatMap g).Perm ((l.flatMap f ++ g a) ++ l.flatMap g) :=
      List.Perm.append_right (l.flatMap g) List.perm_append_comm
    have h3 : ((l.flatMap f ++ g a) ++ l.flatMap g).Perm (l.flatMap f ++ (g a ++ l.flatMap g)) := by
      simp [List.append_assoc]
    exact h1.trans (h2.trans h3)

private theorem sublist_of_mem_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α}
    (ha : a ∈ l) : (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact List.sublist_append_left (f a) _
    · exact (ih hxs).trans (List.sublist_append_right _ _)

private theorem genIds_recursor_nodup {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k)
    (hnd : (genBinderIdsG P s).Nodup) (j : Fin k) :
    let ids := List.finRange k
    let M_ids := ids.map fun j' => (s j').motiveId
    let m_ids := ids.flatMap fun j' => (s j').ctors.map GenCtorT.minorId
    (P.map Prod.fst ++ M_ids ++ m_ids ++ (s j).indices.map Prod.fst ++ [(s j).majorId]).Nodup := by
  intro ids M_ids m_ids
  -- Decompose `genBinderIdsG` via `flatMap_append_perm` into four buckets:
  let f1 : Fin k → List Nat := fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId]
  let f2 : Fin k → List Nat := fun j' => [(s j').motiveId]
  let f3 : Fin k → List Nat := fun j' =>
    (s j').ctors.flatMap fun c => c.fields.map Prod.fst ++ (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])
  let f4 : Fin k → List Nat := fun j' => (s j').ctors.map GenCtorT.minorId
  have hperm1 : (ids.flatMap fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
      (s j').ctors.flatMap fun c => c.fields.map Prod.fst ++
        (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]).Perm
      ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4)) := by
    have hstep1 : ∀ j' : Fin k,
        ((s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
          (s j').ctors.flatMap fun c => c.fields.map Prod.fst ++
            (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]).Perm
          ((f1 j' ++ f2 j') ++ (f3 j' ++ f4 j')) := by
      intro j'
      have hc : ((s j').ctors.flatMap fun c => c.fields.map Prod.fst ++
          (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]).Perm (f3 j' ++ f4 j') := by
        simpa [f3, f4, List.flatMap_map, List.map_eq_flatMap] using
          flatMap_append_perm
            (fun c : GenCtorT k => c.fields.map Prod.fst ++ (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))
            (fun c : GenCtorT k => [c.minorId]) (s j').ctors
      have hidx : (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] = f1 j' ++ f2 j' := by
        simp [f1, f2, List.append_assoc]
      rw [hidx]
      exact List.Perm.append_left _ hc
    have hflatP : ∀ (l : List (Fin k)) (g₁ g₂ : Fin k → List Nat),
        (∀ x, (g₁ x).Perm (g₂ x)) → (l.flatMap g₁).Perm (l.flatMap g₂) := by
      intro l g₁ g₂ hg; induction l with
      | nil => exact .nil
      | cons x xs ih => simp only [List.flatMap_cons]; exact (hg x).append ih
    refine (hflatP ids _ _ hstep1).trans ?_
    refine (flatMap_append_perm (fun j' => f1 j' ++ f2 j') (fun j' => f3 j' ++ f4 j') ids).trans ?_
    exact (flatMap_append_perm f1 f2 ids).append (flatMap_append_perm f3 f4 ids)
  have hfullNd : (P.map Prod.fst ++ ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4))).Nodup :=
    (List.Perm.append_left _ hperm1).nodup_iff.mp hnd
  have hf2Eq : ids.flatMap f2 = M_ids := by
    dsimp only [f2, M_ids]
    induction ids with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hf4Eq : ids.flatMap f4 = m_ids := rfl
  rw [hf2Eq, hf4Eq] at hfullNd
  -- Reorder `(f1 ++ M) ++ (f3 ++ m)` to `M ++ m ++ f1 ++ f3` and take a sublist:
  have hreord : (P.map Prod.fst ++ ((ids.flatMap f1 ++ M_ids) ++ (ids.flatMap f3 ++ m_ids))).Perm
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f1 ++ ids.flatMap f3) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left (P.map Prod.fst) ?_
    have h1 : (ids.flatMap f1 ++ (M_ids ++ (ids.flatMap f3 ++ m_ids))).Perm
        ((M_ids ++ (ids.flatMap f3 ++ m_ids)) ++ ids.flatMap f1) := List.perm_append_comm
    refine h1.trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left M_ids ?_
    have h2 : (ids.flatMap f3 ++ (m_ids ++ ids.flatMap f1)).Perm
        ((m_ids ++ ids.flatMap f1) ++ ids.flatMap f3) := List.perm_append_comm
    simpa [List.append_assoc] using h2
  have hnd2 := hreord.nodup_iff.mp hfullNd
  have hsub : (P.map Prod.fst ++ M_ids ++ m_ids ++ (s j).indices.map Prod.fst ++ [(s j).majorId]).Sublist
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f1 ++ ids.flatMap f3) := by
    have hf1j : f1 j = (s j).indices.map Prod.fst ++ [(s j).majorId] := rfl
    have hsub1 : (f1 j).Sublist (ids.flatMap f1) := sublist_of_mem_flatMap f1 (List.mem_finRange j)
    rw [hf1j] at hsub1
    have hsub2 : (P.map Prod.fst ++ M_ids ++ m_ids ++ ((s j).indices.map Prod.fst ++ [(s j).majorId])).Sublist
        (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f1) :=
      List.Sublist.append_left hsub1 _
    simpa [List.append_assoc] using hsub2.trans (List.sublist_append_left _ _)
  exact hnd2.sublist hsub

private theorem genIds_ctor_nodup {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k)
    (hnd : (genBinderIdsG P s).Nodup) (j : Fin k) (c : GenCtorT k) (hc : c ∈ (s j).ctors) :
    let ids := List.finRange k
    let M_ids := ids.map fun j' => (s j').motiveId
    let m_ids := ids.flatMap fun j' => (s j').ctors.map GenCtorT.minorId
    (P.map Prod.fst ++ M_ids ++ m_ids ++ c.fields.map Prod.fst ++
      (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Nodup := by
  intro ids M_ids m_ids
  let f1 : Fin k → List Nat := fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId]
  let f2 : Fin k → List Nat := fun j' => [(s j').motiveId]
  let f3 : Fin k → List Nat := fun j' =>
    (s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++ (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])
  let f4 : Fin k → List Nat := fun j' => (s j').ctors.map GenCtorT.minorId
  have hperm1 : (ids.flatMap fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
      (s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
        (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Perm
      ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4)) := by
    have hstep1 : ∀ j' : Fin k,
        ((s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
          (s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
            (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Perm
          ((f1 j' ++ f2 j') ++ (f3 j' ++ f4 j')) := by
      intro j'
      have hc' : ((s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
          (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Perm (f3 j' ++ f4 j') := by
        simpa [f3, f4, List.flatMap_map, List.map_eq_flatMap] using
          flatMap_append_perm
            (fun c' : GenCtorT k => c'.fields.map Prod.fst ++ (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))
            (fun c' : GenCtorT k => [c'.minorId]) (s j').ctors
      have hidx : (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] = f1 j' ++ f2 j' := by
        simp [f1, f2, List.append_assoc]
      rw [hidx]
      exact List.Perm.append_left _ hc'
    have hflatP : ∀ (l : List (Fin k)) (g₁ g₂ : Fin k → List Nat),
        (∀ x, (g₁ x).Perm (g₂ x)) → (l.flatMap g₁).Perm (l.flatMap g₂) := by
      intro l g₁ g₂ hg; induction l with
      | nil => exact .nil
      | cons x xs ih => simp only [List.flatMap_cons]; exact (hg x).append ih
    refine (hflatP ids _ _ hstep1).trans ?_
    refine (flatMap_append_perm (fun j' => f1 j' ++ f2 j') (fun j' => f3 j' ++ f4 j') ids).trans ?_
    exact (flatMap_append_perm f1 f2 ids).append (flatMap_append_perm f3 f4 ids)
  have hfullNd : (P.map Prod.fst ++ ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4))).Nodup :=
    (List.Perm.append_left _ hperm1).nodup_iff.mp hnd
  have hf2Eq : ids.flatMap f2 = M_ids := by
    dsimp only [f2, M_ids]
    induction ids with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hf4Eq : ids.flatMap f4 = m_ids := rfl
  rw [hf2Eq, hf4Eq] at hfullNd
  have hreord : (P.map Prod.fst ++ ((ids.flatMap f1 ++ M_ids) ++ (ids.flatMap f3 ++ m_ids))).Perm
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f3 ++ ids.flatMap f1) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left (P.map Prod.fst) ?_
    have h1 : (ids.flatMap f1 ++ (M_ids ++ (ids.flatMap f3 ++ m_ids))).Perm
        ((M_ids ++ (ids.flatMap f3 ++ m_ids)) ++ ids.flatMap f1) := List.perm_append_comm
    refine h1.trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left M_ids ?_
    have h2 : (ids.flatMap f3 ++ (m_ids ++ ids.flatMap f1)).Perm
        (m_ids ++ (ids.flatMap f3 ++ ids.flatMap f1)) := by
      have ha : (ids.flatMap f3 ++ (m_ids ++ ids.flatMap f1)).Perm ((ids.flatMap f3 ++ m_ids) ++ ids.flatMap f1) := by
        simp [List.append_assoc]
      have hb : ((ids.flatMap f3 ++ m_ids) ++ ids.flatMap f1).Perm ((m_ids ++ ids.flatMap f3) ++ ids.flatMap f1) :=
        List.Perm.append_right _ List.perm_append_comm
      have hc2 : ((m_ids ++ ids.flatMap f3) ++ ids.flatMap f1).Perm (m_ids ++ (ids.flatMap f3 ++ ids.flatMap f1)) := by
        simp [List.append_assoc]
      exact ha.trans (hb.trans hc2)
    exact h2
  have hnd2 := hreord.nodup_iff.mp hfullNd
  have hsubC : (c.fields.map Prod.fst ++ (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Sublist
      (ids.flatMap f3) :=
    (sublist_of_mem_flatMap (fun c' : GenCtorT k => c'.fields.map Prod.fst ++
        (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) hc).trans
      (sublist_of_mem_flatMap f3 (List.mem_finRange j))
  have hsub : (P.map Prod.fst ++ M_ids ++ m_ids ++ c.fields.map Prod.fst ++
        (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Sublist
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f3 ++ ids.flatMap f1) := by
    have hsub2 := List.Sublist.append_left hsubC (P.map Prod.fst ++ M_ids ++ m_ids)
    simpa [List.append_assoc] using hsub2.trans (List.sublist_append_left _ _)
  exact hnd2.sublist hsub

/-- Restore a single motive type `OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [major j]) (.sort syn.elim)`
in any well-formed context `Γ` equivalent to `Γ_tgt` whose first `np` binders match `params{rLs}`. -/
theorem restore_motive_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hndFull : (pref ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let sSort := toSortIdx b.types.length syn.registry.length j
    let blockLs := syn.universes.map ULevel.param
    let majorB : OpenBinderH GenHead :=
      ((syn.genSorts j).majorId,
        OpenTermH.apps (.const (syn.genSorts j).family blockLs)
          (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))
    let motG : GenTerm := OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [majorB]) (.sort syn.elim)
    ∃ (g_mot : GenTerm) (t_mot : Term)
      (e_mot : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName motG = some g_mot ∧
      g_mot.ClosedAt 0 ∧
      GenTerm.toTerm? g_mot = some t_mot ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx) t_mot e_mot ∧
      (E₁[Γ_tgt] ⊢ e_mot ≡ E₁.allMotiveType .here rLs (fun q => .var (Fin.castLE hnp_le q)) rL sSort typ) := by
  intro I E₁ ρ₁ rLs rL hnd_rec M sSort blockLs majorB motG
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hIdxLen : (syn.genSorts j).indices.length = (blockSig P b syn bev).allNindices sSort := by
    have h1 := blockSig_allNindices_toSortIdx P b syn bev j
    have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
    dsimp only [sSort]; omega
  have hndPI : (pref ++ (syn.genSorts j).indices.map Prod.fst).Nodup :=
    hndFull.sublist (List.sublist_append_left _ _)
  have hfreshI : ∀ x ∈ (syn.genSorts j).indices, x.1 ∉ pref := by
    intro x hx hmem
    have hdisj := (List.nodup_append.mp hndPI).2.2
    exact hdisj x.1 hmem x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) rfl
  have hfreshMaj : (syn.genSorts j).majorId ∉ pref ++ (syn.genSorts j).indices.map Prod.fst := by
    have hdisj := (List.nodup_append.mp hndFull).2.2
    intro hmem; exact hdisj _ hmem _ List.mem_cons_self rfl
  obtain ⟨Δ_idx, htr_idx, hEq_idx⟩ :=
    restore_indices_tele P b syn bev hlay j hlen hnp_le hprefP hfreshI hEq hΓ hSubP
  have hIdxTgtWF : E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢ ok := by
    -- Follows from `allIndexTele_wf` or `hEq_idx` + `hΔ₀WF`:
    have h1 := htr_idx
    have hB := hE₁.inductiveWF .here
    have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
      simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
    have hAllIdxWF : E₁[(E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sSort .var] ⊢ ok := by
      cases hs : sSort with
      | inl s =>
        have h2 := (hB.indices s).instLevel (Q := fun _ => True) rLs fun _ => trivial
        have hsubId : ∀ {k : Nat} (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k)),
            Ctx.substN (fun v => .var v) k Θ = Θ := by
          intro k Θ; induction Θ using Tele.addInduction with
          | nil => rfl
          | snoc m Θ' A ih =>
            change (Ctx.substN (fun v => .var v) m Θ').snoc (A.subst (Subst.liftN Subst.id m)) = Θ'.snoc A
            rw [ih, Subst.liftN_id, Expr.subst_id]
        change E₁[(E₁.get .here).block.params{rLs} ++ Ctx.substN (fun v => .var v) _ (((E₁.get .here).block.indices s){rLs})] ⊢ ok
        rw [hsubId]; exact h2.appendCtxWF hPwf
      | inr a =>
        let e := bev.entry a
        let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
        have haux := hE₁.inductiveWF (.there e.η)
        have h2 := (haux.indices e.sort).instLevel (Q := fun _ => True) us' fun _ => trivial
        have hPaux : E₁[(E₁.get .here).block.params{rLs}] ⊢
            (E₁.get .here).block.auxParams .here a rLs .var ⊣
            (E₁.get (.there e.η)).block.params{us'} := by
          apply params_substWF; intro q
          exact hB.auxParams_typed a q (fun p => by
            have hv := hPwf.var p
            have hget : ((E₁.get .here).block.params{rLs}).get p = (E₁.get .here).block.paramType rLs .var p := by
              unfold Inductive.paramType
              rw [Ctx.get_eq_entry_rename _ p p.val p.isLt rfl, Ctx.entry_instL, ← Expr.subst_vars]
            rwa [hget] at hv)
        have h2wf : E₁[(E₁.get (.there e.η)).block.params{us'} ++ ((E₁.get (.there e.η)).block.indices e.sort){us'}] ⊢ ok :=
          h2.appendCtxWF (by simpa using (haux.params.instLevel (Q := fun _ => True) us' fun _ => trivial).appendCtxWF .nil)
        have hcastWF : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
            (T : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
            (E₁[(E₁.get .here).block.params{rLs} ++ T] ⊢ ok) →
            (E₁[(E₁.get .here).block.params{rLs} ++ T.castEnd hm] ⊢ ok) := by
          intro _ _ hm _ h; subst hm; exact h
        exact hcastWF _ _ (ctxWF_substN_rb hPwf hPaux h2wf)
    have hSub : E₁[Γ_tgt ++ Ctx.substN (fun q => .var (Fin.castLE hnp_le q)) _ (E₁.allIndexTele .here rLs sSort .var)] ⊢ ok :=
      ctxWF_substN_rb hΓ_tgt hSubP hAllIdxWF
    have hSubstEq : Ctx.substN (fun q => .var (Fin.castLE hnp_le q)) _ (E₁.allIndexTele .here rLs sSort .var) =
        E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q)) := by
      have h := Env.allIndexTele_subst (E := E₁) (η := .here) (ls := rLs) (s := sSort)
        (ps := .var) (σ := fun q => .var (Fin.castLE hnp_le q))
      simpa only [Expr.subst] using h
    rwa [hSubstEq] at hSub
  have hΓIdxWF : E₁[Γ ++ Δ_idx] ⊢ ok := ctxEquiv_wf_left hEq_idx hIdxTgtWF
  let nI := (blockSig P b syn bev).allNindices sSort
  let prefI := pref ++ (syn.genSorts j).indices.map Prod.fst
  have hlenI : prefI.length = n_ctx + nI := by simp [prefI, hlen, hIdxLen, nI]
  have hprefP_I : ∀ q : Fin bev.fe.np, prefI[q.val]'(by omega) = (syn.genP[q.val]'(by omega)).1 := by
    intro q
    obtain ⟨rest, hprefEq⟩ := hprefP
    have h1 : prefI[q.val]'(by omega) = pref[q.val]'(by omega) := List.getElem_append_left (by omega)
    rw [h1]
    have h2 : pref[q.val]'(by omega) = (syn.genP.map Prod.fst ++ rest)[q.val]'(by rw [← hprefEq]; omega) := by
      congr 1
    rw [h2, List.getElem_append_left (by simp [hPlen]), List.getElem_map]
  have hprefIdx_I : ∀ i : Fin nI, prefI[n_ctx + i.val]'(by have := i.isLt; omega) = ((syn.genSorts j).indices[i.val]'(by have := i.isLt; omega)).1 := by
    intro i
    have hi := i.isLt
    rw [List.getElem_append_right (by omega), List.getElem_map]
    congr 1; simp [hlen]
  have hSubP_I : E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q)) ⊣
      (E₁.get .here).block.params{rLs} := by
    have hwk : E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
        (fun v : Var n_ctx => .var (Fin.castLE (Nat.le_add_right n_ctx nI) v)) ⊣ Γ_tgt := by
      intro v
      have hv := hIdxTgtWF.var (Fin.castLE (Nat.le_add_right n_ctx nI) v)
      have hget : (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).get
            (Fin.castLE (Nat.le_add_right n_ctx nI) v) =
          (Γ_tgt.get v).rename (Fin.castLE (Nat.le_add_right n_ctx nI)) := by
        have hL := Ctx.get_eq_entry_rename
          (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q)))
          (Fin.castLE (Nat.le_add_right n_ctx nI) v) v.val (by have := v.isLt; omega) rfl
        have hR := Ctx.get_eq_entry_rename Γ_tgt v v.val v.isLt rfl
        rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) v.isLt, Expr.rename_rename]
        congr 1
      rw [hget] at hv
      rwa [← Expr.subst_vars] at hv
    intro q
    have h1 := (hSubP q).substitution hwk
    rw [Expr.subst, Expr.subst_subst] at h1
    exact h1
  have hIdxTy_I : ∀ i : Fin nI,
      E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
        (.var ⟨n_ctx + i.val, by omega⟩ : Expr _ syn.recUniverses.length (n_ctx + nI)) :
        ((E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q)))
          |>.entry (p := (n_ctx + nI) + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨n_ctx + prev.val, by have := prev.isLt; omega⟩) := by
    intro i
    have hv := hIdxTgtWF.var ⟨n_ctx + i.val, by omega⟩
    have hget : (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).get ⟨n_ctx + i.val, by omega⟩ =
        ((E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).entry
          (p := n_ctx + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).rename
          (Fin.castLE (Nat.add_le_add_left i.isLt.le n_ctx)) := by
      rw [Ctx.get_eq_entry_rename _ _ (n_ctx + i.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
    rw [hget] at hv
    have hWkTele : E₁.allIndexTele .here rLs sSort
          (fun q => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q)) =
        Ctx.renameN (Fin.castLE (Nat.le_add_right n_ctx nI))
          (E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))) := by
      rw [← ctx_substN_var_eq_renameN, Env.allIndexTele_subst]; rfl
    rw [hWkTele, ← ctx_substN_var_eq_renameN,
      Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _),
      Expr.subst_subst]
    rw [← Expr.subst_vars] at hv
    convert hv using 2
    funext v; cases v using Fin.addCases with
    | left u =>
      simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, Expr.subst,
        Subst.precomp, Ren.wkN]
      rw [Fin.append_left]
      rfl
    | right r =>
      simp only [Subst.comp, Subst.liftN_var, Expr.subst]
      rw [Fin.append_right]
      exact congrArg Expr.var (Fin.ext (by simp))
  obtain ⟨g_maj, t_maj, e_maj, hrest_maj, hcl_maj, ht_maj, hrd_maj, hconv_maj⟩ :=
    restore_major_term P b syn bev hlay ctorNames j hlenI hndPI
      (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) hprefP_I (Nat.le_refl _) hprefIdx_I
      hEq_idx hΓIdxWF hSubP_I hIdxTy_I
  have htr_full : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ
      ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) (Δ_idx.snoc e_maj) :=
    htr_idx.snoc hfreshMaj hcl_maj ht_maj hrd_maj
  have hsortRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx (Γ ++ Δ_idx.snoc e_maj))
      (localMapT (pref ++ ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]).map Prod.fst) (n_ctx + nI + 1))
      (.sort syn.elim) (.sort rL) :=
    .sort (recL_denotes P b syn bev hlay)
  obtain ⟨t_mot, ht_mot, hrd_mot⟩ := htr_full.bindRaw (isLam := false) (body := .sort syn.elim)
    trivial rfl hsortRd
  have hrest_mot : restoreExprT syn.genP M.template M.recName motG =
      some (OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) (.sort syn.elim)) := by
    dsimp only [motG]
    rw [restoreExprT_bindRaw syn.genP M.template M.recName (restoreMaps_template_props P b syn bev ctorNames) false]
    have hidxMap : (syn.genSorts j).indices.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
        some (syn.genSorts j).indices := by
      have hInp := (genSort_noPriv P b syn bev hlay).2 j
      have hgo : ∀ bs : List (OpenBinderH GenHead), (∀ x ∈ bs, genTermNoPriv x.2) →
          bs.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some bs := by
        intro bs hbs; induction bs with
        | nil => rfl
        | cons b0 bs' ih =>
          have h0 : restoreExprT syn.genP M.template M.recName b0.2 = some b0.2 :=
            restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) (hbs b0 List.mem_cons_self)
          simp only [List.mapM_cons, h0, Option.map_some, Bind.bind, Option.bind_some,
            ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))]; rfl
      exact hgo _ hInp
    have hlistMap : ((syn.genSorts j).indices ++ [majorB]).mapM
        (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
        some ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) := by
      rw [list_mapM_append_iff]
      refine ⟨(syn.genSorts j).indices, [((syn.genSorts j).majorId, g_maj)], hidxMap, ?_, rfl⟩
      change Option.bind ((restoreExprT syn.genP M.template M.recName majorB.2).map (majorB.1, ·)) _ = _
      have hmb : restoreExprT syn.genP M.template M.recName majorB.2 = some g_maj := hrest_maj
      rw [hmb]; rfl
    rw [hlistMap, Option.bind_some, restoreExprT_sort]; rfl
  have hcl_mot : (OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) (.sort syn.elim)).ClosedAt 0 :=
    openTerm_closedAt_bindRaw htr_full.closedAt trivial
  have hpsWkEq : (fun q : Fin (blockSig P b syn bev).nparams =>
        (.var (Fin.castLE hnp_le q) : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx).wkN nI) =
      fun q => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q) := by
    funext q; simp [Expr.wkN_eq_rename, Expr.rename]; rfl
  have hEq_mot : CtxEquiv E₁ (Γ ++ Δ_idx.snoc e_maj)
      (Γ_tgt ++ (E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).snoc
        ((E₁.get .here).block.sortType .here sSort rLs
          (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI)
          (fun i => .var ⟨n_ctx + i.val, Nat.add_lt_add_left i.isLt n_ctx⟩))) := by
    have h1 : E₁[Γ ++ Δ_idx] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sSort rLs
        (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI)
        (fun i => .var ⟨n_ctx + i.val, Nat.add_lt_add_left i.isLt n_ctx⟩) : .sort bev.fe.level{rLs} := by
      rw [hpsWkEq]
      exact ctxEquiv_toLeft hEq_idx hconv_maj
    exact .snoc hEq_idx (.single ⟨bev.fe.level{rLs}, h1⟩)
  have hPiEq : E₁[Γ_tgt] ⊢ (Δ_idx.snoc e_maj).pi (.sort rL) ≡
      E₁.allMotiveType .here rLs (fun q => .var (Fin.castLE hnp_le q)) rL sSort typ := by
    let Δ_tgt := (E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).snoc
      ((E₁.get .here).block.sortType .here sSort rLs
        (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI)
        (fun i => .var ⟨n_ctx + i.val, Nat.add_lt_add_left i.isLt n_ctx⟩))
    have hTgtMotWF : E₁[Γ_tgt ++ Δ_tgt] ⊢ ok := by
      refine hIdxTgtWF.snoc ⟨bev.fe.level{rLs}, ?_⟩
      change E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
        (E₁.get .here).block.sortType .here sSort rLs
          (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI) _ : _
      rw [hpsWkEq]; exact hconv_maj.right
    have hEqSame : CtxEquiv E₁ (Γ ++ Δ_idx.snoc e_maj) (Γ ++ Δ_tgt) :=
      ctxEquiv_trans hEq_mot (ctxEquiv_append_same_right (ctxEquiv_symm hEq) hTgtMotWF)
    have h1 := ctxEquiv_pi_congr hEqSame
      (hΓIdxWF.snoc ⟨bev.fe.level{rLs}, (ctxEquiv_toLeft hEq_idx hconv_maj).left⟩)
      (.single ⟨rL.succ, .sortDF⟩)
    exact ctxEquiv_typeEq_toRight hEq h1
  exact ⟨_, t_mot, (Δ_idx.snoc e_maj).pi (.sort rL), hrest_mot, hcl_mot, ht_mot, hrd_mot, hPiEq⟩

/-- Restore all motive binders `M = (List.ofFn fun j => ...)` over `Γ_P = params{rLs}`, yielding
`Δ_M` equivalent to `E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL`. -/
theorem restore_M_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let blockLs := syn.universes.map ULevel.param
    let M_gen : List (OpenBinderH GenHead) :=
      (List.ofFn fun j : Fin (memberCountT b syn.registry) =>
        ((syn.genSorts j).motiveId,
          OpenTermH.bindRaw false
            ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
              OpenTermH.apps (.const (syn.genSorts j).family blockLs)
                (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
            (.sort syn.elim)))
    let hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
      rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
    ∃ (M_rest : List (OpenBinderH GenHead))
      (Δ_M : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        bev.fe.np (blockSig P b syn bev).motivesEnd),
      M_gen.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_rest ∧
      M_rest.map Prod.fst = M_gen.map Prod.fst ∧
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) M_rest Δ_M ∧
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_M)
        ((E₁.get .here).block.params{rLs} ++
          E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL) := by
  intro I E₁ ρ₁ rLs rL hnd_rec M blockLs M_gen hPlen
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hIdsNd := hgenWF.1
  -- Split `M_gen` into primary motives `M_p` and auxiliary motives `M_a`:
  let motOf (j : Fin (memberCountT b syn.registry)) : OpenBinderH GenHead :=
    ((syn.genSorts j).motiveId,
      OpenTermH.bindRaw false
        ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
          OpenTermH.apps (.const (syn.genSorts j).family blockLs)
            (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
        (.sort syn.elim))
  let M_p : List (OpenBinderH GenHead) :=
    List.ofFn fun s : Fin b.types.length => motOf (Fin.castAdd syn.registry.length s)
  let M_a : List (OpenBinderH GenHead) :=
    List.ofFn fun a : Fin syn.registry.length => motOf (Fin.natAdd b.types.length a)
  have hMsplit : M_gen = M_p ++ M_a := by
    apply List.ext_getElem (by simp [M_gen, M_p, M_a, memberCountT])
    intro i hi1 hi2
    simp only [M_gen, List.getElem_ofFn]
    by_cases hlt : i < b.types.length
    · rw [List.getElem_append_left (by simp [M_p, hlt])]
      simp only [M_p, List.getElem_ofFn, Fin.castAdd]; rfl
    · rw [List.getElem_append_right (by simp [M_p]; omega)]
      simp only [M_a, List.getElem_ofFn]
      have hlenMp : M_p.length = b.types.length := by simp [M_p]
      exact congrArg motOf (Fin.ext (by simp [Fin.natAdd, hlenMp]; omega))
  -- Restore primary motives at base `Γ_P = params{rLs}`:
  have hSubP_base : E₁[(E₁.get .here).block.params{rLs}] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE (Nat.le_refl _) q)) ⊣
      (E₁.get .here).block.params{rLs} := fun q => by
    have hv := hPwf.var q
    rwa [← Expr.subst_id (((E₁.get .here).block.params{rLs}).get q)] at hv
  have hpStep : ∀ s : Fin b.types.length,
      ∃ g_s, restoreExprT syn.genP M.template M.recName (motOf (Fin.castAdd syn.registry.length s)).2 = some g_s ∧
        g_s.ClosedAt 0 ∧
        ∃ t_s e_s, GenTerm.toTerm? g_s = some t_s ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx ((E₁.get .here).block.params{rLs}))
            (localMapT (syn.genP.map Prod.fst) bev.fe.np) t_s e_s ∧
          (E₁[(E₁.get .here).block.params{rLs}] ⊢ e_s ≡ E₁.allMotiveType .here rLs .var rL (.inl s) typ) := by
    intro s
    let j := Fin.castAdd syn.registry.length s
    have hndJ : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup := by
      have hfull := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd j
      have hsub : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Sublist
          (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
            ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
            (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]) := by
        have h1 : (syn.genP.map Prod.fst).Sublist
            (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
              ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
          (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
        exact (h1.append (List.Sublist.refl _)).append (List.Sublist.refl _)
      exact hfull.sublist hsub
    obtain ⟨g_m, t_m, e_m, hrest, hcl, ht, hrd, hconv⟩ :=
      restore_motive_term P b syn bev hlay ctorNames j hPlen (Nat.le_refl _) ⟨[], by simp⟩
        hndJ (ctxEquiv_refl hPwf) hPwf hSubP_base
    have hsEq : toSortIdx b.types.length syn.registry.length j = .inl s :=
      toSortIdx_fromSortIdx b.types.length syn.registry.length (.inl s)
    refine ⟨g_m, hrest, hcl, t_m, e_m, ht, hrd, ?_⟩
    rw [hsEq] at hconv
    exact hconv
  let gP : Fin b.types.length → GenTerm := fun s => (hpStep s).choose
  let M_p_rest : List (OpenBinderH GenHead) :=
    List.ofFn fun s : Fin b.types.length => ((syn.genSorts (Fin.castAdd syn.registry.length s)).motiveId, gP s)
  have hMp_map : M_p.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_p_rest := by
    have hgo : ∀ (k : Nat) (f : Fin k → OpenBinderH GenHead) (g : Fin k → GenTerm),
        (∀ i : Fin k, restoreExprT syn.genP M.template M.recName (f i).2 = some (g i)) →
        (List.ofFn f).mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
          some (List.ofFn fun i => ((f i).1, g i)) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro f g hfg
        rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, hfg 0]
        simp only [Option.map_some, Bind.bind, Option.bind_some]
        rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]; rfl
    exact hgo _ _ gP (fun s => (hpStep s).choose_spec.1)
  have hMp_nd : (syn.genP.map Prod.fst ++ M_p_rest.map Prod.fst).Nodup := by
    let j0 : Fin (memberCountT b syn.registry) := ⟨0, by have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega⟩
    have h1 := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd j0
    have hsubM : (M_p_rest.map Prod.fst).Sublist
        ((List.finRange (memberCountT b syn.registry)).map fun j' => (syn.genSorts j').motiveId) := by
      have hEq : M_p_rest.map Prod.fst =
          ((List.finRange (memberCountT b syn.registry)).take b.types.length).map fun j' => (syn.genSorts j').motiveId := by
        apply List.ext_getElem (by simp [M_p_rest, memberCountT])
        intro i hi1 hi2
        simp only [M_p_rest, List.getElem_map, List.getElem_ofFn, List.getElem_take, List.getElem_finRange]
        rfl
      rw [hEq]; exact List.Sublist.map _ (List.take_sublist _ _)
    have hsub : (syn.genP.map Prod.fst ++ M_p_rest.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          (syn.genSorts j0).indices.map Prod.fst ++ [(syn.genSorts j0).majorId]) := by
      have h2 := List.Sublist.append_left hsubM (syn.genP.map Prod.fst)
      exact ((h2.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
        (List.sublist_append_left _ _)
    exact h1.sublist hsub
  have hMp_tgtWF : E₁[(E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL] ⊢ ok := by
    have hRecWF := (publicRecrTele_wf hB (.inl ⟨0, List.length_pos_of_ne_nil hlay.1⟩) rLs rL (blockDecor P b syn bev)
      (blockOf_all_rowFieldExchange P b syn bev hlay)).appendCtxWF .nil
    rw [Tele.nil_append] at hRecWF
    cases hRecWF with | snoc h1 _ =>
    exact ctxWF_prefix_rb (ctxWF_prefix_rb (ctxWF_prefix_rb (ctxWF_prefix_rb h1)))
  obtain ⟨Δ_Mp, htr_Mp, hEq_Mp⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hPlen (by simp [M_p_rest]) hMp_nd
      (ctxEquiv_refl hPwf) hPwf hMp_tgtWF
      (fun s => by
        obtain ⟨t_s, e_s, ht_s, hrd_s, hconv_s⟩ := (hpStep s).choose_spec.2.2
        have hget : (M_p_rest[s.val]'(by simp [M_p_rest])).2 = gP s := by simp [M_p_rest]
        exact ⟨t_s, e_s, hget ▸ (hpStep s).choose_spec.2.1, hget ▸ ht_s, hrd_s, hconv_s⟩)
  -- Restore auxiliary motives at base `Γ_P ++ Δ_Mp` (equivalent to `params{rLs} ++ primaryMotiveBinders`):
  let Γ_p := (E₁.get .here).block.params{rLs} ++ Δ_Mp
  let Γ_p_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL
  have hΓp_wf : E₁[Γ_p] ⊢ ok := ctxEquiv_wf_left hEq_Mp hMp_tgtWF
  let pref_p := syn.genP.map Prod.fst ++ M_p_rest.map Prod.fst
  have hlen_p : pref_p.length = bev.fe.np + b.types.length := by simp [pref_p, hPlen, M_p_rest]
  have hSubP_p : E₁[Γ_p_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q)) ⊣
      (E₁.get .here).block.params{rLs} := by
    intro q
    have hv := hMp_tgtWF.var (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q)
    have hget : Γ_p_tgt.get (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q) =
        (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length)) := by
      have hL := Ctx.get_eq_entry_rename Γ_p_tgt (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q)
        q.val (by have := q.isLt; omega) rfl
      have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
      rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Expr.rename_rename]
      congr 1
    rw [hget, ← Expr.subst_vars] at hv
    exact hv
  have haStep : ∀ a : Fin syn.registry.length,
      ∃ g_a, restoreExprT syn.genP M.template M.recName (motOf (Fin.natAdd b.types.length a)).2 = some g_a ∧
        g_a.ClosedAt 0 ∧
        ∃ t_a e_a, GenTerm.toTerm? g_a = some t_a ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ_p)
            (localMapT pref_p (bev.fe.np + b.types.length)) t_a e_a ∧
          (E₁[Γ_p_tgt] ⊢ e_a ≡ E₁.allMotiveType .here rLs (fun p => .var (p.castAdd b.types.length)) rL (.inr a) typ) := by
    intro a
    let j := Fin.natAdd b.types.length a
    have hndJ : (pref_p ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup := by
      have hfull := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd j
      have hsubM : (M_p_rest.map Prod.fst).Sublist
          ((List.finRange (memberCountT b syn.registry)).map fun j' => (syn.genSorts j').motiveId) := by
        have hEq : M_p_rest.map Prod.fst =
            ((List.finRange (memberCountT b syn.registry)).take b.types.length).map fun j' => (syn.genSorts j').motiveId := by
          apply List.ext_getElem (by simp [M_p_rest, memberCountT])
          intro i hi1 hi2
          simp only [M_p_rest, List.getElem_map, List.getElem_ofFn, List.getElem_take, List.getElem_finRange]
          rfl
        rw [hEq]; exact List.Sublist.map _ (List.take_sublist _ _)
      have hsub : (pref_p ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Sublist
          (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
            ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
            (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]) := by
        have h1 : pref_p.Sublist
            (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
              ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
          (List.Sublist.append_left hsubM _).trans (List.sublist_append_left _ _)
        exact (h1.append (List.Sublist.refl _)).append (List.Sublist.refl _)
      exact hfull.sublist hsub
    obtain ⟨g_m, t_m, e_m, hrest, hcl, ht, hrd, hconv⟩ :=
      restore_motive_term P b syn bev hlay ctorNames j hlen_p (Nat.le_add_right bev.fe.np b.types.length)
        ⟨M_p_rest.map Prod.fst, rfl⟩ hndJ hEq_Mp hΓp_wf hSubP_p
    have hsEq : toSortIdx b.types.length syn.registry.length j = .inr a :=
      toSortIdx_fromSortIdx b.types.length syn.registry.length (.inr a)
    refine ⟨g_m, hrest, hcl, t_m, e_m, ht, hrd, ?_⟩
    rw [hsEq] at hconv
    exact hconv
  let gA : Fin syn.registry.length → GenTerm := fun a => (haStep a).choose
  let M_a_rest : List (OpenBinderH GenHead) :=
    List.ofFn fun a : Fin syn.registry.length => ((syn.genSorts (Fin.natAdd b.types.length a)).motiveId, gA a)
  have hMa_map : M_a.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_a_rest := by
    have hgo : ∀ (k : Nat) (f : Fin k → OpenBinderH GenHead) (g : Fin k → GenTerm),
        (∀ i : Fin k, restoreExprT syn.genP M.template M.recName (f i).2 = some (g i)) →
        (List.ofFn f).mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
          some (List.ofFn fun i => ((f i).1, g i)) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro f g hfg
        rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, hfg 0]
        simp only [Option.map_some, Bind.bind, Option.bind_some]
        rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]; rfl
    exact hgo _ _ gA (fun a => (haStep a).choose_spec.1)
  have hM_all_nd : (pref_p ++ M_a_rest.map Prod.fst).Nodup := by
    have h1 := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd ⟨0, by have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega⟩
    have hEqM : M_p_rest.map Prod.fst ++ M_a_rest.map Prod.fst =
        (List.finRange (memberCountT b syn.registry)).map fun j' => (syn.genSorts j').motiveId := by
      apply List.ext_getElem (by simp [M_p_rest, M_a_rest, memberCountT])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange]
      by_cases hlt : i < b.types.length
      · rw [List.getElem_append_left (by simp [M_p_rest, hlt])]
        simp [M_p_rest, Fin.castAdd]
      · rw [List.getElem_append_right (by simp [M_p_rest]; omega)]
        simp only [M_a_rest, List.getElem_map, List.getElem_ofFn]
        have hlenMpr : (M_p_rest.map Prod.fst).length = b.types.length := by simp [M_p_rest]
        exact congrArg (fun j' => (syn.genSorts j').motiveId)
          (Fin.ext (by simp [Fin.natAdd, hlenMpr]; omega))
    have hEq2 : pref_p ++ M_a_rest.map Prod.fst =
        syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) := by
      dsimp only [pref_p]; rw [List.append_assoc, hEqM]
    rw [hEq2]
    exact h1.sublist (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
  have hMa_tgtWF : E₁[Γ_p_tgt ++ E₁.auxMotiveBinders .here rLs rL] ⊢ ok := by
    have hRecWF := (publicRecrTele_wf hB (.inl ⟨0, List.length_pos_of_ne_nil hlay.1⟩) rLs rL (blockDecor P b syn bev)
      (blockOf_all_rowFieldExchange P b syn bev hlay)).appendCtxWF .nil
    rw [Tele.nil_append] at hRecWF
    cases hRecWF with | snoc h1 _ =>
    exact ctxWF_prefix_rb (ctxWF_prefix_rb (ctxWF_prefix_rb h1))
  obtain ⟨Δ_Ma, htr_Ma, hEq_Ma⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hlen_p (by simp [M_a_rest]) hM_all_nd
      hEq_Mp hΓp_wf hMa_tgtWF
      (fun a => by
        obtain ⟨t_a, e_a, ht_a, hrd_a, hconv_a⟩ := (haStep a).choose_spec.2.2
        have hget : (M_a_rest[a.val]'(by simp [M_a_rest])).2 = gA a := by simp [M_a_rest]
        exact ⟨t_a, e_a, hget ▸ (haStep a).choose_spec.2.1, hget ▸ ht_a, hrd_a, hconv_a⟩)
  refine ⟨M_p_rest ++ M_a_rest, Δ_Mp ++ Δ_Ma, ?_, ?_, ?_, ?_⟩
  · rw [hMsplit, list_mapM_append_iff]
    exact ⟨M_p_rest, M_a_rest, hMp_map, hMa_map, rfl⟩
  · rw [hMsplit, List.map_append, List.map_append]
    congr 1
    · apply List.ext_getElem (by simp [M_p_rest, M_p])
      intro i _ _; simp [M_p_rest, M_p, motOf]
    · apply List.ext_getElem (by simp [M_a_rest, M_a])
      intro i _ _; simp [M_a_rest, M_a, motOf]
  · exact htr_Mp.append htr_Ma
  · have hEq' : CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_Mp ++ Δ_Ma)
        ((E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++
          E₁.auxMotiveBinders .here rLs rL) := hEq_Ma
    rwa [Tele.append_assoc] at hEq'

/-! ### 2d. `ctxEquiv_teleTake`, `restore_ctor_fields_small`, `restore_ctor_fields_tele`, and `restore_ih_tele_and_indices_base` -/

private theorem ctxEquiv_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + n)}
    (hEq : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)) (k : Nat) (hk : k ≤ n) :
    CtxEquiv E (Γ₁ ++ teleTake Δ₁ k hk) (Γ₂ ++ teleTake Δ₂ k hk) := by
  have hgo : ∀ (d m : Nat) (hdm : m + d = n) (hm : m ≤ n),
      CtxEquiv E (Γ₁ ++ teleTake Δ₁ m hm) (Γ₂ ++ teleTake Δ₂ m hm) := by
    intro d; induction d with
    | zero =>
      intro m hdm hm
      have hmEq : m = n := by omega
      subst hmEq
      rwa [teleTake_full, teleTake_full]
    | succ d ih =>
      intro m hdm hm
      have h1 := ih (m + 1) (by omega) (by omega)
      rw [teleTake_succ Δ₁ ⟨m, by omega⟩, teleTake_succ Δ₂ ⟨m, by omega⟩] at h1
      cases h1 with
      | snoc h' _ => exact h'
  exact hgo (n - k) k (by omega) hk

private theorem openTerm_closedAt_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) :
    ∀ {t : OpenTermH Hd₁} {d : Nat}, t.ClosedAt d → (t.mapHead f).ClosedAt d := by
  intro t; induction t with
  | bound _ => intro _ h; exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ iha ihb => intro _ ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | lam _ _ iha ihb | pi _ _ iha ihb => intro _ ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | letE _ _ _ iha ihv ihb => intro _ ⟨ha, hv, hb⟩; exact ⟨iha ha, ihv hv, ihb hb⟩
  | proj _ _ _ ihs => intro _ hs; exact ihs hs

private theorem extMapCtx_teleTake_rb (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ a n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ a (a + n))
    (k : Nat) (hk : k ≤ n) :
    extMapCtx P b syn bev (teleTake Δ k hk) = teleTake (extMapCtx P b syn bev Δ) k hk := by
  induction k with
  | zero => rw [teleTake_zero, teleTake_zero]; rfl
  | succ k ih =>
    rw [teleTake_succ Δ ⟨k, hk⟩, teleTake_succ (extMapCtx P b syn bev Δ) ⟨k, hk⟩]
    change (extMapCtx P b syn bev (teleTake Δ k (Nat.le_of_succ_le hk))).snoc
        (extMap P b syn bev (teleAt Δ ⟨k, hk⟩)) =
      (teleTake (extMapCtx P b syn bev Δ) k (Nat.le_of_succ_le hk)).snoc
        (teleAt (extMapCtx P b syn bev Δ) ⟨k, hk⟩)
    rw [ih (Nat.le_of_succ_le hk), teleTake_entry Δ ⟨k, hk⟩,
      teleTake_entry (extMapCtx P b syn bev Δ) ⟨k, hk⟩]
    congr 1
    have hEnt : ∀ {a₀ b₀ : Nat}
        (Θ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ a₀ b₀)
        {p : Nat} (ha : a₀ ≤ p) (hb : p < b₀),
        Ctx.entry (extMapCtx P b syn bev Θ) ha hb = extMap P b syn bev (Ctx.entry Θ ha hb) := by
      intro a₀ b₀ Θ; induction Θ with
      | nil => intro p ha hb; omega
      | @snoc b' Θ' A ihΘ =>
        intro p ha hb
        by_cases hp : p = b'
        · subst hp
          change Ctx.entry ((extMapCtx P b syn bev Θ').snoc (extMap P b syn bev A)) ha hb =
            extMap P b syn bev (Ctx.entry (Θ'.snoc A) ha hb)
          simp [Ctx.entry]
        · change Ctx.entry ((extMapCtx P b syn bev Θ').snoc (extMap P b syn bev A)) ha hb = _
          simp only [Ctx.entry, hp, ↓reduceDIte]
          exact ihΘ ha (by omega)
    exact (hEnt Δ (Nat.le_add_right a k) (Nat.add_lt_add_left hk a)).symm

private theorem extMapCtx_paramsUp_rb (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length)) =
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params := by
  exact axMapCtx_of_prefix (.step .refl) (extTerm P b syn bev) bev.fe.params

private theorem restoreExpr_reads_conv_ofCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    {t : OpenTerm} {g' : GenTerm} {n : Nat}
    {Γ_exp : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0 n}
    {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n}
    {φ : Nat → Option (Var n)}
    {e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n}
    {T : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n}
    (hrest : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (OpenTerm.toGen t) = some g')
    (hpl : privLevelsOk (syn.universes.map ULevel.param) t)
    (hav : t.AvoidsPriv bev.priv)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ
      ((extMapCtx P b syn bev Γ_exp){recLs P b syn bev hlay}))
    (hrd : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup (LocalTele.ofCtx Γ_exp) φ (OpenTerm.close bev.priv t) e)
    (hTy : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢
      (extMap P b syn bev e){recLs P b syn bev hlay} : T) :
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    ∃ (t' : Term) (e' : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n),
      GenTerm.toTerm? g' = some t' ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) φ t' e' ∧
      (E₁[Γ] ⊢ e' ≡ (extMap P b syn bev e){rLs} : T) := by
  intro E₁ ρ₁ rLs hnd_rec
  have hτ : E₁[(LocalTele.ofCtx Γ).toCtx] ⊢ Subst.id ⊣ (extMapCtx P b syn bev (LocalTele.ofCtx Γ_exp).toCtx){rLs} := by
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]
    exact ctxEquiv_id_substWF (ctxEquiv_symm hEq) (ctxEquiv_wf_right hEq hΓ)
  have hlet : ∀ v : Var n, ∃ Tv,
      E₁[(LocalTele.ofCtx Γ).toCtx] ⊢ (LocalTele.ofCtx Γ).letSubst v ≡
        ((extMap P b syn bev ((LocalTele.ofCtx Γ_exp).letSubst v)){rLs}).subst Subst.id : Tv := by
    intro v
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]
    have hv := hΓ.var v
    exact ⟨Γ.get v, by simpa [Subst.id, extMap, axMap, Expr.subst_id] using hv⟩
  have hTy' : E₁[(LocalTele.ofCtx Γ).toCtx] ⊢
      ((extMap P b syn bev (e.subst (LocalTele.ofCtx Γ_exp).letSubst)){rLs}).subst Subst.id : T := by
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id, Expr.subst_id]
    exact hTy
  obtain ⟨t', e', ht', hrd', hconv'⟩ :=
    restoreExpr_reads_conv P b syn bev hlay ctorNames t.treeSize (Nat.le_refl _)
      hrest hpl hav (by rwa [localTele_ofCtx_toCtx]) hτ hlet hrd hTy'
  rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst,
    Expr.subst_id, Expr.subst_id, Expr.subst_id] at hconv'
  exact ⟨t', e', ht', hrd', hconv'⟩

/-- Restore constructor fields `gc.fields` at the small base context `Γ_P = params{rLs}`.
Returns `Δ_f_small` with `TeleReads` for `fields'`, `CtxEquiv` to `(extMapCtx ev.Φ){rLs}`, and
`CtxEquiv` (after `castEnd`) to `((blockDecor P b syn bev).srcFields sSort c){rLs}`. -/
theorem restore_ctor_fields_small (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields') :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let j := fromSortIdx b.types.length syn.registry.length sSort
    let c_exp := toExpCtorIdx P b syn bev sSort c
    let ev := bev.ctor j c_exp
    let hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
      rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
    let hnf : (blockSig P b syn bev).allCtorArity sSort c = ev.nf :=
      blockSig_allCtorArity_eq_nf P b syn bev sSort c
    ∃ Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        bev.fe.np (bev.fe.np + ev.nf),
      fields'.map Prod.fst = gc.fields.map Prod.fst ∧
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) fields' Δ_f ∧
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_f)
        ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev ev.Φ){rLs}) ∧
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_f.castEnd (congrArg (bev.fe.np + ·) hnf.symm))
        ((E₁.get .here).block.params{rLs} ++ ((blockDecor P b syn bev).srcFields sSort c){rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec j c_exp ev hPlen hnf
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.mem_of_getElem? hgc
  have hPFnd : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Nodup := by
    have h1 := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
    have hsub1 : (syn.genP.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    exact h1.sublist ((hsub1.append (List.Sublist.refl _)).trans (List.sublist_append_left _ _))
  obtain ⟨⟨hfl0, hfRd⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  have hfl : gc.fields.length = ev.nf := hfl0
  obtain ⟨hfAv, _, _⟩ := genCtor_avoidsPriv P b syn bev hlay j c_exp gc hgc
  obtain ⟨hmapLen, hmapGet⟩ := list_mapM_getElem hfields_rest
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    apply List.ext_getElem (by simp [hmapLen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have h1 := hmapGet i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨g', _, hEq⟩ := h1
    rw [← hEq]
  have hNoRecToAll : ∀ {m : Nat} {G : Ctx _ syn.universes.length 0 m} {e₁ e₂ T : Expr _ syn.universes.length m},
      DefeqNoRec P.E I G e₁ e₂ T → E₁[G] ⊢ e₁ ≡ e₂ : T := fun h =>
    h.mono (K₂ := .all) (fun _ _ _ => trivial)
  have hgo : ∀ (k : Nat) (hk : k ≤ ev.nf),
      ∃ Δ_k : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
          ((E₁.get .here).block.params{rLs}) (fields'.take k) Δ_k ∧
        (E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ k hk)){rLs}] ⊢ ok) ∧
        CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_k)
          ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ k hk)){rLs}) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨.nil, TeleReads.nil (n := bev.fe.np) (syn.genP.map Prod.fst) hPlen _, ?_, ?_⟩
      · rw [teleTake_zero]; exact hPwf
      · rw [teleTake_zero]; exact ctxEquiv_refl hPwf
    | succ k ih =>
      intro hk
      obtain ⟨Δ_k, htr_k, hExtCtxWF, hEq_k⟩ := ih (Nat.le_of_succ_le hk)
      let g : Fin ev.nf := ⟨k, hk⟩
      obtain ⟨ft, hftEq, hftCl, hftPl, hftRd⟩ := hfRd g
      have hftAv : ft.AvoidsPriv bev.priv := hfAv k (by omega) ft hftEq
      have hmapK := hmapGet k (by omega) (by omega)
      simp only [Option.map_eq_some_iff] at hmapK
      obtain ⟨g_rest, hg_rest, hgPairEq⟩ := hmapK
      have hrestF : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (OpenTerm.toGen ft) = some (fields'[k]'(by omega)).2 := by
        have h2 : (fields'[k]'(by omega)).2 = g_rest := congrArg Prod.snd hgPairEq.symm
        rw [h2, ← hftEq]; exact hg_rest
      have hAtTy : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ k (Nat.le_of_succ_le hk)] ⊢ teleAt ev.Φ g : .sort (ev.u g) :=
        (ev.ann_conv g).right
      have hExpMapEq : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs} =
          (E₁.get .here).block.params{rLs} ++
            (extMapCtx P b syn bev (teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs} := by
        unfold extMapCtx
        rw [axMapCtx_append, Ctx.instL_append]
        exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
      have hExtTy : E₁[(E₁.get .here).block.params{rLs} ++
          (extMapCtx P b syn bev (teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs}] ⊢
          (extMap P b syn bev (teleAt ev.Φ g)){rLs} : .sort (ev.u g){rLs} := by
        have h1 := (hNoRecToAll (extMap_defeq P b syn bev hlay hAtTy)).instLevel rLs
        rwa [hExpMapEq] at h1
      have hΓkWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_k] ⊢ ok :=
        ctxEquiv_wf_left hEq_k hExtCtxWF
      have hTyΓk : E₁[(E₁.get .here).block.params{rLs} ++ Δ_k] ⊢
          (extMap P b syn bev (teleAt ev.Φ g)){rLs} : .sort (ev.u g){rLs} :=
        ctxEquiv_toLeft hEq_k hExtTy
      obtain ⟨t_k, e_k, ht_k, hrd_k, hconv_k⟩ :=
        restoreExpr_reads_conv_ofCtx P b syn bev hlay ctorNames
          (Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ k (Nat.le_of_succ_le hk))
          (Γ := (E₁.get .here).block.params{rLs} ++ Δ_k)
          hrestF hftPl hftAv hΓkWF (hExpMapEq.symm ▸ hEq_k) hftRd hTyΓk
      have htakeNames : (fields'.take k).map Prod.fst = (gc.fields.take k).map Prod.fst := by
        rw [List.map_take, List.map_take, hfNames]
      have hxNot : (fields'[k]'(by omega)).1 ∉ syn.genP.map Prod.fst ++ (fields'.take k).map Prod.fst := by
        rw [htakeNames]
        have hnameK : (fields'[k]'(by omega)).1 = (gc.fields[k]'(by omega)).1 := by rw [← hgPairEq]
        rw [hnameK]
        have htakeS : gc.fields.take (k + 1) = gc.fields.take k ++ [gc.fields[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : (syn.genP.map Prod.fst ++ (gc.fields.take k).map Prod.fst ++ [(gc.fields[k]'(by omega)).1]).Sublist
            (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htakeS]
          exact List.Sublist.append_left (List.Sublist.map _ (List.take_sublist _ _)) _
        have hnd' := hPFnd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
      have hcl_k : (fields'[k]'(by omega)).2.ClosedAt 0 :=
        restoreExprT_closedAt syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (restoreMaps_template_props P b syn bev ctorNames)
          (OpenTerm.toGen ft).treeSize (Nat.le_refl _) hrestF
          (openTerm_closedAt_mapHead SessionHead.toGen hftCl)
      have htakeSucc : fields'.take (k + 1) = fields'.take k ++ [fields'[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_k.snoc e_k, ?_, ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_k.snoc hxNot hcl_k ht_k (htakeNames.symm ▸ hrd_k)
      · rw [teleTake_succ ev.Φ g]
        exact hExtCtxWF.snoc ⟨(ev.u g){rLs}, hExtTy⟩
      · rw [teleTake_succ ev.Φ g]
        change CtxEquiv E₁ (((E₁.get .here).block.params{rLs} ++ Δ_k).snoc e_k)
          (((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs}).snoc
            ((extMap P b syn bev (teleAt ev.Φ g)){rLs}))
        exact .snoc hEq_k (.single ⟨(ev.u g){rLs}, hconv_k⟩)
  obtain ⟨Δ_f, htr_f, _, hEq_f⟩ := hgo ev.nf (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr_f
  rw [teleTake_full] at hEq_f
  have hStage := ctxEquiv_instL rLs (blockOf_stage_fields_ctxEquiv P b syn bev hlay sSort c)
  rw [Ctx.instL_append, Ctx.instL_append] at hStage
  have hParamsEq : I.params.map (.step .refl) = (E₁.get .here).block.params := rfl
  rw [hParamsEq] at hStage
  have hcastCE : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D₁ D₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁) ((E₁.get .here).block.params{rLs} ++ D₂) →
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁.castEnd hm) ((E₁.get .here).block.params{rLs} ++ D₂.castEnd hm) := by
    intro _ _ hm _ _ h; subst hm; exact h
  have hEq_pub : CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_f.castEnd (congrArg (bev.fe.np + ·) hnf.symm))
      ((E₁.get .here).block.params{rLs} ++ ((blockDecor P b syn bev).srcFields sSort c){rLs}) := by
    have h1 := ctxEquiv_trans hEq_f hStage
    have h2 := hcastCE (congrArg (bev.fe.np + ·) hnf.symm) _ _ h1
    have hcastCancel : ∀ {a₀ m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₀ m₁),
        ((D.castEnd hm){rLs}).castEnd hm.symm = D{rLs} := by
      intro _ _ _ hm _; subst hm; rfl
    rwa [hcastCancel] at h2
  exact ⟨Δ_f, hfNames, htr_f, hEq_f, hEq_pub⟩

/-- Weakened constructor fields telescope in any well-formed context `Γ` equivalent to `Γ_tgt`
whose first `np` binders match `params{rLs}`. -/
theorem restore_ctor_fields_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := (blockSig P b syn bev).allCtorArity sSort c
    ∃ Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx (n_ctx + arity),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ fields' Δ_f ∧
      CtxEquiv E₁ (Γ ++ Δ_f)
        (Γ_tgt ++ Ctx.substN (fun q => .var (Fin.castLE hnp_le q)) arity
          (((blockDecor P b syn bev).srcFields sSort c){rLs})) := by
  intro I E₁ ρ₁ rLs hnd_rec arity
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let ev := bev.ctor j c_exp
  have hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  obtain ⟨Δ_small, hfNames, htr_small, _, hEq_pub⟩ :=
    restore_ctor_fields_small P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hPubWF : E₁[(E₁.get .here).block.params{rLs} ++ ((blockDecor P b syn bev).srcFields sSort c){rLs}] ⊢ ok := by
    have h1 := hrfe.1.instLevel rLs; rwa [Ctx.instL_append] at h1
  have hSmallCastWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)] ⊢ ok :=
    ctxEquiv_wf_left hEq_pub hPubWF
  have hSmallWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_small] ⊢ ok := by
    have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
        (E₁[(E₁.get .here).block.params{rLs} ++ D.castEnd hm] ⊢ ok) →
        (E₁[(E₁.get .here).block.params{rLs} ++ D] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; exact h
    exact hcast _ _ hSmallCastWF
  let r : Ren bev.fe.np n_ctx := Fin.castLE hnp_le
  have hSubP_Γ : E₁[Γ] ⊢ (fun v => .var (r v)) ⊣ (E₁.get .here).block.params{rLs} := fun q =>
    ctxEquiv_toLeft hEq (hSubP q)
  have hfresh' : ∀ x ∈ fields', x.1 ∉ pref := by
    intro x hx
    have hmem : x.1 ∈ gc.fields.map Prod.fst := hfNames ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
    rw [← hyEq]; exact hfresh y hy
  have htr_ren := htr_small.rename hE₁ r hlen hSmallWF hΓ hSubP_Γ
    (localMapT_prefix_le hPlen hlen hnp_le hprefP) hfresh'
  have hlenEq : fields'.length = arity := by
    have h1 := htr_small.length_eq
    have h2 : fields'.length = ev.nf := by dsimp only [ev, j, c_exp] at *; omega
    exact h2.trans hnf.symm
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ fields' D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ fields' (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  let Δ_cast : Ctx _ syn.recUniverses.length bev.fe.np (bev.fe.np + arity) :=
    Δ_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)
  have hΔ_eq : (Ctx.renameN r (Δ_small.castEnd htr_small.length_eq)).castEnd (congrArg (n_ctx + ·) hlenEq) =
      Ctx.renameN r Δ_cast := by
    have hgo2 : ∀ {m₁ m₂ m₃ : Nat} (h1 : m₁ = m₂) (h2 : m₁ = m₃) (h3 : m₂ = m₃)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + m₁)),
        (Ctx.renameN r (D.castEnd (congrArg (bev.fe.np + ·) h1))).castEnd (congrArg (n_ctx + ·) h3) =
          Ctx.renameN r (D.castEnd (congrArg (bev.fe.np + ·) h2)) := by
      intro _ _ _ h1 h2 h3 _; subst h1; subst h2; rfl
    have hlenF : ev.nf = fields'.length := by
      have h1 := htr_small.length_eq
      dsimp only [ev, j, c_exp] at *; omega
    exact hgo2 hlenF hnf.symm hlenEq Δ_small
  refine ⟨Ctx.renameN r Δ_cast, hΔ_eq ▸ hcastTR (congrArg (n_ctx + ·) hlenEq) _ htr_ren, ?_⟩
  have hWF1 : E₁[Γ ++ Ctx.substN (fun v => .var (r v)) arity Δ_cast] ⊢ ok :=
    ctxWF_substN_rb hΓ hSubP_Γ hSmallCastWF
  have hCE1 := ctxEquiv_substN hΓ hSubP_Γ hEq_pub hWF1
  have hCE := ctxEquiv_trans hCE1 (ctxEquiv_append_same_right hEq (ctxEquiv_wf_right hCE1 hWF1))
  rwa [ctx_substN_var_eq_renameN] at hCE

end PrefixBuilders

end Model
