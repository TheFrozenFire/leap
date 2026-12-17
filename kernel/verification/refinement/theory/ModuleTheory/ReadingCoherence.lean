module

public import SessionTheory.QuotSig
public import Metalean.Metatheory.SubjectReduction
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Conversion
public import Metalean.Checker.Value.SubstCongr
public import SessionTheory.CtxEquiv

/-! # Definitional coherence for readings over module captures -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value
open Leap.EndStatement (LocalTele)
open Leap.SessionTheory

variable {H : Type} (index : H → Nat)

private theorem exprDenotes_unique_defeq_gen {L : LogicalWorld H} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalTele L.ζ L.ps.length k n}
    {sub₁ sub₂ : Subst L.ζ L.ps.length k n}
    {φ : H → Option (Var k)} {e : H} {e₁ e₂ : Expr L.ζ L.ps.length k}
    {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Γ] ⊢ ok)
    (hctx₁ : CtxEquiv L.E Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquiv L.E Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquiv L.E Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquiv L.E Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquiv L.E Γ sub₁ sub₂)
    (h1 : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₁ φ e e₁)
    (h2 : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ₂ φ e e₂)
    (hty : L.E[Γ] ⊢ e₁.subst sub₁ : T) :
    L.E[Γ] ⊢ e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  induction h1 with
  | bound hlt h =>
    cases h2 with
    | bound _ h' =>
      rw [h] at h'; cases h'
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype L.hE hΓ hdv hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | free h hf =>
    cases h2 with
    | free h' hf' =>
      rw [h] at h'; cases h'; rw [hf] at hf'; cases hf'
      rcases hsub₁₂ _ with heq | ⟨Tv, hdv⟩
      · rw [Expr.subst_var] at hty; rw [Expr.subst_var, Expr.subst_var, ← heq]; exact hty
      · exact Defeq.retype L.hE hΓ hdv hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | sort h hu =>
    cases h2 with
    | sort h' hu' =>
      rw [h] at h'; cases h'
      rw [univDenotes_det index hu hu'] at hty ⊢
      exact hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | const h hres hco hls hden =>
    cases h2 with
    | const h' hres' hco' hls' hden' =>
      rw [h] at h'; cases h'
      rw [hres] at hres'; cases hres'
      rw [hco] at hco'; cases hco'
      rw [univs_det index hls hls'] at hden
      rw [hden] at hden'; cases hden'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | natLit h h1 =>
    cases h2 with
    | natLit h' h1' =>
      rw [h] at h'; cases h'; rw [h1] at h1'; cases h1'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | strLit h h1 =>
    cases h2 with
    | strLit h' h1' =>
      rw [h] at h'; cases h'; rw [h1] at h1'; cases h1'
      simpa [Expr.wkClosed_subst] using hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | app h _ _ ihf iha =>
    cases h2 with
    | app h' hf2 ha2 =>
      rw [h] at h'; cases h'
      obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
      have hfEq := ihf hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hf2 hfTy
      have haEq := iha hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ha2 haTy
      exact Defeq.retype L.hE hΓ (app_typed_congr hfEq haEq) hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @lam _ _ Ξ₁' _ _ _ _ t₁ b₁ h _ _ iht ihb =>
    cases h2 with
    | @lam _ _ _ _ _ _ _ t₂ b₂ h' ht2 hb2 =>
      rw [h] at h'; cases h'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : L.E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ htSort
      have ht₂Let : L.E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ htEq.right
      have hΓ' : L.E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv L.E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv L.E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbTy
      have hlamEq : L.E[Γ] ⊢ (Expr.lam t₁ b₁).subst sub₁ ≡ (Expr.lam t₂ b₂).subst sub₂ :
          .forallE (t₁.subst sub₁) B₀ :=
        Defeq.lamDF htEq hBSort (Defeq.snocConv htEq hBSort) hbEq (Defeq.snocConv htEq hbEq)
      exact hEq.symm.conv hlamEq
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @pi _ _ Ξ₁' _ _ _ _ t₁ b₁ h _ _ iht ihb =>
    cases h2 with
    | @pi _ _ _ _ _ _ _ t₂ b₂ h' ht2 hb2 =>
      rw [h] at h'; cases h'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have ht₁Let : L.E[Γ] ⊢ t₁.subst sub₁ ≡ t₁.subst Ξ₁'.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ htSort
      have ht₂Let : L.E[Γ] ⊢ t₂.subst sub₂ ≡ t₂.subst Ξ₂.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ htEq.right
      have hΓ' : L.E[Γ.snoc (t₁.subst sub₁)] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      have hctx₁' : CtxEquiv L.E (Ξ₁'.snocVar t₁).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₁ (.ofDefEq (ctxEquiv_toLeft hctx₁ ht₁Let.symm))
      have hctx₂' : CtxEquiv L.E (Ξ₂.snocVar t₂).toCtx (Γ.snoc (t₁.subst sub₁)) :=
        .snoc hctx₂ (.ofDefEq (ctxEquiv_toLeft hctx₂ (ht₂Let.symm.trans htEq.symm)))
      have hbEq := ihb hΓ' hctx₁' hctx₂' (substEquiv_lift hsub₁) (substEquiv_lift hsub₂)
        (substEquiv_lift hsub₁₂) hb2 hbSort
      have hpiEq : L.E[Γ] ⊢ (Expr.forallE t₁ b₁).subst sub₁ ≡ (Expr.forallE t₂ b₂).subst sub₂ :
          .sort (uD.imax uB) :=
        Defeq.forallEDF htEq hbEq (Defeq.snocConv htEq hbEq)
      exact Defeq.retype L.hE hΓ hpiEq hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @letE _ _ Ξ₁' _ _ _ _ _ t₁ v₁ b₁ h _ _ _ iht ihv ihb =>
    cases h2 with
    | @letE _ _ _ _ _ _ _ _ t₂ v₂ b₂ h' ht2 hv2 hb2 =>
      rw [h] at h'; cases h'
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, hTEq⟩ := Defeq.letE_inv hty hΓ
      have htEq := iht hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ ht2 htSort
      have hvEq := ihv hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hv2 hvTy
      have hv₁Let : L.E[Γ] ⊢ v₁.subst sub₁ ≡ v₁.subst Ξ₁'.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₁ hvTy
      have hv₂Let : L.E[Γ] ⊢ v₂.subst sub₂ ≡ v₂.subst Ξ₂.letSubst : t₁.subst sub₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub₂ hvEq.right
      have hbSub₁ : L.E[Γ] ⊢ b₁.subst (sub₁.extend (v₁.subst sub₁)) : r := by
        simpa [subst_lift_inst] using hbInst
      have hbEq := ihb hΓ hctx₁ hctx₂
        (substEquiv_extend hsub₁ hv₁Let) (substEquiv_extend hsub₂ hv₂Let)
        (substEquiv_extend hsub₁₂ hvEq) hb2 hbSub₁
      have ⟨ur, hrSort⟩ := hbEq.regular
      have hz1 : L.E[Γ] ⊢ (Expr.letE t₁ v₁ b₁).subst sub₁ ≡ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) : r :=
        Defeq.zeta htSort hvTy hrSort hbInst
      have hbInst2 : L.E[Γ] ⊢ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq.right
      have hz2 : L.E[Γ] ⊢ (Expr.letE t₂ v₂ b₂).subst sub₂ ≡ (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r :=
        Defeq.zeta htEq.right (Defeq.defeqDF htEq hvEq.right) hrSort hbInst2
      have hbInstEq : L.E[Γ] ⊢ (b₁.subst sub₁.lift).inst (v₁.subst sub₁) ≡
          (b₂.subst sub₂.lift).inst (v₂.subst sub₂) : r := by
        simpa [subst_lift_inst] using hbEq
      exact hTEq.symm.conv ((hz1.trans hbInstEq).trans hz2.symm)
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]
  | @proj ι₁ η₁ _ _ _ _ _ _ _ _ s₁ occ₁ sSort₁ c₁ hi₁ ls₁ v₁ ps₁ fieldIdx₁ d₁
      h hres₁ hco₁ hdec₁ hc₁ hlt₁ hfi₁ _ _ _ hgp₁ ihs =>
    cases h2 with
    | @proj ι₂ η₂ _ _ _ _ _ _ _ _ s₂ occ₂ sSort₂ c₂ hi₂ ls₂ v₂ ps₂ fieldIdx₂ d₂
        h' hres₂ hco₂ hdec₂ hc₂ hlt₂ hfi₂ hs₂Den hs₂Let _ hgp₂ =>
      rw [h] at h'; cases h'
      rw [hres₁] at hres₂; cases hres₂
      rw [hco₁] at hco₂; cases hco₂
      rw [hdec₁] at hdec₂; cases hdec₂
      have hcEq : c₂ = c₁ := hc₁ c₂
      subst hcEq
      have hfiEq : fieldIdx₁ = fieldIdx₂ := hfi₁.trans hfi₂.symm
      subst hfiEq
      have hhiEq : hi₁ = hi₂ := Subsingleton.elim hi₁ hi₂
      subst hhiEq
      rw [Metalean.Checker.Value.canonicalProjTerm_subst] at hty ⊢
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      obtain ⟨hps₁_sub, hs₁_sub⟩ := canonicalProjTerm_typing_inv L.hE hty
      have hsEq := ihs hΓ hctx₁ hctx₂ hsub₁ hsub₂ hsub₁₂ hs₂Den hs₁_sub
      -- Move `hs₂Let` from `Ξ₂.toCtx` to `Γ` and from `Ξ₂.letSubst` to `sub₂`
      have hs₂Let_Γ : L.E[Γ] ⊢ s₂.subst Ξ₂.letSubst :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim :=
        ctxEquiv_toRight hctx₂ hs₂Let
      have ⟨_, hind₂Sort⟩ := hs₂Let_Γ.regular
      obtain ⟨ps₂_0, _, hps₂_0, _, _⟩ := Defeq.ind_inv hind₂Sort
      have hps₂_let : ∀ p, L.E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst :
          (L.E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        ((L.hE.inductiveWF η₁).paramType_congr p hps₂_0).conv (hps₂_0 p).right
      have hps₂_eq : ∀ p, L.E[Γ] ⊢ (ps₂ p).subst Ξ₂.letSubst ≡ (ps₂ p).subst sub₂ :
          (L.E.get η₁).block.paramType ls₂ (fun q => (ps₂ q).subst Ξ₂.letSubst) p := fun p =>
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub₂) (hps₂_let p)
      have hind₂Eq : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst Ξ₂.letSubst) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :
          .sort (L.E.get η₁).block.level{ls₂} :=
        Defeq.indDF hps₂_eq (fun i => hi₁.elim i)
      have hs₂_sub : L.E[Γ] ⊢ s₂.subst sub₂ :
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim :=
        Defeq.defeqDF hind₂Eq
          (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub₂) hs₂Let_Γ).right
      -- Equate `ls₁ = ls₂` and `ps₁.subst sub₁ ≡ ps₂.subst sub₂` via `Defeq.ind_inj`
      have hindTEq : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim ≡
          .ind η₁ sSort₁ ls₂ (fun p => (ps₂ p).subst sub₂) hi₁.elim typ :=
        Defeq.uniqTy L.hE hΓ hsEq.right hs₂_sub
      obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq L.hE hΓ
      have hindSort₁ : L.E[Γ] ⊢ .ind η₁ sSort₁ ls₁ (fun p => (ps₁ p).subst sub₁) hi₁.elim :
          .sort (L.E.get η₁).block.level{ls₁} :=
        Defeq.indDF hps₁_sub (fun i => hi₁.elim i)
      have hindDefEq' := Defeq.retype L.hE hΓ hindDefEq hindSort₁
      obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj L.hE hΓ hindDefEq'
      subst hlsEq
      have hvEq : v₁ = v₂ := (hfi₁ ▸ hgp₁.1).level_unique L.hE (hfi₂ ▸ hgp₂.1)
      subst hvEq
      have hpsCongr : ∀ p, L.E[Γ] ⊢ (ps₁ p).subst sub₁ ≡ (ps₂ p).subst sub₂ :
          (L.E.get η₁).block.paramType ls₁ (fun q => (ps₁ q).subst sub₁) p := fun p => by
        obtain ⟨_, hpEq⟩ := hpsRawEq p
        exact Defeq.retype L.hE hΓ hpEq (hps₁_sub p)
      have hcongr := (hfi₁ ▸ hgp₁.1).congr L.hE hpsCongr hsEq
      exact Defeq.retype L.hE hΓ hcongr hty
    | _ => exfalso; simp_all only [Option.some.injEq, reduceCtorEq]

theorem reading_coherent {H : Type} (index : H → Nat) {L : LogicalWorld H} {k n : Nat}
    {Ξ : LocalTele L.ζ L.ps.length k n} {φ : H → Option (Var k)} {e : H}
    {t u : Expr L.ζ L.ps.length k} {T : Expr L.ζ L.ps.length n}
    (hΓ : L.E[Ξ.toCtx] ⊢ ok)
    (ht : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e t)
    (hu : ExprDenotes index L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e u)
    (hTy : L.E[Ξ.toCtx] ⊢ t.subst Ξ.letSubst : T) :
    L.E[Ξ.toCtx] ⊢ t.subst Ξ.letSubst ≡ u.subst Ξ.letSubst : T := by
  have ctx := ctxEquiv_refl hΓ
  exact exprDenotes_unique_defeq_gen index hΓ ctx ctx
    (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl) ht hu hTy

end Leap.ModuleTheory
