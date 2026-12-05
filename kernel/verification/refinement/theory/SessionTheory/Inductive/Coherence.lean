module

public import SessionTheory.Inductive.Certified
public import SessionTheory.Inductive.StageInj

@[expose] public section

/-!
# Coherence of readings at a stage

At a stage rule set `K` of a block (`stageFRules`, `stageCRules`, `stageR0Rules`) the successor world is
not known to be well formed, so the convertibility of two readings of one tree cannot come from the
successor's metatheory. It comes from the predecessor's, through the slot interpretation of the stage
metatheory (inductive theory, section 10, L1–L7): any reading of a tree is convertible at `K` to a chosen
reading whose projections carry their predecessor certificates (`ExprDenotesC`). This is L8, the stage
form of `exprDenotes_unique_defeq_gen`, and it gives the universal conjunct of `TypedReadC`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- Entrywise convertible contexts of one length, at the rule set `K`. -/
inductive CtxEquivAt {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxEquivAt E K .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxEquivAt E K Γ₁ Γ₂ → TypeEqR E K Γ₁ t₁ t₂ → CtxEquivAt E K (Γ₁.snoc t₁) (Γ₂.snoc t₂)

/-- Two substitutions into `Γ` that agree up to equality or conversion in `Γ`, at the rule set `K`. -/
def SubstEquivAt {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {ℓ k n : Nat} (Γ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ k n) : Prop :=
  ∀ v : Var k, σ₁ v = σ₂ v ∨ ∃ T : Expr ζ ℓ n, E[Γ] ⊢[K] σ₁ v ≡ σ₂ v : T


section Equiv

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}

theorem rawUnivDenotes_unique {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup} :
    ∀ {l : H} {r₁ r₂ : RawLevel ps.length}, RawUnivDenotes index levels ps hnodup l r₁ →
      RawUnivDenotes index levels ps hnodup l r₂ → r₁ = r₂ := by
  intro l r₁ r₂ h₁ h₂
  induction h₁ generalizing r₂ with
  | zero hz => cases h₂ <;> simp_all
  | @param l p i hp hi =>
    cases h₂ with
    | @param _ p' j hp' hj =>
      rw [hp] at hp'; cases hp'
      have : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (hi.trans hj.symm))
      rw [this]
    | _ => simp_all
  | succ hs _ ih =>
    cases h₂ with
    | succ hs' h' => rw [hs] at hs'; cases hs'; rw [ih h']
    | _ => simp_all
  | max hm _ _ ih₁ ih₂ =>
    cases h₂ with
    | max hm' h₁' h₂' => rw [hm] at hm'; cases hm'; rw [ih₁ h₁', ih₂ h₂']
    | _ => simp_all
  | imax hm _ _ ih₁ ih₂ =>
    cases h₂ with
    | imax hm' h₁' h₂' => rw [hm] at hm'; cases hm'; rw [ih₁ h₁', ih₂ h₂']
    | _ => simp_all

theorem univDenotes_unique {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {l : H} {u₁ u₂ : Level ps.length} (h₁ : UnivDenotes index levels ps hnodup l u₁)
    (h₂ : UnivDenotes index levels ps hnodup l u₂) : u₁ = u₂ := by
  obtain ⟨r₁, hr₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  rw [rawUnivDenotes_unique index hr₁ hr₂]

private theorem typeEqR_map_ctx {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h12 : ∀ {e₁ e₂ t}, E[Γ₁] ⊢[K] e₁ ≡ e₂ : t → E[Γ₂] ⊢[K] e₁ ≡ e₂ : t)
    {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ₁] ⊢[K] t₁ ≡ t₂ typ) : E[Γ₂] ⊢[K] t₁ ≡ t₂ typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (h12 d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem typeEqR_wk_snoc {n : Nat} {Γ : Ctx ζ ℓ 0 n} (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n}
    (h : E[Γ] ⊢[K] t₁ ≡ t₂ typ) : E[Γ.snoc D] ⊢[K] t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (by simpa [Expr.wk, Expr.wkFrom, Expr.rename] using d.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem ctxEquivAt_get_eq {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquivAt E K Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢[K] Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using typeEqR_wk_snoc _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using typeEqR_wk_snoc _ (ih w)

private theorem ctxEquivAt_transport {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquivAt E K Γ₁ Γ₂) :
    (∀ {e₁ e₂ t}, E[Γ₁] ⊢[K] e₁ ≡ e₂ : t → E[Γ₂] ⊢[K] e₁ ≡ e₂ : t) ∧
    (∀ {e₁ e₂ t}, E[Γ₂] ⊢[K] e₁ ≡ e₂ : t → E[Γ₁] ⊢[K] e₁ ≡ e₂ : t) := by
  induction h with
  | nil => exact ⟨id, id⟩
  | @snoc n Γ₁ Γ₂ t₁ t₂ hprev ht ih =>
    obtain ⟨h12, h21⟩ := ih
    have ht_in_2 : E[Γ₂] ⊢[K] t₁ ≡ t₂ typ := typeEqR_map_ctx h12 ht
    have h12_snoc : ∀ {e₁ e₂ t}, E[Γ₁.snoc t₁] ⊢[K] e₁ ≡ e₂ : t → E[Γ₂.snoc t₂] ⊢[K] e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₁.snoc t₂] ⊢[K] e₁ ≡ e₂ : t := DefeqR.snocConvTy ht hd
      have hsub : SubstWFR E K (Γ₁.snoc t₂) (Γ₂.snoc t₂) (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₂⟩ := ht_in_2.right
          have htwk : E[Γ₂.snoc t₂] ⊢[K] t₂.wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using ht₂.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢[K] .var (Fin.last n) : t₂.wk := by
            simpa [Ctx.get] using DefeqR.var (Γ := Γ₂.snoc t₂) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₂.snoc t₂] ⊢[K] .var (Fin.last n) : ((Γ₁.snoc t₂).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget2 : E[Γ₂] ⊢[K] Γ₁.get w ≡ Γ₂.get w typ := typeEqR_map_ctx h12 (ctxEquivAt_get_eq hprev w)
          have ⟨u, hw2⟩ := hget2.right
          have hw2wk : E[Γ₂.snoc t₂] ⊢[K] (Γ₂.get w).wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using hw2.wk t₂
          have hvar : E[Γ₂.snoc t₂] ⊢[K] .var w.castSucc : (Γ₂.get w).wk := by
            simpa [Ctx.get, hne] using
              DefeqR.var (Γ := Γ₂.snoc t₂) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw2wk)
          have hconv : E[Γ₂.snoc t₂] ⊢[K] (Γ₂.get w).wk ≡ (Γ₁.get w).wk typ := typeEqR_wk_snoc t₂ hget2.symm
          change E[Γ₂.snoc t₂] ⊢[K] .var w.castSucc : ((Γ₁.snoc t₂).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using DefeqR.substitution hsub h1
    have h21_snoc : ∀ {e₁ e₂ t}, E[Γ₂.snoc t₂] ⊢[K] e₁ ≡ e₂ : t → E[Γ₁.snoc t₁] ⊢[K] e₁ ≡ e₂ : t := by
      intro e₁ e₂ t hd
      have h1 : E[Γ₂.snoc t₁] ⊢[K] e₁ ≡ e₂ : t := DefeqR.snocConvTy ht_in_2.symm hd
      have hsub : SubstWFR E K (Γ₂.snoc t₁) (Γ₁.snoc t₁) (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) := by
        intro v
        cases v using Fin.lastCases with
        | last =>
          have ⟨u, ht₁⟩ := ht.left
          have htwk : E[Γ₁.snoc t₁] ⊢[K] t₁.wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using ht₁.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢[K] .var (Fin.last n) : t₁.wk := by
            simpa [Ctx.get] using DefeqR.var (Γ := Γ₁.snoc t₁) (v := Fin.last n) (by simpa [Ctx.get] using htwk)
          change E[Γ₁.snoc t₁] ⊢[K] .var (Fin.last n) : ((Γ₂.snoc t₁).get (Fin.last n)).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get] using hvar
        | cast w =>
          have hne : w.val ≠ n := Nat.ne_of_lt w.isLt
          have hget : E[Γ₁] ⊢[K] Γ₁.get w ≡ Γ₂.get w typ := ctxEquivAt_get_eq hprev w
          have ⟨u, hw1⟩ := hget.left
          have hw1wk : E[Γ₁.snoc t₁] ⊢[K] (Γ₁.get w).wk : .sort u := by
            simpa [Expr.wk, Expr.wkFrom, Expr.rename] using hw1.wk t₁
          have hvar : E[Γ₁.snoc t₁] ⊢[K] .var w.castSucc : (Γ₁.get w).wk := by
            simpa [Ctx.get, hne] using
              DefeqR.var (Γ := Γ₁.snoc t₁) (v := w.castSucc) (by simpa [Ctx.get, hne] using hw1wk)
          have hconv : E[Γ₁.snoc t₁] ⊢[K] (Γ₁.get w).wk ≡ (Γ₂.get w).wk typ := typeEqR_wk_snoc t₁ hget
          change E[Γ₁.snoc t₁] ⊢[K] .var w.castSucc : ((Γ₂.snoc t₁).get w.castSucc).subst Subst.id
          rw [Expr.subst_id]; simpa [Ctx.get, hne] using hconv.conv hvar
      simpa [Expr.subst_id] using DefeqR.substitution hsub h1
    exact ⟨h12_snoc, h21_snoc⟩

theorem ctxEquivAt_toRight {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquivAt E K Γ₁ Γ₂)
    {e₁ e₂ t} (hd : E[Γ₁] ⊢[K] e₁ ≡ e₂ : t) : E[Γ₂] ⊢[K] e₁ ≡ e₂ : t :=
  (ctxEquivAt_transport h).1 hd

theorem ctxEquivAt_toLeft {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (h : CtxEquivAt E K Γ₁ Γ₂)
    {e₁ e₂ t} (hd : E[Γ₂] ⊢[K] e₁ ≡ e₂ : t) : E[Γ₁] ⊢[K] e₁ ≡ e₂ : t :=
  (ctxEquivAt_transport h).2 hd

theorem substEquivAt_symm {k n : Nat} {Γ : Ctx ζ ℓ 0 n} {σ₁ σ₂ : Subst ζ ℓ k n}
    (h : SubstEquivAt E K Γ σ₁ σ₂) : SubstEquivAt E K Γ σ₂ σ₁ := fun v =>
  match h v with
  | .inl heq => .inl heq.symm
  | .inr ⟨T, hd⟩ => .inr ⟨T, hd.symm⟩

theorem substEquivAt_lift {k n : Nat} {Γ : Ctx ζ ℓ 0 n} {D : Expr ζ ℓ n} {σ₁ σ₂ : Subst ζ ℓ k n}
    (h : SubstEquivAt E K Γ σ₁ σ₂) : SubstEquivAt E K (Γ.snoc D) σ₁.lift σ₂.lift := fun v => by
  cases v using Fin.lastCases with
  | last => exact .inl (by simp [Subst.lift])
  | cast w =>
    simp only [Subst.lift_castSucc]
    rcases h w with heq | ⟨T, hd⟩
    · exact .inl (congrArg Expr.wk heq)
    · exact .inr ⟨T.wk, DefeqR.wk D hd⟩

theorem substEquivAt_extend {k n : Nat} {Γ : Ctx ζ ℓ 0 n} {σ₁ σ₂ : Subst ζ ℓ k n} {v₁ v₂ T : Expr ζ ℓ n}
    (hσ : SubstEquivAt E K Γ σ₁ σ₂) (hv : E[Γ] ⊢[K] v₁ ≡ v₂ : T) :
    SubstEquivAt E K Γ (σ₁.extend v₁) (σ₂.extend v₂) := fun i => by
  cases i using Fin.lastCases with
  | last => simp only [Subst.extend_last]; exact .inr ⟨T, hv⟩
  | cast j => simp only [Subst.extend_castSucc]; exact hσ j

theorem app_typed_congr_at (hQ : K.QuotRegular) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n}
    {B : Expr ζ ℓ (n + 1)} (hf : E[Γ] ⊢[K] f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢[K] a₁ ≡ a₂ : D) :
    E[Γ] ⊢[K] .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular hQ
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := DefeqR.forallE_inv hπTy
  exact DefeqR.appDF hD hB hf ha (DefeqR.inst_congr hB ha hQ)

end Equiv

section Proj

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} {ℓ : Nat}
  (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- The parameters and major premise of a typed projection at a stage rule set are typed. -/
theorem canonicalProjTerm_typing_inv_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {ηU : Head (ζ₀.snoc (.inductive ι)) (.inductive PUnit.sig)}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)} {hi : IsEmpty (Fin (ι'.nindices s))}
    {ls : Fin ι'.nlevels → Level ℓ} {v : Level ℓ} {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fieldIdx : Fin (ι'.ctors s c).nfields ⊕ Fin (ι'.ctors s c).nrecFields} {maj T : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (ht : (E₀.snoc (.inductive I))[Γ] ⊢[K]
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps fieldIdx maj : T) :
    (∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps p : ((E₀.snoc (.inductive I)).get η).block.paramType ls ps p) ∧
    ((E₀.snoc (.inductive I))[Γ] ⊢[K] maj : .ind η s ls ps hi.elim) := by
  have hB := inductiveWF_stage hE₀ hI hK η
  unfold canonicalProjTerm derivedProjTerm at ht
  obtain ⟨ps₁, _, _, is₁, maj₁, _, hps, _, _, _, hmaj, _, _⟩ := DefeqR.recr_inv ht
  have hps_r : ∀ p, (E₀.snoc (.inductive I))[Γ] ⊢[K] ps p :
      ((E₀.snoc (.inductive I)).get η).block.paramType ls ps p := fun p =>
    (hB.paramType_congr p hps).conv (hps p).right
  have hindEq : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind η s ls ps₁ is₁ ≡ .ind η s ls ps hi.elim :
      .sort ((E₀.snoc (.inductive I)).get η).block.level{ls} :=
    DefeqR.indDF hps (fun i => hi.elim i) hB.indDF_allow
  have hsortEq : ((E₀.snoc (.inductive I)).get η).block.sortType η (.inl s) ls ps₁ is₁ = .ind η s ls ps₁ is₁ := rfl
  rw [hsortEq] at hmaj
  exact ⟨hps_r, DefeqR.defeqDF hindEq hmaj.right⟩

/-- Projection congruence at a stage rule set. -/
theorem canonicalProjTerm_congr_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig}
    {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {ηU : Head (ζ₀.snoc (.inductive ι)) (.inductive PUnit.sig)}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)} {hi : IsEmpty (Fin (ι'.nindices s))}
    {ls : Fin ι'.nlevels → Level ℓ} {v : Level ℓ} {ps₁ ps₂ : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fieldIdx : Fin (ι'.ctors s c).nfields ⊕ Fin (ι'.ctors s c).nrecFields}
    {maj₁ maj₂ T : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, ∃ T', (E₀.snoc (.inductive I))[Γ] ⊢[K] ps₁ p ≡ ps₂ p : T')
    (hmaj : ∃ T', (E₀.snoc (.inductive I))[Γ] ⊢[K] maj₁ ≡ maj₂ : T')
    (ht : (E₀.snoc (.inductive I))[Γ] ⊢[K]
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps₁ fieldIdx maj₁ : T) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K]
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps₁ fieldIdx maj₁ ≡
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps₂ fieldIdx maj₂ : T := by
  have hσ : ∀ (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n),
      (canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v (fun p => .var p.castSucc) fieldIdx
        (.var (Fin.last _))).subst (Fin.snoc (α := fun _ => Expr (ζ₀.snoc (.inductive ι)) ℓ n) ps maj) =
      canonicalProjTerm (E₀.snoc (.inductive I)) η ηU s c hi ls v ps fieldIdx maj := by
    intro ps maj
    rw [canonicalProjTerm_subst]
    simp
  have h := subst_congr_or_eq_at hE₀ hI hK
    (σ₁ := Fin.snoc (α := fun _ => Expr (ζ₀.snoc (.inductive ι)) ℓ n) ps₁ maj₁)
    (σ₂ := Fin.snoc (α := fun _ => Expr (ζ₀.snoc (.inductive ι)) ℓ n) ps₂ maj₂) hΓ
    (fun w => by
      refine Fin.lastCases ?_ (fun p => ?_) w
      · simp only [Fin.snoc_last]; exact .inr hmaj
      · simp only [Fin.snoc_castSucc]; exact .inr (hps p))
    (by rw [hσ]; exact ht)
  rwa [hσ, hσ] at h

end Proj

/-- L8, coherence of readings at a stage rule set: over a well formed predecessor and a well formed
block, a chosen reading whose projections carry their predecessor certificates is convertible at `K` to
every other reading of the same tree, under convertible contexts and substitutions at `K`. -/
theorem exprDenotes_coherent_at {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ι : IndSig}
    {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I)
    (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B : BindingTable H (E₀.snoc (.inductive I)) pre}
    {nodes : Nat → Option (NodeView H)} {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {k n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 n}
    {Ξ₁ Ξ₂ : LocalTele (ζ₀.snoc (.inductive ι)) ps.length k n}
    {sub₁ sub₂ : Subst (ζ₀.snoc (.inductive ι)) ps.length k n}
    {φ : H → Option (Var k)} {e : H} {e₁ e₂ : Expr (ζ₀.snoc (.inductive ι)) ps.length k}
    {T : Expr (ζ₀.snoc (.inductive ι)) ps.length n}
    (hΓ : CtxWFR (E₀.snoc (.inductive I)) K Γ)
    (hctx₁ : CtxEquivAt (E₀.snoc (.inductive I)) K Ξ₁.toCtx Γ)
    (hctx₂ : CtxEquivAt (E₀.snoc (.inductive I)) K Ξ₂.toCtx Γ)
    (hsub₁ : SubstEquivAt (E₀.snoc (.inductive I)) K Γ sub₁ Ξ₁.letSubst)
    (hsub₂ : SubstEquivAt (E₀.snoc (.inductive I)) K Γ sub₂ Ξ₂.letSubst)
    (hsub₁₂ : SubstEquivAt (E₀.snoc (.inductive I)) K Γ sub₁ sub₂)
    (h1 : ExprDenotesC index E₀ pre₀ I K B nodes levels ps hnodup Ξ₁ φ e e₁)
    (h2 : ExprDenotes index (E₀.snoc (.inductive I)) K B nodes levels ps hnodup Ξ₂ φ e e₂)
    (hty : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁.subst sub₁ : T) :
    (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁.subst sub₁ ≡ e₂.subst sub₂ : T := by
  sorry

/-- The universal conjunct of `TypedReadC` at a stage rule set: a certified reading typed at `K` in a
context well formed at `K` is a typed reading with certificates. -/
theorem typedReadC_of_exprDenotesC {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as} {ι : IndSig}
    {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I)
    (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
    {pre : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} {B : BindingTable H (E₀.snoc (.inductive I)) pre}
    {nodes : Nat → Option (NodeView H)} {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele (ζ₀.snoc (.inductive ι)) ps.length n m} {φ : H → Option (Var n)} {e : H}
    {r : Expr (ζ₀.snoc (.inductive ι)) ps.length n} {T : Expr (ζ₀.snoc (.inductive ι)) ps.length m}
    (hΞ : CtxWFR (E₀.snoc (.inductive I)) K Ξ.toCtx)
    (h : ExprDenotesC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r)
    (hty : (E₀.snoc (.inductive I))[Ξ.toCtx] ⊢[K] r.subst Ξ.letSubst : T) :
    TypedReadC index E₀ pre₀ I K B nodes levels ps hnodup Ξ φ e r T := by
  sorry

end Leap.SessionTheory
