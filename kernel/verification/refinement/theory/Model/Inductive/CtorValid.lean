module

public import Model.Inductive.PartialRepl
public import Model.Inductive.PrimaryStates
public import Model.Inductive.Provenance
public import Model.Inductive.Uniform

/-!
# Container constructor validity (`Model.Inductive.CtorValid`, N4 and N5′)

Milestone 1c §5 (`ctor-valid.md`):
- §1: `wr`, `wrRec`, `auxIsChild`, `defAuxOrdCtx`, `defAuxOrdCtx_to_ctorOrdCtx`, `auxEntry_not_seed`,
  `nonChildBefore`, `ordBefore_ordCut`, `ordToDefAuxRen`, `ordBefore_wrRec`,
  `ordToDefAuxRen_avoids`, `ordCtx_ren_wf`.
- §2: `aux_ord_spec_setup`, Subcase A / Subcase B walk comparison, `pi_tele_levels_noRec`,
  `aux_ordChild_teleSmall`, `evPos`, `aux_ordNonChild_defAux`, `aux_ordNonChild`, `aux_ordChild`,
  `aux_targetNoHere`.
- §3: `SpecOrigin`, `abstractParam_copyLevels_instTerms`, `specOrigin_hitData`, `specOrigin_init`,
  `SpecOrigin.{substOne, step, peel, head_occ, head_priv}`, `auxRecTargetKeyMatch`,
  `aux_recField_isRec`, `aux_recField_valid`, `auxRecTargetIdx`, `auxRecTargetMatch`.
- §4: `nestedCtorValid`, `cert_child_exit`, `cert_rec_exit`, `cert_rec_key_sibling`,
  `cert_rec_key_aux_spec`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Leap.SessionTheory
open Layered.Check (localTeleMap)

/-! ### 1. Written-field maps, `auxIsChild`, `defAuxOrdCtx`, and `auxEntry_not_seed` -/

/-- Written field index of positional ordinary field `fd`. -/
def wr {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Fin (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨fd.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).cast
    ((bev.dims_aux_nf a c).symm.trans (bev.dims_ctor _ _))

/-- Written field index of positional native recursive field `f`. -/
def wrRec {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    Fin (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨((bev.entry a).J.ctors (bev.entry a).sort c).nfields + f.val,
      by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).cast
    ((bev.dims_aux_nf a c).symm.trans (bev.dims_ctor _ _))

/-- An ordinary positional field `f` of container constructor `(a, c)` is a child iff the
block's expanded field walk at its written position `wr bev a c f` exited recursively. -/
def auxIsChild (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) : Bool :=
  match syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) (wr bev a c f) with
  | .ordinary => false
  | .recursive _ _ => true

/-- The written position of ordinary field `f` as a field of the evidence (`bev.dims_ctor`). -/
def evPos {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf :=
  ⟨(wr bev a c f).val, by rw [bev.dims_ctor]; exact (wr bev a c f).isLt⟩

/-- Every registry entry's container head is distinct from the private seed `PUnit`. -/
theorem auxEntry_not_seed (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) :
    (bev.entry a).η.position ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position := by
  have hco : P.ρ.coord (syn.registry[a]).key.containerOcc = some (.ind (bev.entry a).η (bev.entry a).sort) :=
    (bev.reads.2.2.2.2.2.1 a).1
  exact P.ρ.seedPriv (syn.registry[a]).key.containerOcc (.ind (bev.entry a).η (bev.entry a).sort) hco

/-- `st.ctorOrdCtx c k hk` lifted to `defAuxEnv` (via `pubEnv`). -/
def defAuxOrdCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Ctx (defAuxSigs P b syn) syn.universes.length 0 (bev.fe.np + k) :=
  let e := bev.entry a
  let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
  let Δ_K := ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux k hk
  (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us})).map
    (pubToDefAux P b syn bev).sigs

private theorem unfoldDefAuxCtx_map_pub {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ m n : Nat}
    (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ m n) :
    unfoldDefAuxCtx P b syn bev (Δ.map (pubToDefAux P b syn bev).sigs) = Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ' A ih =>
    change (unfoldDefAuxCtx P b syn bev (Ctx.map (pubToDefAux P b syn bev).sigs Δ')).snoc
      (unfoldDefAux P b syn bev (A.map (pubToDefAux P b syn bev).sigs)) = Δ'.snoc A
    rw [ih, unfoldDefAux_pub]

private theorem subst_liftN_castAdd_cv {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (v : Var m),
      Subst.liftN σ k (Fin.castAdd k v) = (σ v).rename (Fin.castAdd k)
  | 0, v => by
    change σ v = (σ v).rename id
    exact (Expr.rename_id (σ v)).symm
  | k + 1, v => by
    change (Subst.liftN σ k).lift (Fin.castSucc (Fin.castAdd k v)) = _
    rw [Subst.lift_castSucc, subst_liftN_castAdd_cv σ k v, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext w; apply Fin.ext
    have hlt : w.val < n + k := by omega
    simp [Ren.comp, Ren.wkFrom, hlt]

private theorem subst_liftN_natAdd_cv {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (j : Fin k),
      Subst.liftN σ k (Fin.natAdd m j) = .var (Fin.natAdd n j)
  | 0, j => j.elim0
  | k + 1, j => by
    refine Fin.lastCases ?_ ?_ j
    · change (Subst.liftN σ k).lift (Fin.last (m + k)) = .var (Fin.last (n + k))
      rw [Subst.lift_last]
    · intro j'
      have h1 : Fin.natAdd m j'.castSucc = Fin.castSucc (Fin.natAdd m j') := by
        apply Fin.ext; simp
      rw [h1]
      change (Subst.liftN σ k).lift (Fin.castSucc (Fin.natAdd m j')) = _
      rw [Subst.lift_castSucc, subst_liftN_natAdd_cv σ k j', Expr.wk, Expr.wkFrom, Expr.rename]
      congr 1; apply Fin.ext; simp

private theorem primMapCtx_substN {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {a₀ m₀ k₀ : Nat}
    (σ : Subst (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₀ m₀)
    (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₀ (a₀ + k₀)) :
    primMapCtx P b syn bev (Ctx.substN σ k₀ Δ) =
      Ctx.substN (fun v => primMap P b syn bev (σ v)) k₀ (primMapCtx P b syn bev Δ) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' A ih =>
    change (primMapCtx P b syn bev (Ctx.substN σ k' Δ')).snoc
      (primMap P b syn bev (A.subst (σ.liftN k'))) =
      (Ctx.substN (fun v => primMap P b syn bev (σ v)) k' (primMapCtx P b syn bev Δ')).snoc
        ((primMap P b syn bev A).subst (Subst.liftN (fun v => primMap P b syn bev (σ v)) k'))
    rw [ih]
    congr 1
    dsimp only [primMap]
    rw [← axMap_subst]
    congr 1
    funext v
    cases v using Fin.addCases with
    | left q =>
      rw [subst_liftN_castAdd_cv, subst_liftN_castAdd_cv]
      exact (axMap_rename _ _ _ _).symm
    | right j =>
      rw [subst_liftN_natAdd_cv, subst_liftN_natAdd_cv]; rfl

theorem defAuxOrdCtx_to_ctorOrdCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (defAuxOrdCtx P b syn bev a c k hk)) =
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).ctorOrdCtx c k hk := by
  unfold defAuxOrdCtx
  rw [unfoldDefAuxCtx_map_pub]
  dsimp only [NestedState.ctorOrdCtx, NestedState.ofAux]
  change axMapCtx Sigs.Prefix.refl.step (primTerm P b syn bev) _ = _
  rw [axMapCtx_append]
  change primMapCtx P b syn bev _ ++ primMapCtx P b syn bev _ = _
  rw [primMapCtx_substN]
  congr 1
  · dsimp only [primMapCtx, FormerEv.paramsUp, blockOf]
    exact axMapCtx_of_prefix _ _ _
  · congr 1
    have h1 : ∀ {a₁ b₁ : Nat} (Δ : Ctx P.ζ (bev.entry a).J.nlevels a₁ b₁),
        primMapCtx P b syn bev ((Δ.map (famAxPrefix P.ζ syn.universes.length b.types.length)){(bev.entry a).us}) =
        (Δ.map (.step .refl)){(bev.entry a).us} := fun Δ => by
      induction Δ with
      | nil => rfl
      | snoc Δ' A ih =>
        change (primMapCtx P b syn bev ((Ctx.map _ Δ'){(bev.entry a).us})).snoc
          (primMap P b syn bev ((A.map _){(bev.entry a).us})) =
          ((Ctx.map (.step .refl) Δ'){(bev.entry a).us}).snoc ((A.map (.step .refl)){(bev.entry a).us})
        rw [ih]
        congr 1
        dsimp only [primMap]
        rw [← Expr.map_instL, ← Expr.map_instL, axMap_of_prefix]
    exact h1 _

/-! ### 2. Universe-bound helper for ordinary child fields (`pi_tele_levels_noRec`, `aux_ordChild_teleSmall`) -/

private theorem teleWFR_appendCtxWF_all {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {K : HeadRuleSet ζ}
    {Q : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hΔ : TeleWFR E K Q Γ Δ) (hΓ : E[Γ] ⊢ ok) : E[Γ ++ Δ] ⊢ ok := by
  induction hΔ with
  | nil => exact hΓ
  | snoc _ ht ih => exact ih.snoc ⟨ht.choose, DefeqR.mono (fun _ _ _ => trivial) ht.choose_spec.2⟩

private theorem teleWFR_mono_pred {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {K : HeadRuleSet ζ}
    {Q₁ Q₂ : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hΔ : TeleWFR E K Q₁ Γ Δ) (hQ : ∀ v, Q₁ v → Q₂ v) : TeleWFR E K Q₂ Γ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc _ ht ih => exact Tele.Forall.snoc ih ⟨ht.choose, hQ _ ht.choose_spec.1, ht.choose_spec.2⟩

/-- Iterated `DefeqR.forallE_ty_inv` at `.noRec` paired with `Defeq.uniqTy` and `TypeEq.sort_inj`
in `E' := E₀.snoc (.inductive I)`: every binder of `Δ` is `.noRec`-typed at a level `v` bounded by
`u` wherever `bLvl` is nonzero. -/
theorem pi_tele_levels_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I))) {a : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 a}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢ ok) :
    ∀ {b : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels a b)
      {B : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels b} {u bLvl : Level ι.nlevels},
      DefeqNoRec E₀ I Γ (Δ.pi B) (Δ.pi B) (.sort u) →
      ((E₀.snoc (.inductive I))[Γ ++ Δ] ⊢ B : .sort bLvl) →
      TeleWFNoRec E₀ I (fun v => ∀ ν, bLvl.eval ν ≠ 0 → v.eval ν ≤ u.eval ν) Γ Δ := by
  intro b Δ
  induction Δ with
  | nil => intro B u bLvl _ _; exact .nil
  | @snoc n Δ' A ih =>
    intro B u bLvl hpi hB
    change DefeqNoRec E₀ I Γ (Ctx.pi (.forallE A B) Δ') (Ctx.pi (.forallE A B) Δ') (.sort u) at hpi
    have hB_sort : ∀ {k : Nat} (Δ₁ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels a k)
        (X : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels k) (u₁ : Level ι.nlevels),
        DefeqNoRec E₀ I Γ (Δ₁.pi X) (Δ₁.pi X) (.sort u₁) →
        ∃ uX, DefeqNoRec E₀ I (Γ ++ Δ₁) X X (.sort uX) ∧
          (∀ ν, uX.eval ν ≠ 0 → uX.eval ν ≤ u₁.eval ν) ∧
          TeleWFNoRec E₀ I (fun v => ∀ ν, uX.eval ν ≠ 0 → v.eval ν ≤ u₁.eval ν) Γ Δ₁ := by
      intro k Δ₁
      induction Δ₁ with
      | nil =>
        intro X u₁ hX
        exact ⟨u₁, hX, fun _ _ => le_refl _, .nil⟩
      | @snoc m Δ₁' D ih₁ =>
        intro X u₁ hpi₁
        obtain ⟨uForall, hF, hF_le, hΔ₁'⟩ := ih₁ (.forallE D X) u₁ hpi₁
        obtain ⟨l₁, l₂, hD, hX, hsort⟩ := DefeqR.forallE_ty_inv hF
        have hΓ₁ : (E₀.snoc (.inductive I))[Γ ++ Δ₁'] ⊢ ok :=
          teleWFR_appendCtxWF_all hΔ₁' hΓ
        have hEqLvl : Level.imax l₁ l₂ = uForall := by
          have hsAll : (E₀.snoc (.inductive I))[Γ ++ Δ₁'] ⊢ .sort uForall ≡ .sort (.imax l₁ l₂) typ :=
            TypeEqR.mono (K₂ := .all) (fun _ _ _ => trivial) hsort
          exact (TypeEq.sort_inj hE' hΓ₁ hsAll).symm
        have hle_l₂ : ∀ ν, l₂.eval ν ≠ 0 → l₂.eval ν ≤ u₁.eval ν := by
          intro ν hnz
          have him : (Level.imax l₁ l₂).eval ν = Nat.max (l₁.eval ν) (l₂.eval ν) := by
            simp only [Level.eval_imax, Nat.imax, hnz, ↓reduceIte]
          have hnzF : uForall.eval ν ≠ 0 := by
            rw [← hEqLvl, him]
            exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hnz) (Nat.le_max_right _ _))
          have h1 := hF_le ν hnzF
          rw [← hEqLvl, him] at h1
          exact Nat.le_trans (Nat.le_max_right _ _) h1
        have hle_l₁ : ∀ ν, l₂.eval ν ≠ 0 → l₁.eval ν ≤ u₁.eval ν := by
          intro ν hnz
          have him : (Level.imax l₁ l₂).eval ν = Nat.max (l₁.eval ν) (l₂.eval ν) := by
            simp only [Level.eval_imax, Nat.imax, hnz, ↓reduceIte]
          have hnzF : uForall.eval ν ≠ 0 := by
            rw [← hEqLvl, him]
            exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hnz) (Nat.le_max_right _ _))
          have h1 := hF_le ν hnzF
          rw [← hEqLvl, him] at h1
          exact Nat.le_trans (Nat.le_max_left _ _) h1
        refine ⟨l₂, hX, hle_l₂, Tele.Forall.snoc (teleWFR_mono_pred hΔ₁' fun v hv ν hnz => ?_) ⟨l₁, hle_l₁, hD⟩⟩
        have him : (Level.imax l₁ l₂).eval ν = Nat.max (l₁.eval ν) (l₂.eval ν) := by
          simp only [Level.eval_imax, Nat.imax, hnz, ↓reduceIte]
        have hnzF : uForall.eval ν ≠ 0 := by
          rw [← hEqLvl, him]
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hnz) (Nat.le_max_right _ _))
        exact hv ν hnzF
    obtain ⟨uForall, hF, hF_le, hΔ'⟩ := hB_sort Δ' (.forallE A B) u hpi
    obtain ⟨l₁, l₂, hA, hB_nr, hsort⟩ := DefeqR.forallE_ty_inv hF
    have hΓ' : (E₀.snoc (.inductive I))[Γ ++ Δ'] ⊢ ok :=
      teleWFR_appendCtxWF_all hΔ' hΓ
    have hΓ'' : (E₀.snoc (.inductive I))[(Γ ++ Δ').snoc A] ⊢ ok :=
      hΓ'.snoc ⟨l₁, DefeqR.mono (fun _ _ _ => trivial) hA⟩
    have hEqB : l₂ = bLvl := by
      have hu := Defeq.uniqTy hE' hΓ'' (DefeqR.mono (fun _ _ _ => trivial) hB_nr) hB
      exact TypeEq.sort_inj hE' hΓ'' hu
    subst hEqB
    have hEqF : Level.imax l₁ l₂ = uForall :=
      (TypeEq.sort_inj hE' hΓ' (TypeEqR.mono (K₂ := .all) (fun _ _ _ => trivial) hsort)).symm
    have hle_l₁ : ∀ ν, l₂.eval ν ≠ 0 → l₁.eval ν ≤ u.eval ν := by
      intro ν hnz
      have him : (Level.imax l₁ l₂).eval ν = Nat.max (l₁.eval ν) (l₂.eval ν) := by
        simp only [Level.eval_imax, Nat.imax, hnz, ↓reduceIte]
      have hnzF : uForall.eval ν ≠ 0 := by
        rw [← hEqF, him]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hnz) (Nat.le_max_right _ _))
      have h1 := hF_le ν hnzF
      rw [← hEqF, him] at h1
      exact Nat.le_trans (Nat.le_max_left _ _) h1
    exact Tele.Forall.snoc (teleWFR_mono_pred hΔ' fun v hv ν hnz => by
      have him : (Level.imax l₁ l₂).eval ν = Nat.max (l₁.eval ν) (l₂.eval ν) := by
        simp only [Level.eval_imax, Nat.imax, hnz, ↓reduceIte]
      exact hv ν (by
        rw [← hEqF, him]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hnz) (Nat.le_max_right _ _)))) ⟨l₁, hle_l₁, hA⟩

private theorem pred_inductive_ord_levelOK_aux {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as)
    (hsup : Env.Prefix.ForallEnv (fun E entry => entry.SetSupported E) pre)
    (hbase : ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (f : Fin (ι.ctors s c).nfields),
      (E₁.get η).block.LevelOK (((E₁.get η).block.ctors s c).ordinary f).level) :
    ∀ {ι : IndSig} (η : Head ζ₂ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (f : Fin (ι.ctors s c).nfields),
      (E₂.get η).block.LevelOK (((E₂.get η).block.ctors s c).ordinary f).level := by
  induction pre with
  | refl => exact hbase
  | step pre' ih =>
    rename_i entry
    have .step hsup' hentry := hsup
    intro ι η s c f
    cases η with
    | here =>
      cases entry with
      | «inductive» I₀ =>
        change I₀.LevelOK ((I₀.ctors s c).ordinary f).level
        rcases hentry with hsmall | ⟨_, hnest⟩
        · exact hsmall.2.1 s c f
        · exact hnest.ordSmall s c f
    | there η₀ =>
      have h1 := ih hsup' hbase η₀ s c f
      simpa only [Env.get, Entry.block_map, Inductive.map, Ctor.map, Field.map, Inductive.LevelOK] using h1

private theorem pred_inductive_ord_levelOK (P : Pred) {ι : IndSig} (η : Head P.ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) :
    (P.E.get η).block.LevelOK (((P.E.get η).block.ctors s c).ordinary f).level :=
  pred_inductive_ord_levelOK_aux P.pre P.supported (fun η _ _ f => by
    cases η with
    | here => exact Fin.elim0 f
    | there η' => cases η') η s c f

private theorem ctorWF_ordinaryTeleAux_wf {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hc : CtorWF E I (I.ctors s c)) :
    ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
      TeleWF E (fun _ => True) I.params ((I.ctors s c).ordinaryTeleAux k hk)
  | 0, _ => .nil
  | k + 1, hk =>
    Tele.Forall.snoc (ctorWF_ordinaryTeleAux_wf hc k (Nat.le_of_succ_le hk))
      ⟨((I.ctors s c).ordinary ⟨k, hk⟩).level, trivial, (hc.ordinary ⟨k, hk⟩).typeExact⟩

private theorem ctor_ordinaryTeleAux_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ι : IndSig}
    {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested} (ctor : Ctor ζ₁ ι s csig) :
    ∀ (k : Nat) (hk : k ≤ csig.nfields),
      (ctor.map pre).ordinaryTeleAux k hk = (ctor.ordinaryTeleAux k hk).map pre
  | 0, _ => rfl
  | k + 1, hk => by
    change ((ctor.map pre).ordinaryTeleAux k (Nat.le_of_succ_le hk)).snoc _ =
      ((ctor.ordinaryTeleAux k (Nat.le_of_succ_le hk)).map pre).snoc _
    rw [ctor_ordinaryTeleAux_map pre ctor k (Nat.le_of_succ_le hk)]
    rfl

private theorem envWF_inductive_ordinary_info {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
      TeleWF E (fun _ => True) (E.get η).block.params
        (((E.get η).block.ctors s c).ordinaryTeleAux k hk)) ∧
    (∀ f : Fin (ι.ctors s c).nfields,
      E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTeleAux f.val f.isLt.le] ⊢
        (((E.get η).block.ctors s c).ordinary f).type :
        .sort (((E.get η).block.ctors s c).ordinary f).level) := by
  obtain ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀⟩ := InductiveWF.all_iff.mp (hE.inductiveWF η)
  let preFull : E₀.as ⟶ E.as := Env.Prefix.step (entry := .inductive I₀) .refl ≫ pre₀
  have hblk : (E.get (Head.here.map pre₀.sigs)).block = I₀.map preFull.sigs := by
    have h1 := Env.get_map pre₀ (Head.here : Head (ζ₀.snoc (.inductive ι)) (.inductive ι))
    have h2 : ((E₀.snoc (.inductive I₀)).get .here).map pre₀.sigs =
        .inductive ((I₀.map (.step .refl)).map pre₀.sigs) := rfl
    rw [h1, h2]
    dsimp only [Entry.block]
    have hcomp := (Inductive.functor ι).map_comp (Sigs.Prefix.step (sig := .inductive ι) .refl) pre₀.sigs
    have hs : Sigs.Prefix.step (sig := .inductive ι) .refl ≫ pre₀.sigs = preFull.sigs :=
      sigsPrefix_eq _ _
    rw [← hs]
    exact (ConcreteCategory.congr_hom hcomp I₀).symm
  refine ⟨fun k hk => ?_, fun f => ?_⟩
  · have htele := (ctorWF_ordinaryTeleAux_wf (hI₀.ctors s c) k hk).map preFull
    rw [hblk]
    dsimp only [Inductive.map]
    rw [ctor_ordinaryTeleAux_map]
    exact htele
  · have hty := ((hI₀.ctors s c).ordinary f).typeExact.map preFull
    rw [hblk]
    dsimp only [Inductive.map]
    rw [ctor_ordinaryTeleAux_map, ← Ctx.map_append]
    exact hty

private theorem paramSubstWF_of_paramType {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {B : Inductive ζ ι}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    (hps : ∀ q : Fin ι.nparams, E[Γ] ⊢ ps q : B.paramType ls ps q) :
    E[Γ] ⊢ ps ⊣ (B.params{ls}) := fun q => by
  have h := hps q
  unfold Inductive.paramType at h
  rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Expr.rename_subst]
  change E[Γ] ⊢ ps q : Expr.subst (fun previous => ps (Fin.castLE _ previous))
    ((B.params{ls}).entry (p := q.val) (Nat.zero_le _) q.isLt)
  rw [← Ctx.entry_instL]
  exact h

theorem aux_ordChild_teleSmall {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (_his : auxIsChild P b syn bev a c f = true)
    (arity : Nat)
    (tele : Ctx P.ζ (blockSig P b syn bev).nlevels
      ((blockSig P b syn bev).nparams + f.val)
      ((blockSig P b syn bev).nparams + f.val + arity))
    (target : Sum (Fin (blockSig P b syn bev).nsorts) (Fin syn.registry.length))
    (indices : Fin (NestedTarget.nindices (nestedStates P b syn bev) target) →
      Expr P.ζ (blockSig P b syn bev).nlevels ((blockSig P b syn bev).nparams + f.val + arity))
    (hconv : TypeEqNoRec P.E (blockOf P b syn bev)
      ((nestedStates P b syn bev a).ctorOrdCtx c f.val f.isLt.le)
      ((nestedStates P b syn bev a).substParams
        (((P.E.get (bev.entry a).η).block.ctors (bev.entry a).sort c).ordinary f).type)
      (Ctx.pi (NestedTarget.sortExpr (nestedStates P b syn bev) f.val arity target indices)
        (tele.map (.step .refl)))) :
    NestedTarget.isLive (nestedStates P b syn bev) target →
    TeleWFNoRec P.E (blockOf P b syn bev) (blockOf P b syn bev).LevelOK
      ((nestedStates P b syn bev a).ctorOrdCtx c f.val f.isLt.le) (tele.map (.step .refl)) := by
  intro _hlive
  let I := blockOf P b syn bev
  let ι := blockSig P b syn bev
  let e := bev.entry a
  let st := nestedStates P b syn bev a
  have hIwf : InductiveBlockWF P.E I := blockOf_wf P b syn bev hlay
  have hE' : EnvWF (P.E.snoc (.inductive I)) := EnvWF.snoc P.wf (.inductive hIwf)
  have ⟨hordTeleWF, hordTyAll⟩ := envWF_inductive_ordinary_info P.wf e.η e.sort c
  have hΓ : (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢ ok := by
    have htele : TeleWF (P.E.snoc (.inductive I)) (fun _ => True)
        (((P.E.snoc (.inductive I)).get (.there e.η)).block.params{e.us})
        ((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val f.isLt.le).map (.step .refl)){e.us} := by
      have h0 := ((hordTeleWF f.val f.isLt.le).map
        (Env.Prefix.step (entry := .inductive I) .refl)).instLevel (Q := fun _ => True) e.us fun _ => trivial
      have hblk : ((P.E.snoc (.inductive I)).get (.there e.η)).block = (P.E.get e.η).block.map (.step .refl) :=
        Entry.block_map (P.E.get e.η) (.step .refl)
      rw [hblk]; exact h0
    have hparWF : (P.E.snoc (.inductive I))[I.params.map (.step .refl)] ⊢ ok := by
      have h1 := (hIwf.params.map (Env.Prefix.step (entry := .inductive I) .refl)).appendCtxWF .nil
      simpa only [Env.Prefix.sigs, Ctx.map, Ctx.nil, Tele.map, Tele.nil_append] using h1
    have hsub : (P.E.snoc (.inductive I))[I.params.map (.step .refl)] ⊢ st.params ⊣
        (((P.E.snoc (.inductive I)).get (.there e.η)).block.params{e.us}) :=
      paramSubstWF_of_paramType (fun q => DefeqR.mono (fun _ _ _ => trivial) (nestedStates_paramsTyping P b syn bev a q))
    exact (htele.substitution hsub).appendCtxWF hparWF
  -- Extract the `.noRec` sort `u` of the RHS `Ctx.pi ...` from `hconv.right`!
  obtain ⟨u, hpi_nr⟩ := hconv.right
  -- Show `u` ≤ `I.level` (from `pred_inductive_ord_levelOK` and `e.level_eq`):
  have hu_le : ∀ ν, I.level.eval ν ≠ 0 → u.eval ν ≤ I.level.eval ν := by
    have hordTy : P.E[(P.E.get e.η).block.params ++ ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val f.isLt.le] ⊢
        (((P.E.get e.η).block.ctors e.sort c).ordinary f).type :
        .sort (((P.E.get e.η).block.ctors e.sort c).ordinary f).level := hordTyAll f
    have hordOK : (P.E.get e.η).block.LevelOK (((P.E.get e.η).block.ctors e.sort c).ordinary f).level :=
      pred_inductive_ord_levelOK P e.η e.sort c f
    -- Lift `hordTy` to `P.E.snoc (.inductive I)` and substitute `st.params`!
    have hordMap : (P.E.snoc (.inductive I))[
        ((((P.E.get e.η).block.params ++ ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val f.isLt.le).map (.step .refl)){e.us})] ⊢
        ((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map (.step .refl)){e.us} :
        .sort ((((P.E.get e.η).block.ctors e.sort c).ordinary f).level{e.us}) := by
      have h1 := (hordTy.map (Env.Prefix.step (entry := .inductive I) .refl)).instLevel e.us
      exact h1
    have hsub : (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢
        Subst.liftN st.params f.val ⊣
        ((((P.E.get e.η).block.params ++ ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val f.isLt.le).map (.step .refl)){e.us}) := by
      rw [Ctx.map_append, Ctx.instL_append]
      have htele : TeleWF (P.E.snoc (.inductive I)) (fun _ => True)
          (((P.E.get e.η).block.params.map (.step .refl)){e.us})
          ((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val f.isLt.le).map (.step .refl)){e.us} :=
        ((hordTeleWF f.val f.isLt.le).map
          (Env.Prefix.step (entry := .inductive I) .refl)).instLevel (Q := fun _ => True) e.us fun _ => trivial
      have hps : (P.E.snoc (.inductive I))[I.params.map (.step .refl)] ⊢ st.params ⊣
          (((P.E.get e.η).block.params.map (.step .refl)){e.us}) := by
        have h0 : (P.E.snoc (.inductive I))[I.params.map (.step .refl)] ⊢ st.params ⊣
            (((P.E.snoc (.inductive I)).get (.there e.η)).block.params{e.us}) :=
          paramSubstWF_of_paramType (fun q => DefeqR.mono (fun _ _ _ => trivial) (nestedStates_paramsTyping P b syn bev a q))
        have hblk : ((P.E.snoc (.inductive I)).get (.there e.η)).block = (P.E.get e.η).block.map (.step .refl) :=
          Entry.block_map (P.E.get e.η) (.step .refl)
        rw [hblk] at h0
        exact h0
      exact SubstWF.liftN htele hps
    have hlhsTy : (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢
        st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type :
        .sort ((((P.E.get e.η).block.ctors e.sort c).ordinary f).level{e.us}) :=
      hordMap.substitution hsub
    have hrhsTy : (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢
        Ctx.pi (NestedTarget.sortExpr (nestedStates P b syn bev) f.val arity target indices) (tele.map (.step .refl)) :
        .sort u := DefeqR.mono (fun _ _ _ => trivial) hpi_nr
    have hsortEq : (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢
        .sort ((((P.E.get e.η).block.ctors e.sort c).ordinary f).level{e.us}) ≡ .sort u typ := by
      have h1 := TypeEqR.mono (K₂ := .all) (fun _ _ _ => trivial) hconv
      have hsame : ∀ {A B : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val)} {lA lB},
          ((P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢ A ≡ B typ) →
          ((P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢ A : .sort lA) →
          ((P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢ B : .sort lB) →
          lA = lB := by
        intro A B lA lB hAB hA hB
        induction hAB using Relation.TransGen.trans_induction_on generalizing lA lB with
        | single h =>
          obtain ⟨w, hw⟩ := h
          have h1 := TypeEq.sort_inj hE' hΓ (Defeq.uniqTy hE' hΓ hA hw.left)
          have h2 := TypeEq.sort_inj hE' hΓ (Defeq.uniqTy hE' hΓ hw.right hB)
          exact h1.trans h2
        | trans h1 h2 ih1 ih2 =>
          obtain ⟨w, hw⟩ := TypeEq.right h1
          exact (ih1 hA hw).trans (ih2 hw hB)
      rw [hsame h1 hlhsTy hrhsTy]
      exact .ofDefEq .sortDF
    have hu_eq : u = (((P.E.get e.η).block.ctors e.sort c).ordinary f).level{e.us} :=
      (TypeEq.sort_inj hE' hΓ hsortEq).symm
    intro ν hnz
    rw [hu_eq, Level.eval_inst]
    have hev : ((P.E.get e.η).block.level).eval (fun k => (e.us k).eval ν) = I.level.eval ν := by
      change ((P.E.get e.η).block.level).eval (Level.eval ν ∘ e.us) = I.level.eval ν
      rw [← Level.eval_inst]
      change ((P.E.get e.η).block.level{e.us}).eval ν = bev.fe.level.eval ν
      rw [e.level_eq]
    have hok := hordOK (fun k => (e.us k).eval ν)
    simp only [Level.eval_imax, Nat.imax, hev, hnz, ↓reduceIte] at hok
    exact Nat.le_trans (Nat.le_max_left _ _) hok
  -- Show the inner target `NestedTarget.sortExpr` has `.all`-type `.sort I.level`:
  have hbodyTy : (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le ++ tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)] ⊢
      NestedTarget.sortExpr (nestedStates P b syn bev) f.val arity target indices : .sort I.level := by
    have hpeel : ∀ {m : Nat} (Δ : Ctx (P.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + f.val) m)
        (B : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels m) {w : Level ι.nlevels},
        ((P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le] ⊢ Δ.pi B : .sort w) →
        ∃ wB, (P.E.snoc (.inductive I))[st.ctorOrdCtx c f.val f.isLt.le ++ Δ] ⊢ B : .sort wB := by
      intro m Δ
      induction Δ with
      | nil => intro B w h; exact ⟨w, h⟩
      | snoc Δ' A ih =>
        intro B w h
        obtain ⟨wF, hF⟩ := ih (.forallE A B) h
        obtain ⟨_, l₂, _, hB, _⟩ := Defeq.forallE_ty_inv hF
        exact ⟨l₂, hB⟩
    obtain ⟨wB, hBw⟩ := hpeel (tele.map (.step .refl)) _ (DefeqR.mono (fun _ _ _ => trivial) hpi_nr)
    cases target with
    | inl s' =>
      obtain ⟨_, _, _, _, hsort⟩ := Defeq.ind_inv hBw
      have hlvl : ((P.E.snoc (.inductive I)).get .here).block.level{Level.param (ℓ := ι.nlevels)} = I.level := by
        simp [Env.get, Entry.map, Entry.block, Inductive.map]
      rw [hlvl] at hsort
      exact hsort.conv hBw
    | inr k' =>
      obtain ⟨_, _, _, _, hsort⟩ := Defeq.ind_inv hBw
      have hblk : ((P.E.snoc (.inductive I)).get (.there (bev.entry k').η)).block =
          (P.E.get (bev.entry k').η).block.map (.step .refl) :=
        Entry.block_map (P.E.get (bev.entry k').η) (.step .refl)
      have hlvl : ((P.E.snoc (.inductive I)).get (.there (nestedStates P b syn bev k').head)).block.level{(nestedStates P b syn bev k').levels} = I.level := by
        change ((P.E.snoc (.inductive I)).get (.there (bev.entry k').η)).block.level{(bev.entry k').us} = I.level
        rw [hblk]; exact (bev.entry k').level_eq
      rw [hlvl] at hsort
      exact hsort.conv hBw
  have htele := pi_tele_levels_noRec hE' hΓ (tele.map (.step .refl)) hpi_nr hbodyTy
  exact teleWFR_mono_pred htele fun v hv ν => by
    change Level.eval ν (v.imax I.level) ≤ Level.eval ν I.level
    simp only [Level.eval_imax, Nat.imax]
    split
    · omega
    · next hnz =>
      have h1 := hv ν hnz
      have h2 := hu_le ν hnz
      exact Nat.max_le.mpr ⟨Nat.le_trans h1 h2, Nat.le_refl _⟩

/-! ### 3. Origin tracking (`SpecOrigin`) and syntactic target key (`auxRecTargetKeyMatch`) -/

/-- `x'` is the registry's specialization of container-side expanded term `x`: literal at the
primary (`N`) and auxiliary (`.priv a₁`) heads a key is read from, up to level evaluation elsewhere.
No rule allows an `N`-const or `.priv`-const through `const`, forcing the head inversions below. -/
inductive SpecOrigin (N : List Name) (kLevels : List Name) (us : List ULevel)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat) (P_K : List Nat) (ps : List OpenTerm)
    {nK : Nat} (hitHead : Fin nK → Name) (hitLs : Fin nK → List ULevel)
    (hitPs : Fin nK → List OpenTerm) : OpenTerm → OpenTerm → Prop where
  | occ {n rest rest'} : n ∈ N →
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        ((OpenTermH.const (.name n) (kLevels.map .param)).apps (P_K.map .free ++ rest))
        ((OpenTermH.const (.name n) us).apps (ps ++ rest'))
  | priv {a₁ : Fin nK} {lsK rest rest'} :
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        ((OpenTermH.const (.priv a₁.val) lsK).apps (P_K.map .free ++ rest))
        ((OpenTermH.const (.name (hitHead a₁)) (hitLs a₁)).apps (hitPs a₁ ++ rest'))
  | param {x p} : θ x = some p →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.free x) p
  | free {x} : θ x = none →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.free x) (.free (fl x))
  | bound {i} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.bound i) (.bound i)
  | sort {l l'} : (∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.sort l) (.sort l')
  | const {hd ls ls'} : (∀ n ∈ N, hd ≠ .name n) → (∀ a, hd ≠ .priv a) →
      List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ls ls' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.const hd ls) (.const hd ls')
  | app {f f' a a'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs f f' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs a a' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.app f a) (.app f' a')
  | lam {t t' b b'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs t t' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.lam t b) (.lam t' b')
  | pi {t t' b b'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs t t' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.pi t b) (.pi t' b')
  | letE {t t' v v' b b'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs t t' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs v v' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs s s' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.proj o i s) (.proj o i s')
  | natLit {k} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.natLit k) (.natLit k)
  | strLit {s} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.strLit s) (.strLit s)

section SpecOriginStructural

variable {N kLevels : List Name} {us : List ULevel}
  {θ : Nat → Option OpenTerm} {fl : Nat → Nat} {P_K : List Nat} {ps : List OpenTerm}
  {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel}
  {hitPs : Fin nK → List OpenTerm}

theorem SpecOrigin.apps {f f' : OpenTerm} {xs xs' : List OpenTerm}
    (hf : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs f f')
    (hxs : List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) xs xs') :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (f.apps xs) (f'.apps xs') := by
  induction hxs generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

private theorem openTerm_mapVars_apps_cv (f : Nat → Nat → OpenTerm) (g : Nat → Nat → OpenTerm)
    (d : Nat) (h : OpenTerm) (xs : List OpenTerm) :
    (h.apps xs).mapVars f g d = (h.mapVars f g d).apps (xs.map (OpenTermH.mapVars f g d)) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (.app h x)

private theorem openTerm_mapVars_id_closed_cv {f : Nat → Nat → OpenTerm} {g : Nat → Nat → OpenTerm}
    (hf : ∀ d i, i < d → f d i = .bound i)
    (hg : ∀ d y, g d y = .free y) :
    ∀ {t : OpenTerm} (d : Nat), t.ClosedAt d → t.mapVars f g d = t
  | .bound i, d, hcl => hf d i hcl
  | .free y, d, _ => hg d y
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl
  | .app a b, d, ⟨ha, hb⟩ =>
    congrArg₂ OpenTermH.app (openTerm_mapVars_id_closed_cv hf hg d ha) (openTerm_mapVars_id_closed_cv hf hg d hb)
  | .lam t b, d, ⟨ht, hb⟩ =>
    congrArg₂ OpenTermH.lam (openTerm_mapVars_id_closed_cv hf hg d ht) (openTerm_mapVars_id_closed_cv hf hg (d + 1) hb)
  | .pi t b, d, ⟨ht, hb⟩ =>
    congrArg₂ OpenTermH.pi (openTerm_mapVars_id_closed_cv hf hg d ht) (openTerm_mapVars_id_closed_cv hf hg (d + 1) hb)
  | .letE t v b, d, ⟨ht, hv, hb⟩ => by
    simp only [OpenTermH.mapVars,
      openTerm_mapVars_id_closed_cv hf hg d ht,
      openTerm_mapVars_id_closed_cv hf hg d hv,
      openTerm_mapVars_id_closed_cv hf hg (d + 1) hb]
  | .proj _ _ s, d, hs =>
    congrArg (OpenTermH.proj _ _) (openTerm_mapVars_id_closed_cv hf hg d hs)

private theorem openTerm_closedAt_mono_cv {t : OpenTerm} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    (h : t.ClosedAt d₁) : t.ClosedAt d₂ := by
  induction t generalizing d₁ d₂ with
  | bound i => exact Nat.lt_of_lt_of_le h hle
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ih1 ih2 => exact ⟨ih1 hle h.1, ih2 hle h.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 hle h.1, ih2 (Nat.add_le_add_right hle 1) h.2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1 hle h.1, ih2 (Nat.add_le_add_right hle 1) h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 hle h.1, ih2 hle h.2.1, ih3 (Nat.add_le_add_right hle 1) h.2.2⟩
  | proj _ _ _ ih => exact ih hle h

private theorem openTerm_shift_apps_cv (n : Nat) (f : OpenTerm) (xs : List OpenTerm) :
    (f.apps xs).shift n = (f.shift n).apps (xs.map (OpenTermH.shift · n)) :=
  openTerm_mapVars_apps_cv _ _ 0 f xs

private theorem openTerm_substOne_apps_cv (v : OpenTerm) (d : Nat) (f : OpenTerm) (xs : List OpenTerm) :
    (f.apps xs).substOne v d = (f.substOne v d).apps (xs.map (OpenTermH.substOne · v d)) :=
  openTerm_mapVars_apps_cv _ _ d f xs

private theorem openTerm_shift_of_closedAt_cv {t : OpenTerm} (hcl : t.ClosedAt 0) (n : Nat) :
    t.shift n = t :=
  openTerm_mapVars_id_closed_cv (fun _ i hi => by simp [hi]) (fun _ _ => rfl) 0 hcl

private theorem openTerm_substOne_of_closedAt_cv {t : OpenTerm} (hcl : t.ClosedAt 0) (v : OpenTerm) (d : Nat) :
    t.substOne v d = t :=
  openTerm_mapVars_id_closed_cv (fun _ i hi => by simp [hi]) (fun _ _ => rfl) d
    (openTerm_closedAt_mono_cv (Nat.zero_le d) hcl)

private theorem sizeOf_le_apps_cv (f : OpenTerm) (xs : List OpenTerm) :
    sizeOf f ≤ sizeOf (f.apps xs) := by
  induction xs generalizing f with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h1 : sizeOf f < sizeOf (OpenTermH.app f x) := by simp; omega
    exact Nat.le_trans (Nat.le_of_lt h1) (ih (.app f x))

private theorem sizeOf_lt_apps_cv {f x : OpenTerm} {xs : List OpenTerm} (hx : x ∈ xs) :
    sizeOf x < sizeOf (f.apps xs) := by
  induction xs generalizing f with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · have h1 : sizeOf x < sizeOf (OpenTermH.app f x) := by simp
      exact Nat.lt_of_lt_of_le h1 (sizeOf_le_apps_cv (.app f x) ys)
    · exact ih hmem

private theorem list_forall₂_append_cv {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem specOrigin_shift_aux
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {x x' : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x') (d n : Nat) :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
      (x.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d)
      (x'.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d) := by
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ nm rest rest' hn hrest =>
    rw [openTerm_mapVars_apps_cv, openTerm_mapVars_apps_cv, List.map_append, List.map_append]
    have h1 : (P_K.map (OpenTermH.free (Hd := SessionHead))).map
        (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d) =
        P_K.map (OpenTermH.free (Hd := SessionHead)) := by
      simp [List.map_map, Function.comp_def, OpenTermH.mapVars]
    have h2 : ps.map
        (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d) = ps :=
      (List.map_congr_left fun p hp =>
        openTerm_mapVars_id_closed_cv (fun _ i hi => by simp [hi]) (fun _ _ => rfl) d
          (openTerm_closedAt_mono_cv (Nat.zero_le d) (hps p hp))).trans (List.map_id ps)
    rw [h1, h2]
    have hfa : ∀ {rs rs' : List OpenTerm},
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rs rs' →
        (∀ y ∈ rs, sizeOf y < sizeOf ((OpenTermH.const (.name nm) (kLevels.map .param)).apps (P_K.map .free ++ rest))) →
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs)
          (rs.map (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d))
          (rs'.map (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d)) := by
      intro rs rs' h0
      induction h0 with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (specOrigin_shift_aux hθ hps hhitPs hr d n)
          (ih fun y hy => hsz y (List.mem_cons_of_mem _ hy))
    exact .occ hn (hfa hrest fun y hy => sizeOf_lt_apps_cv (List.mem_append_right _ hy))
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ a₁ lsK rest rest' hrest =>
    rw [openTerm_mapVars_apps_cv, openTerm_mapVars_apps_cv, List.map_append, List.map_append]
    have h1 : (P_K.map (OpenTermH.free (Hd := SessionHead))).map
        (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d) =
        P_K.map (OpenTermH.free (Hd := SessionHead)) := by
      simp [List.map_map, Function.comp_def, OpenTermH.mapVars]
    have h2 : (hitPs a₁).map
        (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d) = hitPs a₁ :=
      (List.map_congr_left fun p hp =>
        openTerm_mapVars_id_closed_cv (fun _ i hi => by simp [hi]) (fun _ _ => rfl) d
          (openTerm_closedAt_mono_cv (Nat.zero_le d) (hhitPs a₁ p hp))).trans (List.map_id (hitPs a₁))
    rw [h1, h2]
    have hfa : ∀ {rs rs' : List OpenTerm},
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rs rs' →
        (∀ y ∈ rs, sizeOf y < sizeOf ((OpenTermH.const (.priv a₁.val) lsK).apps (P_K.map .free ++ rest))) →
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs)
          (rs.map (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d))
          (rs'.map (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ y => .free y) d)) := by
      intro rs rs' h0
      induction h0 with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (specOrigin_shift_aux hθ hps hhitPs hr d n)
          (ih fun y hy => hsz y (List.mem_cons_of_mem _ hy))
    exact .priv (hfa hrest fun y hy => sizeOf_lt_apps_cv (List.mem_append_right _ hy))
  | .param hx =>
    rw [openTerm_mapVars_id_closed_cv (fun _ i hi => by simp [hi]) (fun _ _ => rfl) d
      (openTerm_closedAt_mono_cv (Nat.zero_le d) (hθ _ _ hx))]
    exact .param hx
  | .free hx => exact .free hx
  | .bound => exact .bound
  | .sort hl => exact .sort hl
  | .const h1 h2 h3 => exact .const h1 h2 h3
  | .natLit => exact .natLit
  | .strLit => exact .strLit
  | .app hf ha =>
    exact .app (specOrigin_shift_aux hθ hps hhitPs hf d n) (specOrigin_shift_aux hθ hps hhitPs ha d n)
  | .lam ht hb =>
    exact .lam (specOrigin_shift_aux hθ hps hhitPs ht d n) (specOrigin_shift_aux hθ hps hhitPs hb (d + 1) n)
  | .pi ht hb =>
    exact .pi (specOrigin_shift_aux hθ hps hhitPs ht d n) (specOrigin_shift_aux hθ hps hhitPs hb (d + 1) n)
  | .letE ht hv hb =>
    exact .letE (specOrigin_shift_aux hθ hps hhitPs ht d n) (specOrigin_shift_aux hθ hps hhitPs hv d n)
      (specOrigin_shift_aux hθ hps hhitPs hb (d + 1) n)
  | .proj hs => exact .proj (specOrigin_shift_aux hθ hps hhitPs hs d n)
termination_by sizeOf x

theorem SpecOrigin.shift
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {x x' : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x') (n : Nat) :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (x.shift n) (x'.shift n) :=
  specOrigin_shift_aux hθ hps hhitPs h 0 n

theorem SpecOrigin.substOne
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {b b' v v' : OpenTerm} (d : Nat)
    (hb : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b')
    (hv : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs v v') :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (b.substOne v d) (b'.substOne v' d) := by
  match hb with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ nm rest rest' hn hrest =>
    rw [openTerm_substOne_apps_cv, openTerm_substOne_apps_cv, List.map_append, List.map_append]
    have h1 : (P_K.map OpenTermH.free).map (OpenTermH.substOne · v d) = P_K.map OpenTermH.free := by
      simp [List.map_map, Function.comp_def, OpenTermH.substOne, OpenTermH.mapVars]
    have h2 : ps.map (OpenTermH.substOne · v' d) = ps :=
      (List.map_congr_left fun p hp => openTerm_substOne_of_closedAt_cv (hps p hp) v' d).trans (List.map_id ps)
    rw [h1, h2]
    have hfa : ∀ {rs rs' : List OpenTerm},
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rs rs' →
        (∀ y ∈ rs, sizeOf y < sizeOf ((OpenTermH.const (.name nm) (kLevels.map .param)).apps (P_K.map .free ++ rest))) →
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs)
          (rs.map (OpenTermH.substOne · v d)) (rs'.map (OpenTermH.substOne · v' d)) := by
      intro rs rs' h0
      induction h0 with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (SpecOrigin.substOne hθ hps hhitPs d hr hv)
          (ih fun y hy => hsz y (List.mem_cons_of_mem _ hy))
    exact .occ hn (hfa hrest fun y hy => sizeOf_lt_apps_cv (List.mem_append_right _ hy))
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ a₁ lsK rest rest' hrest =>
    rw [openTerm_substOne_apps_cv, openTerm_substOne_apps_cv, List.map_append, List.map_append]
    have h1 : (P_K.map OpenTermH.free).map (OpenTermH.substOne · v d) = P_K.map OpenTermH.free := by
      simp [List.map_map, Function.comp_def, OpenTermH.substOne, OpenTermH.mapVars]
    have h2 : (hitPs a₁).map (OpenTermH.substOne · v' d) = hitPs a₁ :=
      (List.map_congr_left fun p hp => openTerm_substOne_of_closedAt_cv (hhitPs a₁ p hp) v' d).trans (List.map_id (hitPs a₁))
    rw [h1, h2]
    have hfa : ∀ {rs rs' : List OpenTerm},
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rs rs' →
        (∀ y ∈ rs, sizeOf y < sizeOf ((OpenTermH.const (.priv a₁.val) lsK).apps (P_K.map .free ++ rest))) →
        List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs)
          (rs.map (OpenTermH.substOne · v d)) (rs'.map (OpenTermH.substOne · v' d)) := by
      intro rs rs' h0
      induction h0 with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (SpecOrigin.substOne hθ hps hhitPs d hr hv)
          (ih fun y hy => hsz y (List.mem_cons_of_mem _ hy))
    exact .priv (hfa hrest fun y hy => sizeOf_lt_apps_cv (List.mem_append_right _ hy))
  | .param hx =>
    rw [openTerm_substOne_of_closedAt_cv (hθ _ _ hx) v' d]
    exact .param hx
  | .free hx => exact .free hx
  | .bound =>
    dsimp only [OpenTermH.substOne, OpenTermH.mapVars]
    split
    · exact .bound
    · split
      · exact SpecOrigin.shift hθ hps hhitPs hv d
      · exact .bound
  | .sort hl => exact .sort hl
  | .const h1 h2 h3 => exact .const h1 h2 h3
  | .natLit => exact .natLit
  | .strLit => exact .strLit
  | .app hf ha =>
    exact .app (SpecOrigin.substOne hθ hps hhitPs d hf hv) (SpecOrigin.substOne hθ hps hhitPs d ha hv)
  | .lam ht hb' =>
    exact .lam (SpecOrigin.substOne hθ hps hhitPs d ht hv) (SpecOrigin.substOne hθ hps hhitPs (d + 1) hb' hv)
  | .pi ht hb' =>
    exact .pi (SpecOrigin.substOne hθ hps hhitPs d ht hv) (SpecOrigin.substOne hθ hps hhitPs (d + 1) hb' hv)
  | .letE ht hv0 hb' =>
    exact .letE (SpecOrigin.substOne hθ hps hhitPs d ht hv) (SpecOrigin.substOne hθ hps hhitPs d hv0 hv)
      (SpecOrigin.substOne hθ hps hhitPs (d + 1) hb' hv)
  | .proj hs => exact .proj (SpecOrigin.substOne hθ hps hhitPs d hs hv)
termination_by sizeOf b

private theorem openTermH_spine_apps_nonApp_cv {Hd : Type} {f : OpenTermH Hd}
    (h : ∀ g a, f ≠ .app g a) (xs : List (OpenTermH Hd)) :
    (f.apps xs).spine = (f, xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    cases f with
    | app g a => exact absurd rfl (h g a)
    | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _
    | natLit _ | strLit _ => rfl
  | append_singleton xs x ih =>
    have happ : f.apps (xs ++ [x]) = (f.apps xs).app x := by
      unfold OpenTermH.apps; rw [List.foldl_append]; rfl
    rw [happ]; simp only [OpenTermH.spine, ih]

theorem SpecOrigin.head_occ {x x' : OpenTerm} {n : Name} {ws : List ULevel} {args : List OpenTerm}
    (hn : n ∈ N)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.const (.name n) ws, args)) :
    ∃ rest rest', ws = kLevels.map .param ∧ args = P_K.map .free ++ rest ∧
      x'.spine = (.const (.name n) us, ps ++ rest') ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest' := by
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ n₀ rest rest' hn₀ hrest =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd hargs
    injection hhd with hsh hws
    injection hsh with hnEq
    subst hnEq; subst hws; subst hargs
    refine ⟨rest, rest', rfl, rfl, ?_, hrest⟩
    exact openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc) _
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp
    cases hsp
  | .const hnotN _ _ =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd _
    injection hhd with hsh _
    exact absurd hsh (hnotN n hn)
  | @SpecOrigin.app _ _ _ _ _ _ _ _ _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨rest, rest', hws, hargs', hspF', hfa⟩ := SpecOrigin.head_occ hn hf hspF
      refine ⟨rest ++ [a], rest' ++ [a'], hws, by rw [hargs', List.append_assoc], ?_,
        list_forall₂_append_cv hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspF', List.append_assoc]
  | .param _ | .free _ | .bound | .sort _ | .natLit | .strLit | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; cases hsp
termination_by sizeOf x

theorem SpecOrigin.head_priv {x x' : OpenTerm} {a₁ : Fin nK} {lsK : List ULevel} {args : List OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.const (.priv a₁.val) lsK, args)) :
    ∃ rest rest', args = P_K.map .free ++ rest ∧
      x'.spine = (.const (.name (hitHead a₁)) (hitLs a₁), hitPs a₁ ++ rest') ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest' := by
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp
    cases hsp
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ a₀ ls₀ rest rest' hrest =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd hargs
    injection hhd with hsh _
    injection hsh with haEq
    have ha : a₀ = a₁ := Fin.ext haEq
    subst ha; subst hargs
    refine ⟨rest, rest', rfl, ?_, hrest⟩
    exact openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc) _
  | .const _ hnotP _ =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd _
    injection hhd with hsh _
    exact absurd hsh (hnotP a₁.val)
  | @SpecOrigin.app _ _ _ _ _ _ _ _ _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨rest, rest', hargs', hspF', hfa⟩ := SpecOrigin.head_priv hf hspF
      refine ⟨rest ++ [a], rest' ++ [a'], by rw [hargs', List.append_assoc], ?_,
        list_forall₂_append_cv hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspF', List.append_assoc]
  | .param _ | .free _ | .bound | .sort _ | .natLit | .strLit | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; cases hsp
termination_by sizeOf x

private theorem specOrigin_spine_lam {x x' A b : OpenTerm} {args : List OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.lam A b, args)) :
    ∃ A' b' args', x'.spine = (.lam A' b', args') ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) args args' := by
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp; cases hsp
  | .lam ht hb =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with h1 h2; subst h1; subst h2; subst hargs
    exact ⟨_, _, [], rfl, ht, hb, .nil⟩
  | @SpecOrigin.app _ _ _ _ _ _ _ _ _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs; subst hhd; subst hargs
      obtain ⟨A', b', args₂, hsp', hA, hb, hfa⟩ := specOrigin_spine_lam hf hspF
      refine ⟨A', b', args₂ ++ [a'], ?_, hA, hb, list_forall₂_append_cv hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hsp']
  | .param _ | .free _ | .bound | .sort _ | .const _ _ _ | .natLit | .strLit | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; cases hsp
termination_by sizeOf x

private theorem specOrigin_spine_letE {x x' A v b : OpenTerm} {args : List OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.letE A v b, args)) :
    ∃ A' v' b' args', x'.spine = (.letE A' v' b', args') ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs v v' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) args args' := by
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp; cases hsp
  | .letE ht hv hb =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with h1 h2 h3; subst h1; subst h2; subst h3; subst hargs
    exact ⟨_, _, _, [], rfl, ht, hv, hb, .nil⟩
  | @SpecOrigin.app _ _ _ _ _ _ _ _ _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs; subst hhd; subst hargs
      obtain ⟨A', v', b', args₂, hsp', hA, hv, hb, hfa⟩ := specOrigin_spine_letE hf hspF
      refine ⟨A', v', b', args₂ ++ [a'], ?_, hA, hv, hb, list_forall₂_append_cv hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hsp']
  | .param _ | .free _ | .bound | .sort _ | .const _ _ _ | .natLit | .strLit | .lam _ _ | .pi _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; cases hsp
termination_by sizeOf x

private theorem specOrigin_spine_const_nonN {x x' : OpenTerm} {nm : Name} {ws : List ULevel}
    {args : List OpenTerm} (hnotN : nm ∉ N)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.const (.name nm) ws, args)) :
    ∃ ws' args', x'.spine = (.const (.name nm) ws', args') ∧
      List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ws ws' ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) args args' := by
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ n₀ _ _ hn₀ _ =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _
    injection hhd with hsh _
    injection hsh with hnEq
    exact absurd (hnEq ▸ hn₀) hnotN
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [openTermH_spine_apps_nonApp_cv (fun _ _ hc => by cases hc)] at hsp; cases hsp
  | .const _ _ hls =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hsh hws; subst hsh; subst hws; subst hargs
    exact ⟨_, [], rfl, hls, .nil⟩
  | @SpecOrigin.app _ _ _ _ _ _ _ _ _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs; subst hhd; subst hargs
      obtain ⟨ws', args₂, hsp', hls, hfa⟩ := specOrigin_spine_const_nonN hnotN hf hspF
      refine ⟨ws', args₂ ++ [a'], ?_, hls, list_forall₂_append_cv hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hsp']
  | .param _ | .free _ | .bound | .sort _ | .natLit | .strLit | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; cases hsp
termination_by sizeOf x

private theorem ulevel_subst_eval_congr_cv {rParams kLevels : List Name} {us ws ws' : List ULevel}
    (hlen : ws.length = rParams.length)
    (hws : List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ws ws')
    {l : ULevel} (hl : l.ParamsIn rParams) (φ : Name → Nat) :
    ((l.subst rParams ws).subst kLevels us).eval φ = (l.subst rParams ws').eval φ := by
  induction l with
  | zero => rfl
  | succ a ih => exact congrArg (· + 1) (ih hl)
  | max a b iha ihb => exact congrArg₂ Nat.max (iha hl.1) (ihb hl.2)
  | imax a b iha ihb =>
    simp only [ULevel.subst, ULevel.eval]
    rw [iha hl.1, ihb hl.2]
  | param nm =>
    simp only [ULevel.subst]
    cases hidx : rParams.idxOf? nm with
    | none => exact absurd hl (List.idxOf?_eq_none_iff.mp hidx)
    | some i =>
      have hi : i < rParams.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hi1 : i < ws.length := by omega
      have hi2 : i < ws'.length := by have := hws.length_eq; omega
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
      exact (List.forall₂_iff_get.mp hws).2 i hi1 hi2 φ

private theorem specOrigin_term_substLevels {rParams : List Name} {ws ws' : List ULevel}
    (hlen : ws.length = rParams.length)
    (hws : List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ws ws')
    (v : Term) (hlvl : Term.LevelsIn rParams v)
    (hnoF : ∀ z, v.toOpen.freeIn z = false)
    (hnoN : OpenTerm.mentions (N.map SessionHead.name) v.toOpen = false) :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
      (v.toOpen.substLevels rParams ws) (v.toOpen.substLevels rParams ws') := by
  induction v with
  | bound i => exact .bound
  | free z =>
    have h := hnoF z; simp [Term.toOpen, OpenTermH.freeIn] at h
  | sort l =>
    exact .sort (ulevel_subst_eval_congr_cv hlen hws hlvl)
  | const nm ls =>
    refine .const ?_ (fun _ hc => by cases hc) ?_
    · intro n₀ hn₀ heq
      injection heq with hnm; subst hnm
      simp only [Term.toOpen, OpenTerm.mentions] at hnoN
      have hmem : SessionHead.name nm ∈ N.map SessionHead.name := List.mem_map.mpr ⟨nm, hn₀, rfl⟩
      have htrue : (N.map SessionHead.name).contains (SessionHead.name nm) = true :=
        List.contains_iff_mem.mpr hmem
      rw [htrue] at hnoN; cases hnoN
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h1 h2 φ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map]
      exact ulevel_subst_eval_congr_cv hlen hws (hlvl _ (List.getElem_mem (by simp at h1; exact h1))) φ
  | natLit k => exact .natLit
  | strLit s => exact .strLit
  | app f a ihf iha =>
    have ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.mp hnoN
    exact .app (ihf hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).1) hn1)
      (iha hlvl.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hn2)
  | lam t b iht ihb =>
    have ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.mp hnoN
    exact .lam (iht hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).1) hn1)
      (ihb hlvl.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hn2)
  | pi t b iht ihb =>
    have ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.mp hnoN
    exact .pi (iht hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).1) hn1)
      (ihb hlvl.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hn2)
  | letE t v b iht ihv ihb =>
    have ⟨hn12, hn3⟩ := Bool.or_eq_false_iff.mp hnoN
    have ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.mp hn12
    exact .letE
      (iht hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hnoF z)).1).1) hn1)
      (ihv hlvl.2.1 (fun z => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hnoF z)).1).2) hn2)
      (ihb hlvl.2.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hn3)
  | proj o i s ihs =>
    have ⟨_, hn2⟩ := Bool.or_eq_false_iff.mp hnoN
    exact .proj (ihs hlvl hnoF hn2)

theorem SpecOrigin.step {rows₀ : List Row}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.name ∉ N ∧ r.params.Nodup ∧ Term.LevelsIn r.params v ∧
      (∀ z, v.toOpen.freeIn z = false) ∧
      OpenTerm.mentions (N.map SessionHead.name) v.toOpen = false)
    {x x' y : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hstep : ExposeStepCanon rows₀ x y) :
    ∃ y', ExposeStepCanon rows₀ x' y' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs y y' := by
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨nm, ws, rest, r, v, hints, hsp, hr, hnm, hk, hu, hp, hlen, rfl⟩
  · obtain ⟨A', b', args', hsp', _, hb, hargs⟩ := specOrigin_spine_lam h hsp
    cases hargs with
    | cons hv hrest =>
      rename_i v' rest'
      exact ⟨(b'.substOne v' 0).apps rest', Or.inl ⟨A', b', v', rest', hsp', rfl⟩,
        SpecOrigin.apps (SpecOrigin.substOne hθ hps hhitPs 0 hb hv) hrest⟩
  · obtain ⟨A', v', b', rest', hsp', _, hv, hb, hrest⟩ := specOrigin_spine_letE h hsp
    exact ⟨(b'.substOne v' 0).apps rest', Or.inr (Or.inl ⟨A', v', b', rest', hsp', rfl⟩),
      SpecOrigin.apps (SpecOrigin.substOne hθ hps hhitPs 0 hb hv) hrest⟩
  · obtain ⟨hnotN, _, hlvl, hnoF, hnoN⟩ := hrows r hr v hints hk hu hp
    rw [hnm] at hnotN
    obtain ⟨ws', rest', hsp', hws, hrest⟩ := specOrigin_spine_const_nonN hnotN h hsp
    have hlen' : ws'.length = r.params.length := by have := hws.length_eq; omega
    refine ⟨(v.toOpen.substLevels r.params ws').apps rest',
      Or.inr (Or.inr ⟨nm, ws', rest', r, v, hints, hsp', hr, hnm, hk, hu, hp, hlen', rfl⟩),
      SpecOrigin.apps (specOrigin_term_substLevels hlen hws v hlvl hnoF hnoN) hrest⟩

private theorem specOrigin_peel_aux
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {x x' A B : OpenTerm} {i : Nat} (hi : θ i = none)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hx : x = .pi A B) :
    ∃ A' B', x' = .pi A' B' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        (B.substOne (.free i) 0) (B'.substOne (.free (fl i)) 0) := by
  cases h with
  | @occ n₀ rest _ _ _ =>
    have hsp := openTermH_spine_apps_nonApp_cv (f := OpenTermH.const (.name n₀) (kLevels.map .param))
      (fun _ _ hc => by cases hc) (P_K.map .free ++ rest)
    rw [hx] at hsp; cases hsp
  | @priv a₁ lsK rest _ _ =>
    have hsp := openTermH_spine_apps_nonApp_cv (f := OpenTermH.const (.priv a₁.val) lsK)
      (fun _ _ hc => by cases hc) (P_K.map .free ++ rest)
    rw [hx] at hsp; cases hsp
  | pi hA hB =>
    injection hx with h1 h2; subst h1; subst h2
    exact ⟨_, _, rfl, hA, SpecOrigin.substOne hθ hps hhitPs 0 hB (.free hi)⟩
  | param _ | free _ | bound | sort _ | const _ _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ | natLit | strLit =>
    cases hx

theorem SpecOrigin.peel
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {A B x' : OpenTerm} {i : Nat} (hi : θ i = none)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.pi A B) x') :
    ∃ A' B', x' = .pi A' B' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        (B.substOne (.free i) 0) (B'.substOne (.free (fl i)) 0) :=
  specOrigin_peel_aux hθ hps hhitPs hi h rfl

end SpecOriginStructural

/-- Expected registry key predicate for the target entry `k'` of a native recursive field `r_f`
of container constructor `(a, c)`, over the container's installing step `inst`. -/
def auxRecTargetKeyMatch (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r_f : Fin (((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields))
    (inst : Installed P (bev.entry a).η)
    (key' : AuxKeyAt SessionHead Name) : Prop :=
  let key := (syn.registry[a]).key
  match ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget r_f with
  | .inl s' =>
      key'.containerOcc = (inst.b.types[s'.cast (congrArg IndSig.nsorts inst.sig_eq.symm)]).sig.name ∧
      key'.containerSort = s'.val ∧
      key'.rawLevels = key.rawLevels ∧
      key'.abstractedParams = key.abstractedParams
  | .inr a₁ =>
      let tk := (inst.syn.registry[a₁.cast (congrArg IndSig.nnested inst.sig_eq.symm)]).key
      key'.containerOcc = tk.containerOcc ∧
      key'.containerSort = tk.containerSort ∧
      (∃ ls', tk.rawLevels.mapM
          (fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1)) = some ls' ∧
        key'.rawLevels = ls') ∧
      (∃ ps', tk.abstractedParams.mapM (fun q =>
          (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
            (DExpr.instTerms key.abstractedParams 0)) = some ps' ∧
        key'.abstractedParams = ps')

/-! #### `specOrigin_hitData` (totality of specialized key data) -/

private theorem univCopy_isSome {ps : List Name} {ls : List RawUniv} (hlen : ps.length ≤ ls.length) :
    ∀ u : RawUniv, ∃ p, univCopy ps ls u = some p
  | .zero => ⟨(.zero, false), rfl⟩
  | .param p => by
    unfold univCopy
    cases hi : ps.idxOf? p with
    | none => exact ⟨(.param p, false), rfl⟩
    | some i =>
      have hlt : i < ps.length := (List.idxOf?_eq_some_iff.mp hi).1
      exact ⟨(ls[i]'(by omega), true), by dsimp only; rw [List.getElem?_eq_getElem (by omega)]; rfl⟩
  | .succ a => by
    obtain ⟨⟨a', ra⟩, ha⟩ := univCopy_isSome hlen a
    exact ⟨if ra then (a'.succ, true) else (a.succ, false), by simp only [univCopy, ha, Option.map_some]⟩
  | .max a b => by
    obtain ⟨⟨a', ra⟩, ha⟩ := univCopy_isSome hlen a
    obtain ⟨⟨b', rb⟩, hb⟩ := univCopy_isSome hlen b
    exact ⟨if ra || rb then (univMkMax a' b', true) else (a.max b, false),
      by simp only [univCopy, ha, hb, Option.bind_some, Option.map_some]⟩
  | .imax a b => by
    obtain ⟨⟨a', ra⟩, ha⟩ := univCopy_isSome hlen a
    obtain ⟨⟨b', rb⟩, hb⟩ := univCopy_isSome hlen b
    exact ⟨if ra || rb then (univMkImax a' b', true) else (a.imax b, false),
      by simp only [univCopy, ha, hb, Option.bind_some, Option.map_some]⟩

private theorem list_mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y) → ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := list_mapM_isSome (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp only [List.mapM_cons, hy, hys, bind, Option.bind_some, pure]⟩

private theorem copyLevels_isSome {Hd : Type} {ps : List Name} {ls : List RawUniv}
    (hlen : ps.length ≤ ls.length) :
    ∀ d : DExpr Hd, ∃ d', DExpr.copyLevels ps ls d = some d'
  | .bound i => ⟨.bound i, rfl⟩
  | .sort u => by
    obtain ⟨⟨u', _⟩, hu⟩ := univCopy_isSome hlen u
    exact ⟨.sort u', by simp only [DExpr.copyLevels, hu, Option.map_some]⟩
  | .const hd us => by
    obtain ⟨us', hus⟩ := list_mapM_isSome (f := fun u => (univCopy ps ls u).map (·.1))
      (xs := us) (fun u _ => by
        obtain ⟨p, hp⟩ := univCopy_isSome hlen u
        exact ⟨p.1, by simp only [hp, Option.map_some]⟩)
    exact ⟨.const hd us', by simp only [DExpr.copyLevels, hus, Option.map_some]⟩
  | .app f a => by
    obtain ⟨f', hf⟩ := copyLevels_isSome hlen f
    obtain ⟨a', ha⟩ := copyLevels_isSome hlen a
    exact ⟨.app f' a', by simp only [DExpr.copyLevels, hf, ha, bind, Option.bind_some]⟩
  | .lam t b => by
    obtain ⟨t', ht⟩ := copyLevels_isSome hlen t
    obtain ⟨b', hb⟩ := copyLevels_isSome hlen b
    exact ⟨.lam t' b', by simp only [DExpr.copyLevels, ht, hb, bind, Option.bind_some]⟩
  | .pi t b => by
    obtain ⟨t', ht⟩ := copyLevels_isSome hlen t
    obtain ⟨b', hb⟩ := copyLevels_isSome hlen b
    exact ⟨.pi t' b', by simp only [DExpr.copyLevels, ht, hb, bind, Option.bind_some]⟩
  | .letE t v b => by
    obtain ⟨t', ht⟩ := copyLevels_isSome hlen t
    obtain ⟨v', hv⟩ := copyLevels_isSome hlen v
    obtain ⟨b', hb⟩ := copyLevels_isSome hlen b
    exact ⟨.letE t' v' b', by simp only [DExpr.copyLevels, ht, hv, hb, bind, Option.bind_some]⟩
  | .proj o i s => by
    obtain ⟨s', hs⟩ := copyLevels_isSome hlen s
    exact ⟨.proj o i s', by simp only [DExpr.copyLevels, hs, Option.map_some]⟩
  | .natLit n => ⟨.natLit n, rfl⟩
  | .strLit s => ⟨.strLit s, rfl⟩

/-- Totality of the specialized key data for every auxiliary entry `a₁` of container `inst`. -/
theorem specOrigin_hitData {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η)
    (a₁ : Fin inst.syn.registry.length) :
    let key := (syn.registry[a]).key
    let tk := (inst.syn.registry[a₁]).key
    ∃ (ls' : List RawUniv) (ps' : List (DExpr SessionHead)),
      tk.rawLevels.mapM (fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1)) = some ls' ∧
      tk.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
          (DExpr.instTerms key.abstractedParams 0)) = some ps' := by
  intro key tk
  have hlen : inst.syn.universes.length ≤ key.rawLevels.length := by
    have h1 : key.rawLevels.length = (bev.entry a).J.nlevels := by
      have h := (bev.reads.2.2.2.2.2.1 a).2.1.1
      simpa [key, List.length_map] using h
    have h2 : inst.syn.universes.length = (bev.entry a).J.nlevels := by
      have h := congrArg IndSig.nlevels inst.sig_eq
      exact h
    omega
  obtain ⟨ls', hls'⟩ := list_mapM_isSome
    (f := fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1))
    (xs := tk.rawLevels) (fun u _ => by
      obtain ⟨p, hp⟩ := univCopy_isSome hlen u
      exact ⟨p.1, by simp only [hp, Option.map_some]⟩)
  obtain ⟨ps', hps'⟩ := list_mapM_isSome
    (f := fun q => (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
      (DExpr.instTerms key.abstractedParams 0))
    (xs := tk.abstractedParams) (fun q _ => by
      obtain ⟨q', hq'⟩ := copyLevels_isSome hlen q
      exact ⟨DExpr.instTerms key.abstractedParams 0 q', by simp only [hq', Option.map_some]⟩)
  exact ⟨ls', ps', hls', hps'⟩

/-! ### 4. Ordinary prefix alignment (`ordCut`, `nonChildBefore`, `ordBefore_ordCut`, `ordToDefAuxRen`, `ordBefore_wrRec`, `ordToDefAuxRen_avoids`) -/

private theorem exit_isRec_iff {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (j : Fin (memberCountT b syn.registry))
    (c : Fin (ctorsOfT syn.outss j.val)) (g : Fin (syn.fields j c).length) :
    let gc : Fin (bev.ctor j c).nf := ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩
    ((bev.ctor j c).isRec gc = true ↔ ∃ t idx, syn.exits j c g = .recursive t idx) ∧
    ((bev.ctor j c).isRec gc = false ↔ syn.exits j c g = .ordinary) := by
  intro gc
  have hex := bev.reads.2.2.1 j c g
  dsimp only at hex
  cases h1 : syn.exits j c g with
  | ordinary =>
    cases h2 : (bev.ctor j c).exit gc with
    | ordinary _ _ =>
      simp [CtorEv.isRec, h2]
    | recursive _ _ _ _ _ _ =>
      rw [h1, h2] at hex; exact False.elim hex
  | recursive t idx =>
    cases h2 : (bev.ctor j c).exit gc with
    | ordinary _ _ =>
      rw [h1, h2] at hex; exact False.elim hex
    | recursive _ _ _ _ _ _ =>
      simp [CtorEv.isRec, h2]

private theorem ev_isRec_evPos_eq_auxIsChild {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec (evPos bev a c f) =
      auxIsChild P b syn bev a c f := by
  have ⟨ht, hf⟩ := exit_isRec_iff bev (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) (wr bev a c f)
  unfold auxIsChild
  cases h : syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) (wr bev a c f) with
  | ordinary => exact hf.mpr h
  | recursive t idx => exact ht.mpr ⟨t, idx, h⟩

private theorem wr_strictMono {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (inst : Installed P (bev.entry a).η)
    {f₁ f₂ : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields}
    (h : f₁.val < f₂.val) :
    (wr bev a c f₁).val < (wr bev a c f₂).val := by
  have hm := inst.perm_ord_mono (bev.entryDecor_eq a) (bev.entry a).sort c f₁ f₂ h
  simpa only [wr, Fin.val_cast] using hm

private theorem wr_ne_wrRec {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    (wr bev a c fd).val ≠ (wrRec bev a c r_f).val := by
  intro heq
  let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
  let p1 : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c) :=
    ⟨fd.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
  let p2 : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c) :=
    ⟨((bev.entry a).J.ctors (bev.entry a).sort c).nfields + r_f.val,
      by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
  have hfin : perm.toLean p1 = perm.toLean p2 := Fin.ext (by simpa [wr, wrRec, perm, p1, p2] using heq)
  have h1 := congrArg perm.toMeta hfin
  rw [perm.right_inv, perm.right_inv] at h1
  have hval := congrArg Fin.val h1
  dsimp [p1, p2] at hval
  omega

private theorem wr_or_wrRec {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf) :
    (∃ fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields, (wr bev a c fd).val = g.val) ∨
    (∃ r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields, (wrRec bev a c r_f).val = g.val) := by
  let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
  let g' : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c) :=
    g.cast (bev.dims_aux_nf a c)
  let pos := perm.toMeta g'
  have hrt : (perm.toLean pos).val = g.val := by
    have h := perm.left_inv g'
    simpa [pos, g'] using congrArg Fin.val h
  by_cases hlt : pos.val < ((bev.entry a).J.ctors (bev.entry a).sort c).nfields
  · exact Or.inl ⟨⟨pos.val, hlt⟩, by simpa [wr, perm, Fin.val_cast] using hrt⟩
  · have hposLt : pos.val < ((bev.entry a).J.ctors (bev.entry a).sort c).nfields +
        ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields := by
      simpa [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] using pos.isLt
    refine Or.inr ⟨⟨pos.val - ((bev.entry a).J.ctors (bev.entry a).sort c).nfields, by omega⟩, ?_⟩
    have hsub : ((bev.entry a).J.ctors (bev.entry a).sort c).nfields +
        (pos.val - ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) = pos.val := by omega
    have hfin : (⟨((bev.entry a).J.ctors (bev.entry a).sort c).nfields +
        (pos.val - ((bev.entry a).J.ctors (bev.entry a).sort c).nfields),
        by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ :
        Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)) = pos := Fin.ext hsub
    simpa [wrRec, perm, Fin.val_cast, hfin] using hrt

private theorem list_eq_of_pairwise_lt_iff :
    ∀ {l₁ l₂ : List Nat},
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hiff => absurd ((hiff b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, hiff => absurd ((hiff a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: as, b :: bs, hp1, hp2, hiff => by
    rw [List.pairwise_cons] at hp1 hp2
    have ha : a = b ∨ a ∈ bs := List.mem_cons.mp ((hiff a).mp (List.mem_cons_self ..))
    have hb : b = a ∨ b ∈ as := List.mem_cons.mp ((hiff b).mpr (List.mem_cons_self ..))
    have hab : a = b := by
      rcases ha with rfl | ha'
      · rfl
      · rcases hb with rfl | hb'
        · rfl
        · have h1 := hp2.1 a ha'
          have h2 := hp1.1 b hb'
          omega
    subst hab
    refine congrArg (a :: ·) (list_eq_of_pairwise_lt_iff hp1.2 hp2.2 fun x => ?_)
    constructor
    · intro hx
      have hne : a ≠ x := Nat.ne_of_lt (hp1.1 x hx)
      rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd rfl hne
      · exact hx'
    · intro hx
      have hne : a ≠ x := Nat.ne_of_lt (hp2.1 x hx)
      rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd rfl hne
      · exact hx'

/-- Cut position in written-field indices corresponding to ordinary positional prefix `k`. -/
def ordCut {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (_hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) : Nat :=
  if h : k < ((bev.entry a).J.ctors (bev.entry a).sort c).nfields then (wr bev a c ⟨k, h⟩).val
  else (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf

theorem ordCut_le_nf {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    ordCut bev a c k hk ≤ (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf := by
  unfold ordCut
  split
  · next h =>
    exact Nat.le_of_lt (by rw [bev.dims_ctor]; exact (wr bev a c ⟨k, h⟩).isLt)
  · exact Nat.le_refl _

/-- Non-child ordinary positional fields strictly before `k`, in positional order. -/
def nonChildBefore {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) : List (Fin k) :=
  (List.finRange k).filter fun f' => !auxIsChild P b syn bev a c (f'.castLE hk)

private theorem pairwise_finRange_lt_cv (n : Nat) :
    (List.finRange n).Pairwise (fun x y : Fin n => x.val < y.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

/-- Under `hrec` (every native recursive field exits recursively), the ordinary-exit written fields
before `ordCut k` are the non-child ordinary fields before `k`, in order. -/
private theorem ordBefore_ordCut_of_rec {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (inst : Installed P (bev.entry a).η)
    (hrec : ∀ r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields,
      ∃ k' idx_b, syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
        (wrRec bev a c r_f) = .recursive (.inr k') idx_b)
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
      (ordCut bev a c k hk)).map (·.val) =
      (nonChildBefore bev a c k hk).map fun f' => (wr bev a c (f'.castLE hk)).val := by
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  apply list_eq_of_pairwise_lt_iff
  · have h1 : (ev.ordBefore (ordCut bev a c k hk)).Pairwise (fun x y => x.val < y.val) :=
      (pairwise_finRange_lt_cv ev.nf).filter _
    exact List.pairwise_map.mpr h1
  · have h1 : (nonChildBefore bev a c k hk).Pairwise (fun x y : Fin k => x.val < y.val) :=
      (pairwise_finRange_lt_cv k).filter _
    exact List.pairwise_map.mpr (h1.imp fun h => wr_strictMono bev a c inst h)
  · intro x
    constructor
    · intro hx
      rw [List.mem_map] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      simp only [CtorEv.ordBefore, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
      obtain ⟨hgLt, hgNotRec⟩ := hg
      rcases wr_or_wrRec bev a c g with ⟨fd, hfd⟩ | ⟨r_f, hrf⟩
      · have hfdLt : fd.val < k := by
          unfold ordCut at hgLt
          split at hgLt
          · next hlt =>
            by_contra hge
            have hle : k ≤ fd.val := Nat.le_of_not_lt hge
            rcases Nat.eq_or_lt_of_le hle with hEq | hStrict
            · have hfdEq : fd = ⟨k, hlt⟩ := Fin.ext hEq.symm
              rw [hfdEq] at hfd; omega
            · have hmono := wr_strictMono bev a c inst (f₁ := ⟨k, hlt⟩) (f₂ := fd) hStrict
              omega
          · next hge => omega
        have hnotChild : auxIsChild P b syn bev a c fd = false := by
          rw [← ev_isRec_evPos_eq_auxIsChild bev a c fd]
          have hposEq : evPos bev a c fd = g := Fin.ext hfd
          rw [hposEq]; exact hgNotRec
        rw [List.mem_map]
        refine ⟨⟨fd.val, hfdLt⟩, ?_, by simpa [Fin.castLE] using hfd⟩
        simp only [nonChildBefore, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true']
        exact hnotChild
      · obtain ⟨k', idx_b, hrx⟩ := hrec r_f
        have hrecTrue := (exit_isRec_iff bev (Fin.natAdd b.types.length a)
          (c.cast (bev.dims_aux_ctors a)) (wrRec bev a c r_f)).1.mpr ⟨.inr k', idx_b, hrx⟩
        have hgEq : (⟨(wrRec bev a c r_f).val, by rw [bev.dims_ctor]; exact (wrRec bev a c r_f).isLt⟩ : Fin ev.nf) = g :=
          Fin.ext hrf
        rw [hgEq] at hrecTrue
        rw [hrecTrue] at hgNotRec; cases hgNotRec
    · intro hx
      rw [List.mem_map] at hx
      obtain ⟨f', hf', rfl⟩ := hx
      simp only [nonChildBefore, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hf'
      let g : Fin ev.nf := evPos bev a c (f'.castLE hk)
      rw [List.mem_map]
      refine ⟨g, ?_, rfl⟩
      simp only [CtorEv.ordBefore, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨?_, ?_⟩
      · unfold ordCut
        split
        · next hlt =>
          exact wr_strictMono bev a c inst (f₁ := f'.castLE hk) (f₂ := ⟨k, hlt⟩) f'.isLt
        · exact g.isLt
      · rw [ev_isRec_evPos_eq_auxIsChild]; exact hf'

/-- Monotone renaming `ordCtx P ev (ordCut k) _ ↪ defAuxOrdCtx a c k hk` (parameterized on `hrec`). -/
private def ordToDefAuxRen_of_rec {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (inst : Installed P (bev.entry a).η)
    (hrec : ∀ r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields,
      ∃ k' idx_b, syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
        (wrRec bev a c r_f) = .recursive (.inr k') idx_b)
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Ren (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
      (ordCut bev a c k hk)).length) (bev.fe.np + k) := fun v =>
  if h : v.val < bev.fe.np then ⟨v.val, by omega⟩
  else
    have hlen : ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        (ordCut bev a c k hk)).length = (nonChildBefore bev a c k hk).length := by
      have h1 := congrArg List.length (ordBefore_ordCut_of_rec bev a c inst hrec k hk)
      simpa only [List.length_map] using h1
    ⟨bev.fe.np + ((nonChildBefore bev a c k hk)[v.val - bev.fe.np]'(by omega)).val, by omega⟩

private theorem ordBefore_wrRec_of_rec {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (inst : Installed P (bev.entry a).η)
    (hrec : ∀ r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields,
      ∃ k' idx_b, syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
        (wrRec bev a c r_f) = .recursive (.inr k') idx_b)
    (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    ∃ (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields),
      (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        (wrRec bev a c r_f).val =
        (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
          (ordCut bev a c k hk) := by
  let nOrd := ((bev.entry a).J.ctors (bev.entry a).sort c).nfields
  let gr := (wrRec bev a c r_f).val
  let before := (List.finRange nOrd).filter fun fd => decide ((wr bev a c fd).val < gr)
  let k := before.length
  have hk : k ≤ nOrd := by
    have h1 := List.length_filter_le (fun fd : Fin nOrd => decide ((wr bev a c fd).val < gr)) (List.finRange nOrd)
    simpa [k, before] using h1
  -- All elements `< k` have `(wr fd).val < gr` and all elements `≥ k` have `gr < (wr fd).val`:
  have hprefix : ∀ fd : Fin nOrd, (wr bev a c fd).val < gr ↔ fd.val < k := by
    have htake : ∀ (n : Nat) (p : Fin n → Bool),
        (∀ i j : Fin n, i.val < j.val → p j = true → p i = true) →
        ∀ i : Fin n, p i = true ↔ i.val < ((List.finRange n).filter p).length := by
      intro n p hdown
      have heq : (List.finRange n).filter p = (List.finRange n).take ((List.finRange n).filter p).length := by
        induction n with
        | zero => simp
        | succ n ih =>
          cases hp0 : p 0 with
          | false =>
            have hall : ∀ i : Fin (n + 1), p i = false := by
              intro i
              cases hi : i.val with
              | zero => have : i = 0 := Fin.ext hi; rw [this, hp0]
              | succ m =>
                cases hpi : p i with
                | false => rfl
                | true =>
                  have h0lt : (0 : Fin (n + 1)).val < i.val := by rw [hi]; exact Nat.zero_lt_succ m
                  have := hdown 0 i h0lt hpi
                  rw [hp0] at this; cases this
            have hnil : (List.finRange (n + 1)).filter p = [] :=
              List.filter_eq_nil_iff.mpr fun i _ => by simp [hall i]
            rw [hnil]; simp
          | true =>
            rw [List.finRange_succ, List.filter_cons]
            simp only [hp0, ↓reduceIte, List.length_cons, List.take_succ_cons]
            congr 1
            rw [List.filter_map, ← List.map_take, List.length_map]
            congr 1
            exact ih (p ∘ Fin.succ) (fun i j hij hj => hdown i.succ j.succ (Nat.succ_lt_succ hij) hj)
      intro i
      have hlen : ((List.finRange n).filter p).length ≤ n := by
        simpa using List.length_filter_le p (List.finRange n)
      constructor
      · intro hi
        have hmem : i ∈ (List.finRange n).filter p := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
        rw [heq] at hmem
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_take, List.length_finRange, Nat.min_eq_left hlen] at hidx
        rw [List.getElem_take, List.getElem_finRange] at hget
        have hval := congrArg Fin.val hget
        dsimp at hval; omega
      · intro hlt
        have hmem : i ∈ (List.finRange n).take ((List.finRange n).filter p).length := by
          rw [List.mem_iff_getElem]
          refine ⟨i.val, ?_, ?_⟩
          · rw [List.length_take, List.length_finRange, Nat.min_eq_left hlen]; exact hlt
          · rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
        rw [← heq] at hmem
        exact (List.mem_filter.mp hmem).2
    have h2 := htake nOrd (fun fd => decide ((wr bev a c fd).val < gr)) (fun i j hij hj => by
      simp only [decide_eq_true_eq] at hj ⊢
      exact Nat.lt_trans (wr_strictMono bev a c inst hij) hj)
    intro fd; simpa [k, before, decide_eq_true_eq] using h2 fd
  refine ⟨k, hk, ?_⟩
  unfold CtorEv.ordBefore
  apply List.filter_congr
  intro g _
  cases his : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec g with
  | true => simp
  | false =>
    simp only [Bool.not_false, Bool.and_true, decide_eq_decide]
    rcases wr_or_wrRec bev a c g with ⟨fd, hfd⟩ | ⟨r', hr'⟩
    · rw [← hfd, hprefix fd]
      unfold ordCut
      split
      · next hlt =>
        constructor
        · intro hfk; exact wr_strictMono bev a c inst (f₁ := fd) (f₂ := ⟨k, hlt⟩) hfk
        · intro hwr
          by_contra hge
          have hle : k ≤ fd.val := Nat.le_of_not_lt hge
          rcases Nat.eq_or_lt_of_le hle with hEq | hStrict
          · have hfdEq : fd = ⟨k, hlt⟩ := Fin.ext hEq.symm
            rw [hfdEq] at hwr; omega
          · have := wr_strictMono bev a c inst (f₁ := ⟨k, hlt⟩) (f₂ := fd) hStrict; omega
      · next hge =>
        have hlt : fd.val < k := by have := fd.isLt; omega
        have hglt : (wr bev a c fd).val < (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf := by
          rw [hfd]; exact g.isLt
        exact ⟨fun _ => hglt, fun _ => hlt⟩
    · obtain ⟨k', idx_b, hrx⟩ := hrec r'
      have hrecTrue := (exit_isRec_iff bev (Fin.natAdd b.types.length a)
        (c.cast (bev.dims_aux_ctors a)) (wrRec bev a c r')).1.mpr ⟨.inr k', idx_b, hrx⟩
      have hgEq : (⟨(wrRec bev a c r').val, by rw [bev.dims_ctor]; exact (wrRec bev a c r').isLt⟩ :
          Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf) = g := Fin.ext hr'
      rw [hgEq] at hrecTrue; rw [hrecTrue] at his; cases his

private theorem ren_liftN_castAdd_cv {m n : Nat} (r : Ren m n) :
    ∀ (j : Nat) (v : Var m), (r.liftN j (Fin.castAdd j v)).val = (r v).val
  | 0, _ => rfl
  | j + 1, v => by
    change (Ren.lift (r.liftN j) (Fin.castSucc (Fin.castAdd j v))).val = (r v).val
    have hlt : v.val < m + j := by omega
    simp only [Ren.lift, Fin.val_castSucc, Fin.val_castAdd, hlt, ↓reduceDIte]
    exact ren_liftN_castAdd_cv r j v

private theorem ren_liftN_natAdd_cv {m n : Nat} (r : Ren m n) :
    ∀ (j : Nat) (i : Fin j), (r.liftN j (Fin.natAdd m i)).val = n + i.val
  | 0, i => i.elim0
  | j + 1, i => by
    refine Fin.lastCases ?_ ?_ i
    · change (Ren.lift (r.liftN j) (Fin.last (m + j))).val = n + j
      simp [Ren.lift]
    · intro i'
      have h1 : Fin.natAdd m i'.castSucc = Fin.castSucc (Fin.natAdd m i') := Fin.ext (by simp)
      rw [h1]
      change (Ren.lift (r.liftN j) (Fin.castSucc (Fin.natAdd m i'))).val = n + i'.val
      have hlt : m + i'.val < m + j := by omega
      simp only [Ren.lift, Fin.val_castSucc, Fin.val_natAdd, hlt, ↓reduceDIte]
      exact ren_liftN_natAdd_cv r j i'

private theorem ordToDefAuxRen_avoids_of_rec {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (inst : Installed P (bev.entry a).η)
    (hrec : ∀ r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields,
      ∃ k' idx_b, syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
        (wrRec bev a c r_f) = .recursive (.inr k') idx_b)
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) (j : Nat)
    (v : Var (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
      (ordCut bev a c k hk)).length + j)) :
    childAvoidMask (ι := blockSig P b syn bev) (auxIsChild P b syn bev a c) k j hk
      ((ordToDefAuxRen_of_rec bev a c inst hrec k hk).liftN j v) = false := by
  let ren := ordToDefAuxRen_of_rec bev a c inst hrec k hk
  cases v using Fin.addCases with
  | left v₀ =>
    have hlt : (ren.liftN j (Fin.castAdd j v₀)).val = (ren v₀).val :=
      ren_liftN_castAdd_cv ren j v₀
    unfold childAvoidMask
    split
    · next h1 =>
      split
      · next h2 =>
        have hv1 : ((ordToDefAuxRen_of_rec bev a c inst hrec k hk).liftN j (Fin.castAdd j v₀)).val =
            (ordToDefAuxRen_of_rec bev a c inst hrec k hk v₀).val := hlt
        by_cases hnp : v₀.val < bev.fe.np
        · have hv2 : (ordToDefAuxRen_of_rec bev a c inst hrec k hk v₀).val = v₀.val := by
            simp [ordToDefAuxRen_of_rec, hnp]
          have hnp_eq : (blockSig P b syn bev).nparams = bev.fe.np := rfl
          omega
        · have hlen : ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
              (ordCut bev a c k hk)).length = (nonChildBefore bev a c k hk).length := by
            have h1' := congrArg List.length (ordBefore_ordCut_of_rec bev a c inst hrec k hk)
            simpa only [List.length_map] using h1'
          let f' := (nonChildBefore bev a c k hk)[v₀.val - bev.fe.np]'(by omega)
          have hv2 : (ordToDefAuxRen_of_rec bev a c inst hrec k hk v₀).val = bev.fe.np + f'.val := by
            simp [ordToDefAuxRen_of_rec, hnp, f']
          have hf'_mem : f' ∈ nonChildBefore bev a c k hk := List.getElem_mem _
          have hf'_nc : auxIsChild P b syn bev a c (f'.castLE hk) = false := by
            simpa [nonChildBefore] using (List.mem_filter.mp hf'_mem).2
          have hfin : (⟨((ordToDefAuxRen_of_rec bev a c inst hrec k hk).liftN j (Fin.castAdd j v₀)).val -
              (blockSig P b syn bev).nparams, by omega⟩ :
              Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) = f'.castLE hk := by
            apply Fin.ext
            change ((ordToDefAuxRen_of_rec bev a c inst hrec k hk).liftN j (Fin.castAdd j v₀)).val - bev.fe.np = f'.val
            rw [hv1, hv2]; omega
          change auxIsChild P b syn bev a c
            ⟨((ordToDefAuxRen_of_rec bev a c inst hrec k hk).liftN j (Fin.castAdd j v₀)).val -
              (blockSig P b syn bev).nparams, _⟩ = false
          rw [hfin]; exact hf'_nc
      · rfl
    · rfl
  | right j₀ =>
    have hge : (ren.liftN j (Fin.natAdd _ j₀)).val = bev.fe.np + k + j₀.val :=
      ren_liftN_natAdd_cv ren j j₀
    unfold childAvoidMask
    split
    · next h1 =>
      split
      · next h2 =>
        have hnp_eq : (blockSig P b syn bev).nparams = bev.fe.np := rfl
        have hge' : ((ordToDefAuxRen_of_rec bev a c inst hrec k hk).liftN j (Fin.natAdd _ j₀)).val =
            bev.fe.np + k + j₀.val := hge
        omega
      · rfl
    · rfl

/-! ### 5. `bindRaw` / `peelPis` / `piDomainAt` / `ReplaceQueueAt` bridges -/

private theorem ulevel_ofRaw_toRaw_cv : ∀ u : ULevel, ULevel.ofRaw u.toRaw = u
  | .zero => rfl
  | .succ a => congrArg ULevel.succ (ulevel_ofRaw_toRaw_cv a)
  | .max a b => congrArg₂ ULevel.max (ulevel_ofRaw_toRaw_cv a) (ulevel_ofRaw_toRaw_cv b)
  | .imax a b => congrArg₂ ULevel.imax (ulevel_ofRaw_toRaw_cv a) (ulevel_ofRaw_toRaw_cv b)
  | .param _ => rfl

theorem openTerm_ofDExpr_toClosedDExpr :
    ∀ {t : OpenTerm} {d : DExpr SessionHead},
      OpenTerm.toClosedDExpr t = some d → OpenTerm.ofDExpr d = t
  | .bound i, _, h => by simp [OpenTerm.toClosedDExpr] at h; subst h; rfl
  | .free _, _, h => by simp [OpenTerm.toClosedDExpr] at h
  | .sort u, _, h => by
    simp [OpenTerm.toClosedDExpr] at h; subst h
    simp [OpenTerm.ofDExpr, ulevel_ofRaw_toRaw_cv]
  | .const hd ls, _, h => by
    simp [OpenTerm.toClosedDExpr] at h; subst h
    simp only [OpenTerm.ofDExpr, List.map_map, Function.comp_def]
    congr 1
    exact (List.map_congr_left fun u _ => ulevel_ofRaw_toRaw_cv u).trans (List.map_id ls)
  | .natLit k, _, h => by simp [OpenTerm.toClosedDExpr] at h; subst h; rfl
  | .strLit s, _, h => by simp [OpenTerm.toClosedDExpr] at h; subst h; rfl
  | .app f a, _, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨df, hdf, da, hda, rfl⟩ := h
    exact congrArg₂ OpenTermH.app (openTerm_ofDExpr_toClosedDExpr hdf) (openTerm_ofDExpr_toClosedDExpr hda)
  | .lam t b, _, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h
    exact congrArg₂ OpenTermH.lam (openTerm_ofDExpr_toClosedDExpr hdt) (openTerm_ofDExpr_toClosedDExpr hdb)
  | .pi t b, _, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := h
    exact congrArg₂ OpenTermH.pi (openTerm_ofDExpr_toClosedDExpr hdt) (openTerm_ofDExpr_toClosedDExpr hdb)
  | .letE t v b, _, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := h
    simp only [OpenTerm.ofDExpr, openTerm_ofDExpr_toClosedDExpr hdt,
      openTerm_ofDExpr_toClosedDExpr hdv, openTerm_ofDExpr_toClosedDExpr hdb]
  | .proj o i s, _, h => by
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨ds, hds, rfl⟩
    exact congrArg (OpenTermH.proj o i) (openTerm_ofDExpr_toClosedDExpr hds)

private theorem openTerm_mapVars_shift_cv {f g : Nat → Nat → OpenTerm} :
    ∀ (e : OpenTerm) (k₁ k₂ : Nat),
      e.mapVars (fun d i => f (k₁ + d) i) (fun d x => g (k₁ + d) x) k₂ =
        e.mapVars f g (k₁ + k₂)
  | .bound _, _, _ => rfl
  | .free _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl
  | .app a b, k₁, k₂ => congrArg₂ OpenTermH.app (openTerm_mapVars_shift_cv a k₁ k₂) (openTerm_mapVars_shift_cv b k₁ k₂)
  | .lam t b, k₁, k₂ =>
    congrArg₂ OpenTermH.lam (openTerm_mapVars_shift_cv t k₁ k₂)
      (by simpa [Nat.add_assoc] using openTerm_mapVars_shift_cv b k₁ (k₂ + 1))
  | .pi t b, k₁, k₂ =>
    congrArg₂ OpenTermH.pi (openTerm_mapVars_shift_cv t k₁ k₂)
      (by simpa [Nat.add_assoc] using openTerm_mapVars_shift_cv b k₁ (k₂ + 1))
  | .letE t v b, k₁, k₂ => by
    have hb := openTerm_mapVars_shift_cv (f := f) (g := g) b k₁ (k₂ + 1)
    rw [show k₁ + (k₂ + 1) = (k₁ + k₂) + 1 by omega] at hb
    simp only [OpenTermH.mapVars, openTerm_mapVars_shift_cv t k₁ k₂, openTerm_mapVars_shift_cv v k₁ k₂, hb]
  | .proj _ _ s, k₁, k₂ => congrArg (OpenTermH.proj _ _) (openTerm_mapVars_shift_cv s k₁ k₂)

private theorem openAtDepth_pi_cv (cb : Nat) (xs : List Nat) (A B : OpenTerm) :
    openAtDepth cb xs (.pi A B) = .pi (openAtDepth cb xs A) (openAtDepth (cb + 1) xs B) := by
  unfold openAtDepth
  simp only [OpenTermH.mapVars]
  congr 1
  have h := openTerm_mapVars_shift_cv
    (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
        .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
    (g := fun _ x => .free x) B 1 0
  have heq : (fun d i =>
      if h : cb + (1 + d) ≤ i ∧ i - (cb + (1 + d)) < xs.length then
        (OpenTermH.free (Hd := SessionHead) (xs[xs.length - 1 - (i - (cb + (1 + d)))]'(by omega)))
      else .bound i) =
    (fun d i =>
      if h : (cb + 1) + d ≤ i ∧ i - ((cb + 1) + d) < xs.length then
        (OpenTermH.free (Hd := SessionHead) (xs[xs.length - 1 - (i - ((cb + 1) + d))]'(by omega)))
      else .bound i) := by
    funext d i; simp only [Nat.add_assoc]
  rw [← h, heq]

private theorem openAtDepth_append_cv (xs ys : List Nat) :
    ∀ (t : OpenTerm) (cb : Nat),
      openAtDepth cb (xs ++ ys) t = openAtDepth cb ys (openAtDepth (cb + ys.length) xs t) := by
  intro t
  induction t with
  | bound i =>
    intro cb
    unfold openAtDepth OpenTermH.mapVars
    simp only [Nat.add_zero, List.length_append]
    by_cases h1 : cb ≤ i ∧ i - cb < ys.length
    · have h2 : cb ≤ i ∧ i - cb < xs.length + ys.length := ⟨h1.1, by omega⟩
      have hnot : ¬ (cb + ys.length ≤ i ∧ i - (cb + ys.length) < xs.length) := by omega
      simp only [dif_pos h2, dif_neg hnot, OpenTermH.mapVars, Nat.add_zero, dif_pos h1]
      congr 1
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · by_cases h2 : cb + ys.length ≤ i ∧ i - (cb + ys.length) < xs.length
      · have h3 : cb ≤ i ∧ i - cb < xs.length + ys.length := ⟨by omega, by omega⟩
        simp only [Nat.add_zero, dif_pos h3, dif_pos h2, OpenTermH.mapVars]
        congr 1
        rw [List.getElem_append_left (by omega)]
        congr 1; omega
      · have h3 : ¬ (cb ≤ i ∧ i - cb < xs.length + ys.length) := by omega
        simp only [Nat.add_zero, dif_neg h3, dif_neg h2, OpenTermH.mapVars, dif_neg h1]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | app f a ihf iha =>
    intro cb
    have h1 : ∀ c, openAtDepth c (xs ++ ys) (.app f a) = .app (openAtDepth c (xs ++ ys) f) (openAtDepth c (xs ++ ys) a) := fun _ => rfl
    simp only [h1, ihf cb, iha cb]; rfl
  | lam t b iht ihb =>
    intro cb
    have hlam : ∀ zs c t' b', openAtDepth c zs (.lam t' b') = .lam (openAtDepth c zs t') (openAtDepth (c + 1) zs b') := by
      intro zs c t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < zs.length then
            .free (zs[zs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlam, hlam, hlam, iht cb, ihb (cb + 1), show cb + 1 + ys.length = cb + ys.length + 1 by omega]
  | pi t b iht ihb =>
    intro cb
    rw [openAtDepth_pi_cv, openAtDepth_pi_cv, openAtDepth_pi_cv, iht cb, ihb (cb + 1),
      show cb + 1 + ys.length = cb + ys.length + 1 by omega]
  | letE t v b iht ihv ihb =>
    intro cb
    have hlet : ∀ zs c t' v' b', openAtDepth c zs (.letE t' v' b') =
        .letE (openAtDepth c zs t') (openAtDepth c zs v') (openAtDepth (c + 1) zs b') := by
      intro zs c t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < zs.length then
            .free (zs[zs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlet, hlet, hlet, iht cb, ihv cb, ihb (cb + 1), show cb + 1 + ys.length = cb + ys.length + 1 by omega]
  | proj o i s ihs =>
    intro cb
    change OpenTermH.proj o i (openAtDepth cb (xs ++ ys) s) =
      OpenTermH.proj o i (openAtDepth cb ys (openAtDepth (cb + ys.length) xs s))
    rw [ihs cb]

private theorem openAtDepth_singleton_abstractOne_aux (x : Nat) :
    ∀ (t : OpenTerm) (d : Nat), t.ClosedAt d →
      (t.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d).mapVars
        (fun d' i => if h : 0 + d' ≤ i ∧ i - (0 + d') < ([x] : List Nat).length then
          .free (([x] : List Nat)[([x] : List Nat).length - 1 - (i - (0 + d'))]'(by omega))
          else .bound i)
        (fun _ y => .free y) d = t
  | .bound i, d, hcl => by
    dsimp [OpenTermH.ClosedAt] at hcl
    simp only [OpenTermH.mapVars]
    split
    · omega
    · rfl
  | .free y, d, _ => by
    simp only [OpenTermH.mapVars]
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte, OpenTermH.mapVars]
      split
      · simp
      · simp at *
    · simp [hy, OpenTermH.mapVars]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl
  | .app f a, d, ⟨hf, ha⟩ =>
    congrArg₂ OpenTermH.app (openAtDepth_singleton_abstractOne_aux x f d hf)
      (openAtDepth_singleton_abstractOne_aux x a d ha)
  | .lam t b, d, ⟨ht, hb⟩ =>
    congrArg₂ OpenTermH.lam (openAtDepth_singleton_abstractOne_aux x t d ht)
      (openAtDepth_singleton_abstractOne_aux x b (d + 1) hb)
  | .pi t b, d, ⟨ht, hb⟩ =>
    congrArg₂ OpenTermH.pi (openAtDepth_singleton_abstractOne_aux x t d ht)
      (openAtDepth_singleton_abstractOne_aux x b (d + 1) hb)
  | .letE t v b, d, ⟨ht, hv, hb⟩ => by
    simp only [OpenTermH.mapVars,
      openAtDepth_singleton_abstractOne_aux x t d ht,
      openAtDepth_singleton_abstractOne_aux x v d hv,
      openAtDepth_singleton_abstractOne_aux x b (d + 1) hb]
  | .proj o i s, d, hs =>
    congrArg (OpenTermH.proj o i) (openAtDepth_singleton_abstractOne_aux x s d hs)

private theorem openAtDepth_singleton_abstractOne {t : OpenTerm} (hcl : t.ClosedAt 0) (x : Nat) :
    openAtDepth 0 ([x]) (t.abstractOne x) = t := by
  unfold openAtDepth OpenTermH.abstractOne
  exact openAtDepth_singleton_abstractOne_aux x t 0 hcl

private theorem openTerm_abstractOne_closedAt {x : Nat} :
    ∀ {t : OpenTerm} {d : Nat}, t.ClosedAt d →
      (t.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d).ClosedAt (d + 1) := by
  intro t
  induction t with
  | bound i => intro d hcl; dsimp [OpenTermH.ClosedAt, OpenTermH.mapVars] at hcl ⊢; omega
  | free y =>
    intro d _
    simp only [OpenTermH.mapVars]
    split
    · dsimp [OpenTermH.ClosedAt]; omega
    · trivial
  | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro d ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro d h1; exact ih h1

private theorem bindRaw_closedAt {xs : List OpenBinderT} {body : OpenTerm}
    (hxs : ∀ b ∈ xs, b.2.ClosedAt 0) (hb : body.ClosedAt 0) :
    (OpenTermH.bindRaw false xs body).ClosedAt 0 := by
  induction xs with
  | nil => exact hb
  | cons p ps ih =>
    have h1 := hxs p (List.mem_cons_self ..)
    have h2 := ih fun b hb' => hxs b (List.mem_cons_of_mem _ hb')
    exact ⟨h1, openTerm_abstractOne_closedAt h2⟩

/-- Peeling `xs.length` leading `Π`s from `r` when `openAtDepth cb prefix (ofDExpr r) = bindRaw false xs body`:
extracts each `DExpr.piDomainAt` and the peeled `body_d`, with exact `openAtDepth` identities. -/
private theorem bindRaw_peel_extract :
    ∀ (xs : List OpenBinderT) (body : OpenTerm) (pref : List Nat) (r : DExpr SessionHead),
      (∀ b ∈ xs, b.2.ClosedAt 0) → body.ClosedAt 0 →
      openAtDepth 0 pref (dexprToOpen r) = OpenTermH.bindRaw false xs body →
      (∀ g : Fin xs.length, ∃ dom_g : DExpr SessionHead,
        DExpr.piDomainAt r g.val = some dom_g ∧
        openAtDepth 0 (pref ++ (xs.take g.val).map Prod.fst) (dexprToOpen dom_g) = (xs[g]).2) ∧
      ∃ body_d : DExpr SessionHead,
        DExpr.peelPis xs.length r = some body_d ∧
        openAtDepth 0 (pref ++ xs.map Prod.fst) (dexprToOpen body_d) = body
  | [], body, pref, r, _, _, hEq =>
    ⟨fun g => Fin.elim0 g, ⟨r, rfl, by simpa [OpenTermH.bindRaw] using hEq⟩⟩
  | (x, A) :: xs, body, pref, r, hxs, hbody, hEq => by
    cases r with
    | pi dA r' =>
      have hpi : openAtDepth 0 pref (dexprToOpen (DExpr.pi dA r')) =
          .pi (openAtDepth 0 pref (dexprToOpen dA)) (openAtDepth 1 pref (dexprToOpen r')) :=
        openAtDepth_pi_cv 0 pref (dexprToOpen dA) (dexprToOpen r')
      rw [hpi] at hEq
      change OpenTermH.pi _ _ = OpenTermH.pi A ((OpenTermH.bindRaw false xs body).abstractOne x) at hEq
      injection hEq with hA hr'
      have hxs' : ∀ b ∈ xs, b.2.ClosedAt 0 := fun b hb => hxs b (List.mem_cons_of_mem _ hb)
      have hbindCl : (OpenTermH.bindRaw false xs body).ClosedAt 0 := bindRaw_closedAt hxs' hbody
      have hr'_open : openAtDepth 0 (pref ++ [x]) (dexprToOpen r') = OpenTermH.bindRaw false xs body := by
        rw [openAtDepth_append_cv, List.length_singleton, Nat.zero_add, hr',
          openAtDepth_singleton_abstractOne hbindCl x]
      obtain ⟨hdoms, body_d, hpeel, hbody_open⟩ := bindRaw_peel_extract xs body (pref ++ [x]) r' hxs' hbody hr'_open
      refine ⟨fun g => ?_, body_d, hpeel, ?_⟩
      · cases g using Fin.cases with
        | zero => exact ⟨dA, rfl, by simpa using hA⟩
        | succ g' =>
          obtain ⟨dom_g, hdg, hopen_g⟩ := hdoms g'
          refine ⟨dom_g, hdg, ?_⟩
          simpa [List.append_assoc] using hopen_g
      · simpa [List.append_assoc] using hbody_open
    | bound _ =>
      simp only [dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars, OpenTermH.bindRaw] at hEq
      split at hEq <;> cases hEq
    | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      simp [dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars, OpenTermH.bindRaw] at hEq

private theorem dexpr_copyLevels_piDomainAt {Hd : Type} {ps : List Name} {ls : List RawUniv} :
    ∀ {e copied : DExpr Hd} (g : Nat) {d : DExpr Hd},
      DExpr.copyLevels ps ls e = some copied → DExpr.piDomainAt e g = some d →
      ∃ d', DExpr.piDomainAt copied g = some d' ∧ DExpr.copyLevels ps ls d = some d'
  | .pi A B, copied, 0, d, hcopy, hdom => by
    simp only [DExpr.piDomainAt, Option.some.injEq] at hdom; rcases hdom with rfl
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨A', hA', B', hB', rfl⟩ := hcopy
    exact ⟨A', rfl, hA'⟩
  | .pi A B, copied, g + 1, d, hcopy, hdom => by
    simp only [DExpr.piDomainAt] at hdom
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨A', _, B', hB', rfl⟩ := hcopy
    exact dexpr_copyLevels_piDomainAt g hB' hdom
  | .bound _, _, _, _, _, hdom | .sort _, _, _, _, _, hdom | .const _ _, _, _, _, _, hdom
  | .app _ _, _, _, _, _, hdom | .lam _ _, _, _, _, _, hdom | .letE _ _ _, _, _, _, _, hdom
  | .proj _ _ _, _, _, _, _, hdom | .natLit _, _, _, _, _, hdom | .strLit _, _, _, _, _, hdom => by
    simp [DExpr.piDomainAt] at hdom

private theorem dexpr_copyLevels_peelPis {Hd : Type} {ps : List Name} {ls : List RawUniv} :
    ∀ (k : Nat) {e copied body : DExpr Hd},
      DExpr.copyLevels ps ls e = some copied → DExpr.peelPis k e = some body →
      ∃ body', DExpr.peelPis k copied = some body' ∧ DExpr.copyLevels ps ls body = some body'
  | 0, _, _, _, hcopy, hpeel => by
    simp only [DExpr.peelPis, Option.some.injEq] at hpeel; rcases hpeel with rfl; exact ⟨_, rfl, hcopy⟩
  | k + 1, .pi A B, copied, body, hcopy, hpeel => by
    simp only [DExpr.peelPis] at hpeel
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨A', _, B', hB', rfl⟩ := hcopy
    exact dexpr_copyLevels_peelPis k hB' hpeel
  | _ + 1, .bound _, _, _, _, hpeel | _ + 1, .sort _, _, _, _, hpeel | _ + 1, .const _ _, _, _, _, hpeel
  | _ + 1, .app _ _, _, _, _, hpeel | _ + 1, .lam _ _, _, _, _, hpeel | _ + 1, .letE _ _ _, _, _, _, hpeel
  | _ + 1, .proj _ _ _, _, _, _, hpeel | _ + 1, .natLit _, _, _, _, hpeel | _ + 1, .strLit _, _, _, _, hpeel => by
    simp [DExpr.peelPis] at hpeel

private theorem dexpr_instTerms_piDomainAt {Hd : Type} (ds : List (DExpr Hd)) :
    ∀ {e d : DExpr Hd} (depth g : Nat),
      DExpr.piDomainAt e g = some d →
      DExpr.piDomainAt (DExpr.instTerms ds depth e) g = some (DExpr.instTerms ds (depth + g) d)
  | .pi A B, d, depth, 0, hdom => by
    simp only [DExpr.piDomainAt, Option.some.injEq] at hdom; subst hdom
    simp [DExpr.instTerms, DExpr.piDomainAt]
  | .pi A B, d, depth, g + 1, hdom => by
    simp only [DExpr.piDomainAt] at hdom
    have ih := dexpr_instTerms_piDomainAt ds (depth + 1) g hdom
    simpa [DExpr.instTerms, DExpr.piDomainAt, Nat.add_assoc, Nat.add_comm 1 g] using ih
  | .bound _, _, _, _, hdom | .sort _, _, _, _, hdom | .const _ _, _, _, _, hdom
  | .app _ _, _, _, _, hdom | .lam _ _, _, _, _, hdom | .letE _ _ _, _, _, _, hdom
  | .proj _ _ _, _, _, _, hdom | .natLit _, _, _, _, hdom | .strLit _, _, _, _, hdom => by
    simp [DExpr.piDomainAt] at hdom

private theorem dexpr_instTerms_peelPis {Hd : Type} (ds : List (DExpr Hd)) :
    ∀ (k : Nat) {e body : DExpr Hd} (depth : Nat),
      DExpr.peelPis k e = some body →
      DExpr.peelPis k (DExpr.instTerms ds depth e) = some (DExpr.instTerms ds (depth + k) body)
  | 0, _, _, depth, hpeel => by
    simp only [DExpr.peelPis, Option.some.injEq] at hpeel; subst hpeel; simp [DExpr.peelPis]
  | k + 1, .pi A B, body, depth, hpeel => by
    simp only [DExpr.peelPis] at hpeel
    have ih := dexpr_instTerms_peelPis ds k (depth + 1) hpeel
    simpa [DExpr.instTerms, DExpr.peelPis, Nat.add_assoc, Nat.add_comm 1 k] using ih
  | _ + 1, .bound _, _, _, hpeel | _ + 1, .sort _, _, _, hpeel | _ + 1, .const _ _, _, _, hpeel
  | _ + 1, .app _ _, _, _, hpeel | _ + 1, .lam _ _, _, _, hpeel | _ + 1, .letE _ _ _, _, _, hpeel
  | _ + 1, .proj _ _ _, _, _, hpeel | _ + 1, .natLit _, _, _, hpeel | _ + 1, .strLit _, _, _, hpeel => by
    simp [DExpr.peelPis] at hpeel

private theorem replaceBodyAt_reg_prefix_cv {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cb e out σ τ}
    (hrb : ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ out τ) :
    σ.1 <+: τ.1 := by
  induction hrb with
  | existing => exact List.prefix_refl _
  | allocate => exact List.prefix_append _ _
  | app _ _ _ ih1 ih2 => exact ih1.trans ih2
  | pi _ _ ih1 ih2 => exact ih1.trans ih2
  | lam _ _ ih1 ih2 => exact ih1.trans ih2
  | letE _ _ _ ih1 ih2 ih3 => exact (ih1.trans ih2).trans ih3
  | proj _ ih => exact ih
  | leaf => exact List.prefix_refl _

private theorem replaceCtorsAt_reg_prefix_cv {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cs outs σ τ}
    (hrc : ReplaceCtorsAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cs σ outs τ) :
    σ.1 <+: τ.1 := by
  induction hrc with
  | nil => exact List.prefix_refl _
  | cons hb _ ih => exact (replaceBodyAt_reg_prefix_cv hb).trans ih

private theorem replaceQueueAt_reg_prefix_cv {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {reg q outss regF}
    (hrq : ReplaceQueueAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB reg q outss regF) :
    reg <+: regF := by
  induction hrq with
  | done => exact List.prefix_refl _
  | step hc _ ih => exact (replaceCtorsAt_reg_prefix_cv hc).trans ih

private theorem replaceBodyAt_pi_inv {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cb A B out σ τ}
    (hrb : ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb (.pi A B) σ out τ) :
    ∃ A' B' μ, out = .pi A' B' ∧
      ReplaceBodyAt containers primary privAt litSupport np lsB cb A σ A' μ ∧
      ReplaceBodyAt containers primary privAt litSupport np lsB (cb + 1) B μ B' τ := by
  cases hrb with
  | existing hhit => cases hhit.1
  | allocate hhit => cases hhit.1
  | pi hA hB => exact ⟨_, _, _, rfl, hA, hB⟩
  | leaf h => cases h

private theorem replaceBodyAt_piDomainAt {Hd Pl : Type} {containers primary privAt litSupport np lsB} :
    ∀ {cb e out dom_s σ τ} (g : Nat),
      ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ out τ →
      DExpr.piDomainAt e g = some dom_s →
      ∃ dom_b σ₁ τ₁,
        DExpr.piDomainAt out g = some dom_b ∧
        σ.1 <+: σ₁.1 ∧ τ₁.1 <+: τ.1 ∧
        ReplaceBodyAt containers primary privAt litSupport np lsB (cb + g) dom_s σ₁ dom_b τ₁
  | cb, .pi A B, out, dom_s, σ, τ, 0, hrb, hdom => by
    simp only [DExpr.piDomainAt, Option.some.injEq] at hdom; subst hdom
    obtain ⟨A', B', μ, rfl, hA, hB⟩ := replaceBodyAt_pi_inv hrb
    exact ⟨A', σ, μ, rfl, List.prefix_refl _, replaceBodyAt_reg_prefix_cv hB, hA⟩
  | cb, .pi A B, out, dom_s, σ, τ, g + 1, hrb, hdom => by
    simp only [DExpr.piDomainAt] at hdom
    obtain ⟨A', B', μ, rfl, hA, hB⟩ := replaceBodyAt_pi_inv hrb
    obtain ⟨dom_b, σ₁, τ₁, hdb, h1, h2, hrb'⟩ := replaceBodyAt_piDomainAt g hB hdom
    refine ⟨dom_b, σ₁, τ₁, hdb, (replaceBodyAt_reg_prefix_cv hA).trans h1, h2, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 g] using hrb'
  | _, .bound _, _, _, _, _, _, _, hdom | _, .sort _, _, _, _, _, _, _, hdom
  | _, .const _ _, _, _, _, _, _, _, hdom | _, .app _ _, _, _, _, _, _, _, hdom
  | _, .lam _ _, _, _, _, _, _, _, hdom | _, .letE _ _ _, _, _, _, _, _, _, hdom
  | _, .proj _ _ _, _, _, _, _, _, _, hdom | _, .natLit _, _, _, _, _, _, _, hdom
  | _, .strLit _, _, _, _, _, _, _, hdom => by simp [DExpr.piDomainAt] at hdom

private theorem replaceBodyAt_peelPis {Hd Pl : Type} {containers primary privAt litSupport np lsB} :
    ∀ (k : Nat) {cb e out ret_s σ τ},
      ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ out τ →
      DExpr.peelPis k e = some ret_s →
      ∃ ret_b σ₁ τ₁,
        DExpr.peelPis k out = some ret_b ∧
        σ.1 <+: σ₁.1 ∧ τ₁.1 <+: τ.1 ∧
        ReplaceBodyAt containers primary privAt litSupport np lsB (cb + k) ret_s σ₁ ret_b τ₁
  | 0, cb, e, out, ret_s, σ, τ, hrb, hpeel => by
    simp only [DExpr.peelPis, Option.some.injEq] at hpeel; subst hpeel
    exact ⟨out, σ, τ, rfl, List.prefix_refl _, List.prefix_refl _, hrb⟩
  | k + 1, cb, .pi A B, out, ret_s, σ, τ, hrb, hpeel => by
    simp only [DExpr.peelPis] at hpeel
    obtain ⟨A', B', μ, rfl, hA, hB⟩ := replaceBodyAt_pi_inv hrb
    obtain ⟨ret_b, σ₁, τ₁, hrb_peel, h1, h2, hrb'⟩ := replaceBodyAt_peelPis k hB hpeel
    refine ⟨ret_b, σ₁, τ₁, hrb_peel, (replaceBodyAt_reg_prefix_cv hA).trans h1, h2, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrb'
  | _ + 1, _, .bound _, _, _, _, _, _, hpeel | _ + 1, _, .sort _, _, _, _, _, _, hpeel
  | _ + 1, _, .const _ _, _, _, _, _, _, hpeel | _ + 1, _, .app _ _, _, _, _, _, _, hpeel
  | _ + 1, _, .lam _ _, _, _, _, _, _, hpeel | _ + 1, _, .letE _ _ _, _, _, _, _, _, hpeel
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, hpeel | _ + 1, _, .natLit _, _, _, _, _, _, hpeel
  | _ + 1, _, .strLit _, _, _, _, _, _, hpeel => by simp [DExpr.peelPis] at hpeel

private theorem partialRepl_openAtDepth_aux {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams, (dexprOpenAt P p).ClosedAt 0)
    (cb : Nat) (xs : List Nat) {s b : OpenTerm}
    (h : PartialRepl P lsB reg s b) :
    PartialRepl P lsB reg (openAtDepth cb xs s) (openAtDepth cb xs b) := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b hrest =>
    have happs : ∀ f rs, openAtDepth cb xs (f.apps rs) = (openAtDepth cb xs f).apps (rs.map (openAtDepth cb xs)) :=
      fun f rs => openTerm_mapVars_apps_cv _ _ 0 f rs
    rw [happs, happs, List.map_append, List.map_append]
    have hps : (reg[a].key.abstractedParams.map (dexprOpenAt P)).map (openAtDepth cb xs) =
        reg[a].key.abstractedParams.map (dexprOpenAt P) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp =>
        openTerm_mapVars_id_closed_cv (fun d i hi => by
          have hnot : ¬ (cb + d ≤ i ∧ i - (cb + d) < xs.length) := by omega
          simp [hnot]) (fun _ _ => rfl) 0 (hregClosed a p hp)
    have hvars : (OpenTermH.vars P).map (openAtDepth cb xs) = OpenTermH.vars P := by
      simp [OpenTermH.vars, List.map_map, Function.comp_def, openAtDepth, OpenTermH.mapVars]
    rw [hps, hvars]
    have hfa : ∀ {rs rb : List OpenTerm},
        List.Forall₂ (PartialRepl P lsB reg) rs rb →
        (∀ y ∈ rs, sizeOf y < sizeOf ((OpenTermH.const (.name reg[a].key.containerOcc)
          (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
          (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))) →
        List.Forall₂ (PartialRepl P lsB reg) (rs.map (openAtDepth cb xs)) (rb.map (openAtDepth cb xs)) := by
      intro rs rb h0
      induction h0 with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (partialRepl_openAtDepth_aux hregClosed cb xs hr)
          (ih fun y hy => hsz y (List.mem_cons_of_mem _ hy))
    exact .hit (hfa hrest fun y hy => sizeOf_lt_apps_cv (List.mem_append_right _ hy))
  | .bound =>
    unfold openAtDepth OpenTermH.mapVars
    split <;> [exact .free; exact .bound]
  | .free => exact .free
  | .sort => exact .sort
  | .const => exact .const
  | .natLit => exact .natLit
  | .strLit => exact .strLit
  | .app hf ha =>
    exact .app (partialRepl_openAtDepth_aux hregClosed cb xs hf)
      (partialRepl_openAtDepth_aux hregClosed cb xs ha)
  | .lam ht hb =>
    have hlam : ∀ t' b', openAtDepth cb xs (.lam t' b') =
        .lam (openAtDepth cb xs t') (openAtDepth (cb + 1) xs b') := by
      intro t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h1 := openTerm_mapVars_shift_cv
        (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
            .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h1]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlam, hlam]
    exact .lam (partialRepl_openAtDepth_aux hregClosed cb xs ht)
      (partialRepl_openAtDepth_aux hregClosed (cb + 1) xs hb)
  | .pi ht hb =>
    rw [openAtDepth_pi_cv, openAtDepth_pi_cv]
    exact .pi (partialRepl_openAtDepth_aux hregClosed cb xs ht)
      (partialRepl_openAtDepth_aux hregClosed (cb + 1) xs hb)
  | .letE ht hv hb =>
    have hlet : ∀ t' v' b', openAtDepth cb xs (.letE t' v' b') =
        .letE (openAtDepth cb xs t') (openAtDepth cb xs v') (openAtDepth (cb + 1) xs b') := by
      intro t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h1 := openTerm_mapVars_shift_cv
        (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
            .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h1]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlet, hlet]
    exact .letE (partialRepl_openAtDepth_aux hregClosed cb xs ht)
      (partialRepl_openAtDepth_aux hregClosed cb xs hv)
      (partialRepl_openAtDepth_aux hregClosed (cb + 1) xs hb)
  | .proj hs =>
    exact .proj (partialRepl_openAtDepth_aux hregClosed cb xs hs)
termination_by sizeOf s

private theorem partialRepl_pi_bwd_aux {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {s b A' B' : OpenTerm} (h : PartialRepl P lsB reg s b) (hb : b = .pi A' B') :
    ∃ A B, s = .pi A B ∧ PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg B B' := by
  cases h with
  | @hit a _ rest_b _ =>
    have hsp := openTermH_spine_apps_nonApp_cv (f := OpenTermH.const (.priv a.val) lsB)
      (fun _ _ hc => by cases hc) (OpenTermH.vars P ++ rest_b)
    rw [hb] at hsp; cases hsp
  | pi hA hB =>
    injection hb with h1 h2; subst h1; subst h2
    exact ⟨_, _, rfl, hA, hB⟩
  | bound | free | sort | const | natLit | strLit | app _ _ | lam _ _ | letE _ _ _ | proj _ =>
    cases hb

private theorem partialRepl_pi_bwd {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {s A' B' : OpenTerm} (h : PartialRepl P lsB reg s (.pi A' B')) :
    ∃ A B, s = .pi A B ∧ PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg B B' :=
  partialRepl_pi_bwd_aux h rfl

private theorem partialRepl_pi_fwd_aux {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {s b A B : OpenTerm} (h : PartialRepl P lsB reg s b) (hs : s = .pi A B) :
    ∃ A' B', b = .pi A' B' ∧ PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg B B' := by
  cases h with
  | @hit a rest_s _ _ =>
    have hsp := openTermH_spine_apps_nonApp_cv
      (f := OpenTermH.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw))
      (fun _ _ hc => by cases hc) (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s)
    rw [hs] at hsp; cases hsp
  | pi hA hB =>
    injection hs with h1 h2; subst h1; subst h2
    exact ⟨_, _, rfl, hA, hB⟩
  | bound | free | sort | const | natLit | strLit | app _ _ | lam _ _ | letE _ _ _ | proj _ =>
    cases hs

private theorem partialRepl_pi_fwd {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {A B b : OpenTerm} (h : PartialRepl P lsB reg (.pi A B) b) :
    ∃ A' B', b = .pi A' B' ∧ PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg B B' :=
  partialRepl_pi_fwd_aux h rfl

/-! #### `ReplaceQueueAt` invariants: allocations, queue-output alignment, and `registry_keys_nodup` -/

private theorem replaceBodyAt_queue_sync {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cb e out σ τ}
    (hrb : ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ out τ) :
    ∃ newEntries : List (AuxEntryAt Hd Pl),
      τ.1 = σ.1 ++ newEntries ∧ τ.2 = σ.2 ++ newEntries.map (·.specializedCtorBodies) := by
  induction hrb with
  | existing => exact ⟨[], by simp, by simp⟩
  | @allocate _ _ _ _ _ _ _ _ entries _ _ _ _ _ => exact ⟨entries, rfl, rfl⟩
  | app _ _ _ ih1 ih2 =>
    obtain ⟨e1, h1, q1⟩ := ih1; obtain ⟨e2, h2, q2⟩ := ih2
    exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc], by rw [q2, q1, List.map_append, List.append_assoc]⟩
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    obtain ⟨e1, h1, q1⟩ := ih1; obtain ⟨e2, h2, q2⟩ := ih2
    exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc], by rw [q2, q1, List.map_append, List.append_assoc]⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, q1⟩ := ih1; obtain ⟨e2, h2, q2⟩ := ih2; obtain ⟨e3, h3, q3⟩ := ih3
    exact ⟨e1 ++ e2 ++ e3,
      by rw [h3, h2, h1]; simp [List.append_assoc],
      by rw [q3, q2, q1]; simp [List.map_append, List.append_assoc]⟩
  | proj _ ih => exact ih
  | leaf => exact ⟨[], by simp, by simp⟩

private theorem replaceCtorsAt_queue_sync {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cs outs σ τ}
    (hrc : ReplaceCtorsAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cs σ outs τ) :
    ∃ newEntries : List (AuxEntryAt Hd Pl),
      τ.1 = σ.1 ++ newEntries ∧ τ.2 = σ.2 ++ newEntries.map (·.specializedCtorBodies) := by
  induction hrc with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons hb _ ih =>
    obtain ⟨e1, h1, q1⟩ := replaceBodyAt_queue_sync hb
    obtain ⟨e2, h2, q2⟩ := ih
    exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc], by rw [q2, q1, List.map_append, List.append_assoc]⟩

private theorem replaceCtorsAt_getElem {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cs outs σ τ}
    (hrc : ReplaceCtorsAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cs σ outs τ) :
    outs.length = cs.length ∧
    ∀ (i : Nat) (hi : i < cs.length),
      ∃ σ₁ τ₁, σ.1 <+: σ₁.1 ∧ τ₁.1 <+: τ.1 ∧
        ReplaceBodyAt containers primary privAt litSupport np lsB 0 (cs[i]'hi) σ₁
          (outs[i]'(by rw [hrc.length_prefix.1]; exact hi)) τ₁ := by
  induction hrc with
  | nil => exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons hb hrc' ih =>
    refine ⟨by simp [ih.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      exact ⟨_, _, List.prefix_refl _, replaceCtorsAt_reg_prefix_cv hrc', hb⟩
    | succ i' =>
      obtain ⟨σ₁, τ₁, h1, h2, hrb⟩ := ih.2 i' (Nat.lt_of_succ_lt_succ hi)
      exact ⟨σ₁, τ₁, (replaceBodyAt_reg_prefix_cv hb).trans h1, h2, hrb⟩

private theorem replaceQueueAt_items_aux {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {initQ : List (List (DExpr Hd))} :
    ∀ {doneIn : List (List (DExpr Hd))} {reg₀ q₀ outss regF},
      ReplaceQueueAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB reg₀ q₀ outss regF →
      doneIn ++ q₀ = initQ ++ reg₀.map (·.specializedCtorBodies) →
      outss.length = q₀.length + (regF.length - reg₀.length) ∧
      ∀ (j : Nat) (hj : doneIn.length ≤ j) (hjn : j < initQ.length + regF.length),
        ∃ outs σ₁ τ₁,
          outss[j - doneIn.length]? = some outs ∧
          reg₀ <+: σ₁.1 ∧ τ₁.1 <+: regF ∧
          ReplaceCtorsAt containers primary privAt litSupport np lsB
            ((initQ ++ regF.map (·.specializedCtorBodies))[j]'(by simp [hjn])) σ₁ outs τ₁ := by
  intro doneIn reg₀ q₀ outss regF hrq
  induction hrq generalizing doneIn with
  | @done reg =>
    intro hsync
    have hlen : doneIn.length = initQ.length + reg.length := by
      have h := congrArg List.length hsync
      simpa using h
    refine ⟨by simp, fun j hj hjn => by omega⟩
  | @step item rest outs outss reg₀ reg₁ q₁ regF hc htail ih =>
    intro hsync
    obtain ⟨newE, hreg1, hq1⟩ := replaceCtorsAt_queue_sync hc
    dsimp only at hreg1 hq1
    have hsync' : (doneIn ++ [item]) ++ q₁ = initQ ++ reg₁.map (·.specializedCtorBodies) := by
      rw [hq1, hreg1, List.map_append]
      have h1 : (doneIn ++ [item]) ++ (rest ++ List.map AuxEntryAt.specializedCtorBodies newE) =
          (doneIn ++ item :: rest) ++ List.map AuxEntryAt.specializedCtorBodies newE := by
        simp [List.append_assoc]
      rw [h1, hsync, List.append_assoc]
    obtain ⟨hlenTail, htailItems⟩ := ih hsync'
    have hregLe : reg₀.length ≤ reg₁.length := hc.reg_le
    have hregFLe : reg₁.length ≤ regF.length := htail.reg_le
    have hlenQ1 : q₁.length = rest.length + (reg₁.length - reg₀.length) := by
      have h1 := congrArg List.length hq1
      have h2 := congrArg List.length hreg1
      simp only [List.length_append, List.length_map] at h1 h2
      omega
    refine ⟨by simp [hlenTail, hlenQ1]; omega, fun j hj hjn => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hgt
    · have hitem : (initQ ++ regF.map (·.specializedCtorBodies))[doneIn.length]'(by simp [hjn]) = item := by
        have hpre : reg₀ <+: regF := (replaceCtorsAt_reg_prefix_cv hc).trans (replaceQueueAt_reg_prefix_cv htail)
        obtain ⟨tl, htl⟩ := hpre
        have hopt : (initQ ++ regF.map (·.specializedCtorBodies))[doneIn.length]? = some item := by
          rw [← htl, List.map_append, ← List.append_assoc, ← hsync]
          rw [List.getElem?_append_left (by simp)]
          simp
        rw [List.getElem?_eq_getElem (by simp [hjn])] at hopt
        exact Option.some.inj hopt
      rw [hitem]
      exact ⟨outs, (reg₀, rest), (reg₁, q₁), by simp, List.prefix_refl _,
        replaceQueueAt_reg_prefix_cv htail, hc⟩
    · have hge : (doneIn ++ [item]).length ≤ j := by simp; omega
      obtain ⟨o, σ₁, τ₁, ho, h1, h2, hrc⟩ := htailItems j hge hjn
      have hsub : j - doneIn.length = (j - (doneIn ++ [item]).length) + 1 := by simp; omega
      rw [hsub]
      exact ⟨o, σ₁, τ₁, ho, (replaceCtorsAt_reg_prefix_cv hc).trans h1, h2, hrc⟩

/-- For a full `ReplaceQueueAt` run from empty registry: every seed item `s < seeds.length` and every
registry item `a < regF.length` (at `seeds.length + a`) is produced by `ReplaceCtorsAt` at some
prefix of `regF`. -/
theorem replaceQueueAt_outss_items {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {seeds outss regF}
    (hrq : ReplaceQueueAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB List.nil seeds outss regF) :
    outss.length = seeds.length + regF.length ∧
    (∀ s : Fin seeds.length, ∃ outs σ₁ τ₁, outss[s.val]? = some outs ∧ τ₁.1 <+: regF ∧
      ReplaceCtorsAt containers primary privAt litSupport np lsB seeds[s] σ₁ outs τ₁) ∧
    (∀ a : Fin regF.length, ∃ outs σ₁ τ₁, outss[seeds.length + a.val]? = some outs ∧ τ₁.1 <+: regF ∧
      ReplaceCtorsAt containers primary privAt litSupport np lsB regF[a].specializedCtorBodies σ₁ outs τ₁) := by
  obtain ⟨hlen, hall⟩ := replaceQueueAt_items_aux (doneIn := List.nil) (initQ := seeds) hrq (by simp)
  refine ⟨by simpa using hlen, fun s => ?_, fun a => ?_⟩
  · obtain ⟨outs, σ₁, τ₁, ho, _, h2, hrc⟩ := hall s.val (Nat.zero_le _) (by omega)
    rw [List.getElem_append_left s.isLt] at hrc
    exact ⟨outs, σ₁, τ₁, by simpa using ho, h2, hrc⟩
  · obtain ⟨outs, σ₁, τ₁, ho, _, h2, hrc⟩ := hall (seeds.length + a.val) (Nat.zero_le _) (by omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hrc
    simp only [Nat.add_sub_cancel_left, List.getElem_map] at hrc
    exact ⟨outs, σ₁, τ₁, by simpa using ho, h2, hrc⟩

/-- Invariant on `reg`: every entry came from an `allocate` step on a container in `containers`,
with all its siblings present in `reg`, and distinct keys when sibling groups agree on shared names. -/
def RegAllocInv {Hd Pl : Type} (containers : Hd → Option (ContainerAt Hd Pl))
    (reg : List (AuxEntryAt Hd Pl)) : Prop :=
  (reg.map (·.key)).Nodup ∧
  ∀ ent ∈ reg, ∃ hd ci ls absDs entries,
    containers hd = some ci ∧ SiblingsAt ls ci absDs entries ∧
    ent ∈ entries ∧ ∀ e' ∈ entries, e' ∈ reg

private theorem siblingsAt_nodup_keys {Hd Pl : Type} {ls : List RawUniv} {ci : ContainerAt Hd Pl}
    {absDs : List (DExpr Hd)} {entries : List (AuxEntryAt Hd Pl)}
    (hsib : SiblingsAt ls ci absDs entries) :
    (entries.map (·.key)).Nodup := by
  obtain ⟨_, _, hne, hper⟩ := hsib
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  simp only [List.getElem_map] at heq
  have hi' := (hper ⟨i.val, by have := i.isLt; simp at this; omega⟩).1
  have hj' := (hper ⟨j.val, by have := j.isLt; simp at this; omega⟩).1
  dsimp only at hi' hj'
  rw [hi', hj'] at heq
  have hsort := congrArg AuxKeyAt.containerSort heq
  exact Fin.ext hsort

private theorem replaceBodyAt_regAllocInv {Hd Pl : Type}
    {containers : Hd → Option (ContainerAt Hd Pl)}
    (hself : ∀ hd ci, containers hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (huniq : ∀ hd₁ ci₁ hd₂ ci₂, containers hd₁ = some ci₁ → containers hd₂ = some ci₂ →
      ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
      ci₁.siblingOccs = ci₂.siblingOccs)
    {primary privAt litSupport np lsB cb e out σ τ}
    (hrb : ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ out τ)
    (hinv : RegAllocInv containers σ.1) :
    RegAllocInv containers τ.1 := by
  induction hrb with
  | existing => exact hinv
  | @allocate cb e hd ls args ci absDs σ entries hhit _ hfresh hsib hsortLt =>
    have hcont : containers hd = some ci := hhit.2.1
    obtain ⟨hnd, hall⟩ := hinv
    have hndE := siblingsAt_nodup_keys hsib
    obtain ⟨hso, hsc, hne, hper⟩ := hsib
    have hdisj : ∀ k ∈ σ.1.map (·.key), k ∉ entries.map (·.key) := by
      intro k hk1 hk2
      obtain ⟨ent₁, hent₁, rfl⟩ := List.mem_map.mp hk1
      obtain ⟨ent₂, hent₂, hkeyEq⟩ := List.mem_map.mp hk2
      obtain ⟨hd₁, ci₁, ls₁, absDs₁, entries₁, hcont₁, hsib₁, hent₁_in, hsub₁⟩ := hall ent₁ hent₁
      obtain ⟨hso₁, hsc₁, hne₁, hper₁⟩ := hsib₁
      obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp hent₁_in
      obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp hent₂
      have hk₁ := (hper₁ ⟨i₁, by omega⟩).1
      have hk₂ := (hper ⟨i₂, by omega⟩).1
      dsimp only at hk₁ hk₂
      rw [hget₁] at hk₁; rw [hget₂] at hk₂
      rw [hk₁, hk₂] at hkeyEq
      injection hkeyEq with hocc hsort hls habs
      subst hsort
      have hoccEq : ci₁.siblingOccs = ci.siblingOccs := by
        apply huniq hd₁ ci₁ hd ci hcont₁ hcont i₂
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some hocc.symm
      have hsortLt1 : ci.sortIdx < ci₁.nsorts := by
        have hlenEq : ci₁.siblingOccs.length = ci.siblingOccs.length := congrArg List.length hoccEq
        omega
      let sibEnt := entries₁[ci.sortIdx]'(by omega)
      have hsibMem : sibEnt ∈ σ.1 := hsub₁ sibEnt (List.getElem_mem _)
      have hsibKey : sibEnt.key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩ := by
        have h := (hper₁ ⟨ci.sortIdx, hsortLt1⟩).1
        dsimp only at h
        have hciOcc : ci₁.siblingOccs[ci.sortIdx]'(by omega) = ci.occ := by
          have h1 := hself hd ci hcont
          have h2 : ci.siblingOccs[ci.sortIdx]? = some (ci₁.siblingOccs[ci.sortIdx]'(by omega)) := by
            rw [← hoccEq, List.getElem?_eq_getElem (by omega)]
          rw [h1] at h2; exact (Option.some.inj h2).symm
        rw [h, hciOcc, hls, habs]
      exact hfresh sibEnt hsibMem hsibKey
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨hnd, hndE, fun k₁ hk₁ k₂ hk₂ heq => hdisj k₁ hk₁ (heq ▸ hk₂)⟩
    · intro ent hent
      rcases List.mem_append.mp hent with h1 | h2
      · obtain ⟨hd₁, ci₁, ls₁, absDs₁, entries₁, hc₁, hs₁, hm₁, hsub₁⟩ := hall ent h1
        exact ⟨hd₁, ci₁, ls₁, absDs₁, entries₁, hc₁, hs₁, hm₁, fun e' he' => List.mem_append_left _ (hsub₁ e' he')⟩
      · exact ⟨hd, ci, ls, absDs, entries, hcont, ⟨hso, hsc, hne, hper⟩, h2, fun e' he' => List.mem_append_right _ he'⟩
  | app _ _ _ ih1 ih2 => exact ih2 (ih1 hinv)
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 => exact ih2 (ih1 hinv)
  | letE _ _ _ ih1 ih2 ih3 => exact ih3 (ih2 (ih1 hinv))
  | proj _ ih => exact ih hinv
  | leaf => exact hinv

private theorem replaceCtorsAt_regAllocInv {Hd Pl : Type}
    {containers : Hd → Option (ContainerAt Hd Pl)}
    (hself : ∀ hd ci, containers hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (huniq : ∀ hd₁ ci₁ hd₂ ci₂, containers hd₁ = some ci₁ → containers hd₂ = some ci₂ →
      ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
      ci₁.siblingOccs = ci₂.siblingOccs)
    {primary privAt litSupport np lsB cs outs σ τ}
    (hrc : ReplaceCtorsAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cs σ outs τ)
    (hinv : RegAllocInv containers σ.1) :
    RegAllocInv containers τ.1 := by
  induction hrc with
  | nil => exact hinv
  | cons hb _ ih => exact ih (replaceBodyAt_regAllocInv hself huniq hb hinv)

private theorem replaceQueueAt_regAllocInv {Hd Pl : Type}
    {containers : Hd → Option (ContainerAt Hd Pl)}
    (hself : ∀ hd ci, containers hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (huniq : ∀ hd₁ ci₁ hd₂ ci₂, containers hd₁ = some ci₁ → containers hd₂ = some ci₂ →
      ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
      ci₁.siblingOccs = ci₂.siblingOccs)
    {primary privAt litSupport np lsB reg q outss regF}
    (hrq : ReplaceQueueAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB reg q outss regF)
    (hinv : RegAllocInv containers reg) :
    RegAllocInv containers regF := by
  induction hrq with
  | done => exact hinv
  | step hc _ ih => exact ih (replaceCtorsAt_regAllocInv hself huniq hc hinv)

private theorem list_mem_of_lookup_eq_some_cv {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have heq : k = a := beq_iff_eq.mp hk
      subst heq; subst h; exact List.mem_cons_self ..
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (list_mem_of_lookup_eq_some_cv h)

private theorem row_eq_of_name_eq_cv {rows : List Row} (hnd : (rows.map (·.name)).Nodup)
    {r₁ r₂ : Row} (h₁ : r₁ ∈ rows) (h₂ : r₂ ∈ rows) (hnm : r₁.name = r₂.name) :
    r₁ = r₂ := by
  induction rows with
  | nil => cases h₁
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨r₂, h₂', hnm.symm⟩) hnd.1
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd (List.mem_map.mpr ⟨r₁, h₁', hnm⟩) hnd.1
      · exact ih hnd.2 h₁' h₂'

private theorem containerFn_mem_containers {b : BlockDecl} {syn : BlockSyn b}
    {hd : SessionHead} {ci : ContainerAt SessionHead Name}
    (h : syn.containerFn hd = some ci) :
    ∃ n, hd = .name n ∧ (n, ci) ∈ syn.containers := by
  cases hd with
  | priv _ => simp [BlockSyn.containerFn] at h
  | name n =>
    simp only [BlockSyn.containerFn, Option.map_eq_some_iff] at h
    obtain ⟨⟨k, v⟩, hfind, rfl⟩ := h
    have hk : k = n := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    subst hk
    exact ⟨k, rfl, List.mem_of_find?_eq_some hfind⟩

/-- Distinct registry keys and sibling-allocation provenance for any `BlockLayoutPos` over a
nodup predecessor `P`. -/
theorem blockLayoutPos_regAllocInv {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) :
    RegAllocInv syn.containerFn syn.registry := by
  have hcat := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine replaceQueueAt_regAllocInv ?_ ?_ hrq ⟨List.nodup_nil, fun _ h => by cases h⟩
  · intro hd ci h
    obtain ⟨n, rfl, hmem⟩ := containerFn_mem_containers h
    have hc := hcat.2.2.1 (n, ci) hmem
    rw [hc.1]
    exact hc.2.2.2.2.2.1
  · intro hd₁ ci₁ hd₂ ci₂ h₁ h₂ j ⟨hj2, hget1⟩
    obtain ⟨n₁, rfl, hmem₁⟩ := containerFn_mem_containers h₁
    obtain ⟨n₂, rfl, hmem₂⟩ := containerFn_mem_containers h₂
    have hc₁ := hcat.2.2.1 (n₁, ci₁) hmem₁
    have hc₂ := hcat.2.2.1 (n₂, ci₂) hmem₂
    have hj1 : j < ci₁.siblingOccs.length := by
      cases h : ci₁.siblingOccs[j]? with
      | none => rw [h] at hget1; cases hget1
      | some _ => exact (List.getElem?_eq_some_iff.mp h).1
    have hj1' : j < ci₁.nsorts := by rw [← hc₁.2.1]; exact hj1
    have hj2' : j < ci₂.nsorts := by rw [← hc₂.2.1]; exact hj2
    obtain ⟨_, _, r₁, hr₁, hrnm₁, _, _, _, _, _, _, _, _, _, _, hk₁, _⟩ := hc₁.2.2.2.2.2.2.2 ⟨j, hj1'⟩
    obtain ⟨_, _, r₂, hr₂, hrnm₂, _, _, _, _, _, _, _, _, _, _, hk₂, _⟩ := hc₂.2.2.2.2.2.2.2 ⟨j, hj2'⟩
    have hget1' : ci₁.siblingOccs[j]'hj1 = ci₂.siblingOccs[j]'hj2 := by
      rw [List.getElem?_eq_getElem hj1] at hget1
      exact Option.some.inj hget1
    have hrEq : r₁ = r₂ := row_eq_of_name_eq_cv P.denotes.nodup hr₁ hr₂ (by rw [hrnm₁, hrnm₂, hget1'])
    rw [hrEq] at hk₁
    rw [hk₁] at hk₂
    injection hk₂ with _ _ _ _ _ _ hsibs _ _

/-- Every registry entry of a `BlockLayoutPos` over `P` has a distinct key (`zero-graph.md` §2). -/
theorem registry_keys_nodup {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) :
    (syn.registry.map (·.key)).Nodup :=
  (blockLayoutPos_regAllocInv hlay).1

theorem installed_nctors_eq {P : Pred} {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (inst : Installed P η) (s : Fin ι.nsorts) :
    ι.nctors s = (inst.b.types[s.cast (congrArg IndSig.nsorts inst.sig_eq.symm)]).ctors.length := by
  rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
  subst sig_eq
  rfl

private theorem entry_installed_ctor_row {P : Pred} {P₀ : Pred} {bK : BlockDecl} {synK : BlockSyn bK}
    {rsK : List Row} (layoutK : BlockLayoutPos P₀.rows bK synK rsK)
    (rows_subK : ∀ r ∈ P₀.rows ++ rsK, r ∈ P.rows)
    (s_K : Fin bK.types.length) (c_K : Fin (bK.types[s_K]).ctors.length) :
    ∃ rcK ∈ P.rows, SigEq ((bK.types[s_K]).ctors[c_K]).sig rcK := by
  have hctF2 := layoutK.2.2.2.2.2.2.2.2.2.2.2.1
  have hpairMem : (bK.types[s_K], (bK.types[s_K]).ctors[c_K]) ∈
      bK.types.flatMap fun i => i.ctors.map (i, ·) := by
    rw [List.mem_flatMap]
    exact ⟨bK.types[s_K], List.getElem_mem s_K.isLt,
      List.mem_map.mpr ⟨(bK.types[s_K]).ctors[c_K], List.getElem_mem c_K.isLt, rfl⟩⟩
  have h := List.forall₂_iff_get.mp hctF2
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpairMem
  have hidx2 : idx < ((rsK.drop bK.types.length).take (totalCtorsT bK)).length := by omega
  let rcK := ((rsK.drop bK.types.length).take (totalCtorsT bK))[idx]'hidx2
  have hrcK_sub : rcK ∈ (rsK.drop bK.types.length).take (totalCtorsT bK) := List.getElem_mem hidx2
  have hrcK_P : rcK ∈ P.rows :=
    rows_subK rcK (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hrcK_sub)))
  have hrel := h.2 idx hidx hidx2
  simp only [List.get_eq_getElem, hget] at hrel
  exact ⟨rcK, hrcK_P, hrel.1⟩

private theorem entry_installed_seed_bind {P₀ : Pred} {bK : BlockDecl} {synK : BlockSyn bK}
    {rsK : List Row} (layoutK : BlockLayoutPos P₀.rows bK synK rsK)
    (s_K : Fin bK.types.length) (c_K : Fin (bK.types[s_K]).ctors.length) :
    ∃ (hsKLt : s_K.val < synK.seeds.length) (hcKLt : c_K.val < (synK.seeds[s_K.val]'hsKLt).length),
      (OpenTerm.toClosedDExpr ((bK.types[s_K]).ctors[c_K]).sig.type.toOpen).bind
        (DExpr.peelPis bK.params) = some ((synK.seeds[s_K.val]'hsKLt)[c_K.val]'hcKLt) := by
  have hseedsF2 := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsKLt : s_K.val < synK.seeds.length := by rw [← hseedsF2.length_eq]; exact s_K.isLt
  have hseedC := (List.forall₂_iff_get.mp hseedsF2).2 s_K.val s_K.isLt hsKLt
  simp only [List.get_eq_getElem] at hseedC
  have hcKLt : c_K.val < (synK.seeds[s_K.val]'hsKLt).length := by
    rw [← hseedC.length_eq]; exact c_K.isLt
  have hseedBind := (List.forall₂_iff_get.mp hseedC).2 c_K.val c_K.isLt hcKLt
  simp only [List.get_eq_getElem] at hseedBind
  exact ⟨hsKLt, hcKLt, hseedBind⟩

private theorem entry_installed_out_body {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (a : Fin syn.registry.length)
    (cIdx : Nat) (hcLt : cIdx < (syn.registry[a]).specializedCtorBodies.length) :
    ∃ (out_b : DExpr SessionHead) (σ₁ τ₁ : RunState SessionHead Name),
      (syn.outss[b.types.length + a.val]?.bind (·[cIdx]?)) = some out_b ∧
      σ₁.1 <+: syn.registry ∧ τ₁.1 <+: syn.registry ∧
      ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
        sessionLitSupport b.params (syn.universes.map RawUniv.param) 0
        ((syn.registry[a]).specializedCtorBodies[cIdx]'hcLt) σ₁ out_b τ₁ := by
  have hrq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseedsLenB : syn.seeds.length = b.types.length :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).length_eq.symm
  obtain ⟨_, _, houtA⟩ := replaceQueueAt_outss_items hrq
  obtain ⟨outs_a, σA, τA, houtA_get, hτA_pre, hrcA⟩ := houtA a
  obtain ⟨houtsLen, hgetBody⟩ := replaceCtorsAt_getElem hrcA
  obtain ⟨σ₁, τ₁, _, hτ1, hrb⟩ := hgetBody cIdx hcLt
  refine ⟨outs_a[cIdx]'(by omega), σ₁, τ₁, ?_,
    (replaceBodyAt_reg_prefix_cv hrb).trans (hτ1.trans hτA_pre), hτ1.trans hτA_pre, hrb⟩
  rw [← hseedsLenB, houtA_get, Option.bind_some, List.getElem?_eq_getElem (by omega)]

private theorem entry_installed_ctor_link_aux {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (s : Fin ι.nsorts) (hcoA : P.ρ.coord (syn.registry[a]).key.containerOcc = some (.ind η s))
    (inst : Installed P η) :
    let key := (syn.registry[a]).key
    let s_K : Fin inst.b.types.length := s.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    key.containerOcc = (inst.b.types[s_K]).sig.name ∧
    key.containerSort = s.val ∧
    ∃ hspecLen : (syn.registry[a]).specializedCtorBodies.length = (inst.b.types[s_K]).ctors.length,
    ∀ (c : Fin (ι.nctors s)),
      let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst s)
      ∃ (seed_K copied : DExpr SessionHead) (out_b : DExpr SessionHead) (σ₁ τ₁ : RunState SessionHead Name),
        (inst.syn.seeds[s_K.val]?.bind (·[c_K.val]?)) = some seed_K ∧
        (OpenTerm.toClosedDExpr ((inst.b.types[s_K]).ctors[c_K]).sig.type.toOpen).bind
          (DExpr.peelPis inst.b.params) = some seed_K ∧
        DExpr.copyLevels inst.syn.universes key.rawLevels seed_K = some copied ∧
        (syn.registry[a]).specializedCtorBodies[c_K.val]'(by omega) =
          DExpr.instTerms key.abstractedParams 0 copied ∧
        (syn.outss[b.types.length + a.val]?.bind (·[c_K.val]?)) = some out_b ∧
        σ₁.1 <+: syn.registry ∧ τ₁.1 <+: syn.registry ∧
        ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
          sessionLitSupport b.params (syn.universes.map RawUniv.param) 0
          ((syn.registry[a]).specializedCtorBodies[c_K.val]'(by omega)) σ₁ out_b τ₁ := by
  rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
  subst sig_eq
  dsimp only
  let s_K : Fin bK.types.length := ⟨s.val, s.isLt⟩
  obtain ⟨rK, hrsK, hsigK, idxLK, _, hkindK⟩ := layoutK.2.2.2.2.2.2.2.2.2.2.1 s_K
  have hrK_mem : rK ∈ P.rows := rows_subK rK (List.mem_append_right _ (List.mem_of_getElem? hrsK))
  have hcoK : P.ρ.coord rK.name = some (.ind η s) := by
    have h1 : (blockRoles P₀ bK synK bevK).coord (bK.types[s_K]).sig.name = some (.ind .here s_K) := by
      simp only [blockRoles, Roles.snocInd, blockBind_former P₀ bK synK bevK layoutK s_K, Option.orElse]
    have h2 := rolesK.coord_mono (bK.types[s_K]).sig.name (.ind .here s_K) h1
    rw [← hsigK.1]
    have h3 : (RoleCoord.ind Head.here s_K).map extK.sigs = .ind η s := by
      simp only [RoleCoord.map, head_eqK]; rfl
    rwa [h3] at h2
  have hoccEq : (syn.registry[a]).key.containerOcc = (bK.types[s_K]).sig.name := by
    rw [hsigK.1]
    exact P.ρ.coordInj _ _ _ hcoA hcoK
  obtain ⟨_, hall⟩ := blockLayoutPos_regAllocInv hlay
  obtain ⟨hd, ci, ls, absDs, entries, hcont, hsib, hentMem, _⟩ := hall (syn.registry[a]) (List.getElem_mem a.isLt)
  obtain ⟨hso, hsc, hne, hperAll⟩ := hsib
  obtain ⟨nC, rfl, hciMem⟩ := containerFn_mem_containers hcont
  obtain ⟨jE, hjE, hgetE⟩ := List.mem_iff_getElem.mp hentMem
  have hci := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2.1 (nC, ci) hciMem
  have hjE_ns : jE < ci.nsorts := by omega
  have hper := hperAll ⟨jE, hjE_ns⟩
  dsimp only at hper
  rw [hgetE] at hper
  obtain ⟨hkeyA, hspecF2⟩ := hper
  obtain ⟨hsibJ, hctJ, rSib, hrSib, hrSibNm, hrSibParams, _, _, niS, csS, recS, reflS, nstS, resS, idxS,
    hkSib, hcsLen, hctRows⟩ := hci.2.2.2.2.2.2.2 ⟨jE, hjE_ns⟩
  have hoccSib : rSib.name = rK.name := by
    have hkOcc : (syn.registry[a]).key.containerOcc = ci.siblingOccs[jE]'hsibJ :=
      congrArg AuxKeyAt.containerOcc hkeyA
    rw [hrSibNm, ← hkOcc, hoccEq, hsigK.1]
  have hrSibEq : rSib = rK := row_eq_of_name_eq_cv P.denotes.nodup hrSib hrK_mem hoccSib
  rw [hrSibEq, hkindK] at hkSib
  injection hkSib with hnpEq hniEq hcsEq _ _ _ hsibOccsEq _ _
  have hparamsEq : ci.levelParams = synK.universes := by
    rw [← hrSibParams, hrSibEq, ← hsigK.2.1]
    exact (layoutK.2.1 (bK.types[s_K]) (List.getElem_mem s_K.isLt)).2.1
  have hsortEq : jE = s_K.val := by
    have hndK : (bK.types.map (·.sig.name)).Nodup := bevK.primNames_nodup
    have hjE_lt : jE < (bK.types.map (·.sig.name)).length := by rw [hsibOccsEq]; exact hsibJ
    have h1 : (bK.types.map (·.sig.name))[jE]'hjE_lt =
        (bK.types.map (·.sig.name))[s_K.val]'(by simp) := by
      have h2 : (bK.types.map (·.sig.name))[jE]'hjE_lt = ci.siblingOccs[jE]'hsibJ := by
        simp [hsibOccsEq]
      rw [h2, ← hrSibNm, hrSibEq, ← hsigK.1, List.getElem_map]
      rfl
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndK) (a₁ := ⟨jE, hjE_lt⟩) (a₂ := ⟨s_K.val, by simp⟩) h1)
  have hkeySort : (syn.registry[a]).key.containerSort = s_K.val :=
    (congrArg AuxKeyAt.containerSort hkeyA).trans hsortEq
  dsimp only at hcsLen
  have hspecLen : (syn.registry[a]).specializedCtorBodies.length = (bK.types[s_K]).ctors.length := by
    have h1 := hspecF2.length_eq
    have h2 : csS.length = (bK.types[s_K]).ctors.length := by rw [← hcsEq, List.length_map]
    omega
  refine ⟨hoccEq, hkeySort, hspecLen, fun c => ?_⟩
  let c_K : Fin (bK.types[s_K]).ctors.length := ⟨c.val, c.isLt⟩
  have hcLt : c_K.val < csS.length := by rw [← hcsEq, List.length_map]; exact c_K.isLt
  obtain ⟨rc, hrcMem, hrcNm, _, _, _, _, _, hrcDExpr⟩ := hctRows ⟨c_K.val, hcLt⟩
  obtain ⟨rcK, hrcK_P, hsigRC⟩ := entry_installed_ctor_row layoutK rows_subK s_K c_K
  have hrcNmEq : rc.name = rcK.name := by
    rw [hrcNm, ← hsigRC.1]
    have hcsOpt := congrArg (fun l => l[c_K.val]?) hcsEq
    have hcMapLt : c_K.val < ((bK.types[s_K]).ctors.map (·.sig.name)).length := by
      rw [List.length_map]; exact c_K.isLt
    rw [List.getElem?_eq_getElem hcMapLt, List.getElem?_eq_getElem hcLt, List.getElem_map] at hcsOpt
    exact (Option.some.inj hcsOpt).symm
  have hrcEq : rc = rcK := row_eq_of_name_eq_cv P.denotes.nodup hrcMem hrcK_P hrcNmEq
  have hcLt1 : c_K.val < (ci.siblingCtors[jE]'hctJ).length := by omega
  have hcLt2 : c_K.val < (syn.registry[a]).specializedCtorBodies.length := by omega
  obtain ⟨peeled, copied, hpeel, hcopy, hspecEq⟩ :=
    (List.forall₂_iff_get.mp hspecF2).2 c_K.val hcLt1 hcLt2
  simp only [List.get_eq_getElem] at hpeel hcopy hspecEq
  obtain ⟨hsKLt, hcKLt, hseedBind⟩ := entry_installed_seed_bind layoutK s_K c_K
  have htypeEq : rc.type = ((bK.types[s_K]).ctors[c_K]).sig.type := by rw [hrcEq, ← hsigRC.2.2]
  have hrcDExpr' : OpenTerm.toClosedDExpr ((bK.types[s_K]).ctors[c_K]).sig.type.toOpen =
      some ((ci.siblingCtors[jE]'hctJ)[c_K.val]'hcLt1) := by
    rw [← htypeEq]; exact hrcDExpr
  have hseedEq : peeled = (synK.seeds[s_K.val]'hsKLt)[c_K.val]'hcKLt := by
    have h1 := hseedBind
    rw [hrcDExpr', Option.bind_some, hnpEq, hpeel] at h1
    exact Option.some.inj h1
  rw [hseedEq] at hcopy
  obtain ⟨out_b, σ₁, τ₁, hout_b, hσ1_pre, hτ1_pre, hrb⟩ :=
    entry_installed_out_body hlay a c_K.val hcLt2
  have hlsEq : (syn.registry[a]).key.rawLevels = ls := congrArg AuxKeyAt.rawLevels hkeyA
  have habsEq : (syn.registry[a]).key.abstractedParams = absDs := congrArg AuxKeyAt.abstractedParams hkeyA
  refine ⟨(synK.seeds[s_K.val]'hsKLt)[c_K.val]'hcKLt, copied, out_b, σ₁, τ₁, ?_, hseedBind, ?_, ?_, hout_b, hσ1_pre, hτ1_pre, hrb⟩
  · simp only [Fin.val_cast]
    rw [List.getElem?_eq_getElem hsKLt, Option.bind_some, List.getElem?_eq_getElem hcKLt]
  · rwa [hparamsEq, ← hlsEq] at hcopy
  · rwa [← habsEq] at hspecEq

/-- Linking registry entry `a` to its container's installing step `inst : Installed P (bev.entry a).η`. -/
theorem entry_installed_ctor_link {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η) :
    let e := bev.entry a
    let key := (syn.registry[a]).key
    let s_K : Fin inst.b.types.length := e.sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    key.containerOcc = (inst.b.types[s_K]).sig.name ∧
    key.containerSort = e.sort.val ∧
    ∃ hspecLen : (syn.registry[a]).specializedCtorBodies.length = (inst.b.types[s_K]).ctors.length,
    ∀ (c : Fin (e.J.nctors e.sort)),
      let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst e.sort)
      ∃ (seed_K copied : DExpr SessionHead) (out_b : DExpr SessionHead) (σ₁ τ₁ : RunState SessionHead Name),
        (inst.syn.seeds[s_K.val]?.bind (·[c_K.val]?)) = some seed_K ∧
        (OpenTerm.toClosedDExpr ((inst.b.types[s_K]).ctors[c_K]).sig.type.toOpen).bind
          (DExpr.peelPis inst.b.params) = some seed_K ∧
        DExpr.copyLevels inst.syn.universes key.rawLevels seed_K = some copied ∧
        (syn.registry[a]).specializedCtorBodies[c_K.val]'(by omega) =
          DExpr.instTerms key.abstractedParams 0 copied ∧
        (syn.outss[b.types.length + a.val]?.bind (·[c_K.val]?)) = some out_b ∧
        σ₁.1 <+: syn.registry ∧ τ₁.1 <+: syn.registry ∧
        ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
          sessionLitSupport b.params (syn.universes.map RawUniv.param) 0
          ((syn.registry[a]).specializedCtorBodies[c_K.val]'(by omega)) σ₁ out_b τ₁ :=
  entry_installed_ctor_link_aux hlay a (bev.entry a).sort (bev.reads.2.2.2.2.2.1 a).1 inst

/-! ### 6. Canonical walks (`CanonWalk`), `partial-replacement.md` §4, and walk typing -/

/-- Canonicalized field walk: `ExposeStepCanon` + `UnannotatesT` on `.pi` domains. -/
inductive CanonWalk (rows₀ : List Row) (unary binary : List Name) :
    OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : CanonWalk rows₀ unary binary x List.nil x
  | expose {x y bs z} : ExposeStepCanon rows₀ x y →
      CanonWalk rows₀ unary binary y bs z →
      CanonWalk rows₀ unary binary x bs z
  | peel {A A' B i bs z} : UnannotatesT unary binary A A' →
      CanonWalk rows₀ unary binary (B.substOne (.free i) 0) bs z →
      CanonWalk rows₀ unary binary (.pi A B) ((i, A') :: bs) z

/-- Lifting a `FieldWalkT` to `CanonWalk` across `OpenTermH.LvlMapEq`. -/
theorem fieldWalkT_to_canonWalk {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {x₀ x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : FieldWalkT rows₀ Avoid Indep unary binary x bs z)
    (hlvl : OpenTermH.LvlMapEq x₀ x) :
    ∃ bs₀ z₀, CanonWalk rows₀ unary binary x₀ bs₀ z₀ ∧
      List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) bs₀ bs ∧
      OpenTermH.LvlMapEq z₀ z := by
  induction hw generalizing x₀ with
  | done => exact ⟨List.nil, x₀, .done, .nil, hlvl⟩
  | expose hstep _ ih =>
    obtain ⟨y₀, hstep₀, hyLvl⟩ := exposeStepT_to_canon hlvl hstep
    obtain ⟨bs₀, z₀, hw₀, hbs, hz⟩ := ih hyLvl
    exact ⟨bs₀, z₀, .expose hstep₀ hw₀, hbs, hz⟩
  | @peel A A' B i bs z hu _ _ _ ih =>
    obtain ⟨A₀, B₀, rfl, hA, _, hSub⟩ := lvlMapEq_peel (openTermH_lvlMapEq_symm hlvl)
    obtain ⟨A₀', hu₀, hA'⟩ := unannotatesT_lvlMapEq (openTermH_lvlMapEq_symm hA) hu
    obtain ⟨bs₀, z₀, hw₀, hbs, hz⟩ := ih (openTermH_lvlMapEq_symm (hSub i))
    exact ⟨(i, A₀') :: bs₀, z₀, .peel hu₀ hw₀, .cons ⟨rfl, hA'⟩ hbs, hz⟩

/-- Transporting `CanonWalk` across `OpenTermH.LvlMapEq`. -/
theorem canonWalk_lvlMapEq {rows₀ : List Row} {unary binary : List Name}
    {x₁ x₂ : OpenTerm} {bs₁ : List OpenBinderT} {z₁ : OpenTerm}
    (hw : CanonWalk rows₀ unary binary x₁ bs₁ z₁)
    (hlvl : OpenTermH.LvlMapEq x₁ x₂) :
    ∃ bs₂ z₂, CanonWalk rows₀ unary binary x₂ bs₂ z₂ ∧
      List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) bs₁ bs₂ ∧
      OpenTermH.LvlMapEq z₁ z₂ := by
  induction hw generalizing x₂ with
  | done => exact ⟨List.nil, x₂, .done, .nil, hlvl⟩
  | expose hstep _ ih =>
    obtain ⟨y₂, hstep₂, hyLvl⟩ := exposeStepCanon_lvlMapEq hlvl hstep
    obtain ⟨bs₂, z₂, hw₂, hbs, hz⟩ := ih hyLvl
    exact ⟨bs₂, z₂, .expose hstep₂ hw₂, hbs, hz⟩
  | @peel A A' B i bs z hu _ ih =>
    obtain ⟨A₂, B₂, rfl, hA, _, hSub⟩ := lvlMapEq_peel hlvl
    obtain ⟨A₂', hu₂, hA'⟩ := unannotatesT_lvlMapEq (openTermH_lvlMapEq_symm hA) hu
    obtain ⟨bs₂, z₂, hw₂, hbs, hz⟩ := ih (hSub i)
    exact ⟨(i, A₂') :: bs₂, z₂, .peel hu₂ hw₂,
      .cons ⟨rfl, openTermH_lvlMapEq_symm hA'⟩ hbs, hz⟩

/-- Monotonicity of `CanonWalk` under row extension. -/
theorem canonWalk_mono_rows {rows₁ rows₂ : List Row} {unary binary : List Name}
    (hsub : ∀ r ∈ rows₁, r ∈ rows₂) {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : CanonWalk rows₁ unary binary x bs z) :
    CanonWalk rows₂ unary binary x bs z := by
  induction hw with
  | done => exact .done
  | expose hstep _ ih =>
    refine .expose ?_ ih
    rcases hstep with h1 | h2 | ⟨n, us, rest, r, v, h, hsp, hr, rest2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨n, us, rest, r, v, h, hsp, hsub r hr, rest2⟩)
  | peel hu _ ih => exact .peel hu ih

/-- Backward `PartialRepl` pullback of a `CanonWalk` (`partial-replacement.md` §4):
every canonical walk on a replaced body pulls back to a canonical walk on the public source
with `PartialRepl`-related peeled domains and exit. -/
theorem canonWalk_partialRepl_bwd {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b : OpenTerm} {bs_b : List OpenBinderT} {z_b : OpenTerm}
    (hpr : PartialRepl P lsB reg s b)
    (hw : CanonWalk rows₀ unary binary b bs_b z_b) :
    ∃ bs_s z_s, CanonWalk rows₀ unary binary s bs_s z_s ∧
      List.Forall₂ (fun p q => p.1 = q.1 ∧ PartialRepl P lsB reg p.2 q.2) bs_s bs_b ∧
      PartialRepl P lsB reg z_s z_b := by
  induction hw generalizing s with
  | done => exact ⟨List.nil, s, .done, .nil, hpr⟩
  | expose hstep _ ih =>
    obtain ⟨s₁, hstepS, hpr₁⟩ := PartialRepl.step_expose_bwd hnd hregClosed hregFormer hpr hstep
    obtain ⟨bs_s, z_s, hw_s, hbs, hz⟩ := ih hpr₁
    exact ⟨bs_s, z_s, .expose hstepS hw_s, hbs, hz⟩
  | @peel A A' B i bs z hu _ ih =>
    obtain ⟨As, Bs, rfl, hprA, hprB⟩ := partialRepl_pi_bwd hpr
    obtain ⟨As', huS, hprA'⟩ := PartialRepl.unannotates_bwd hnd hregFormer hg hprA hu
    have hprSub : PartialRepl P lsB reg (Bs.substOne (.free i) 0) (B.substOne (.free i) 0) :=
      PartialRepl.substOne hregClosed hprB .free 0
    obtain ⟨bs_s, z_s, hw_s, hbs, hz⟩ := ih hprSub
    exact ⟨(i, As') :: bs_s, z_s, .peel huS hw_s, .cons ⟨rfl, hprA'⟩ hbs, hz⟩

/-- Pushing a `CanonWalk` forward through `specOpen`. -/
theorem canonWalk_specOpen {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat} {rows₀ : List Row}
    {unary binary : List Name}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.params.Nodup ∧ Term.LevelsIn r.params v ∧ ∀ x, v.toOpen.freeIn x = false)
    {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : CanonWalk rows₀ unary binary x bs z)
    (hnone : ∀ p ∈ bs, θ p.1 = none) :
    ∃ bs', CanonWalk rows₀ unary binary (specOpen kLevels us θ fl x) bs' (specOpen kLevels us θ fl z) ∧
      List.Forall₂ (fun p q => q.1 = fl p.1 ∧
        UnannotatesT unary binary (specOpen kLevels us θ fl p.2) q.2) bs bs' := by
  induction hw with
  | done => exact ⟨List.nil, .done, .nil⟩
  | expose hstep _ ih =>
    obtain ⟨bs', hw', hbs⟩ := ih hnone
    exact ⟨bs', .expose (specOpen_exposeStepCanon hθ hrows hstep) hw', hbs⟩
  | @peel A A' B i bs z hu _ ih =>
    have hi : θ i = none := hnone (i, A') (List.mem_cons_self ..)
    have hnone' : ∀ p ∈ bs, θ p.1 = none := fun p hp => hnone p (List.mem_cons_of_mem _ hp)
    obtain ⟨A'', hu''⟩ := unannotatesT_total unary binary (specOpen kLevels us θ fl A')
    have huSpec : UnannotatesT unary binary (specOpen kLevels us θ fl A) A'' :=
      specOpen_unannotates hu hu''
    obtain ⟨bs', hw', hbs⟩ := ih hnone'
    rw [specOpen_peel hθ hi B] at hw'
    exact ⟨(fl i, A'') :: bs', .peel huSpec hw', .cons ⟨rfl, hu''⟩ hbs⟩

/-- Matched binder pair between a specialized container walk and an entry walk: same binder ID `i`,
with pre-unannotation domains `A_s`, `A_b` related by `PartialRepl` and unannotated to `p.2` and `q.2`. -/
def MatchedBinder (P : List OpenBinderT) (lsB : List ULevel) (reg : Registry)
    (unaryK binaryK unaryB binaryB : List Name) (p q : OpenBinderT) : Prop :=
  p.1 = q.1 ∧ ∃ A_s A_b,
    PartialRepl P lsB reg A_s A_b ∧
    UnannotatesT unaryK binaryK A_s p.2 ∧
    UnannotatesT unaryB binaryB A_b q.2

/-- Subcase A / Subcase B dichotomy comparing a specialized container `CanonWalk` against an entry
`CanonWalk` under `PartialRepl`. -/
theorem canonWalk_partialRepl_compare {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {unaryK binaryK unaryB binaryB : List Name}
    {s b : OpenTerm} {bs_s bs_b : List OpenBinderT} {z_s z_b : OpenTerm}
    (hws : CanonWalk rows₀ unaryK binaryK s bs_s z_s)
    (hwb : CanonWalk rows₀ unaryB binaryB b bs_b z_b)
    (hpr : PartialRepl P lsB reg s b)
    (hids : ∀ j (hj1 : j < bs_s.length) (hj2 : j < bs_b.length), (bs_s[j]'hj1).1 = (bs_b[j]'hj2).1) :
    (∃ bs_b1 bs_b2 b_m,
      bs_b = bs_b1 ++ bs_b2 ∧
      List.Forall₂ (MatchedBinder P lsB reg unaryK binaryK unaryB binaryB) bs_s bs_b1 ∧
      PartialRepl P lsB reg z_s b_m ∧
      CanonWalk rows₀ unaryB binaryB b_m bs_b2 z_b) ∨
    (∃ bs_s1 bs_s2 s_j,
      bs_s = bs_s1 ++ bs_s2 ∧
      List.Forall₂ (MatchedBinder P lsB reg unaryK binaryK unaryB binaryB) bs_s1 bs_b ∧
      PartialRepl P lsB reg s_j z_b ∧
      CanonWalk rows₀ unaryK binaryK s_j bs_s2 z_s ∧
      ((∃ b', ExposeStepCanon rows₀ z_b b') ∨ (∃ A B, z_b = .pi A B))) := by
  induction hws generalizing b bs_b with
  | done =>
    exact Or.inl ⟨List.nil, bs_b, b, rfl, .nil, hpr, hwb⟩
  | @expose s₁ s₂ bs_s z_s hstepS hws' ih =>
    obtain ⟨b₁, hstepB, hpr₁⟩ := PartialRepl.step_expose_fwd hnd hregClosed hregFormer hpr hstepS
    cases hwb with
    | done =>
      exact Or.inr ⟨List.nil, bs_s, s₁, rfl, .nil, hpr, .expose hstepS hws', Or.inl ⟨b₁, hstepB⟩⟩
    | expose hstepB' hwb' =>
      have hEq := exposeStepCanon_det hnd hstepB hstepB'
      subst hEq
      exact ih hwb' hpr₁ hids
    | peel _ _ =>
      exact absurd hstepB exposeStepCanon_not_pi
  | @peel A_s A_s' B_s i_s bs_s' z_s huS hws' ih =>
    obtain ⟨A_b, B_b, rfl, hprA, hprB⟩ := partialRepl_pi_fwd hpr
    cases hwb with
    | done =>
      exact Or.inr ⟨List.nil, (i_s, A_s') :: bs_s', .pi A_s B_s, rfl, .nil, hpr, .peel huS hws',
        Or.inr ⟨A_b, B_b, rfl⟩⟩
    | expose hstepB _ =>
      exact absurd hstepB exposeStepCanon_not_pi
    | @peel _ A_b' _ i_b bs_b' _ huB hwb' =>
      have hiEq : i_s = i_b := hids 0 (by simp) (by simp)
      subst hiEq
      have hprSub : PartialRepl P lsB reg (B_s.substOne (.free i_s) 0) (B_b.substOne (.free i_s) 0) :=
        PartialRepl.substOne hregClosed hprB .free 0
      have hids' : ∀ j (hj1 : j < bs_s'.length) (hj2 : j < bs_b'.length),
          (bs_s'[j]'hj1).1 = (bs_b'[j]'hj2).1 :=
        fun j hj1 hj2 => hids (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
      have hmatch : MatchedBinder P lsB reg unaryK binaryK unaryB binaryB (i_s, A_s') (i_s, A_b') :=
        ⟨rfl, A_s, A_b, hprA, huS, huB⟩
      rcases ih hwb' hprSub hids' with
        ⟨bs_b1, bs_b2, b_m, hApp, hF2, hprZ, htail⟩ |
        ⟨bs_s1, bs_s2, s_j, hApp, hF2, hprZ, hrem, hnotStop⟩
      · exact Or.inl ⟨(i_s, A_b') :: bs_b1, bs_b2, b_m, by rw [hApp]; rfl, .cons hmatch hF2, hprZ, htail⟩
      · exact Or.inr ⟨(i_s, A_s') :: bs_s1, bs_s2, s_j, by rw [hApp]; rfl, .cons hmatch hF2, hprZ, hrem, hnotStop⟩

private theorem gadgetArg_unique_lists {u₁ b₁ u₂ b₂ : List Name} {x y₁ y₂ : OpenTerm}
    (h₁ : x.gadgetArg u₁ b₁ = some y₁) (h₂ : x.gadgetArg u₂ b₂ = some y₂) : y₁ = y₂ := by
  unfold OpenTerm.gadgetArg at h₁ h₂
  cases hsp : x.spine with
  | mk hd args =>
    rw [hsp] at h₁ h₂
    cases hd with
    | const sh ls =>
      cases sh with
      | name nm =>
        cases ls with
        | nil => cases h₁
        | cons u ls' =>
          cases ls' with
          | cons _ _ => cases h₁
          | nil =>
            cases args with
            | nil => cases h₁
            | cons a rest =>
              cases rest with
              | nil =>
                by_cases c1 : u₁.contains nm = true
                · simp only [c1, ↓reduceIte, Option.some.injEq] at h₁
                  by_cases c2 : u₂.contains nm = true
                  · simp only [c2, ↓reduceIte, Option.some.injEq] at h₂
                    exact h₁.symm.trans h₂
                  · simp only [c2, ↓reduceIte] at h₂; cases h₂
                · simp only [c1, ↓reduceIte] at h₁; cases h₁
              | cons b rest' =>
                cases rest' with
                | nil =>
                  by_cases c1 : b₁.contains nm = true
                  · simp only [c1, ↓reduceIte, Option.some.injEq] at h₁
                    by_cases c2 : b₂.contains nm = true
                    · simp only [c2, ↓reduceIte, Option.some.injEq] at h₂
                      exact h₁.symm.trans h₂
                    · simp only [c2, ↓reduceIte] at h₂; cases h₂
                  · simp only [c1, ↓reduceIte] at h₁; cases h₁
                | cons _ _ => cases h₁
      | priv _ => cases h₁
    | _ => cases h₁

private theorem openTermH_spine_apps_const_cv {Hd : Type} (hd : Hd) (ls : List ULevel)
    (args : List (OpenTermH Hd)) :
    ((OpenTermH.const hd ls).apps args).spine = (.const hd ls, args) := by
  suffices ∀ (acc : List (OpenTermH Hd)),
      (((OpenTermH.const hd ls).apps acc).apps args).spine = (.const hd ls, acc ++ args) by
    simpa [OpenTermH.apps] using this List.nil
  induction args with
  | nil =>
    intro acc
    induction acc using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
      have happ : (OpenTermH.const hd ls).apps (xs ++ [x]) = .app ((OpenTermH.const hd ls).apps xs) x := by
        simp [OpenTermH.apps, List.foldl_append]
      rw [show ((OpenTermH.const hd ls).apps (xs ++ [x])).apps List.nil =
            (OpenTermH.const hd ls).apps (xs ++ [x]) from rfl, happ]
      simp only [OpenTermH.spine, show ((OpenTermH.const hd ls).apps xs).spine = (.const hd ls, xs) from by
        simpa [OpenTermH.apps] using ih]
      simp
  | cons a rest ih =>
    intro acc
    have happ : (((OpenTermH.const hd ls).apps acc).apps (a :: rest)) =
        (((OpenTermH.const hd ls).apps (acc ++ [a])).apps rest) := by
      simp [OpenTermH.apps, List.foldl_append]
    rw [happ, ih (acc ++ [a]), List.append_assoc]; rfl

private theorem partialRepl_app_right_cv {P : List OpenBinderT} {lsB : List ULevel}
    {reg : Registry} {s t f_b a_b : OpenTerm}
    (hpr : PartialRepl P lsB reg s t) (ht : t = .app f_b a_b)
    (hnotPriv : ∀ (a : Fin reg.length) (rest_b : List OpenTerm),
      .app f_b a_b ≠ (OpenTermH.const (.priv a.val) lsB).apps (OpenTermH.vars P ++ rest_b)) :
    ∃ f_s a_s, s = .app f_s a_s ∧ PartialRepl P lsB reg f_s f_b ∧ PartialRepl P lsB reg a_s a_b := by
  cases hpr with
  | app hf ha => injection ht with h1 h2; subst h1; subst h2; exact ⟨_, _, rfl, hf, ha⟩
  | @hit a _ rest_b _ => exact absurd ht.symm (hnotPriv a rest_b)
  | bound | free | sort | const | lam _ _ | pi _ _ | letE _ _ _ | proj _ | natLit | strLit => cases ht

private theorem partialRepl_constName_right_cv {P : List OpenBinderT} {lsB : List ULevel}
    {reg : Registry} {s t : OpenTerm} {nm : Name} {ls : List ULevel}
    (hpr : PartialRepl P lsB reg s t) (ht : t = .const (.name nm) ls) :
    s = .const (.name nm) ls := by
  cases hpr with
  | const => exact ht
  | @hit a _ rest_b _ =>
    exfalso
    have h1 := congrArg OpenTermH.spine ht
    rw [openTermH_spine_apps_const_cv] at h1
    simp [OpenTermH.spine] at h1
  | bound | free | sort | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ | natLit | strLit => cases ht

private theorem partialRepl_gadget_step_both {P : List OpenBinderT} {lsB : List ULevel}
    {reg : Registry} {uK bK uB bB : List Name} {x₁ x₂ b₁ b₂ : OpenTerm}
    (hpr : PartialRepl P lsB reg x₁ b₁)
    (hgaK : x₁.gadgetArg uK bK = some x₂)
    (hgaB : b₁.gadgetArg uB bB = some b₂) :
    PartialRepl P lsB reg x₂ b₂ := by
  have hbEq : b₁ = b₁.spine.1.apps b₁.spine.2 := (openTermH_spine_apps_eq b₁).symm
  unfold OpenTerm.gadgetArg at hgaB
  cases hsp : b₁.spine with
  | mk hd args =>
    rw [hsp] at hgaB hbEq
    cases hd with
    | const sh ls =>
      cases sh with
      | name nm =>
        cases ls with
        | nil => cases hgaB
        | cons u ls' =>
          cases ls' with
          | cons _ _ => cases hgaB
          | nil =>
            cases args with
            | nil => cases hgaB
            | cons a rest =>
              cases rest with
              | nil =>
                by_cases cB : uB.contains nm = true
                · simp only [cB, ↓reduceIte, Option.some.injEq] at hgaB; subst hgaB
                  simp only [OpenTermH.apps, List.foldl] at hbEq
                  obtain ⟨fx, ax, rfl, hfx, hax⟩ := partialRepl_app_right_cv hpr hbEq (fun idx rb hHit => by
                    have h1 := congrArg OpenTermH.spine hHit
                    rw [openTermH_spine_apps_const_cv] at h1
                    simp [OpenTermH.spine] at h1)
                  have hfxEq := partialRepl_constName_right_cv hfx rfl
                  subst hfxEq
                  have hspX : (OpenTermH.app (.const (SessionHead.name nm) ([u])) ax).spine =
                      (.const (SessionHead.name nm) ([u]), ([ax])) := rfl
                  unfold OpenTerm.gadgetArg at hgaK
                  rw [hspX] at hgaK
                  by_cases cK : uK.contains nm = true
                  · simp only [cK, ↓reduceIte, Option.some.injEq] at hgaK; subst hgaK; exact hax
                  · simp only [cK, ↓reduceIte] at hgaK; cases hgaK
                · simp only [cB, ↓reduceIte] at hgaB; cases hgaB
              | cons c rest' =>
                cases rest' with
                | nil =>
                  by_cases cB : bB.contains nm = true
                  · simp only [cB, ↓reduceIte, Option.some.injEq] at hgaB; subst hgaB
                    simp only [OpenTermH.apps, List.foldl] at hbEq
                    obtain ⟨fx, cx, rfl, hfx, _⟩ := partialRepl_app_right_cv hpr hbEq (fun idx rb hHit => by
                      have h1 := congrArg OpenTermH.spine hHit
                      rw [openTermH_spine_apps_const_cv] at h1
                      simp [OpenTermH.spine] at h1)
                    obtain ⟨ffx, ax, rfl, hffx, hax⟩ := partialRepl_app_right_cv hfx rfl (fun idx rb hHit => by
                      have h1 := congrArg OpenTermH.spine hHit
                      rw [openTermH_spine_apps_const_cv] at h1
                      simp [OpenTermH.spine] at h1)
                    have hffxEq := partialRepl_constName_right_cv hffx rfl
                    subst hffxEq
                    have hspX : (OpenTermH.app (.app (.const (SessionHead.name nm) ([u])) ax) cx).spine =
                        (.const (SessionHead.name nm) ([u]), ([ax, cx])) := rfl
                    unfold OpenTerm.gadgetArg at hgaK
                    rw [hspX] at hgaK
                    by_cases cK : bK.contains nm = true
                    · simp only [cK, ↓reduceIte, Option.some.injEq] at hgaK; subst hgaK; exact hax
                    · simp only [cK, ↓reduceIte] at hgaK; cases hgaK
                  · simp only [cB, ↓reduceIte] at hgaB; cases hgaB
                | cons _ _ => cases hgaB
      | priv _ => cases hgaB
    | _ => cases hgaB

/-- Diamond for two gadget lists across `PartialRepl`: given `PartialRepl A_s A_b`,
`UnannotatesT uK bK A_s A_s'`, and `UnannotatesT uB bB A_b A_b'`, there is an intermediate term
`A_mid` with `PartialRepl A_s' A_mid` such that either `A_mid` strips to `A_b'` by `(uB, bB)` or
`A_b'` strips to `A_mid` by `(uK, bK)`. -/
theorem partialRepl_two_unannotates {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {uK bK uB bB : List Name}
    (hgK : GadgetsOK rows₀ uK bK)
    {A_s A_s' A_b A_b' : OpenTerm}
    (hpr : PartialRepl P lsB reg A_s A_b)
    (huK : UnannotatesT uK bK A_s A_s')
    (huB : UnannotatesT uB bB A_b A_b') :
    ∃ A_mid, PartialRepl P lsB reg A_s' A_mid ∧
      (UnannotatesT uB bB A_mid A_b' ∨ UnannotatesT uK bK A_b' A_mid) := by
  induction huK generalizing A_b with
  | done _ => exact ⟨A_b, hpr, Or.inl huB⟩
  | @strip x₁ x₂ y hgaK huK' ih =>
    cases huB with
    | done _ =>
      obtain ⟨A_mid, huMid, hprMid⟩ :=
        PartialRepl.unannotates_fwd hnd hregFormer hgK hpr (.strip hgaK huK')
      exact ⟨A_mid, hprMid, Or.inr huMid⟩
    | @strip b₁ b₂ _ hgaB huB' =>
      exact ih (partialRepl_gadget_step_both hpr hgaK hgaB) huB'

private theorem localMapT_append_singleton_none {xs : List Nat} {n i : Nat}
    (hnd : (xs ++ [i]).Nodup) : localMapT xs n i = none := by
  have hnot : i ∉ xs := by
    rw [List.nodup_append] at hnd
    intro hm; exact hnd.2.2 i hm i (List.mem_singleton_self i) rfl
  simp only [localMapT]
  have hidx : xs.idxOf? i = none := List.idxOf?_eq_none_iff.mpr hnot
  rw [hidx]

private theorem localMapT_append_singleton_self {xs : List Nat} {n i : Nat}
    (hlen : xs.length = n) (hnd : (xs ++ [i]).Nodup) :
    localMapT (xs ++ [i]) (n + 1) i = some (Fin.last n) := by
  have hnot : i ∉ xs := by
    rw [List.nodup_append] at hnd
    intro hm; exact hnd.2.2 i hm i (List.mem_singleton_self i) rfl
  have hidx : (xs ++ [i]).idxOf? i = some n := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by simp [hlen], by rw [List.getElem_append_right (by omega)]; simp [hlen], ?_⟩
    intro j hj heq
    rw [List.getElem_append_left (by omega)] at heq
    exact hnot (heq ▸ List.getElem_mem (by omega))
  simp only [localMapT, hidx, Nat.lt_succ_self, ↓reduceDIte]
  rfl

private theorem localMapT_append_singleton_other {xs : List Nat} {n i y : Nat}
    (hlen : xs.length = n) (hy : y ≠ i) :
    localMapT (xs ++ [i]) (n + 1) y = (localMapT xs n y).map Fin.castSucc := by
  simp only [localMapT]
  cases h : xs.idxOf? y with
  | none =>
    have hnot : y ∉ xs := List.idxOf?_eq_none_iff.mp h
    have hnot2 : y ∉ xs ++ [i] := by simp [hnot, hy]
    rw [List.idxOf?_eq_none_iff.mpr hnot2]; rfl
  | some k =>
    have ⟨hk, hget, hfirst⟩ := List.idxOf?_eq_some_iff.mp h
    have hidx2 : (xs ++ [i]).idxOf? y = some k := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by simp; omega, by rw [List.getElem_append_left hk]; exact hget, ?_⟩
      intro j hj heq
      rw [List.getElem_append_left (by omega)] at heq
      exact hfirst j hj heq
    rw [hidx2]
    have hkn : k < n := by omega
    have hkn1 : k < n + 1 := by omega
    simp only [hkn, hkn1, ↓reduceDIte, Option.map_some]
    rfl

private theorem reads_substOne_freshVar_gen {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    (n0 i : Nat) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ₁ φ₂ : Nat → Option (Var n)}
      {B : OpenTerm} {d : Nat} {e : Expr ζ ps.length n} (hn : n = n0 + 1 + d),
      B.ClosedAt (d + 1) →
      φ₁ i = none → φ₂ i = some ⟨n0, by omega⟩ →
      (∀ y, y ≠ i → φ₂ y = φ₁ y) →
      Reads E .all ρ ps hnd Ξ φ₁ (OpenTerm.close priv B) e →
      Reads E .all ρ ps hnd Ξ φ₂ (OpenTerm.close priv (B.substOne (.free i) d)) e := by
  intro n m Ξ φ₁ φ₂ B d e hn hcl hnone hhi hother hr
  induction B generalizing n m Ξ φ₁ φ₂ d e with
  | bound k =>
    dsimp [OpenTermH.ClosedAt] at hcl
    simp only [OpenTermH.substOne, OpenTermH.mapVars]
    cases hr with
    | bound hlt =>
      split
      · exact .bound hlt
      · split
        · rename_i heq
          have hvar : (⟨n - 1 - k, by omega⟩ : Var n) = ⟨n0, by omega⟩ := Fin.ext (by
            change n - 1 - k = n0; omega)
          rw [hvar]
          exact .free hhi
        · omega
  | free y =>
    simp only [OpenTermH.substOne, OpenTermH.mapVars]
    cases hr with
    | free hy =>
      have hne : y ≠ i := by intro heq; subst heq; rw [hnone] at hy; cases hy
      exact .free (by rw [hother y hne]; exact hy)
  | sort _ => cases hr with | sort hu => exact .sort hu
  | const _ _ => cases hr with | const hls hhd => exact .const hls hhd
  | natLit _ => cases hr with | natLit h => exact .natLit h
  | strLit _ => cases hr with | strLit h => exact .strLit h
  | app f a ihf iha =>
    cases hr with
    | app hf ha => exact .app (ihf hn hcl.1 hnone hhi hother hf) (iha hn hcl.2 hnone hhi hother ha)
  | lam t b iht ihb =>
    cases hr with
    | lam ht hb =>
      refine .lam (iht hn hcl.1 hnone hhi hother ht) (ihb (d := d + 1) (by omega) hcl.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | pi t b iht ihb =>
    cases hr with
    | pi ht hb =>
      refine .pi (iht hn hcl.1 hnone hhi hother ht) (ihb (d := d + 1) (by omega) hcl.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | letE t v b iht ihv ihb =>
    cases hr with
    | letE ht hv hb =>
      refine .letE (iht hn hcl.1 hnone hhi hother ht) (ihv hn hcl.2.1 hnone hhi hother hv)
        (ihb (d := d + 1) (by omega) hcl.2.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | proj o idx s ihs =>
    cases hr with
    | proj hco hdec huniq hlt hfi hs hsty hok hgp =>
      exact .proj hco hdec huniq hlt hfi (ihs hn hcl hnone hhi hother hs) hsty hok hgp

private theorem reads_abstractOne_freshVar_gen {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    (n0 i : Nat) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ₁ φ₂ : Nat → Option (Var n)}
      {t : OpenTerm} {d : Nat} {e : Expr ζ ps.length n} (hn : n = n0 + 1 + d),
      t.ClosedAt d →
      φ₁ i = none → φ₂ i = some ⟨n0, by omega⟩ →
      (∀ y, y ≠ i → φ₂ y = φ₁ y) →
      Reads E .all ρ ps hnd Ξ φ₂ (OpenTerm.close priv t) e →
      Reads E .all ρ ps hnd Ξ φ₁
        (OpenTerm.close priv
          (t.mapVars (fun _ k => .bound k) (fun d' y => if y = i then .bound d' else .free y) d)) e := by
  intro n m Ξ φ₁ φ₂ t d e hn hcl hnone hhi hother hr
  induction t generalizing n m Ξ φ₁ φ₂ d e with
  | bound k =>
    cases hr with | bound hlt => exact .bound hlt
  | free y =>
    simp only [OpenTermH.mapVars]
    cases hr with
    | free hy =>
      by_cases heq : y = i
      · subst heq
        rw [hhi] at hy; injection hy with hvar
        simp only [↓reduceIte, OpenTerm.close]
        have hidx : (⟨n - 1 - d, by omega⟩ : Var n) = ⟨n0, by omega⟩ := Fin.ext (by
          change n - 1 - d = n0; omega)
        rw [← hvar, ← hidx]
        exact .bound (by omega)
      · simp only [heq, ↓reduceIte, OpenTerm.close]
        rw [hother y heq] at hy
        exact .free hy
  | sort _ => cases hr with | sort hu => exact .sort hu
  | const _ _ => cases hr with | const hls hhd => exact .const hls hhd
  | natLit _ => cases hr with | natLit h => exact .natLit h
  | strLit _ => cases hr with | strLit h => exact .strLit h
  | app f a ihf iha =>
    cases hr with
    | app hf ha => exact .app (ihf hn hcl.1 hnone hhi hother hf) (iha hn hcl.2 hnone hhi hother ha)
  | lam t b iht ihb =>
    cases hr with
    | lam ht hb =>
      refine .lam (iht hn hcl.1 hnone hhi hother ht) (ihb (d := d + 1) (by omega) hcl.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | pi t b iht ihb =>
    cases hr with
    | pi ht hb =>
      refine .pi (iht hn hcl.1 hnone hhi hother ht) (ihb (d := d + 1) (by omega) hcl.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | letE t v b iht ihv ihb =>
    cases hr with
    | letE ht hv hb =>
      refine .letE (iht hn hcl.1 hnone hhi hother ht) (ihv hn hcl.2.1 hnone hhi hother hv)
        (ihb (d := d + 1) (by omega) hcl.2.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | proj o idx s ihs =>
    cases hr with
    | proj hco hdec huniq hlt hfi hs hsty hok hgp =>
      exact .proj hco hdec huniq hlt hfi (ihs hn hcl hnone hhi hother hs) hsty hok hgp

private def teleCons {ζ : Sigs} {ℓ n k : Nat} (A : Expr ζ ℓ n)
    (Δ : Ctx ζ ℓ (n + 1) (n + 1 + k)) : Ctx ζ ℓ n (n + (k + 1)) :=
  ((Tele.nil.snoc A) ++ Δ).castEnd (by omega)

private theorem teleCons_append {ζ : Sigs} {ℓ n k : Nat}
    (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) (n + 1 + k)) :
    Γ ++ teleCons A Δ = ((Γ.snoc A) ++ Δ).castEnd (by omega) := by
  unfold teleCons
  have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (T : Ctx ζ ℓ n m₁),
      Γ ++ T.castEnd h = (Γ ++ T).castEnd h := by
    intro m₁ m₂ h T; subst h; rfl
  rw [hgo]
  have hassoc : ∀ {c : Nat} (T : Ctx ζ ℓ (n + 1) c), Γ ++ (Tele.nil.snoc A ++ T) = Γ.snoc A ++ T := by
    intro c T
    induction T with
    | nil => rfl
    | snoc _ B ih => exact congrArg (fun C => C.snoc B) ih
  rw [hassoc Δ]

private theorem teleCons_pi {ζ : Sigs} {ℓ n k : Nat}
    (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) (n + 1 + k))
    (body : Expr ζ ℓ (n + 1 + k)) :
    Ctx.pi (body.rename (Fin.cast (by omega))) (teleCons A Δ) = .forallE A (Ctx.pi body Δ) := by
  unfold teleCons
  have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (T : Ctx ζ ℓ n m₁) (b : Expr ζ ℓ m₁),
      Ctx.pi (b.rename (Fin.cast h)) (T.castEnd h) = Ctx.pi b T := by
    intro m₁ m₂ h T b; subst h
    change Ctx.pi (b.rename Ren.id) T = Ctx.pi b T
    rw [Expr.rename_id]
  rw [hgo, tele_append_pi]
  rfl

private theorem teleCons_snoc {ζ : Sigs} {ℓ n k' : Nat}
    (A : Expr ζ ℓ n) (Δ' : Ctx ζ ℓ (n + 1) (n + 1 + k')) (B : Expr ζ ℓ (n + 1 + k')) :
    teleCons A (Δ'.snoc B) = (teleCons A Δ').snoc (B.rename (Fin.cast (Nat.add_right_comm n 1 k'))) := by
  unfold teleCons
  have hcast : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (T : Ctx ζ ℓ n m₁) (X : Expr ζ ℓ m₁),
      (T.snoc X).castEnd (congrArg Nat.succ h) = (T.castEnd h).snoc (X.rename (Fin.cast h)) := by
    intro m₁ m₂ h T X; subst h
    change T.snoc X = T.snoc (X.rename Ren.id)
    rw [Expr.rename_id]
  exact hcast (Nat.add_right_comm n 1 k') ((Tele.nil.snoc A) ++ Δ') B

private theorem teleCons_proj_zero {ζ : Sigs} {ℓ n k : Nat}
    (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) (n + 1 + k)) :
    (teleCons A Δ).proj ⟨0, Nat.succ_pos k⟩ = A := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' B ih =>
    rw [teleCons_snoc A Δ' B]
    exact (Ctx.proj_castSucc (teleCons A Δ') _ ⟨0, Nat.succ_pos k'⟩).trans ih

private theorem teleCons_proj_succ {ζ : Sigs} {ℓ n k : Nat}
    (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) (n + 1 + k)) (j : Fin k) :
    (teleCons A Δ).proj j.succ =
      (Δ.proj j).rename (Fin.cast (Nat.add_right_comm n 1 j.val)) := by
  induction Δ using Tele.addInduction with
  | nil => exact Fin.elim0 j
  | snoc k' Δ' B ih =>
    rw [teleCons_snoc A Δ' B]
    cases j using Fin.lastCases with
    | last =>
      rw [Ctx.proj_last Δ' B]
      exact Ctx.proj_last (teleCons A Δ') (B.rename (Fin.cast (Nat.add_right_comm n 1 k')))
    | cast j' =>
      rw [Ctx.proj_castSucc Δ' B j']
      exact (Ctx.proj_castSucc (teleCons A Δ') _ j'.succ).trans (ih j')

private theorem teleCons_take_succ {ζ : Sigs} {ℓ n k : Nat}
    (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) (n + 1 + k))
    (j : Nat) (hj : j ≤ k) :
    Γ ++ (teleCons A Δ).take (j + 1) (Nat.succ_le_succ hj) =
      ((Γ.snoc A) ++ Δ.take j hj).castEnd (by omega) := by
  induction j with
  | zero =>
    simp only [Ctx.take_succ, Ctx.take_zero, teleCons_proj_zero]
    rfl
  | succ j' ih =>
    rw [Ctx.take_succ (teleCons A Δ) (j' + 1), Ctx.take_succ Δ j']
    change (Γ ++ (teleCons A Δ).take (j' + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hj))).snoc _ = _
    rw [ih (Nat.le_of_succ_le hj)]
    have hproj : (teleCons A Δ).proj ⟨j' + 1, Nat.succ_lt_succ hj⟩ =
        (Δ.proj ⟨j', hj⟩).rename (Fin.cast (Nat.add_right_comm n 1 j')) :=
      teleCons_proj_succ A Δ ⟨j', hj⟩
    rw [hproj]
    have hcast : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ℓ 0 m₁) (X : Expr ζ ℓ m₁),
        (G.castEnd h).snoc (X.rename (Fin.cast h)) = (G.snoc X).castEnd (congrArg Nat.succ h) := by
      intro m₁ m₂ h G X; subst h
      change G.snoc (X.rename Ren.id) = G.snoc X
      rw [Expr.rename_id]
    exact hcast (Nat.add_right_comm n 1 j') (Γ.snoc A ++ Δ.take j' (Nat.le_of_succ_le hj)) (Δ.proj ⟨j', hj⟩)

/-- Inverting `Reads` on `OpenTermH.bindRaw false bs z` into a binder telescope `Δ` and body `e_z`. -/
theorem reads_bindRaw_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    {bs : List OpenBinderT} {z : OpenTerm} {xs : List Nat} {n : Nat}
    {Γ : Ctx ζ ps.length 0 n} {e : Expr ζ ps.length n} {u : Level ps.length}
    (hxs : xs.length = n) (hndXs : (xs ++ bs.map Prod.fst).Nodup)
    (hΓ : E[Γ] ⊢ ok) (hbs_cl : ∀ p ∈ bs, p.2.ClosedAt 0) (hz_cl : z.ClosedAt 0)
    (hr : Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n) (OpenTerm.close priv (OpenTermH.bindRaw false bs z)) e)
    (hty : E[Γ] ⊢ e : .sort u) :
    ∃ (Δ : Ctx ζ ps.length n (n + bs.length)) (e_z : Expr ζ ps.length (n + bs.length)) (u_z : Level ps.length),
      e = Ctx.pi e_z Δ ∧
      (E[Γ ++ Δ] ⊢ ok) ∧
      (E[Γ ++ Δ] ⊢ e_z : .sort u_z) ∧
      (∀ j : Fin bs.length,
        Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ.take j.val (Nat.le_of_lt j.isLt)))
          (localMapT (xs ++ (bs.take j.val).map Prod.fst) (n + j.val))
          (OpenTerm.close priv (bs[j]).2) (Δ.proj j)) ∧
      Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ))
        (localMapT (xs ++ bs.map Prod.fst) (n + bs.length))
        (OpenTerm.close priv z) e_z := by
  induction bs generalizing xs n Γ e u with
  | nil =>
    exact ⟨.nil, e, u, rfl, hΓ, hty, fun j => Fin.elim0 j, by simpa [OpenTermH.bindRaw] using hr⟩
  | cons p bs' ih =>
    rcases p with ⟨i, A⟩
    have hbs'_cl : ∀ q ∈ bs', q.2.ClosedAt 0 := fun q hq => hbs_cl q (List.mem_cons_of_mem _ hq)
    have hnd1 : (xs ++ [i]).Nodup := by
      have h : xs ++ i :: bs'.map Prod.fst = (xs ++ [i]) ++ bs'.map Prod.fst := by simp [List.append_assoc]
      rw [List.map_cons, h, List.nodup_append] at hndXs
      exact hndXs.1
    have hnd2 : ((xs ++ [i]) ++ bs'.map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hndXs
    cases hr with
    | @pi _ _ _ _ _ _ eA eB hrA hrB =>
      obtain ⟨⟨uA, hA_ty⟩, ⟨uB, hB_ty⟩⟩ := Defeq.forallE_inv hty
      have hΓ' : E[Γ.snoc eA] ⊢ ok := hΓ.snoc ⟨uA, hA_ty⟩
      have hbindCl : (OpenTermH.bindRaw false bs' z).ClosedAt 0 := bindRaw_closedAt hbs'_cl hz_cl
      have habsCl : ((OpenTermH.bindRaw false bs' z).abstractOne i).ClosedAt 1 :=
        openTerm_abstractOne_closedAt hbindCl
      have hrB_sub := reads_substOne_freshVar_gen (n0 := n) (i := i) (d := 0)
        (φ₁ := fun y => (localMapT xs n y).map Fin.castSucc)
        (φ₂ := localMapT (xs ++ [i]) (n + 1))
        rfl habsCl
        (by simp [localMapT_append_singleton_none hnd1])
        (localMapT_append_singleton_self hxs hnd1)
        (fun y hy => localMapT_append_singleton_other hxs hy)
        hrB
      have hsubEq : ((OpenTermH.bindRaw false bs' z).abstractOne i).substOne (.free i) 0 =
          OpenTermH.bindRaw false bs' z := by
        have h1 := openAtDepth_singleton_abstractOne hbindCl i
        have hgo : ∀ (t : OpenTerm) (d : Nat), t.ClosedAt (d + 1) →
            t.substOne (.free i) d =
              t.mapVars (fun d' k => if h : 0 + d' ≤ k ∧ k - (0 + d') < ([i] : List Nat).length then
                .free (([i] : List Nat)[([i] : List Nat).length - 1 - (k - (0 + d'))]'(by omega))
                else .bound k) (fun _ y => .free y) d := by
          intro t; induction t with
          | bound k =>
            intro d hcl; dsimp [OpenTermH.ClosedAt] at hcl
            simp only [OpenTermH.substOne, OpenTermH.mapVars, OpenTermH.shift]
            by_cases hlt : k < d
            · simp only [hlt, ↓reduceIte]
              split
              · omega
              · rfl
            · have heq : k = d := by omega
              subst heq
              simp only [Nat.lt_irrefl, ↓reduceIte]
              split
              · simp
              · simp at *
          | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
          | app f a ihf iha => intro d ⟨h1, h2⟩; exact congrArg₂ OpenTermH.app (ihf d h1) (iha d h2)
          | lam t b iht ihb => intro d ⟨h1, h2⟩; exact congrArg₂ OpenTermH.lam (iht d h1) (ihb (d + 1) h2)
          | pi t b iht ihb => intro d ⟨h1, h2⟩; exact congrArg₂ OpenTermH.pi (iht d h1) (ihb (d + 1) h2)
          | letE t v b iht ihv ihb =>
            intro d ⟨h1, h2, h3⟩
            change OpenTermH.letE (t.substOne (.free i) d) (v.substOne (.free i) d) (b.substOne (.free i) (d + 1)) = _
            rw [iht d h1, ihv d h2, ihb (d + 1) h3]; rfl
          | proj o idx s ihs => intro d h1; exact congrArg (OpenTermH.proj o idx) (ihs d h1)
        rw [hgo _ 0 habsCl]
        exact h1
      rw [hsubEq] at hrB_sub
      obtain ⟨Δ', e_z', u_z, heB, hΓ_end, hz_ty, hdoms, hrz⟩ :=
        ih (xs := xs ++ [i]) (n := n + 1) (Γ := Γ.snoc eA) (by simp [hxs]) hnd2 hΓ' hbs'_cl hrB_sub hB_ty
      have hcast : n + 1 + bs'.length = n + (bs'.length + 1) := by omega
      refine ⟨teleCons eA Δ', e_z'.rename (Fin.cast hcast), u_z, ?_, ?_, ?_, ?_, ?_⟩
      · rw [teleCons_pi, ← heB]
      · rw [teleCons_append]; exact ctxWF_castEnd_cv hcast hΓ_end
      · rw [teleCons_append]
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ps.length 0 m₁) (x : Expr ζ ps.length m₁),
            (E[G] ⊢ x : .sort u_z) → (E[G.castEnd h] ⊢ x.rename (Fin.cast h) : .sort u_z) := by
          intro m₁ m₂ h G x hx; subst h
          change E[G] ⊢ x.rename Ren.id : .sort u_z; rwa [Expr.rename_id]
        exact hgo hcast _ _ hz_ty
      · intro j
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, Ctx.take_zero, List.take_zero, List.map_nil, List.append_nil,
            Nat.add_zero]
          change Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n) (OpenTerm.close priv A)
            ((teleCons eA Δ').proj ⟨0, Nat.succ_pos _⟩)
          rw [teleCons_proj_zero]; exact hrA
        | succ j' =>
          have hdj := hdoms j'
          dsimp only [Fin.val_succ]
          rw [teleCons_proj_succ, teleCons_take_succ]
          have hcastJ : n + 1 + j'.val = n + (j'.val + 1) := Nat.add_right_comm n 1 j'.val
          have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ps.length 0 m₁)
              (ys : List Nat) (t : Term) (x : Expr ζ ps.length m₁),
              Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t x →
              Reads E .all ρ ps hnd (.ofCtx (G.castEnd h)) (localMapT ys m₂) t (x.rename (Fin.cast h)) := by
            intro m₁ m₂ h G ys t x hx; subst h
            change Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t (x.rename Ren.id)
            rwa [Expr.rename_id]
          have hres := hgo hcastJ _ _ _ _ hdj
          simpa [List.append_assoc] using hres
      · rw [teleCons_append]
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ps.length 0 m₁)
            (ys : List Nat) (t : Term) (x : Expr ζ ps.length m₁),
            Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t x →
            Reads E .all ρ ps hnd (.ofCtx (G.castEnd h)) (localMapT ys m₂) t (x.rename (Fin.cast h)) := by
          intro m₁ m₂ h G ys t x hx; subst h
          change Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t (x.rename Ren.id)
          rwa [Expr.rename_id]
        have hres := hgo hcast _ _ _ _ hrz
        simpa [List.append_assoc] using hres
where
  ctxWF_castEnd_cv {m₁ m₂ : Nat} (h : m₁ = m₂) {G : Ctx ζ ps.length 0 m₁} (hG : E[G] ⊢ ok) :
      E[G.castEnd h] ⊢ ok := by subst h; exact hG

/-- Soundness of a `CanonWalk` on typed `Reads`: produces a telescope `Δ` and body `e_z` reading
`bs` and `z` (and `bindRaw false bs z`), `Defeq`-equal to `e_x` at `: .sort u`. -/
theorem canonWalk_reads_bindRaw {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows₀ : List Row} (hdefs : DefRowsRead E ρ rows₀)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : CanonWalk rows₀ unary binary x bs z)
    {xs : List Nat} {n : Nat} {Γ : Ctx ζ ps.length 0 n}
    {e_x : Expr ζ ps.length n} {u : Level ps.length}
    (hxs : xs.length = n) (hndXs : (xs ++ bs.map Prod.fst).Nodup)
    (hΓ : E[Γ] ⊢ ok) (hcl : x.ClosedAt 0)
    (hrx : Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n) (OpenTerm.close priv x) e_x)
    (hty : E[Γ] ⊢ e_x : .sort u) :
    (∀ p ∈ bs, p.2.ClosedAt 0) ∧ z.ClosedAt 0 ∧
    ∃ (Δ : Ctx ζ ps.length n (n + bs.length)) (e_z : Expr ζ ps.length (n + bs.length)) (u_z : Level ps.length),
      (E[Γ ++ Δ] ⊢ ok) ∧
      (E[Γ ++ Δ] ⊢ e_z : .sort u_z) ∧
      (∀ j : Fin bs.length,
        Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ.take j.val (Nat.le_of_lt j.isLt)))
          (localMapT (xs ++ (bs.take j.val).map Prod.fst) (n + j.val))
          (OpenTerm.close priv (bs[j]).2) (Δ.proj j)) ∧
      Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ))
        (localMapT (xs ++ bs.map Prod.fst) (n + bs.length))
        (OpenTerm.close priv z) e_z ∧
      Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n)
        (OpenTerm.close priv (OpenTermH.bindRaw false bs z)) (Ctx.pi e_z Δ) ∧
      (E[Γ] ⊢ e_x ≡ Ctx.pi e_z Δ : .sort u) := by
  induction hw generalizing xs n Γ e_x u with
  | done =>
    exact ⟨(fun _ h => nomatch h), hcl, .nil, e_x, u, hΓ, hty, (fun j => Fin.elim0 j),
      by simpa using hrx, hrx, hty⟩
  | @expose x y bs z hstep _ ih =>
    obtain ⟨hy_cl, e_y, hry, hdeq⟩ :=
      reads_exposeStepCanon hE hdefs hnd (by rw [localTele_ofCtx_toCtx]; exact hΓ) hcl hstep hrx
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty)
    simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq
    obtain ⟨hbs_cl, hz_cl, Δ, e_z, u_z, hΓ_end, hz_ty, hdoms, hrz, hbind, hdeq'⟩ :=
      ih hxs hndXs hΓ hy_cl hry hdeq.right
    exact ⟨hbs_cl, hz_cl, Δ, e_z, u_z, hΓ_end, hz_ty, hdoms, hrz, hbind, hdeq.trans hdeq'⟩
  | @peel A A' B i bs' z hu _ ih =>
    have hnd1 : (xs ++ [i]).Nodup := by
      have h : xs ++ i :: bs'.map Prod.fst = (xs ++ [i]) ++ bs'.map Prod.fst := by simp [List.append_assoc]
      rw [List.map_cons, h, List.nodup_append] at hndXs
      exact hndXs.1
    have hnd2 : ((xs ++ [i]) ++ bs'.map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hndXs
    cases hrx with
    | @pi _ _ _ _ _ _ eA eB hrA hrB =>
      obtain ⟨⟨uA, hA_ty⟩, ⟨uB, hB_ty⟩⟩ := Defeq.forallE_inv hty
      have hsortConv : E[Γ] ⊢ .sort (uA.imax uB) ≡ .sort u typ := by
        have hpiTy := Defeq.forallEDF hA_ty hB_ty hB_ty
        exact Defeq.uniqTy hE hΓ hpiTy hty
      obtain ⟨hA'_cl, eA', hrA', hA_eq⟩ :=
        reads_unannotates hE hdefs hg hnd (by rw [localTele_ofCtx_toCtx]; exact hΓ) hcl.1 hu hrA
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hA_ty)
      simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hA_eq
      have hΓ1 : E[Γ.snoc eA] ⊢ ok := hΓ.snoc ⟨uA, hA_ty⟩
      have hΓ2 : E[Γ.snoc eA'] ⊢ ok := hΓ.snoc ⟨uA, hA_eq.right⟩
      have hce : CtxEquiv E (Γ.snoc eA) (Γ.snoc eA') :=
        CtxEquiv.snoc (ctxEquiv_refl hΓ) (Relation.TransGen.single ⟨uA, hA_eq⟩)
      have hrB_sub : Reads E .all ρ ps hnd (.ofCtx (Γ.snoc eA)) (localMapT (xs ++ [i]) (n + 1))
          (OpenTerm.close priv (B.substOne (.free i) 0)) eB :=
        reads_substOne_freshVar_gen (n0 := n) (i := i) (d := 0)
          (φ₁ := fun y => (localMapT xs n y).map Fin.castSucc)
          (φ₂ := localMapT (xs ++ [i]) (n + 1))
          rfl hcl.2
          (by simp [localMapT_append_singleton_none hnd1])
          (localMapT_append_singleton_self hxs hnd1)
          (fun y hy => localMapT_append_singleton_other hxs hy)
          hrB
      have hrB' : Reads E .all ρ ps hnd (.ofCtx (Γ.snoc eA')) (localMapT (xs ++ [i]) (n + 1))
          (OpenTerm.close priv (B.substOne (.free i) 0)) eB :=
        reads_ctxEquiv hE hnd
          (by rw [localTele_ofCtx_toCtx]; exact hΓ1)
          (by rw [localTele_ofCtx_toCtx]; exact hΓ2)
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hce)
          (fun v => ⟨(Γ.snoc eA).get v, by
            rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]
            exact Defeq.var (hΓ1.get v).choose_spec⟩)
          hrB_sub (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hB_ty)
      have hB_ty' : E[Γ.snoc eA'] ⊢ eB : .sort uB := ctxEquiv_toRight hce hB_ty
      have hsub_cl : (B.substOne (.free i) 0).ClosedAt 0 :=
        openTermH_closedAt_substOne (v := .free i) trivial hcl.2
      obtain ⟨hbs'_cl, hz_cl, Δ', e_z', u_z, hΓ_end, hz_ty, hdoms, hrz, hbind', hB_eq⟩ :=
        ih (xs := xs ++ [i]) (n := n + 1) (Γ := Γ.snoc eA') (by simp [hxs]) hnd2 hΓ2 hsub_cl hrB' hB_ty'
      have hbindCl : (OpenTermH.bindRaw false bs' z).ClosedAt 0 := bindRaw_closedAt hbs'_cl hz_cl
      have hrAbs : Reads E .all ρ ps hnd (.snocVar (.ofCtx Γ) eA')
          (fun y => (localMapT xs n y).map Fin.castSucc)
          (OpenTerm.close priv ((OpenTermH.bindRaw false bs' z).abstractOne i)) (Ctx.pi e_z' Δ') :=
        reads_abstractOne_freshVar_gen (n0 := n) (i := i) (d := 0)
          (φ₁ := fun y => (localMapT xs n y).map Fin.castSucc)
          (φ₂ := localMapT (xs ++ [i]) (n + 1))
          rfl hbindCl
          (by simp [localMapT_append_singleton_none hnd1])
          (localMapT_append_singleton_self hxs hnd1)
          (fun y hy => localMapT_append_singleton_other hxs hy)
          hbind'
      have hrPi : Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n)
          (OpenTerm.close priv (OpenTermH.bindRaw false ((i, A') :: bs') z)) (.forallE eA' (Ctx.pi e_z' Δ')) :=
        .pi hrA' hrAbs
      have hB_eq1 : E[Γ.snoc eA] ⊢ eB ≡ Ctx.pi e_z' Δ' : .sort uB :=
        ctxEquiv_toRight (ctxEquiv_symm hce) hB_eq
      have hpi_eq : E[Γ] ⊢ .forallE eA eB ≡ .forallE eA' (Ctx.pi e_z' Δ') : .sort u :=
        hsortConv.conv (Defeq.forallEDF hA_eq hB_eq1 hB_eq)
      have hcast : n + 1 + bs'.length = n + (bs'.length + 1) := by omega
      refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hA'_cl) (hbs'_cl p), hz_cl,
        teleCons eA' Δ', e_z'.rename (Fin.cast hcast), u_z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [teleCons_append]; exact ctxWF_castEnd_cv hcast hΓ_end
      · rw [teleCons_append]
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ps.length 0 m₁) (x : Expr ζ ps.length m₁),
            (E[G] ⊢ x : .sort u_z) → (E[G.castEnd h] ⊢ x.rename (Fin.cast h) : .sort u_z) := by
          intro m₁ m₂ h G x hx; subst h
          change E[G] ⊢ x.rename Ren.id : .sort u_z; rwa [Expr.rename_id]
        exact hgo hcast _ _ hz_ty
      · intro j
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, Ctx.take_zero, List.take_zero, List.map_nil, List.append_nil,
            Nat.add_zero]
          change Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n) (OpenTerm.close priv A')
            ((teleCons eA' Δ').proj ⟨0, Nat.succ_pos _⟩)
          rw [teleCons_proj_zero]; exact hrA'
        | succ j' =>
          have hdj := hdoms j'
          dsimp only [Fin.val_succ]
          rw [teleCons_proj_succ, teleCons_take_succ]
          have hcastJ : n + 1 + j'.val = n + (j'.val + 1) := Nat.add_right_comm n 1 j'.val
          have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ps.length 0 m₁)
              (ys : List Nat) (t : Term) (x : Expr ζ ps.length m₁),
              Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t x →
              Reads E .all ρ ps hnd (.ofCtx (G.castEnd h)) (localMapT ys m₂) t (x.rename (Fin.cast h)) := by
            intro m₁ m₂ h G ys t x hx; subst h
            change Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t (x.rename Ren.id)
            rwa [Expr.rename_id]
          have hres := hgo hcastJ _ _ _ _ hdj
          simpa [List.append_assoc] using hres
      · rw [teleCons_append]
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : Ctx ζ ps.length 0 m₁)
            (ys : List Nat) (t : Term) (x : Expr ζ ps.length m₁),
            Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t x →
            Reads E .all ρ ps hnd (.ofCtx (G.castEnd h)) (localMapT ys m₂) t (x.rename (Fin.cast h)) := by
          intro m₁ m₂ h G ys t x hx; subst h
          change Reads E .all ρ ps hnd (.ofCtx G) (localMapT ys m₁) t (x.rename Ren.id)
          rwa [Expr.rename_id]
        have hres := hgo hcast _ _ _ _ hrz
        simpa [List.append_assoc] using hres
      · rw [teleCons_pi]; exact hrPi
      · rw [teleCons_pi]; exact hpi_eq
where
  ctxWF_castEnd_cv {m₁ m₂ : Nat} (h : m₁ = m₂) {G : Ctx ζ ps.length 0 m₁} (hG : E[G] ⊢ ok) :
      E[G.castEnd h] ⊢ ok := by subst h; exact hG

/-! ### 7. `abstractParam_copyLevels_instTerms`, `DExprUniformOccs`, `specOrigin_init`, and `aux_recField_isRec` -/

private theorem openAtDepth_lift_closed (xs : List Nat) (amount : Nat) :
    ∀ (d : DExpr SessionHead) (cutoff : Nat),
      (dexprToOpen d).ClosedAt (cutoff + xs.length) →
      openAtDepth (cutoff + amount) xs (dexprToOpen (DExpr.lift amount cutoff d)) =
        openAtDepth cutoff xs (dexprToOpen d) := by
  intro d
  induction d with
  | bound i =>
    intro cutoff hcl
    dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hcl
    unfold DExpr.lift dexprToOpen OpenTerm.ofDExpr openAtDepth OpenTermH.mapVars
    simp only [Nat.add_zero]
    by_cases hlt : i < cutoff
    · have h1 : ¬ (cutoff + amount ≤ i ∧ i - (cutoff + amount) < xs.length) := by omega
      have h2 : ¬ (cutoff ≤ i ∧ i - cutoff < xs.length) := by omega
      simp only [hlt, ↓reduceIte, OpenTerm.ofDExpr, OpenTermH.mapVars, dif_neg h1, dif_neg h2]
    · have h1 : cutoff + amount ≤ i + amount ∧ (i + amount) - (cutoff + amount) < xs.length := by omega
      have h2 : cutoff ≤ i ∧ i - cutoff < xs.length := by omega
      simp only [hlt, ↓reduceIte, OpenTerm.ofDExpr, OpenTermH.mapVars, dif_pos h1, dif_pos h2]
      congr 2; omega
  | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro cutoff ⟨hf, ha⟩
    exact congrArg₂ OpenTermH.app (ihf cutoff hf) (iha cutoff ha)
  | lam t b iht ihb =>
    intro cutoff ⟨ht, hb⟩
    have hlam : ∀ c t' b', openAtDepth c xs (.lam t' b') =
        .lam (openAtDepth c xs t') (openAtDepth (c + 1) xs b') := by
      intro c t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < xs.length then
            .free (xs[xs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    change openAtDepth (cutoff + amount) xs (.lam _ _) = openAtDepth cutoff xs (.lam _ _)
    rw [hlam, hlam, iht cutoff ht]
    have hb' : (dexprToOpen b).ClosedAt ((cutoff + 1) + xs.length) := by
      rwa [show cutoff + 1 + xs.length = cutoff + xs.length + 1 by omega]
    have hcomm : cutoff + amount + 1 = (cutoff + 1) + amount := by omega
    rw [hcomm, ihb (cutoff + 1) hb']
  | pi t b iht ihb =>
    intro cutoff ⟨ht, hb⟩
    change openAtDepth (cutoff + amount) xs (.pi _ _) = openAtDepth cutoff xs (.pi _ _)
    rw [openAtDepth_pi_cv, openAtDepth_pi_cv, iht cutoff ht]
    have hb' : (dexprToOpen b).ClosedAt ((cutoff + 1) + xs.length) := by
      rwa [show cutoff + 1 + xs.length = cutoff + xs.length + 1 by omega]
    have hcomm : cutoff + amount + 1 = (cutoff + 1) + amount := by omega
    rw [hcomm, ihb (cutoff + 1) hb']
  | letE t v b iht ihv ihb =>
    intro cutoff ⟨ht, hv, hb⟩
    have hlet : ∀ c t' v' b', openAtDepth c xs (.letE t' v' b') =
        .letE (openAtDepth c xs t') (openAtDepth c xs v') (openAtDepth (c + 1) xs b') := by
      intro c t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < xs.length then
            .free (xs[xs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    change openAtDepth (cutoff + amount) xs (.letE _ _ _) = openAtDepth cutoff xs (.letE _ _ _)
    rw [hlet, hlet, iht cutoff ht, ihv cutoff hv]
    have hb' : (dexprToOpen b).ClosedAt ((cutoff + 1) + xs.length) := by
      rwa [show cutoff + 1 + xs.length = cutoff + xs.length + 1 by omega]
    have hcomm : cutoff + amount + 1 = (cutoff + 1) + amount := by omega
    rw [hcomm, ihb (cutoff + 1) hb']
  | proj o i s ihs =>
    intro cutoff hs
    exact congrArg (OpenTermH.proj o i) (ihs cutoff hs)

private theorem abstractParam_copyLevels_instTerms_gen
    {kLevels : List Name} {ls : List RawUniv}
    {np_c cb : Nat} {absParams : List (DExpr SessionHead)} {P : List OpenBinderT}
    (hps : absParams.length = np_c)
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length) :
    ∀ (arg : DExpr SessionHead) (inner : Nat) {q arg_c q_c : DExpr SessionHead},
      DExpr.abstractParam np_c cb inner arg = some q →
      DExpr.copyLevels kLevels ls arg = some arg_c →
      DExpr.copyLevels kLevels ls q = some q_c →
      openAtDepth (cb + inner) (P.map Prod.fst) (dexprToOpen (DExpr.instTerms absParams (cb + inner) arg_c)) =
        openAtDepth inner (P.map Prod.fst) (dexprToOpen (DExpr.instTerms absParams inner q_c)) := by
  intro arg
  induction arg with
  | bound idx =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.copyLevels, Option.some.injEq] at hca; subst hca
    simp only [DExpr.abstractParam] at habs
    by_cases h1 : idx < inner
    · simp only [h1, ↓reduceIte, Option.some.injEq] at habs; subst habs
      simp only [DExpr.copyLevels, Option.some.injEq] at hcq; subst hcq
      have h1' : idx < cb + inner := by omega
      simp only [DExpr.instTerms, dite_eq_left h1, dite_eq_left h1']
      unfold dexprToOpen OpenTerm.ofDExpr openAtDepth OpenTermH.mapVars
      have hn1 : ¬ (cb + inner + 0 ≤ idx ∧ idx - (cb + inner + 0) < (P.map Prod.fst).length) := by omega
      have hn2 : ¬ (inner + 0 ≤ idx ∧ idx - (inner + 0) < (P.map Prod.fst).length) := by omega
      simp only [dif_neg hn1, dif_neg hn2]
    · by_cases h2 : idx < inner + cb
      · simp only [h1, h2, ↓reduceIte] at habs; cases habs
      · by_cases h3 : idx < inner + cb + np_c
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at habs; subst habs
          simp only [DExpr.copyLevels, Option.some.injEq] at hcq; subst hcq
          have ha1 : ¬ (idx < cb + inner) := by omega
          have ha2 : idx < cb + inner + absParams.length := by omega
          have hq1 : ¬ (idx - cb < inner) := by omega
          have hq2 : idx - cb < inner + absParams.length := by omega
          simp only [DExpr.instTerms, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hq1, dite_eq_left hq2]
          have hidxEq : absParams.length - 1 - (idx - (cb + inner)) =
              absParams.length - 1 - ((idx - cb) - inner) := by omega
          have hpEq : absParams[absParams.length - 1 - (idx - (cb + inner))]'(by omega) =
              absParams[absParams.length - 1 - ((idx - cb) - inner)]'(by omega) := by
            congr 1
          rw [hpEq]
          let p := absParams[absParams.length - 1 - ((idx - cb) - inner)]'(by omega)
          have hpCl : (dexprToOpen p).ClosedAt (0 + (P.map Prod.fst).length) := by
            simpa using habs_cl p (List.getElem_mem _)
          have hl1 := openAtDepth_lift_closed (P.map Prod.fst) (cb + inner) p 0 hpCl
          have hl2 := openAtDepth_lift_closed (P.map Prod.fst) inner p 0 hpCl
          simp only [Nat.zero_add] at hl1 hl2
          exact hl1.trans hl2.symm
        · simp only [h1, h2, h3, ↓reduceIte] at habs; cases habs
  | sort u =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Option.some.injEq] at habs; subst habs
    rw [hca] at hcq; injection hcq with heq; subst heq
    cases arg_c <;> simp [DExpr.copyLevels] at hca ⊢
    rfl
  | const hd us =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Option.some.injEq] at habs; subst habs
    rw [hca] at hcq; injection hcq with heq; subst heq
    cases arg_c <;> simp [DExpr.copyLevels] at hca ⊢
    rfl
  | natLit n =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Option.some.injEq] at habs; subst habs
    simp only [DExpr.copyLevels, Option.some.injEq] at hca hcq; subst hca; subst hcq; rfl
  | strLit s =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Option.some.injEq] at habs; subst habs
    simp only [DExpr.copyLevels, Option.some.injEq] at hca hcq; subst hca; subst hcq; rfl
  | app f a ihf iha =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨fq, hfq, aq, haq, rfl⟩ := habs
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hca hcq
    obtain ⟨fc, hfc, ac, hac, rfl⟩ := hca
    obtain ⟨fqc, hfqc, aqc, haqc, rfl⟩ := hcq
    exact congrArg₂ OpenTermH.app (ihf inner hfq hfc hfqc) (iha inner haq hac haqc)
  | lam t b iht ihb =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨tq, htq, bq, hbq, rfl⟩ := habs
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hca hcq
    obtain ⟨tc, htc, bc, hbc, rfl⟩ := hca
    obtain ⟨tqc, htqc, bqc, hbqc, rfl⟩ := hcq
    have hlam : ∀ c t' b', openAtDepth c (P.map Prod.fst) (.lam t' b') =
        .lam (openAtDepth c (P.map Prod.fst) t') (openAtDepth (c + 1) (P.map Prod.fst) b') := by
      intro c t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < (P.map Prod.fst).length then
            .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    change openAtDepth (cb + inner) (P.map Prod.fst) (.lam _ _) = openAtDepth inner (P.map Prod.fst) (.lam _ _)
    rw [hlam, hlam, iht inner htq htc htqc]
    have hcomm : cb + inner + 1 = cb + (inner + 1) := by omega
    rw [hcomm, ihb (inner + 1) hbq hbc hbqc]
  | pi t b iht ihb =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨tq, htq, bq, hbq, rfl⟩ := habs
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hca hcq
    obtain ⟨tc, htc, bc, hbc, rfl⟩ := hca
    obtain ⟨tqc, htqc, bqc, hbqc, rfl⟩ := hcq
    change openAtDepth (cb + inner) (P.map Prod.fst) (.pi _ _) = openAtDepth inner (P.map Prod.fst) (.pi _ _)
    rw [openAtDepth_pi_cv, openAtDepth_pi_cv, iht inner htq htc htqc]
    have hcomm : cb + inner + 1 = cb + (inner + 1) := by omega
    rw [hcomm, ihb (inner + 1) hbq hbc hbqc]
  | letE t v b iht ihv ihb =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨tq, htq, vq, hvq, bq, hbq, rfl⟩ := habs
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hca hcq
    obtain ⟨tc, htc, vc, hvc, bc, hbc, rfl⟩ := hca
    obtain ⟨tqc, htqc, vqc, hvqc, bqc, hbqc, rfl⟩ := hcq
    have hlet : ∀ c t' v' b', openAtDepth c (P.map Prod.fst) (.letE t' v' b') =
        .letE (openAtDepth c (P.map Prod.fst) t') (openAtDepth c (P.map Prod.fst) v')
          (openAtDepth (c + 1) (P.map Prod.fst) b') := by
      intro c t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < (P.map Prod.fst).length then
            .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    change openAtDepth (cb + inner) (P.map Prod.fst) (.letE _ _ _) = openAtDepth inner (P.map Prod.fst) (.letE _ _ _)
    rw [hlet, hlet, iht inner htq htc htqc, ihv inner hvq hvc hvqc]
    have hcomm : cb + inner + 1 = cb + (inner + 1) := by omega
    rw [hcomm, ihb (inner + 1) hbq hbc hbqc]
  | proj o i s ihs =>
    intro inner q arg_c q_c habs hca hcq
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨sq, hsq, rfl⟩ := habs
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hca hcq
    obtain ⟨sc, hsc, rfl⟩ := hca
    obtain ⟨sqc, hsqc, rfl⟩ := hcq
    exact congrArg (OpenTermH.proj o i) (ihs inner hsq hsc hsqc)

/-- `DExpr.abstractParam` commutes with `DExpr.copyLevels` and `DExpr.instTerms`:
specializing an argument at depth `cb` then opening `P` at depth `cb` equals specializing the
abstracted parameter at depth `0` then opening `P` at depth `0` (`ctor-valid.md` §3.1). -/
theorem abstractParam_copyLevels_instTerms
    {kLevels : List Name} {ls : List RawUniv}
    {np_c cb : Nat} {absParams : List (DExpr SessionHead)} {P : List OpenBinderT}
    (hps : absParams.length = np_c)
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    {arg q arg_c q_c : DExpr SessionHead}
    (habs : DExpr.abstractParam np_c cb 0 arg = some q)
    (hcopy_arg : DExpr.copyLevels kLevels ls arg = some arg_c)
    (hcopy_q : DExpr.copyLevels kLevels ls q = some q_c) :
    openAtDepth cb (P.map Prod.fst) (dexprToOpen (DExpr.instTerms absParams cb arg_c)) =
      dexprOpenAt P (DExpr.instTerms absParams 0 q_c) := by
  have h := abstractParam_copyLevels_instTerms_gen hps habs_cl arg 0 habs hcopy_arg hcopy_q
  dsimp only [dexprOpenAt]
  simpa only [Nat.add_zero] using h

/-- `ULevel.ofRaw` is injective (`ULevel.toRaw` is its left inverse). -/
theorem ulevel_ofRaw_inj {u₁ u₂ : RawUniv} (h : ULevel.ofRaw u₁ = ULevel.ofRaw u₂) : u₁ = u₂ := by
  have hinv : ∀ u : RawUniv, (ULevel.ofRaw u).toRaw = u := by
    intro u; induction u with
    | zero => rfl
    | succ a ih => exact congrArg RawUniv.succ ih
    | max a b iha ihb => exact congrArg₂ RawUniv.max iha ihb
    | imax a b iha ihb => exact congrArg₂ RawUniv.imax iha ihb
    | param _ => rfl
  rw [← hinv u₁, ← hinv u₂, h]

/-- `dexprOpenAt P` is injective on `DExpr`s closed at `P.length` when `(P.map Prod.fst).Nodup`. -/
theorem dexprOpenAt_inj {P : List OpenBinderT} (hnd : (P.map Prod.fst).Nodup) :
    ∀ {d₁ d₂ : DExpr SessionHead},
      (dexprToOpen d₁).ClosedAt P.length → (dexprToOpen d₂).ClosedAt P.length →
      dexprOpenAt P d₁ = dexprOpenAt P d₂ → d₁ = d₂ := by
  suffices hgen : ∀ (d₁ d₂ : DExpr SessionHead) (cb : Nat),
      (dexprToOpen d₁).ClosedAt (cb + P.length) → (dexprToOpen d₂).ClosedAt (cb + P.length) →
      openAtDepth cb (P.map Prod.fst) (dexprToOpen d₁) =
        openAtDepth cb (P.map Prod.fst) (dexprToOpen d₂) → d₁ = d₂ by
    intro d₁ d₂ h1 h2 heq
    exact hgen d₁ d₂ 0 (by simpa using h1) (by simpa using h2) heq
  intro d₁
  induction d₁ with
  | bound i₁ =>
    intro d₂ cb h1 h2 heq
    dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at h1
    cases d₂ with
    | bound i₂ =>
      dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at h2
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      simp only [Nat.add_zero, List.length_map] at heq
      by_cases hi1 : cb ≤ i₁ ∧ i₁ - cb < P.length
      · by_cases hi2 : cb ≤ i₂ ∧ i₂ - cb < P.length
        · simp only [dif_pos hi1, dif_pos hi2] at heq
          injection heq with hfEq
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have hfin := hinj (a₁ := ⟨P.length - 1 - (i₁ - cb), by simp; omega⟩)
            (a₂ := ⟨P.length - 1 - (i₂ - cb), by simp; omega⟩) hfEq
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          congr 1; omega
        · simp only [dif_pos hi1, dif_neg hi2] at heq; cases heq
      · by_cases hi2 : cb ≤ i₂ ∧ i₂ - cb < P.length
        · simp only [dif_neg hi1, dif_pos hi2] at heq; cases heq
        · simp only [dif_neg hi1, dif_neg hi2] at heq
          injection heq with hiEq; subst hiEq; rfl
    | sort _ | const _ _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
  | sort u₁ =>
    intro d₂ cb _ _ heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | sort u₂ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      injection heq with hu
      exact congrArg DExpr.sort (ulevel_ofRaw_inj hu)
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | const hd₁ ls₁ =>
    intro d₂ cb _ _ heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | const hd₂ ls₂ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      injection heq with hhd hls
      subst hhd
      have hlsEq : ls₁ = ls₂ := List.map_injective_iff.mpr (fun _ _ h => ulevel_ofRaw_inj h) hls
      subst hlsEq; rfl
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | natLit n₁ =>
    intro d₂ cb _ _ heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | natLit n₂ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      injection heq with hn; subst hn; rfl
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | strLit s₁ =>
    intro d₂ cb _ _ heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | strLit s₂ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      injection heq with hs; subst hs; rfl
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | app f₁ a₁ ihf iha =>
    intro d₂ cb h1 h2 heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | app f₂ a₂ =>
      change OpenTermH.app _ _ = OpenTermH.app _ _ at heq
      injection heq with hf ha
      exact congrArg₂ DExpr.app (ihf f₂ cb h1.1 h2.1 hf) (iha a₂ cb h1.2 h2.2 ha)
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | lam t₁ b₁ iht ihb =>
    intro d₂ cb h1 h2 heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | lam t₂ b₂ =>
      have hlam : ∀ c t' b', openAtDepth c (P.map Prod.fst) (.lam t' b') =
          .lam (openAtDepth c (P.map Prod.fst) t') (openAtDepth (c + 1) (P.map Prod.fst) b') := by
        intro c t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
        have h := openTerm_mapVars_shift_cv
          (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < (P.map Prod.fst).length then
              .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (c + d))]'(by omega)) else .bound i)
          (g := fun _ x => .free x) b' 1 0
        rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
      change openAtDepth cb (P.map Prod.fst) (.lam _ _) = openAtDepth cb (P.map Prod.fst) (.lam _ _) at heq
      rw [hlam, hlam] at heq
      injection heq with ht hb
      have hb1 : (dexprToOpen b₁).ClosedAt ((cb + 1) + P.length) := by
        have := h1.2; rwa [show cb + 1 + P.length = cb + P.length + 1 by omega]
      have hb2 : (dexprToOpen b₂).ClosedAt ((cb + 1) + P.length) := by
        have := h2.2; rwa [show cb + 1 + P.length = cb + P.length + 1 by omega]
      exact congrArg₂ DExpr.lam (iht t₂ cb h1.1 h2.1 ht) (ihb b₂ (cb + 1) hb1 hb2 hb)
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | pi t₁ b₁ iht ihb =>
    intro d₂ cb h1 h2 heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | pi t₂ b₂ =>
      change openAtDepth cb (P.map Prod.fst) (.pi _ _) = openAtDepth cb (P.map Prod.fst) (.pi _ _) at heq
      rw [openAtDepth_pi_cv, openAtDepth_pi_cv] at heq
      injection heq with ht hb
      have hb1 : (dexprToOpen b₁).ClosedAt ((cb + 1) + P.length) := by
        have := h1.2; rwa [show cb + 1 + P.length = cb + P.length + 1 by omega]
      have hb2 : (dexprToOpen b₂).ClosedAt ((cb + 1) + P.length) := by
        have := h2.2; rwa [show cb + 1 + P.length = cb + P.length + 1 by omega]
      exact congrArg₂ DExpr.pi (iht t₂ cb h1.1 h2.1 ht) (ihb b₂ (cb + 1) hb1 hb2 hb)
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | letE t₁ v₁ b₁ iht ihv ihb =>
    intro d₂ cb h1 h2 heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | letE t₂ v₂ b₂ =>
      have hlet : ∀ c t' v' b', openAtDepth c (P.map Prod.fst) (.letE t' v' b') =
          .letE (openAtDepth c (P.map Prod.fst) t') (openAtDepth c (P.map Prod.fst) v')
            (openAtDepth (c + 1) (P.map Prod.fst) b') := by
        intro c t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
        have h := openTerm_mapVars_shift_cv
          (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < (P.map Prod.fst).length then
              .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (c + d))]'(by omega)) else .bound i)
          (g := fun _ x => .free x) b' 1 0
        rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
      change openAtDepth cb (P.map Prod.fst) (.letE _ _ _) = openAtDepth cb (P.map Prod.fst) (.letE _ _ _) at heq
      rw [hlet, hlet] at heq
      injection heq with ht hv hb
      have hb1 : (dexprToOpen b₁).ClosedAt ((cb + 1) + P.length) := by
        have := h1.2.2; rwa [show cb + 1 + P.length = cb + P.length + 1 by omega]
      have hb2 : (dexprToOpen b₂).ClosedAt ((cb + 1) + P.length) := by
        have := h2.2.2; rwa [show cb + 1 + P.length = cb + P.length + 1 by omega]
      rw [iht t₂ cb h1.1 h2.1 ht, ihv v₂ cb h1.2.1 h2.2.1 hv, ihb b₂ (cb + 1) hb1 hb2 hb]
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq
  | proj o₁ i₁ s₁ ihs =>
    intro d₂ cb h1 h2 heq
    cases d₂ with
    | bound _ =>
      unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars at heq
      split at heq <;> cases heq
    | proj o₂ i₂ s₂ =>
      change OpenTermH.proj o₁ i₁ _ = OpenTermH.proj o₂ i₂ _ at heq
      injection heq with ho hi hs
      subst ho; subst hi
      exact congrArg (DExpr.proj o₁ i₁) (ihs s₂ cb h1 h2 hs)
    | _ => simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at heq

/-- `DExpr` counterpart of `Term.UniformOccs` (over `SessionHead`, forbidding `.priv` heads). -/
inductive DExprUnif (primaryNames : List Name) (ps : List Name) (np : Nat) :
    Nat → DExpr SessionHead → Prop where
  | occ {d n} : n ∈ primaryNames →
      DExprUnif primaryNames ps np d
        ((List.ofFn fun q : Fin np => DExpr.bound (d + (np - 1 - q.val))).foldl .app
          (.const (.name n) (ps.map RawUniv.param)))
  | const {d n us} : n ∉ primaryNames →
      DExprUnif primaryNames ps np d (.const (.name n) us)
  | app {d f a} : DExprUnif primaryNames ps np d f →
      DExprUnif primaryNames ps np d a →
      DExprUnif primaryNames ps np d (.app f a)
  | lam {d t b} : DExprUnif primaryNames ps np d t →
      DExprUnif primaryNames ps np (d + 1) b →
      DExprUnif primaryNames ps np d (.lam t b)
  | pi {d t b} : DExprUnif primaryNames ps np d t →
      DExprUnif primaryNames ps np (d + 1) b →
      DExprUnif primaryNames ps np d (.pi t b)
  | letE {d t v b} : DExprUnif primaryNames ps np d t →
      DExprUnif primaryNames ps np d v →
      DExprUnif primaryNames ps np (d + 1) b →
      DExprUnif primaryNames ps np d (.letE t v b)
  | proj {d o i s} : o ∉ primaryNames →
      DExprUnif primaryNames ps np d s →
      DExprUnif primaryNames ps np d (.proj (.name o) i s)
  | bound {d i} : DExprUnif primaryNames ps np d (.bound i)
  | sort {d l} : DExprUnif primaryNames ps np d (.sort l)
  | natLit {d k} : (∀ n ∈ natLiteralNames, n ∉ primaryNames) →
      DExprUnif primaryNames ps np d (.natLit k)
  | strLit {d s} : (∀ n ∈ stringLiteralNames, n ∉ primaryNames) →
      DExprUnif primaryNames ps np d (.strLit s)

private theorem toClosedDExpr_term_apps (f : Term) (xs : List Term) :
    ∀ {df : DExpr SessionHead} {dxs : List (DExpr SessionHead)},
      OpenTerm.toClosedDExpr f.toOpen = some df →
      xs.mapM (fun x => OpenTerm.toClosedDExpr x.toOpen) = some dxs →
      OpenTerm.toClosedDExpr (Term.apps f xs).toOpen = some (dxs.foldl .app df) := by
  induction xs generalizing f with
  | nil =>
    intro df dxs hf hxs
    simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hxs
    subst hxs; exact hf
  | cons x rest ih =>
    intro df dxs hf hxs
    simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hxs
    obtain ⟨dx, hdx, drest, hdrest, rfl⟩ := hxs
    have hfa : OpenTerm.toClosedDExpr (Term.app f x).toOpen = some (.app df dx) := by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, hf, hdx, Option.bind_some]; rfl
    exact ih (.app f x) (df := .app df dx) hfa hdrest

private theorem dexprUnif_of_term {N ps : List Name} {np : Nat} :
    ∀ {d : Nat} {t : Term} {de : DExpr SessionHead},
      t.UniformOccs N ps np d →
      OpenTerm.toClosedDExpr t.toOpen = some de →
      DExprUnif N ps np d de := by
  intro d t de hu hto
  induction hu generalizing de with
  | @occ d n hn =>
    have hf : OpenTerm.toClosedDExpr (Term.const n (ps.map ULevel.param)).toOpen =
        some (.const (.name n) (ps.map RawUniv.param)) := by
      simp only [Term.toOpen, OpenTerm.toClosedDExpr, List.map_map, Function.comp_def]
      rfl
    have hxs : (List.ofFn fun q : Fin np => Term.bound (d + (np - 1 - q.val))).mapM
        (fun x => OpenTerm.toClosedDExpr x.toOpen) =
        some (List.ofFn fun q : Fin np => DExpr.bound (d + (np - 1 - q.val))) := by
      have hgo : ∀ (k : Nat) (f : Fin k → Nat),
          (List.ofFn fun q : Fin k => Term.bound (f q)).mapM (fun x => OpenTerm.toClosedDExpr x.toOpen) =
            some (List.ofFn fun q : Fin k => DExpr.bound (f q)) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro f
          simp only [List.ofFn_succ, List.mapM_cons, Term.toOpen, OpenTerm.toClosedDExpr,
            Bind.bind, Pure.pure, Option.pure_def, Option.bind_some, ih]
      exact hgo np (fun q => d + (np - 1 - q.val))
    have htot := toClosedDExpr_term_apps _ _ hf hxs
    rw [htot] at hto; injection hto with hEq; subst hEq
    exact .occ hn
  | const hn =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Option.some.injEq] at hto; subst hto
    exact .const hn
  | app _ _ ihf iha =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at hto
    obtain ⟨df, hdf, da, hda, rfl⟩ := hto
    exact .app (ihf hdf) (iha hda)
  | lam _ _ iht ihb =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at hto
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := hto
    exact .lam (iht hdt) (ihb hdb)
  | pi _ _ iht ihb =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at hto
    obtain ⟨dt, hdt, db, hdb, rfl⟩ := hto
    exact .pi (iht hdt) (ihb hdb)
  | letE _ _ _ iht ihv ihb =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Pure.pure, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at hto
    obtain ⟨dt, hdt, dv, hdv, db, hdb, rfl⟩ := hto
    exact .letE (iht hdt) (ihv hdv) (ihb hdb)
  | proj ho _ ihs =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq] at hto
    obtain ⟨ds, hds, rfl⟩ := hto
    exact .proj ho (ihs hds)
  | bound =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Option.some.injEq] at hto; subst hto; exact .bound
  | free => simp [Term.toOpen, OpenTerm.toClosedDExpr] at hto
  | sort =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Option.some.injEq] at hto; subst hto; exact .sort
  | natLit h =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Option.some.injEq] at hto; subst hto; exact .natLit h
  | strLit h =>
    simp only [Term.toOpen, OpenTerm.toClosedDExpr, Option.some.injEq] at hto; subst hto; exact .strLit h

private theorem dexpr_spine_foldl_app_cv {Hd : Type} (f : DExpr Hd) (xs : List (DExpr Hd)) :
    (xs.foldl DExpr.app f).spine = (f.spine.1, f.spine.2 ++ xs) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, DExpr.spine, List.append_assoc, List.cons_append, List.nil_append]

private theorem dexpr_spine_eq_foldl_cv {Hd : Type} :
    ∀ e : DExpr Hd, e.spine.2.foldl DExpr.app e.spine.1 = e
  | .app f a => by
    have hsp : (DExpr.app f a).spine = (f.spine.1, f.spine.2 ++ [a]) := rfl
    rw [hsp, List.foldl_append]; simp [dexpr_spine_eq_foldl_cv f]
  | .bound _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _
  | .proj _ _ _ | .natLit _ | .strLit _ => rfl

private theorem dexprUnif_pi_inv {N ps : List Name} {np d : Nat} {A B : DExpr SessionHead}
    (hu : DExprUnif N ps np d (.pi A B)) :
    DExprUnif N ps np d A ∧ DExprUnif N ps np (d + 1) B := by
  generalize he : DExpr.pi A B = e at hu
  cases hu with
  | occ =>
    exfalso
    have h1 := congrArg (Prod.fst ∘ DExpr.spine) he
    dsimp only [Function.comp_def] at h1
    rw [dexpr_spine_foldl_app_cv] at h1; simp [DExpr.spine] at h1
  | pi hA hB =>
    injection he with h1 h2; subst h1; subst h2; exact ⟨hA, hB⟩
  | const | app | lam | letE | proj | bound | sort | natLit | strLit => cases he

private theorem dexprUnif_piDomainAt {N ps : List Name} {np : Nat} :
    ∀ {d g : Nat} {e dom : DExpr SessionHead},
      DExprUnif N ps np d e → DExpr.piDomainAt e g = some dom →
      DExprUnif N ps np (d + g) dom := by
  intro d g e dom hu hdom
  induction g generalizing d e with
  | zero =>
    cases e with
    | pi A B =>
      simp only [DExpr.piDomainAt, Option.some.injEq] at hdom; subst hdom
      simpa using (dexprUnif_pi_inv hu).1
    | _ => simp [DExpr.piDomainAt] at hdom
  | succ g ih =>
    cases e with
    | pi A B =>
      simp only [DExpr.piDomainAt] at hdom
      have hres := ih (dexprUnif_pi_inv hu).2 hdom
      rwa [show d + 1 + g = d + (g + 1) by omega] at hres
    | _ => simp [DExpr.piDomainAt] at hdom

private theorem dexpr_mentions_lift {Hd : Type} {T : Hd → Prop} {lit : Bool → Hd → Prop}
    (amount : Nat) :
    ∀ {cutoff : Nat} {e : DExpr Hd},
      e.Mentions T lit → (DExpr.lift amount cutoff e).Mentions T lit := by
  intro cutoff e
  induction e generalizing cutoff with
  | bound _ | sort _ => intro h; exact False.elim h
  | const _ _ | natLit _ | strLit _ => intro h; exact h
  | app _ _ ihf iha => intro h; exact h.elim (Or.inl ∘ ihf) (Or.inr ∘ iha)
  | lam _ _ iht ihb => intro h; exact h.elim (Or.inl ∘ iht) (Or.inr ∘ ihb)
  | pi _ _ iht ihb => intro h; exact h.elim (Or.inl ∘ iht) (Or.inr ∘ ihb)
  | letE _ _ _ iht ihv ihb =>
    intro h; rcases h with h1 | h2 | h3
    · exact Or.inl (iht h1)
    · exact Or.inr (Or.inl (ihv h2))
    · exact Or.inr (Or.inr (ihb h3))
  | proj _ _ _ ihs => intro h; exact h.elim Or.inl (Or.inr ∘ ihs)

private theorem dexpr_mentions_foldl_app {Hd : Type} {T : Hd → Prop} {lit : Bool → Hd → Prop}
    {f : DExpr Hd} {xs : List (DExpr Hd)} {x : DExpr Hd}
    (hx : x ∈ xs) (hm : x.Mentions T lit) :
    (xs.foldl .app f).Mentions T lit := by
  induction xs generalizing f with
  | nil => cases hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hleft : ∀ (g : DExpr Hd) (ys : List (DExpr Hd)),
          g.Mentions T lit → (ys.foldl .app g).Mentions T lit := by
        intro g ys; induction ys generalizing g with
        | nil => exact id
        | cons z zs ihz => intro hg; exact ihz (.app g z) (Or.inl hg)
      exact hleft (.app f x) rest (Or.inr hm)
    · exact ih hmem

private theorem dexpr_copyLevels_foldl_app {Hd : Type} {ps : List Name} {ls : List RawUniv} :
    ∀ (f : DExpr Hd) (xs : List (DExpr Hd)) {c : DExpr Hd},
      DExpr.copyLevels ps ls (xs.foldl .app f) = some c →
      ∃ fc xsc, DExpr.copyLevels ps ls f = some fc ∧
        xs.mapM (DExpr.copyLevels ps ls) = some xsc ∧ c = xsc.foldl .app fc := by
  intro f xs
  induction xs generalizing f with
  | nil => intro c h; exact ⟨c, List.nil, h, rfl, rfl⟩
  | cons x rest ih =>
    intro c h
    obtain ⟨fxc, restc, hfx, hrest, rfl⟩ := ih (.app f x) h
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hfx
    obtain ⟨fc, hfc, xc, hxc, rfl⟩ := hfx
    exact ⟨fc, xc :: restc, hfc, by simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def,
      hxc, hrest, Option.bind_some], rfl⟩

private theorem dexpr_instTerms_foldl_app {Hd : Type} (ds : List (DExpr Hd)) (depth : Nat) :
    ∀ (f : DExpr Hd) (xs : List (DExpr Hd)),
      DExpr.instTerms ds depth (xs.foldl .app f) =
        (xs.map (DExpr.instTerms ds depth)).foldl .app (DExpr.instTerms ds depth f) := by
  intro f xs
  induction xs generalizing f with
  | nil => rfl
  | cons x rest ih => exact ih (.app f x)

/-- If a `DExprUnif`-well-formed term mentions a primary name in `N`, then after
`copyLevels` + `instTerms ds` (where some `ds[j₀]` mentions `T`), the result mentions `T`. -/
private theorem dexprUnif_mentions_copyLevels_instTerms
    {N ps kLevels : List Name} {ls : List RawUniv} {np : Nat}
    {ds : List (DExpr SessionHead)} (hds : ds.length = np)
    {T : SessionHead → Prop}
    (hT : ∃ j₀ : Fin np, (ds[j₀.val]'(by omega)).Mentions T sessionLitSupport) :
    ∀ {d : Nat} {e ec : DExpr SessionHead},
      DExprUnif N ps np d e →
      DExpr.copyLevels kLevels ls e = some ec →
      e.Mentions (fun hd => hd ∈ N.map SessionHead.name) sessionLitSupport →
      (DExpr.instTerms ds d ec).Mentions T sessionLitSupport := by
  intro d e ec hu hcopy hm
  induction hu generalizing ec with
  | @occ d n hn =>
    obtain ⟨fc, xsc, _, hxsc, rfl⟩ := dexpr_copyLevels_foldl_app _ _ hcopy
    have hxsEq : xsc = List.ofFn fun q : Fin np => DExpr.bound (d + (np - 1 - q.val)) := by
      have hgo : ∀ (k : Nat) (f : Fin k → Nat),
          (List.ofFn fun q : Fin k => DExpr.bound (f q) : List (DExpr SessionHead)).mapM
            (DExpr.copyLevels kLevels ls) =
          some (List.ofFn fun q : Fin k => DExpr.bound (f q)) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro f
          simp only [List.ofFn_succ, List.mapM_cons, DExpr.copyLevels, Bind.bind, Pure.pure,
            Option.pure_def, Option.bind_some, ih]
      rw [hgo] at hxsc; exact (Option.some.inj hxsc).symm
    rw [hxsEq, dexpr_instTerms_foldl_app]
    obtain ⟨j₀, hj₀⟩ := hT
    have hmem : DExpr.instTerms ds d (.bound (d + (np - 1 - j₀.val))) ∈
        (List.ofFn fun q : Fin np => DExpr.bound (d + (np - 1 - q.val))).map (DExpr.instTerms ds d) :=
      List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j₀, rfl⟩, rfl⟩
    have hinst : DExpr.instTerms ds d (.bound (d + (np - 1 - j₀.val))) =
        DExpr.lift d 0 (ds[j₀.val]'(by omega)) := by
      have h1 : ¬ (d + (np - 1 - j₀.val) < d) := by omega
      have h2 : d + (np - 1 - j₀.val) < d + ds.length := by omega
      simp only [DExpr.instTerms, dite_eq_right h1, dite_eq_left h2]
      congr 2; omega
    exact dexpr_mentions_foldl_app hmem (hinst ▸ dexpr_mentions_lift d hj₀)
  | const hn =>
    exfalso; simp only [DExpr.Mentions, List.mem_map] at hm
    obtain ⟨n', hn', hEq⟩ := hm; injection hEq with hEq'; exact hn (hEq' ▸ hn')
  | app _ _ ihf iha =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨fc, hfc, ac, hac, rfl⟩ := hcopy
    rcases hm with hf | ha
    · exact Or.inl (ihf hfc hf)
    · exact Or.inr (iha hac ha)
  | lam _ _ iht ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨tc, htc, bc, hbc, rfl⟩ := hcopy
    rcases hm with ht | hb
    · exact Or.inl (iht htc ht)
    · exact Or.inr (ihb hbc hb)
  | pi _ _ iht ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨tc, htc, bc, hbc, rfl⟩ := hcopy
    rcases hm with ht | hb
    · exact Or.inl (iht htc ht)
    · exact Or.inr (ihb hbc hb)
  | letE _ _ _ iht ihv ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨tc, htc, vc, hvc, bc, hbc, rfl⟩ := hcopy
    rcases hm with ht | hv | hb
    · exact Or.inl (iht htc ht)
    · exact Or.inr (Or.inl (ihv hvc hv))
    · exact Or.inr (Or.inr (ihb hbc hb))
  | proj ho _ ihs =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hcopy
    obtain ⟨sc, hsc, rfl⟩ := hcopy
    rcases hm with hmO | hmS
    · exfalso; rw [List.mem_map] at hmO
      obtain ⟨n', hn', hEq⟩ := hmO; injection hEq with hEq'; exact ho (hEq' ▸ hn')
    · exact Or.inr (ihs hsc hmS)
  | bound | sort => exact False.elim hm
  | natLit h =>
    exfalso; obtain ⟨hd, ⟨k, hk, rfl⟩, hmem⟩ := hm
    rw [List.mem_map] at hmem; obtain ⟨n, hn, hEq⟩ := hmem
    injection hEq with hEq'; exact h k hk (hEq' ▸ hn)
  | strLit h =>
    exfalso; obtain ⟨hd, ⟨k, hk, rfl⟩, hmem⟩ := hm
    rw [List.mem_map] at hmem; obtain ⟨n, hn, hEq⟩ := hmem
    injection hEq with hEq'; exact h k hk (hEq' ▸ hn)

private theorem univCopy_param_list {ps : List Name} {ls : List RawUniv}
    (hnd : ps.Nodup) (hlen : ps.length = ls.length) :
    (ps.map RawUniv.param).mapM (fun u => (univCopy ps ls u).map (·.1)) = some ls := by
  have hgo : ∀ (k : Nat) (hk : k ≤ ps.length),
      ((ps.drop k).map RawUniv.param).mapM (fun u => (univCopy ps ls u).map (·.1)) =
        some (ls.drop k) := by
    intro k hk
    induction hrem : ps.length - k generalizing k with
    | zero =>
      have hkEq : k = ps.length := by omega
      subst hkEq
      rw [List.drop_length, List.drop_of_length_le (by omega)]; rfl
    | succ r ih =>
      have hkLt : k < ps.length := by omega
      have hdropP : ps.drop k = ps[k]'hkLt :: ps.drop (k + 1) := List.drop_eq_getElem_cons hkLt
      have hdropL : ls.drop k = ls[k]'(by omega) :: ls.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdropP, hdropL, List.map_cons, List.mapM_cons]
      have hidx : ps.idxOf? (ps[k]'hkLt) = some k := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hkLt, rfl, fun j hj heq => ?_⟩
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hkLt⟩) heq
        have hval := congrArg Fin.val hfin; dsimp only at hval; omega
      have huc : (univCopy ps ls (.param (ps[k]'hkLt))).map (·.1) = some (ls[k]'(by omega)) := by
        simp [univCopy, hidx, List.getElem?_eq_getElem (by omega)]
      rw [huc, ih (k + 1) (by omega) (by omega)]; rfl
  simpa using hgo 0 (Nat.zero_le _)

private theorem dexprToOpen_foldl_app (f : DExpr SessionHead) (xs : List (DExpr SessionHead)) :
    dexprToOpen (xs.foldl .app f) = (dexprToOpen f).apps (xs.map dexprToOpen) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x rest ih => exact ih (.app f x)

private theorem openAtDepth_apps (cb : Nat) (xs : List Nat) (f : OpenTerm) (args : List OpenTerm) :
    openAtDepth cb xs (f.apps args) = (openAtDepth cb xs f).apps (args.map (openAtDepth cb xs)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

private theorem openAtDepth_of_closedAt (xs : List Nat) :
    ∀ {t : OpenTerm} (cb : Nat), t.ClosedAt cb → openAtDepth cb xs t = t := by
  intro t
  induction t with
  | bound i =>
    intro cb hcl; dsimp [OpenTermH.ClosedAt] at hcl
    unfold openAtDepth OpenTermH.mapVars
    have hnot : ¬ (cb + 0 ≤ i ∧ i - (cb + 0) < xs.length) := by omega
    simp only [dif_neg hnot]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro cb ⟨hf, ha⟩; exact congrArg₂ OpenTermH.app (ihf cb hf) (iha cb ha)
  | lam t b iht ihb =>
    intro cb ⟨ht, hb⟩
    have hlam : openAtDepth cb xs (.lam t b) = .lam (openAtDepth cb xs t) (openAtDepth (cb + 1) xs b) := by
      unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
            .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlam, iht cb ht, ihb (cb + 1) hb]
  | pi t b iht ihb =>
    intro cb ⟨ht, hb⟩
    rw [openAtDepth_pi_cv, iht cb ht, ihb (cb + 1) hb]
  | letE t v b iht ihv ihb =>
    intro cb ⟨ht, hv, hb⟩
    have hlet : openAtDepth cb xs (.letE t v b) =
        .letE (openAtDepth cb xs t) (openAtDepth cb xs v) (openAtDepth (cb + 1) xs b) := by
      unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
            .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlet, iht cb ht, ihv cb hv, ihb (cb + 1) hb]
  | proj o i s ihs =>
    intro cb hs; exact congrArg (OpenTermH.proj o i) (ihs cb hs)

private theorem dexprOpenAt_closedAt {P : List OpenBinderT} {d : DExpr SessionHead}
    (hcl : (dexprToOpen d).ClosedAt P.length) : (dexprOpenAt P d).ClosedAt 0 := by
  suffices ∀ (t : OpenTerm) (cb : Nat), t.ClosedAt (cb + P.length) →
      (openAtDepth cb (P.map Prod.fst) t).ClosedAt cb by
    exact this (dexprToOpen d) 0 (by simpa using hcl)
  intro t
  induction t with
  | bound i =>
    intro cb hcl; dsimp [OpenTermH.ClosedAt] at hcl
    unfold openAtDepth OpenTermH.mapVars
    simp only [Nat.add_zero, List.length_map]
    split
    · trivial
    · dsimp [OpenTermH.ClosedAt]; omega
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app f a ihf iha => intro cb ⟨hf, ha⟩; exact ⟨ihf cb hf, iha cb ha⟩
  | lam t b iht ihb =>
    intro cb ⟨ht, hb⟩
    have hlam : openAtDepth cb (P.map Prod.fst) (.lam t b) =
        .lam (openAtDepth cb (P.map Prod.fst) t) (openAtDepth (cb + 1) (P.map Prod.fst) b) := by
      unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < (P.map Prod.fst).length then
            .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlam]
    exact ⟨iht cb ht, ihb (cb + 1) (by rwa [show cb + 1 + P.length = cb + P.length + 1 by omega])⟩
  | pi t b iht ihb =>
    intro cb ⟨ht, hb⟩
    rw [openAtDepth_pi_cv]
    exact ⟨iht cb ht, ihb (cb + 1) (by rwa [show cb + 1 + P.length = cb + P.length + 1 by omega])⟩
  | letE t v b iht ihv ihb =>
    intro cb ⟨ht, hv, hb⟩
    have hlet : openAtDepth cb (P.map Prod.fst) (.letE t v b) =
        .letE (openAtDepth cb (P.map Prod.fst) t) (openAtDepth cb (P.map Prod.fst) v)
          (openAtDepth (cb + 1) (P.map Prod.fst) b) := by
      unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < (P.map Prod.fst).length then
            .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    rw [hlet]
    exact ⟨iht cb ht, ihv cb hv,
      ihb (cb + 1) (by rwa [show cb + 1 + P.length = cb + P.length + 1 by omega])⟩
  | proj o i s ihs => intro cb hs; exact ihs cb hs

private theorem openAtDepth_paramVars_eq (P_K extra_K : List Nat) (inner : Nat) :
    (List.ofFn fun q : Fin P_K.length => DExpr.bound (extra_K.length + inner + (P_K.length - 1 - q.val))).map
      (fun d => openAtDepth inner (P_K ++ extra_K) (dexprToOpen d)) = P_K.map OpenTermH.free := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, dexprToOpen, OpenTerm.ofDExpr,
    openAtDepth, OpenTermH.mapVars, Nat.add_zero, List.length_append]
  have hok : inner ≤ extra_K.length + inner + (P_K.length - 1 - j) ∧
      extra_K.length + inner + (P_K.length - 1 - j) - inner < P_K.length + extra_K.length := by
    simp at h2; omega
  simp only [dif_pos hok]
  congr 1
  rw [List.getElem_append_left (by simp at h2; omega)]
  congr 1; simp at h2; omega

private theorem openAtDepth_instParamVars_eq (P : List OpenBinderT) (extra_b : List Nat)
    (absParams : List (DExpr SessionHead)) (inner : Nat)
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length) :
    (List.ofFn fun q : Fin absParams.length =>
        DExpr.bound (extra_b.length + inner + (absParams.length - 1 - q.val))).map
      (fun d => openAtDepth inner (P.map Prod.fst ++ extra_b)
        (dexprToOpen (DExpr.instTerms absParams (extra_b.length + inner) d))) =
    absParams.map (dexprOpenAt P) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map] at h2
  simp only [List.getElem_map, List.getElem_ofFn, DExpr.instTerms]
  have hnot : ¬ (extra_b.length + inner + (absParams.length - 1 - j) < extra_b.length + inner) := by omega
  have hlt : extra_b.length + inner + (absParams.length - 1 - j) < extra_b.length + inner + absParams.length := by omega
  simp only [dite_eq_right hnot, dite_eq_left hlt]
  have hidx : absParams.length - 1 - (extra_b.length + inner + (absParams.length - 1 - j) - (extra_b.length + inner)) = j := by
    omega
  have hpEq : absParams[absParams.length - 1 - (extra_b.length + inner + (absParams.length - 1 - j) - (extra_b.length + inner))]'(by omega) =
      absParams[j]'h2 := by congr 1
  rw [hpEq, openAtDepth_append_cv]
  have hcl : (dexprToOpen (absParams[j]'h2)).ClosedAt (0 + (P.map Prod.fst).length) := by
    simpa using habs_cl (absParams[j]'h2) (List.getElem_mem h2)
  have hl := openAtDepth_lift_closed (P.map Prod.fst) (extra_b.length + inner) (absParams[j]'h2) 0 hcl
  simp only [Nat.zero_add] at hl
  rw [show inner + extra_b.length = extra_b.length + inner by omega, hl]
  exact openAtDepth_of_closedAt extra_b inner (openTermH_closedAt_mono (Nat.zero_le _)
    (dexprOpenAt_closedAt (habs_cl (absParams[j]'h2) (List.getElem_mem h2))))

private theorem specOrigin_of_dexprUnif
    {N kLevels : List Name} {ls : List RawUniv} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K extra_K extra_b : List Nat} {P : List OpenBinderT}
    {absParams : List (DExpr SessionHead)} {ps : List OpenTerm}
    {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel}
    {hitPs : Fin nK → List OpenTerm}
    (hndK : kLevels.Nodup) (hlenK : kLevels.length = ls.length)
    (hus : us = ls.map ULevel.ofRaw)
    (hps_len : absParams.length = P_K.length) (hps_eq : ps = absParams.map (dexprOpenAt P))
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    (hexLen : extra_K.length = extra_b.length)
    (hθ_P : ∀ q : Fin P_K.length, θ (P_K[q]) = some (ps[q.val]'(by rw [hps_eq, List.length_map, hps_len]; exact q.isLt)))
    (hθ_ex : ∀ x ∈ extra_K, θ x = none)
    (hfl_ex : ∀ j : Fin extra_K.length, fl (extra_K[j]) = extra_b[j.val]'(by omega)) :
    ∀ {inner : Nat} {e ec : DExpr SessionHead},
      DExprUnif N kLevels P_K.length (extra_K.length + inner) e →
      (dexprToOpen e).ClosedAt (extra_K.length + inner + P_K.length) →
      DExpr.copyLevels kLevels ls e = some ec →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        (openAtDepth inner (P_K ++ extra_K) (dexprToOpen e))
        (openAtDepth inner (P.map Prod.fst ++ extra_b)
          (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) ec))) := by
  intro inner e ec hu hcl hcopy
  generalize hcb : extra_K.length + inner = cb at hu
  induction hu generalizing inner ec with
  | @occ d n hn =>
    subst hcb
    obtain ⟨fc, xsc, hfc, hxsc, rfl⟩ := dexpr_copyLevels_foldl_app _ _ hcopy
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hfc
    obtain ⟨lsc, hlsc, rfl⟩ := hfc
    rw [univCopy_param_list hndK hlenK] at hlsc; injection hlsc with hlEq; subst hlEq
    have hxsEq : xsc = List.ofFn fun q : Fin P_K.length => DExpr.bound (extra_K.length + inner + (P_K.length - 1 - q.val)) := by
      have hgo : ∀ (k : Nat) (f : Fin k → Nat),
          (List.ofFn fun q : Fin k => DExpr.bound (f q) : List (DExpr SessionHead)).mapM
            (DExpr.copyLevels kLevels ls) =
          some (List.ofFn fun q : Fin k => DExpr.bound (f q)) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro f
          simp only [List.ofFn_succ, List.mapM_cons, DExpr.copyLevels, Bind.bind, Pure.pure,
            Option.pure_def, Option.bind_some, ih]
      rw [hgo] at hxsc; exact (Option.some.inj hxsc).symm
    rw [hxsEq, dexprToOpen_foldl_app, openAtDepth_apps, dexpr_instTerms_foldl_app,
      dexprToOpen_foldl_app, openAtDepth_apps]
    have hL1 : openAtDepth inner (P_K ++ extra_K) (dexprToOpen (.const (.name n) (kLevels.map RawUniv.param))) =
        .const (.name n) (kLevels.map ULevel.param) := by
      simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, List.map_map, Function.comp_def, ULevel.ofRaw]
    have hR1 : openAtDepth inner (P.map Prod.fst ++ extra_b)
        (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) (.const (.name n) ls))) =
        .const (.name n) us := by
      simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, DExpr.instTerms, hus]
    have hL2 : ((List.ofFn fun q : Fin P_K.length =>
          DExpr.bound (extra_K.length + inner + (P_K.length - 1 - q.val))).map dexprToOpen).map
          (openAtDepth inner (P_K ++ extra_K)) = P_K.map OpenTermH.free := by
      rw [List.map_map]; exact openAtDepth_paramVars_eq P_K extra_K inner
    have hR2 : (((List.ofFn fun q : Fin P_K.length =>
          DExpr.bound (extra_K.length + inner + (P_K.length - 1 - q.val))).map
          (DExpr.instTerms absParams (extra_K.length + inner))).map dexprToOpen).map
          (openAtDepth inner (P.map Prod.fst ++ extra_b)) = ps := by
      rw [List.map_map, List.map_map, hps_eq]
      have hlenSwap : ∀ (k : Nat) (hk : k = absParams.length) (cb : Nat) (hcb : cb = extra_b.length),
          (List.ofFn fun q : Fin k => DExpr.bound (cb + inner + (k - 1 - q.val))).map
            (fun d => openAtDepth inner (P.map Prod.fst ++ extra_b)
              (dexprToOpen (DExpr.instTerms absParams (cb + inner) d))) =
          absParams.map (dexprOpenAt P) := by
        intro k hk cb hcb; subst hk; subst hcb
        exact openAtDepth_instParamVars_eq P extra_b absParams inner habs_cl
      exact hlenSwap P_K.length hps_len.symm extra_K.length hexLen
    rw [hL1, hR1, hL2, hR2]
    simpa only [List.append_nil] using SpecOrigin.occ (rest := List.nil) (rest' := List.nil) hn .nil
  | @const d n us0 hn =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hcopy
    obtain ⟨ls', hls', rfl⟩ := hcopy
    simp only [DExpr.instTerms, dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars]
    refine .const (fun n' hn' hEq => by injection hEq with hEq'; exact hn (hEq' ▸ hn')) (fun _ h => by cases h) ?_
    clear hcl
    induction us0 generalizing ls' with
    | nil =>
      simp only [List.mapM_nil, Pure.pure, Option.pure_def, Option.some.injEq] at hls'; subst hls'; exact .nil
    | cons u rest ih =>
      simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, Option.some.injEq] at hls'
      obtain ⟨u1, ⟨⟨u', r⟩, huc, rfl⟩, rest', hrest', rfl⟩ := hls'
      refine .cons ?_ (ih rest' hrest')
      intro φ
      have heq := univCopy_lvlEq hndK hlenK.symm huc φ
      rw [hus]; exact heq.symm
  | app _ _ ihf iha =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨fc, hfc, ac, hac, rfl⟩ := hcopy
    exact .app (ihf hcl.1 hfc hcb) (iha hcl.2 hac hcb)
  | @lam _ _ b _ _ iht ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨tc, htc, bc, hbc, rfl⟩ := hcopy
    have hlam : ∀ zs c t' b', openAtDepth c zs (.lam t' b') =
        .lam (openAtDepth c zs t') (openAtDepth (c + 1) zs b') := by
      intro zs c t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < zs.length then
            .free (zs[zs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    change SpecOrigin _ _ _ _ _ _ _ _ _ _ (openAtDepth inner _ (.lam _ _)) (openAtDepth inner _ (.lam _ _))
    rw [hlam, hlam]
    have hbCl : (dexprToOpen b).ClosedAt (extra_K.length + (inner + 1) + P_K.length) := by
      have := hcl.2; rwa [show extra_K.length + (inner + 1) + P_K.length = extra_K.length + inner + P_K.length + 1 by omega]
    exact .lam (iht hcl.1 htc hcb) (ihb (inner := inner + 1) hbCl hbc (by omega))
  | @pi _ _ b _ _ iht ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨tc, htc, bc, hbc, rfl⟩ := hcopy
    change SpecOrigin _ _ _ _ _ _ _ _ _ _ (openAtDepth inner _ (.pi _ _)) (openAtDepth inner _ (.pi _ _))
    rw [openAtDepth_pi_cv, openAtDepth_pi_cv]
    have hbCl : (dexprToOpen b).ClosedAt (extra_K.length + (inner + 1) + P_K.length) := by
      have := hcl.2; rwa [show extra_K.length + (inner + 1) + P_K.length = extra_K.length + inner + P_K.length + 1 by omega]
    exact .pi (iht hcl.1 htc hcb) (ihb (inner := inner + 1) hbCl hbc (by omega))
  | @letE _ _ _ b _ _ _ iht ihv ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨tc, htc, vc, hvc, bc, hbc, rfl⟩ := hcopy
    have hlet : ∀ zs c t' v' b', openAtDepth c zs (.letE t' v' b') =
        .letE (openAtDepth c zs t') (openAtDepth c zs v') (openAtDepth (c + 1) zs b') := by
      intro zs c t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
      have h := openTerm_mapVars_shift_cv
        (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < zs.length then
            .free (zs[zs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
        (g := fun _ x => .free x) b' 1 0
      rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
    change SpecOrigin _ _ _ _ _ _ _ _ _ _ (openAtDepth inner _ (.letE _ _ _)) (openAtDepth inner _ (.letE _ _ _))
    rw [hlet, hlet]
    have hbCl : (dexprToOpen b).ClosedAt (extra_K.length + (inner + 1) + P_K.length) := by
      have := hcl.2.2; rwa [show extra_K.length + (inner + 1) + P_K.length = extra_K.length + inner + P_K.length + 1 by omega]
    exact .letE (iht hcl.1 htc hcb) (ihv hcl.2.1 hvc hcb) (ihb (inner := inner + 1) hbCl hbc (by omega))
  | proj _ _ ihs =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hcopy
    obtain ⟨sc, hsc, rfl⟩ := hcopy
    exact .proj (ihs hcl hsc hcb)
  | @bound d idx =>
    subst hcb
    simp only [DExpr.copyLevels, Option.some.injEq] at hcopy; subst hcopy
    dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hcl
    by_cases h1 : idx < inner
    · have h1' : idx < extra_K.length + inner := by omega
      simp only [DExpr.instTerms, dite_eq_left h1']
      unfold dexprToOpen OpenTerm.ofDExpr openAtDepth OpenTermH.mapVars
      have hn1 : ¬ (inner + 0 ≤ idx ∧ idx - (inner + 0) < (P_K ++ extra_K).length) := by omega
      have hn2 : ¬ (inner + 0 ≤ idx ∧ idx - (inner + 0) < (P.map Prod.fst ++ extra_b).length) := by omega
      simp only [dite_eq_right hn1, dite_eq_right hn2]
      exact .bound
    · by_cases h2 : idx < extra_K.length + inner
      · simp only [DExpr.instTerms, dite_eq_left h2]
        unfold dexprToOpen OpenTerm.ofDExpr openAtDepth OpenTermH.mapVars
        have hok1 : inner + 0 ≤ idx ∧ idx - (inner + 0) < (P_K ++ extra_K).length := by simp; omega
        have hok2 : inner + 0 ≤ idx ∧ idx - (inner + 0) < (P.map Prod.fst ++ extra_b).length := by simp; omega
        simp only [dite_eq_left hok1, dite_eq_left hok2]
        have hget1 : (P_K ++ extra_K)[(P_K ++ extra_K).length - 1 - (idx - (inner + 0))]'(by simp; omega) =
            extra_K[extra_K.length - 1 - (idx - inner)]'(by omega) := by
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
        have hget2 : (P.map Prod.fst ++ extra_b)[(P.map Prod.fst ++ extra_b).length - 1 - (idx - (inner + 0))]'(by simp; omega) =
            extra_b[extra_K.length - 1 - (idx - inner)]'(by omega) := by
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
        rw [hget1, hget2, ← hfl_ex ⟨extra_K.length - 1 - (idx - inner), by omega⟩]
        exact .free (hθ_ex _ (List.getElem_mem _))
      · have hlt : idx < extra_K.length + inner + absParams.length := by omega
        simp only [DExpr.instTerms, dite_eq_right h2, dite_eq_left hlt]
        have hok1 : inner + 0 ≤ idx ∧ idx - (inner + 0) < (P_K ++ extra_K).length := by simp; omega
        have hL : openAtDepth inner (P_K ++ extra_K) (dexprToOpen (.bound idx)) =
            .free (P_K[absParams.length - 1 - (idx - (extra_K.length + inner))]'(by omega)) := by
          unfold openAtDepth dexprToOpen OpenTerm.ofDExpr OpenTermH.mapVars
          simp only [dite_eq_left hok1]
          congr 1
          rw [List.getElem_append_left (by simp; omega)]; congr 1; simp; omega
        let qIdx := absParams.length - 1 - (idx - (extra_K.length + inner))
        have hqLt : qIdx < absParams.length := by omega
        have hR : openAtDepth inner (P.map Prod.fst ++ extra_b)
            (dexprToOpen (DExpr.lift (extra_K.length + inner) 0 (absParams[qIdx]'hqLt))) =
            ps[qIdx]'(by rw [hps_eq, List.length_map]; exact hqLt) := by
          rw [openAtDepth_append_cv]
          have hpCl : (dexprToOpen (absParams[qIdx]'hqLt)).ClosedAt (0 + (P.map Prod.fst).length) := by
            simpa using habs_cl (absParams[qIdx]'hqLt) (List.getElem_mem hqLt)
          have hl := openAtDepth_lift_closed (P.map Prod.fst) (extra_K.length + inner) (absParams[qIdx]'hqLt) 0 hpCl
          simp only [Nat.zero_add] at hl
          rw [show inner + extra_b.length = extra_K.length + inner by omega, hl]
          have hcl0 : (openAtDepth 0 (P.map Prod.fst) (dexprToOpen (absParams[qIdx]'hqLt))).ClosedAt inner :=
            openTermH_closedAt_mono (Nat.zero_le _)
              (dexprOpenAt_closedAt (habs_cl (absParams[qIdx]'hqLt) (List.getElem_mem hqLt)))
          rw [openAtDepth_of_closedAt extra_b inner hcl0]
          simp [hps_eq, dexprOpenAt]
        rw [hL, hR]
        exact .param (hθ_P ⟨qIdx, by omega⟩)
  | sort =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hcopy
    obtain ⟨⟨u', r⟩, huc, rfl⟩ := hcopy
    simp only [DExpr.instTerms, dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars]
    refine .sort fun φ => ?_
    have heq := univCopy_lvlEq hndK hlenK.symm huc φ
    rw [hus]; exact heq.symm
  | natLit _ =>
    simp only [DExpr.copyLevels, Option.some.injEq] at hcopy; subst hcopy; exact .natLit
  | strLit _ =>
    simp only [DExpr.copyLevels, Option.some.injEq] at hcopy; subst hcopy; exact .strLit

private theorem dexprUnif_spine_args {N ps : List Name} {np : Nat} :
    ∀ {d : Nat} {e : DExpr SessionHead} {hd : SessionHead} {ls : List RawUniv} {args : List (DExpr SessionHead)},
      DExprUnif N ps np d e → e.spine = (.const hd ls, args) →
      (∀ n ∈ N, hd ≠ .name n) → ∀ a ∈ args, DExprUnif N ps np d a := by
  intro d e hd ls args hu hsp hne
  induction hu generalizing hd ls args with
  | @occ d n hn =>
    rw [dexpr_spine_foldl_app_cv] at hsp
    simp only [DExpr.spine, List.nil_append, Prod.mk.injEq, DExpr.const.injEq] at hsp
    exact absurd hsp.1.1.symm (hne n hn)
  | const _ =>
    simp only [DExpr.spine, Prod.mk.injEq] at hsp
    rcases hsp with ⟨_, rfl⟩; intro _ h; cases h
  | app _ ha ihf _ =>
    simp only [DExpr.spine, Prod.mk.injEq] at hsp
    obtain ⟨h1, rfl⟩ := hsp
    intro x hx
    rcases List.mem_append.mp hx with hL | hR
    · exact ihf (Prod.ext h1 rfl) hne x hL
    · simp only [List.mem_singleton] at hR; subst hR; exact ha
  | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ | bound | sort | natLit _ | strLit _ =>
    simp [DExpr.spine] at hsp

private theorem closedAt_foldl_app_inv {f : DExpr SessionHead} {xs : List (DExpr SessionHead)} {d : Nat}
    (h : (dexprToOpen (xs.foldl .app f)).ClosedAt d) :
    (dexprToOpen f).ClosedAt d ∧ ∀ x ∈ xs, (dexprToOpen x).ClosedAt d := by
  rw [dexprToOpen_foldl_app] at h
  have hgo : ∀ (g : OpenTerm) (ys : List OpenTerm), (g.apps ys).ClosedAt d →
      g.ClosedAt d ∧ ∀ y ∈ ys, y.ClosedAt d := by
    intro g ys; induction ys generalizing g with
    | nil => intro hg; exact ⟨hg, fun _ h => nomatch h⟩
    | cons y rest ih =>
      intro hg; obtain ⟨hgy, hrest⟩ := ih (.app g y) hg
      exact ⟨hgy.1, fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hgy.2) (hrest z)⟩
  obtain ⟨hf, hxs⟩ := hgo _ _ h
  exact ⟨hf, fun x hx => hxs _ (List.mem_map_of_mem hx)⟩

private theorem replaceBodyAt_of_dexprUnif_occ {containers primary privAt litSupport np lsB}
    (hnoPrim : ∀ n ∈ primary, containers n = none) :
    ∀ {cb : Nat} {hd : SessionHead} {ls : List RawUniv} {args : List (DExpr SessionHead)}
      {out : DExpr SessionHead} {σ τ : RunState SessionHead Name},
      hd ∈ primary →
      (∀ a ∈ args, ∃ i, a = .bound i) →
      ReplaceBodyAt containers primary privAt litSupport np lsB cb (args.foldl .app (.const hd ls)) σ out τ →
      out = args.foldl .app (.const hd ls) := by
  intro cb hd ls args out σ τ hhd hargs hrb
  induction args using List.reverseRecOn generalizing out σ τ with
  | nil =>
    cases hrb with
    | existing hhit | allocate hhit =>
      have hsp := hhit.1
      dsimp only [List.foldl, DExpr.spine] at hsp
      injection hsp with h1 _
      injection h1 with hhdEq _
      have h21 := hhit.2.1
      rw [← hhdEq, hnoPrim hd hhd] at h21; cases h21
    | leaf => rfl
  | append_singleton xs x ih =>
    rw [List.foldl_append] at hrb ⊢
    dsimp only [List.foldl] at hrb ⊢
    cases hrb with
    | existing hhit | allocate hhit =>
      have hsp := hhit.1
      simp only [DExpr.spine, dexpr_spine_foldl_app_cv, List.nil_append, Prod.mk.injEq, DExpr.const.injEq] at hsp
      have h21 := hhit.2.1
      rw [← hsp.1.1, hnoPrim hd hhd] at h21; cases h21
    | @app _ _ _ f' a' _ _ _ _ hf ha =>
      have hx := hargs x (List.mem_append_right _ (List.mem_singleton_self x))
      obtain ⟨i, rfl⟩ := hx
      have haEq : a' = DExpr.bound i := by
        cases ha with
        | existing hhit | allocate hhit => simp [ContainerHit, DExpr.spine] at hhit
        | leaf => rfl
      rw [ih (fun a ha' => hargs a (List.mem_append_left _ ha')) hf, haEq]
    | leaf _ => rfl

private theorem specOrigin_of_replaceBodyAt_hit
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {N kLevels : List Name} {ls : List RawUniv} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K extra_K extra_b : List Nat} {P : List OpenBinderT}
    {absParams : List (DExpr SessionHead)} {ps : List OpenTerm}
    {regK : Registry} {hitHead : Fin regK.length → Name} {hitLs : Fin regK.length → List ULevel}
    {hitPs : Fin regK.length → List OpenTerm}
    (hndK : kLevels.Nodup) (hlenK : kLevels.length = ls.length)
    (hus : us = ls.map ULevel.ofRaw)
    (hps_len : absParams.length = P_K.length) (hps_eq : ps = absParams.map (dexprOpenAt P))
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    (hexLen : extra_K.length = extra_b.length)
    (hθ_P : ∀ q : Fin P_K.length, θ (P_K[q]) = some (ps[q.val]'(by rw [hps_eq, List.length_map, hps_len]; exact q.isLt)))
    (hθ_ex : ∀ x ∈ extra_K, θ x = none)
    (hfl_ex : ∀ j : Fin extra_K.length, fl (extra_K[j]) = extra_b[j.val]'(by omega))
    (hcatOcc : ∀ hd ci, containers hd = some ci → hd = .name ci.occ ∧ ci.occ ∉ N)
    (hhitHead : ∀ a₁ : Fin regK.length, hitHead a₁ = (regK[a₁]).key.containerOcc)
    (hhitLs : ∀ a₁ : Fin regK.length, ∃ ls',
      (regK[a₁]).key.rawLevels.mapM (fun u => (univCopy kLevels ls u).map (·.1)) = some ls' ∧
      hitLs a₁ = ls'.map ULevel.ofRaw)
    (hhitPs : ∀ a₁ : Fin regK.length, ∃ ps',
      (regK[a₁]).key.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels kLevels ls q).map (DExpr.instTerms absParams 0)) = some ps' ∧
      hitPs a₁ = ps'.map (dexprOpenAt P))
    {inner cb : Nat} {reg : Registry} {e ec : DExpr SessionHead} {hd : SessionHead} {ls0 : List RawUniv}
    {args absDs : List (DExpr SessionHead)} {ci : ContainerAt SessionHead Name}
    (hcb : extra_K.length + inner = cb)
    (hhit : ContainerHit containers (N.map .name) SessionHead.priv sessionLitSupport reg e hd ls0 args ci)
    (habs : (args.take ci.nparams).mapM (DExpr.abstractParam P_K.length cb 0) = some absDs)
    (aK : Fin regK.length)
    (hkeyK : (regK[aK]).key = ⟨ci.occ, ci.sortIdx, ls0, absDs⟩)
    (hu : DExprUnif N kLevels P_K.length (extra_K.length + inner) e)
    (hcl : (dexprToOpen e).ClosedAt (extra_K.length + inner + P_K.length))
    (hcopy : DExpr.copyLevels kLevels ls e = some ec) :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
      (openAtDepth inner (P_K ++ extra_K)
        (dexprToOpen (privApp SessionHead.priv P_K.length (kLevels.map RawUniv.param) cb aK.val (args.drop ci.nparams))))
      (openAtDepth inner (P.map Prod.fst ++ extra_b)
        (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) ec))) := by
  obtain ⟨rfl, hoccNotN⟩ := hcatOcc hd ci hhit.2.1
  have heEq : e = args.foldl .app (.const (.name ci.occ) ls0) := by
    have h1 := dexpr_spine_eq_foldl_cv e; rw [hhit.1] at h1; exact h1.symm
  subst heEq
  have hclArgs := closedAt_foldl_app_inv hcl
  have hunifArgs := dexprUnif_spine_args (hcb ▸ hu) hhit.1
    (fun n hn hEq => by injection hEq with hEq'; exact hoccNotN (hEq' ▸ hn))
  obtain ⟨fc, argsc, hfc, hargsc, rfl⟩ := dexpr_copyLevels_foldl_app _ _ hcopy
  simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hfc
  obtain ⟨lsc, hlsc, rfl⟩ := hfc
  have hlsMatch : lsc.map ULevel.ofRaw = hitLs aK := by
    obtain ⟨ls', hls', hhitL⟩ := hhitLs aK
    rw [hkeyK] at hls'
    rw [hlsc] at hls'; injection hls' with hEq; subst hEq; exact hhitL.symm
  have hlenArgs : args.length = argsc.length := by
    have hgo : ∀ (xs ys : List (DExpr SessionHead)),
        xs.mapM (DExpr.copyLevels kLevels ls) = some ys → xs.length = ys.length := by
      intro xs; induction xs with
      | nil => intro ys h; simp [Pure.pure, Option.pure_def] at h; subst h; rfl
      | cons x rest ih =>
        intro ys h
        simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
          Option.some.injEq] at h
        obtain ⟨_, _, _, hr, rfl⟩ := h; simp [ih _ hr]
    exact hgo args argsc hargsc
  have hgetCopy : ∀ (j : Nat) (hj : j < args.length),
      DExpr.copyLevels kLevels ls (args[j]'hj) = some (argsc[j]'(by omega)) := by
    have hgo : ∀ (xs ys : List (DExpr SessionHead)),
        xs.mapM (DExpr.copyLevels kLevels ls) = some ys →
        ∀ j (hj : j < xs.length) (hj' : j < ys.length), DExpr.copyLevels kLevels ls (xs[j]'hj) = some (ys[j]'hj') := by
      intro xs; induction xs with
      | nil => intro _ _ j hj; simp at hj
      | cons x rest ih =>
        intro ys h j hj hj'
        simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
          Option.some.injEq] at h
        obtain ⟨y, hy, yr, hyr, rfl⟩ := h
        cases j with
        | zero => exact hy
        | succ j' => exact ih yr hyr j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')
    intro j hj; exact hgo args argsc hargsc j hj (by omega)
  have htakeEq : (argsc.take ci.nparams).map (fun d =>
      openAtDepth inner (P.map Prod.fst ++ extra_b) (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) d))) =
      hitPs aK := by
    obtain ⟨ps', hps', hhitP⟩ := hhitPs aK
    rw [hkeyK] at hps'
    have hlenAbs : absDs.length = (args.take ci.nparams).length := by
      have hgo : ∀ (xs ys : List (DExpr SessionHead)),
          xs.mapM (DExpr.abstractParam P_K.length cb 0) = some ys → ys.length = xs.length := by
        intro xs; induction xs with
        | nil => intro ys h; simp [Pure.pure, Option.pure_def] at h; subst h; rfl
        | cons _ _ ih =>
          intro ys h
          simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨_, _, _, hr, rfl⟩ := h; simp [ih _ hr]
      exact hgo _ _ habs
    have hlenPs : ps'.length = absDs.length := by
      have hgo : ∀ (xs ys : List (DExpr SessionHead)),
          xs.mapM (fun q => (DExpr.copyLevels kLevels ls q).map (DExpr.instTerms absParams 0)) = some ys →
          ys.length = xs.length := by
        intro xs; induction xs with
        | nil => intro ys h; simp [Pure.pure, Option.pure_def] at h; subst h; rfl
        | cons _ _ ih =>
          intro ys h
          simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨_, _, _, hr, rfl⟩ := h; simp [ih _ hr]
      exact hgo _ _ hps'
    rw [hhitP]
    apply List.ext_getElem (by simp [hlenAbs, hlenPs, hlenArgs])
    intro j h1 h2
    simp only [List.length_map, List.length_take] at h1 h2
    simp only [List.getElem_map, List.getElem_take]
    have hjArgs : j < args.length := by omega
    have hjAbs : j < absDs.length := by omega
    have habsJ : DExpr.abstractParam P_K.length cb 0 (args[j]'hjArgs) = some (absDs[j]'hjAbs) := by
      have hgo : ∀ (xs ys : List (DExpr SessionHead)),
          xs.mapM (DExpr.abstractParam P_K.length cb 0) = some ys →
          ∀ k (hk1 : k < xs.length) (hk2 : k < ys.length),
            DExpr.abstractParam P_K.length cb 0 (xs[k]'hk1) = some (ys[k]'hk2) := by
        intro xs; induction xs with
        | nil => intro _ _ k hk; simp at hk
        | cons x rest ih =>
          intro ys h k hk1 hk2
          simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨y, hy, yr, hyr, rfl⟩ := h
          cases k with
          | zero => exact hy
          | succ k' => exact ih yr hyr k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
      have h := hgo (args.take ci.nparams) absDs habs j (by simp; omega) hjAbs
      simpa [List.getElem_take] using h
    have hpsJ : (DExpr.copyLevels kLevels ls (absDs[j]'hjAbs)).map (DExpr.instTerms absParams 0) =
        some (ps'[j]'(by omega)) := by
      have hgo : ∀ (xs ys : List (DExpr SessionHead)),
          xs.mapM (fun q => (DExpr.copyLevels kLevels ls q).map (DExpr.instTerms absParams 0)) = some ys →
          ∀ k (hk1 : k < xs.length) (hk2 : k < ys.length),
            (DExpr.copyLevels kLevels ls (xs[k]'hk1)).map (DExpr.instTerms absParams 0) = some (ys[k]'hk2) := by
        intro xs; induction xs with
        | nil => intro _ _ k hk; simp at hk
        | cons x rest ih =>
          intro ys h k hk1 hk2
          simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨y, hy, yr, hyr, rfl⟩ := h
          cases k with
          | zero => exact hy
          | succ k' => exact ih yr hyr k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
      exact hgo absDs ps' hps' j hjAbs (by omega)
    simp only [Option.map_eq_some_iff] at hpsJ
    obtain ⟨qc, hqc, hpsEq⟩ := hpsJ
    rw [← hpsEq]
    have hcomm := abstractParam_copyLevels_instTerms hps_len habs_cl (hcb ▸ habsJ) (hgetCopy j hjArgs) hqc
    rw [openAtDepth_append_cv, show inner + extra_b.length = extra_K.length + inner by omega, hcomm]
    have hqcCl : (dexprToOpen (DExpr.instTerms absParams 0 qc)).ClosedAt P.length := by
      have hclQ : (dexprToOpen (absDs[j]'hjAbs)).ClosedAt P_K.length := by
        have hgo : ∀ (cb0 inner0 : Nat) (x y : DExpr SessionHead),
            DExpr.abstractParam P_K.length cb0 inner0 x = some y →
            (dexprToOpen y).ClosedAt (inner0 + P_K.length) := by
          intro cb0 inner0 x; induction x generalizing inner0 with
          | bound idx =>
            intro y h; simp only [DExpr.abstractParam] at h
            split at h
            · injection h with h; subst h; dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; omega
            · split at h
              · cases h
              · split at h
                · injection h with h; subst h; dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; omega
                · cases h
          | sort _ | const _ _ | natLit _ | strLit _ =>
            intro y h; simp only [DExpr.abstractParam, Option.some.injEq] at h; subst h; trivial
          | app f a ihf iha =>
            intro y h; simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨fy, hfy, ay, hay, rfl⟩ := h; exact ⟨ihf inner0 _ hfy, iha inner0 _ hay⟩
          | lam t b iht ihb =>
            intro y h; simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨ty, hty, by', hby, rfl⟩ := h
            exact ⟨iht inner0 _ hty, by have := ihb (inner0 + 1) _ hby; rwa [show inner0 + 1 + P_K.length = inner0 + P_K.length + 1 by omega] at this⟩
          | pi t b iht ihb =>
            intro y h; simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨ty, hty, by', hby, rfl⟩ := h
            exact ⟨iht inner0 _ hty, by have := ihb (inner0 + 1) _ hby; rwa [show inner0 + 1 + P_K.length = inner0 + P_K.length + 1 by omega] at this⟩
          | letE t v b iht ihv ihb =>
            intro y h; simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨ty, hty, vy, hvy, by', hby, rfl⟩ := h
            exact ⟨iht inner0 _ hty, ihv inner0 _ hvy, by have := ihb (inner0 + 1) _ hby; rwa [show inner0 + 1 + P_K.length = inner0 + P_K.length + 1 by omega] at this⟩
          | proj o i s ihs =>
            intro y h; simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨sy, hsy, rfl⟩ := h; exact ihs inner0 sy hsy
        simpa using hgo cb 0 _ _ habsJ
      have hclCopy : ∀ {x y : DExpr SessionHead} {d0 : Nat},
          (dexprToOpen x).ClosedAt d0 → DExpr.copyLevels kLevels ls x = some y → (dexprToOpen y).ClosedAt d0 := by
        intro x; induction x with
        | bound _ =>
          intro y d0 hx hc; simp only [DExpr.copyLevels, Option.some.injEq] at hc; subst hc; exact hx
        | sort _ | const _ _ | natLit _ | strLit _ =>
          intro y d0 _ hc; cases y <;> simp [DExpr.copyLevels] at hc <;> trivial
        | app _ _ ih1 ih2 =>
          intro y d0 ⟨h1, h2⟩ hc
          simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
          obtain ⟨_, hc1, _, hc2, rfl⟩ := hc; exact ⟨ih1 h1 hc1, ih2 h2 hc2⟩
        | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
          intro y d0 ⟨h1, h2⟩ hc
          simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
          obtain ⟨_, hc1, _, hc2, rfl⟩ := hc; exact ⟨ih1 h1 hc1, ih2 h2 hc2⟩
        | letE _ _ _ ih1 ih2 ih3 =>
          intro y d0 ⟨h1, h2, h3⟩ hc
          simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
          obtain ⟨_, hc1, _, hc2, _, hc3, rfl⟩ := hc; exact ⟨ih1 h1 hc1, ih2 h2 hc2, ih3 h3 hc3⟩
        | proj _ _ _ ih1 =>
          intro y d0 h1 hc
          simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
          obtain ⟨w, hc1, rfl⟩ := hc; exact ih1 (y := w) h1 hc1
      have hclInst : ∀ {x : DExpr SessionHead} {d0 : Nat},
          (dexprToOpen x).ClosedAt (d0 + absParams.length) →
          (dexprToOpen (DExpr.instTerms absParams d0 x)).ClosedAt (d0 + P.length) := by
        intro x; induction x with
        | bound idx =>
          intro d0 hx; dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hx
          by_cases h1 : idx < d0
          · simp only [DExpr.instTerms, dite_eq_left h1]
            dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; omega
          · simp only [DExpr.instTerms, dite_eq_right h1, dite_eq_left hx]
            have hp := habs_cl (absParams[absParams.length - 1 - (idx - d0)]'(by omega)) (List.getElem_mem _)
            have hliftCl : ∀ (z : DExpr SessionHead) (c0 : Nat),
                (dexprToOpen z).ClosedAt (c0 + P.length) →
                (dexprToOpen (DExpr.lift d0 c0 z)).ClosedAt (c0 + d0 + P.length) := by
              intro z; induction z with
              | bound i =>
                intro c0 hz; dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hz
                dsimp [DExpr.lift, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; split <;> omega
              | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
              | app _ _ ih1 ih2 => intro c0 ⟨h1, h2⟩; exact ⟨ih1 c0 h1, ih2 c0 h2⟩
              | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
                intro c0 ⟨h1, h2⟩
                exact ⟨ih1 c0 h1, by have := ih2 (c0 + 1) (by rwa [show c0 + 1 + P.length = c0 + P.length + 1 by omega]); rwa [show c0 + 1 + d0 + P.length = c0 + d0 + P.length + 1 by omega] at this⟩
              | letE _ _ _ ih1 ih2 ih3 =>
                intro c0 ⟨h1, h2, h3⟩
                exact ⟨ih1 c0 h1, ih2 c0 h2, by have := ih3 (c0 + 1) (by rwa [show c0 + 1 + P.length = c0 + P.length + 1 by omega]); rwa [show c0 + 1 + d0 + P.length = c0 + d0 + P.length + 1 by omega] at this⟩
              | proj _ _ _ ih1 => intro c0 h1; exact ih1 c0 h1
            simpa using hliftCl _ 0 (by simpa using hp)
        | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
        | app _ _ ih1 ih2 => intro d0 ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
        | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
          intro d0 ⟨h1, h2⟩
          exact ⟨ih1 h1, by have := ih2 (d0 := d0 + 1) (by rwa [show d0 + 1 + absParams.length = d0 + absParams.length + 1 by omega]); rwa [show d0 + 1 + P.length = d0 + P.length + 1 by omega] at this⟩
        | letE _ _ _ ih1 ih2 ih3 =>
          intro d0 ⟨h1, h2, h3⟩
          exact ⟨ih1 h1, ih2 h2, by have := ih3 (d0 := d0 + 1) (by rwa [show d0 + 1 + absParams.length = d0 + absParams.length + 1 by omega]); rwa [show d0 + 1 + P.length = d0 + P.length + 1 by omega] at this⟩
        | proj _ _ _ ih1 => intro d0 h1; exact ih1 h1
      simpa using hclInst (d0 := 0) (by simpa [hps_len] using hclCopy hclQ hqc)
    exact openAtDepth_of_closedAt extra_b inner (openTermH_closedAt_mono (Nat.zero_le _)
      (dexprOpenAt_closedAt hqcCl))
  have hdropF2 : List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs)
      ((args.drop ci.nparams).map (fun d => openAtDepth inner (P_K ++ extra_K) (dexprToOpen d)))
      ((argsc.drop ci.nparams).map (fun d =>
        openAtDepth inner (P.map Prod.fst ++ extra_b) (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) d)))) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenArgs], fun j hj1 hj2 => ?_⟩
    simp only [List.length_map, List.length_drop] at hj1 hj2
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_drop]
    have hjA : ci.nparams + j < args.length := by omega
    exact specOrigin_of_dexprUnif hndK hlenK hus hps_len hps_eq habs_cl hexLen hθ_P hθ_ex hfl_ex
      (hcb ▸ hunifArgs _ (List.getElem_mem hjA)) (hclArgs.2 _ (List.getElem_mem hjA)) (hgetCopy (ci.nparams + j) hjA)
  have hL : openAtDepth inner (P_K ++ extra_K) (dexprToOpen (privApp SessionHead.priv P_K.length (kLevels.map RawUniv.param) cb aK.val (args.drop ci.nparams))) =
      (OpenTermH.const (.priv aK.val) (kLevels.map ULevel.param)).apps
        (P_K.map OpenTermH.free ++ (args.drop ci.nparams).map (fun d => openAtDepth inner (P_K ++ extra_K) (dexprToOpen d))) := by
    unfold privApp
    rw [dexprToOpen_foldl_app, openAtDepth_apps, List.map_append, List.map_append, ← hcb]
    congr 1
    · simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, List.map_map, Function.comp_def, ULevel.ofRaw]
    · congr 1
      · rw [List.map_map]; exact openAtDepth_paramVars_eq P_K extra_K inner
      · rw [List.map_map]; rfl
  have hR : openAtDepth inner (P.map Prod.fst ++ extra_b)
      (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) (argsc.foldl .app (.const (.name ci.occ) lsc)))) =
      (OpenTermH.const (.name (hitHead aK)) (hitLs aK)).apps
        (hitPs aK ++ (argsc.drop ci.nparams).map (fun d =>
          openAtDepth inner (P.map Prod.fst ++ extra_b) (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) d)))) := by
    rw [dexpr_instTerms_foldl_app, dexprToOpen_foldl_app, openAtDepth_apps]
    conv_lhs => rw [← List.take_append_drop ci.nparams argsc]
    rw [List.map_append, List.map_append, List.map_append]
    congr 1
    · simp only [DExpr.instTerms, dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars,
        hhitHead aK, hkeyK, hlsMatch]
    · congr 1
      · rw [List.map_map, List.map_map]; exact htakeEq
      · rw [List.map_map, List.map_map]; rfl
  rw [hL, hR]
  exact .priv (a₁ := aK) hdropF2

private theorem specOrigin_of_replaceBodyAt
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {N kLevels : List Name} {ls : List RawUniv} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K extra_K extra_b : List Nat} {P : List OpenBinderT}
    {absParams : List (DExpr SessionHead)} {ps : List OpenTerm}
    {regK : Registry} {hitHead : Fin regK.length → Name} {hitLs : Fin regK.length → List ULevel}
    {hitPs : Fin regK.length → List OpenTerm}
    (hndK : kLevels.Nodup) (hlenK : kLevels.length = ls.length)
    (hus : us = ls.map ULevel.ofRaw)
    (hps_len : absParams.length = P_K.length) (hps_eq : ps = absParams.map (dexprOpenAt P))
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    (hexLen : extra_K.length = extra_b.length)
    (hθ_P : ∀ q : Fin P_K.length, θ (P_K[q]) = some (ps[q.val]'(by rw [hps_eq, List.length_map, hps_len]; exact q.isLt)))
    (hθ_ex : ∀ x ∈ extra_K, θ x = none)
    (hfl_ex : ∀ j : Fin extra_K.length, fl (extra_K[j]) = extra_b[j.val]'(by omega))
    (hnoPrim : ∀ n ∈ N, containers (.name n) = none)
    (hcatOcc : ∀ hd ci, containers hd = some ci → hd = .name ci.occ ∧ ci.occ ∉ N)
    (hself : ∀ hd ci, containers hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (hhitHead : ∀ a₁ : Fin regK.length, hitHead a₁ = (regK[a₁]).key.containerOcc)
    (hhitLs : ∀ a₁ : Fin regK.length, ∃ ls',
      (regK[a₁]).key.rawLevels.mapM (fun u => (univCopy kLevels ls u).map (·.1)) = some ls' ∧
      hitLs a₁ = ls'.map ULevel.ofRaw)
    (hhitPs : ∀ a₁ : Fin regK.length, ∃ ps',
      (regK[a₁]).key.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels kLevels ls q).map (DExpr.instTerms absParams 0)) = some ps' ∧
      hitPs a₁ = ps'.map (dexprOpenAt P)) :
    ∀ {inner : Nat} {e out ec : DExpr SessionHead} {σ τ : RunState SessionHead Name},
      ReplaceBodyAt containers (N.map .name) SessionHead.priv sessionLitSupport P_K.length
        (kLevels.map RawUniv.param) (extra_K.length + inner) e σ out τ →
      σ.1 <+: regK → τ.1 <+: regK →
      DExprUnif N kLevels P_K.length (extra_K.length + inner) e →
      (dexprToOpen e).ClosedAt (extra_K.length + inner + P_K.length) →
      DExpr.copyLevels kLevels ls e = some ec →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        (openAtDepth inner (P_K ++ extra_K) (dexprToOpen out))
        (openAtDepth inner (P.map Prod.fst ++ extra_b)
          (dexprToOpen (DExpr.instTerms absParams (extra_K.length + inner) ec))) := by
  intro inner e out ec σ τ hrb
  generalize hcb : extra_K.length + inner = cb at hrb
  induction hrb generalizing inner ec with
  | @existing cb e hd ls0 args ci absDs σ hhit habs a₁ hkeyA =>
    intro hσ _ hu hcl hcopy
    subst hcb
    have ha₁_lt : a₁.val < regK.length := Nat.lt_of_lt_of_le a₁.isLt hσ.length_le
    let aK : Fin regK.length := ⟨a₁.val, ha₁_lt⟩
    have hkeyK : (regK[aK]).key = ⟨ci.occ, ci.sortIdx, ls0, absDs⟩ := by
      have hget := hσ.getElem a₁.isLt
      change (regK[a₁.val]'ha₁_lt).key = _
      rw [← hget]; exact hkeyA
    exact specOrigin_of_replaceBodyAt_hit hndK hlenK hus hps_len hps_eq habs_cl hexLen hθ_P hθ_ex hfl_ex
      hcatOcc hhitHead hhitLs hhitPs rfl hhit habs aK hkeyK hu hcl hcopy
  | @allocate cb e hd ls0 args ci absDs σ entries hhit habs hfresh hsib hsortLt =>
    intro _ hτ hu hcl hcopy
    subst hcb
    have haK_lt : σ.1.length + ci.sortIdx < regK.length := by
      have h1 : σ.1.length + ci.sortIdx < (σ.1 ++ entries).length := by simp; omega
      exact Nat.lt_of_lt_of_le h1 hτ.length_le
    let aK : Fin regK.length := ⟨σ.1.length + ci.sortIdx, haK_lt⟩
    have hkeyK : (regK[aK]).key = ⟨ci.occ, ci.sortIdx, ls0, absDs⟩ := by
      have hget := hτ.getElem (by simp; omega : σ.1.length + ci.sortIdx < (σ.1 ++ entries).length)
      change (regK[σ.1.length + ci.sortIdx]'haK_lt).key = _
      rw [← hget]
      dsimp only
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      obtain ⟨hso, hsc, hne, hper⟩ := hsib
      have hp := (hper ⟨ci.sortIdx, by omega⟩).1
      have hoccSelf : ci.siblingOccs[ci.sortIdx]'(by omega) = ci.occ := by
        have hs := hself hd ci hhit.2.1
        rw [List.getElem?_eq_getElem (by omega)] at hs
        exact Option.some.inj hs
      dsimp only at hp
      rw [hp, hoccSelf]
    exact specOrigin_of_replaceBodyAt_hit hndK hlenK hus hps_len hps_eq habs_cl hexLen hθ_P hθ_ex hfl_ex
      hcatOcc hhitHead hhitLs hhitPs rfl hhit habs aK hkeyK hu hcl hcopy
  | @app cb f a f' a' σ τ υ hnotHit hf ha ihf iha =>
    intro hσ hυ hu hcl hcopy
    generalize hEq : DExpr.app f a = e0 at hu
    cases hu with
    | @occ _ n hn =>
      have houtEq : DExpr.app f' a' =
          (List.ofFn fun q : Fin P_K.length => DExpr.bound (cb + (P_K.length - 1 - q.val))).foldl .app
            (.const (.name n) (kLevels.map RawUniv.param)) := by
        have hrb_app : ReplaceBodyAt containers (N.map .name) SessionHead.priv sessionLitSupport P_K.length
            (kLevels.map RawUniv.param) cb (.app f a) σ (.app f' a') υ := .app hnotHit hf ha
        rw [hEq] at hrb_app
        exact replaceBodyAt_of_dexprUnif_occ (fun n' hn' => by
          rw [List.mem_map] at hn'; obtain ⟨m, hm, rfl⟩ := hn'; exact hnoPrim m hm)
          (List.mem_map_of_mem hn)
          (fun x hx => by
            obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx; exact ⟨_, rfl⟩)
          hrb_app
      rw [houtEq]
      subst hcb
      exact specOrigin_of_dexprUnif hndK hlenK hus hps_len hps_eq habs_cl hexLen hθ_P hθ_ex hfl_ex
        (.occ hn) (by rw [← hEq]; exact hcl) (by rw [← hEq]; exact hcopy)
    | app huf hua =>
      injection hEq with h1 h2; subst h1; subst h2
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
      obtain ⟨fc, hfc, ac, hac, rfl⟩ := hcopy
      have hτ_pre : τ.1 <+: regK := (replaceBodyAt_reg_prefix_cv ha).trans hυ
      exact .app (ihf hcb hσ hτ_pre huf hcl.1 hfc) (iha hcb hτ_pre hυ hua hcl.2 hac)
    | const | lam | pi | letE | proj | bound | sort | natLit | strLit => cases hEq
  | @pi cb A B A' B' σ τ υ hA hB ihA ihB =>
    intro hσ hυ hu hcl hcopy
    have hτ_pre : τ.1 <+: regK := (replaceBodyAt_reg_prefix_cv hB).trans hυ
    obtain ⟨huA, huB⟩ := dexprUnif_pi_inv hu
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
    obtain ⟨Ac, hAc, Bc, hBc, rfl⟩ := hcopy
    change SpecOrigin _ _ _ _ _ _ _ _ _ _ (openAtDepth inner _ (.pi _ _)) (openAtDepth inner _ (.pi _ _))
    rw [openAtDepth_pi_cv, openAtDepth_pi_cv]
    have hbCl : (dexprToOpen B).ClosedAt (cb + 1 + P_K.length) := by
      have := hcl.2; rwa [show cb + 1 + P_K.length = cb + P_K.length + 1 by omega]
    exact .pi (ihA hcb hσ hτ_pre huA hcl.1 hAc) (ihB (inner := inner + 1) (by omega) hτ_pre hυ huB hbCl hBc)
  | @lam cb A B A' B' σ τ υ hA hB ihA ihB =>
    intro hσ hυ hu hcl hcopy
    have hτ_pre : τ.1 <+: regK := (replaceBodyAt_reg_prefix_cv hB).trans hυ
    generalize hEq : DExpr.lam A B = e0 at hu
    cases hu with
    | occ =>
      exfalso
      have h1 := congrArg (Prod.fst ∘ DExpr.spine) hEq
      dsimp only [Function.comp_def] at h1; rw [dexpr_spine_foldl_app_cv] at h1; simp [DExpr.spine] at h1
    | lam huA huB =>
      injection hEq with h1 h2; subst h1; subst h2
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
      obtain ⟨Ac, hAc, Bc, hBc, rfl⟩ := hcopy
      have hlam : ∀ zs c t' b', openAtDepth c zs (.lam t' b') =
          .lam (openAtDepth c zs t') (openAtDepth (c + 1) zs b') := by
        intro zs c t' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
        have h := openTerm_mapVars_shift_cv
          (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < zs.length then
              .free (zs[zs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
          (g := fun _ x => .free x) b' 1 0
        rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
      change SpecOrigin _ _ _ _ _ _ _ _ _ _ (openAtDepth inner _ (.lam _ _)) (openAtDepth inner _ (.lam _ _))
      rw [hlam, hlam]
      have hbCl : (dexprToOpen B).ClosedAt (cb + 1 + P_K.length) := by
        have := hcl.2; rwa [show cb + 1 + P_K.length = cb + P_K.length + 1 by omega]
      exact .lam (ihA hcb hσ hτ_pre huA hcl.1 hAc) (ihB (inner := inner + 1) (by omega) hτ_pre hυ huB hbCl hBc)
    | const | app | pi | letE | proj | bound | sort | natLit | strLit => cases hEq
  | @letE cb A v B A' v' B' σ τ υ ω hA hv hB ihA ihv ihB =>
    intro hσ hω hu hcl hcopy
    have hυ_pre : υ.1 <+: regK := (replaceBodyAt_reg_prefix_cv hB).trans hω
    have hτ_pre : τ.1 <+: regK := (replaceBodyAt_reg_prefix_cv hv).trans hυ_pre
    generalize hEq : DExpr.letE A v B = e0 at hu
    cases hu with
    | occ =>
      exfalso
      have h1 := congrArg (Prod.fst ∘ DExpr.spine) hEq
      dsimp only [Function.comp_def] at h1; rw [dexpr_spine_foldl_app_cv] at h1; simp [DExpr.spine] at h1
    | letE huA huv huB =>
      injection hEq with h1 h2 h3; subst h1; subst h2; subst h3
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hcopy
      obtain ⟨Ac, hAc, vc, hvc, Bc, hBc, rfl⟩ := hcopy
      have hlet : ∀ zs c t' v' b', openAtDepth c zs (.letE t' v' b') =
          .letE (openAtDepth c zs t') (openAtDepth c zs v') (openAtDepth (c + 1) zs b') := by
        intro zs c t' v' b'; unfold openAtDepth; simp only [OpenTermH.mapVars]; congr 1
        have h := openTerm_mapVars_shift_cv
          (f := fun d i => if h : c + d ≤ i ∧ i - (c + d) < zs.length then
              .free (zs[zs.length - 1 - (i - (c + d))]'(by omega)) else .bound i)
          (g := fun _ x => .free x) b' 1 0
        rw [← h]; congr 1; funext d i; simp only [Nat.add_assoc]
      change SpecOrigin _ _ _ _ _ _ _ _ _ _ (openAtDepth inner _ (.letE _ _ _)) (openAtDepth inner _ (.letE _ _ _))
      rw [hlet, hlet]
      have hbCl : (dexprToOpen B).ClosedAt (cb + 1 + P_K.length) := by
        have := hcl.2.2; rwa [show cb + 1 + P_K.length = cb + P_K.length + 1 by omega]
      exact .letE (ihA hcb hσ hτ_pre huA hcl.1 hAc) (ihv hcb hτ_pre hυ_pre huv hcl.2.1 hvc)
        (ihB (inner := inner + 1) (by omega) hυ_pre hω huB hbCl hBc)
    | const | app | lam | pi | proj | bound | sort | natLit | strLit => cases hEq
  | @proj cb o i s s' σ τ hS ihS =>
    intro hσ hτ hu hcl hcopy
    generalize hEq : DExpr.proj o i s = e0 at hu
    cases hu with
    | occ =>
      exfalso
      have h1 := congrArg (Prod.fst ∘ DExpr.spine) hEq
      dsimp only [Function.comp_def] at h1; rw [dexpr_spine_foldl_app_cv] at h1; simp [DExpr.spine] at h1
    | proj _ huS =>
      injection hEq with h1 h2 h3; subst h1; subst h2; subst h3
      simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hcopy
      obtain ⟨sc, hsc, rfl⟩ := hcopy
      exact .proj (ihS hcb hσ hτ huS hcl hsc)
    | const | app | lam | pi | letE | bound | sort | natLit | strLit => cases hEq
  | leaf _ =>
    intro _ _ hu hcl hcopy
    subst hcb
    exact specOrigin_of_dexprUnif hndK hlenK hus hps_len hps_eq habs_cl hexLen hθ_P hθ_ex hfl_ex hu hcl hcopy

/-! #### Field extraction helpers & `specOrigin_init` -/

private theorem dexpr_peelPis_closedAt :
    ∀ (k : Nat) {n : Nat} {d d' : DExpr SessionHead},
      (dexprToOpen d).ClosedAt n → DExpr.peelPis k d = some d' →
      (dexprToOpen d').ClosedAt (n + k)
  | 0, _, _, _, hcl, hpeel => by
    simp only [DExpr.peelPis, Option.some.injEq] at hpeel; subst hpeel; simpa using hcl
  | k + 1, n, .pi A B, d', ⟨_, hB⟩, hpeel => by
    simp only [DExpr.peelPis] at hpeel
    have h := dexpr_peelPis_closedAt k hB hpeel
    rwa [show n + 1 + k = n + (k + 1) by omega] at h
  | _ + 1, _, .bound _, _, _, hpeel | _ + 1, _, .sort _, _, _, hpeel
  | _ + 1, _, .const _ _, _, _, hpeel | _ + 1, _, .app _ _, _, _, hpeel
  | _ + 1, _, .lam _ _, _, _, hpeel | _ + 1, _, .letE _ _ _, _, _, hpeel
  | _ + 1, _, .proj _ _ _, _, _, hpeel | _ + 1, _, .natLit _, _, _, hpeel
  | _ + 1, _, .strLit _, _, _, hpeel => by simp [DExpr.peelPis] at hpeel

private theorem dexpr_piDomainAt_closedAt :
    ∀ (g : Nat) {n : Nat} {d dom : DExpr SessionHead},
      (dexprToOpen d).ClosedAt n → DExpr.piDomainAt d g = some dom →
      (dexprToOpen dom).ClosedAt (n + g)
  | 0, _, .pi A _, _, ⟨hA, _⟩, hdom => by
    simp only [DExpr.piDomainAt, Option.some.injEq] at hdom; subst hdom; simpa using hA
  | g + 1, n, .pi _ B, _, ⟨_, hB⟩, hdom => by
    simp only [DExpr.piDomainAt] at hdom
    have h := dexpr_piDomainAt_closedAt g hB hdom
    rwa [show n + 1 + g = n + (g + 1) by omega] at h
  | _, _, .bound _, _, _, hdom | _, _, .sort _, _, _, hdom
  | _, _, .const _ _, _, _, hdom | _, _, .app _ _, _, _, hdom
  | _, _, .lam _ _, _, _, hdom | _, _, .letE _ _ _, _, _, hdom
  | _, _, .proj _ _ _, _, _, hdom | _, _, .natLit _, _, _, hdom
  | _, _, .strLit _, _, _, hdom => by simp [DExpr.piDomainAt] at hdom

private theorem foldl_app_ne_pi {Hd : Type} {f A B : DExpr Hd} {xs : List (DExpr Hd)}
    (hf : ∀ A' B', f ≠ .pi A' B') :
    xs.foldl .app f ≠ .pi A B := by
  induction xs generalizing f with
  | nil => exact hf A B
  | cons x rest ih => exact ih fun _ _ h => by cases h

private theorem privApp_ne_pi {Hd : Type} (privAt : Nat → Hd) (np : Nat) (lsB : List RawUniv)
    (cb a : Nat) (args : List (DExpr Hd)) (A B : DExpr Hd) :
    privApp privAt np lsB cb a args ≠ .pi A B :=
  foldl_app_ne_pi fun _ _ h => by cases h

private theorem replaceBodyAt_pi_inv_bwd {Hd Pl : Type} {containers primary privAt litSupport np lsB}
    {cb e A' B' σ τ}
    (hrb : ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ (.pi A' B') τ) :
    ∃ A B μ, e = .pi A B ∧
      ReplaceBodyAt containers primary privAt litSupport np lsB cb A σ A' μ ∧
      ReplaceBodyAt containers primary privAt litSupport np lsB (cb + 1) B μ B' τ := by
  generalize hout : DExpr.pi A' B' = out at hrb
  cases hrb with
  | existing => exact (privApp_ne_pi _ _ _ _ _ _ _ _ hout.symm).elim
  | allocate => exact (privApp_ne_pi _ _ _ _ _ _ _ _ hout.symm).elim
  | pi hA hB =>
    injection hout with h1 h2; subst h1; subst h2
    exact ⟨_, _, _, rfl, hA, hB⟩
  | leaf h => subst hout; cases h
  | app | lam | letE | proj => cases hout

private theorem replaceBodyAt_piDomainAt_bwd {Hd Pl : Type} {containers primary privAt litSupport np lsB} :
    ∀ {cb e out dom_b σ τ} (g : Nat),
      ReplaceBodyAt (Hd := Hd) (Pl := Pl) containers primary privAt litSupport np lsB cb e σ out τ →
      DExpr.piDomainAt out g = some dom_b →
      ∃ dom_s σ₁ τ₁,
        DExpr.piDomainAt e g = some dom_s ∧
        σ.1 <+: σ₁.1 ∧ τ₁.1 <+: τ.1 ∧
        ReplaceBodyAt containers primary privAt litSupport np lsB (cb + g) dom_s σ₁ dom_b τ₁
  | cb, e, .pi A' B', dom_b, σ, τ, 0, hrb, hdom => by
    simp only [DExpr.piDomainAt, Option.some.injEq] at hdom; subst hdom
    obtain ⟨A, B, μ, rfl, hA, hB⟩ := replaceBodyAt_pi_inv_bwd hrb
    exact ⟨A, σ, μ, rfl, List.prefix_refl _, replaceBodyAt_reg_prefix_cv hB, hA⟩
  | cb, e, .pi A' B', dom_b, σ, τ, g + 1, hrb, hdom => by
    simp only [DExpr.piDomainAt] at hdom
    obtain ⟨A, B, μ, rfl, hA, hB⟩ := replaceBodyAt_pi_inv_bwd hrb
    obtain ⟨dom_s, σ₁, τ₁, hds, h1, h2, hrb'⟩ := replaceBodyAt_piDomainAt_bwd g hB hdom
    refine ⟨dom_s, σ₁, τ₁, hds, (replaceBodyAt_reg_prefix_cv hA).trans h1, h2, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 g] using hrb'
  | _, _, .bound _, _, _, _, _, _, hdom | _, _, .sort _, _, _, _, _, _, hdom
  | _, _, .const _ _, _, _, _, _, _, hdom | _, _, .app _ _, _, _, _, _, _, hdom
  | _, _, .lam _ _, _, _, _, _, _, hdom | _, _, .letE _ _ _, _, _, _, _, _, hdom
  | _, _, .proj _ _ _, _, _, _, _, _, hdom | _, _, .natLit _, _, _, _, _, _, hdom
  | _, _, .strLit _, _, _, _, _, _, hdom => by simp [DExpr.piDomainAt] at hdom

private theorem prim_seed_replaceBodyAt {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    ∃ (seed out : DExpr SessionHead) (σ₁ τ₁ : RunState SessionHead Name),
      (syn.seeds[s.val]?.bind (·[c.val]?)) = some seed ∧
      (syn.outss[s.val]?.bind (·[c.val]?)) = some out ∧
      σ₁.1 <+: syn.registry ∧ τ₁.1 <+: syn.registry ∧
      ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
        sessionLitSupport b.params (syn.universes.map RawUniv.param) 0 seed σ₁ out τ₁ := by
  have hrq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hsKLt, hcKLt, _⟩ := entry_installed_seed_bind hlay s c
  obtain ⟨_, houtS, _⟩ := replaceQueueAt_outss_items hrq
  obtain ⟨outs_s, σS, τS, houtS_get, hτS_pre, hrcS⟩ := houtS ⟨s.val, hsKLt⟩
  obtain ⟨houtsLen, hgetBody⟩ := replaceCtorsAt_getElem hrcS
  simp only [Fin.getElem_fin] at houtsLen
  obtain ⟨σ₁, τ₁, _, hτ1, hrb⟩ := hgetBody c.val (by omega)
  refine ⟨(syn.seeds[s.val]'hsKLt)[c.val]'hcKLt, outs_s[c.val]'(by omega), σ₁, τ₁, ?_, ?_,
    (replaceBodyAt_reg_prefix_cv hrb).trans (hτ1.trans hτS_pre), hτ1.trans hτS_pre, hrb⟩
  · rw [List.getElem?_eq_getElem hsKLt, Option.bind_some, List.getElem?_eq_getElem hcKLt]
  · rw [houtS_get, Option.bind_some, List.getElem?_eq_getElem (by omega)]

private theorem openAtDepth_nil_cv (d : Nat) (t : OpenTerm) :
    openAtDepth d List.nil t = t := by
  have hgo : ∀ (t0 : OpenTerm) (c : Nat),
      t0.mapVars (fun d' i => if h : d + d' ≤ i ∧ i - (d + d') < ([] : List Nat).length then
        .free (([] : List Nat)[([] : List Nat).length - 1 - (i - (d + d'))]'(by omega)) else .bound i)
        (fun _ x => .free x) c = t0 := by
    intro t0
    induction t0 with
    | bound i => intro c; simp [OpenTermH.mapVars]
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
    | app _ _ ih1 ih2 => intro c; exact congrArg₂ OpenTermH.app (ih1 c) (ih2 c)
    | lam _ _ ih1 ih2 => intro c; exact congrArg₂ OpenTermH.lam (ih1 c) (ih2 (c + 1))
    | pi _ _ ih1 ih2 => intro c; exact congrArg₂ OpenTermH.pi (ih1 c) (ih2 (c + 1))
    | letE _ _ _ ih1 ih2 ih3 =>
      intro c; simp only [OpenTermH.mapVars, ih1 c, ih2 c, ih3 (c + 1)]
    | proj o i _ ih => intro c; exact congrArg (OpenTermH.proj o i) (ih c)
  exact hgo t 0

private theorem expandedRoot_field_extract {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    {out : DExpr SessionHead}
    (hout_nil : syn.registry = [] → ∃ r, OpenTerm.toClosedDExpr (syn.expandedRoot j c) = some r ∧
      DExpr.peelPis b.params r = some out)
    (hout_cons : syn.registry ≠ [] → (syn.outss[j.val]?.bind (·[c.val]?)) = some out) :
    (∀ g : Fin (syn.fields j c).length, ∃ dom_g,
      DExpr.piDomainAt out g.val = some dom_g ∧
      openAtDepth 0 (syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst) (dexprToOpen dom_g) =
        ((syn.fields j c)[g]).2) ∧
    ∃ ret_d,
      DExpr.peelPis (syn.fields j c).length out = some ret_d ∧
      openAtDepth 0 (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) (dexprToOpen ret_d) =
        syn.ret j c := by
  have hexpR := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have hPLen : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hopen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  obtain ⟨hpmap, hrootEq, _, _, _, hpCl, hfCl, hretCl⟩ := hopen
  have hrBody : ∃ r, OpenTerm.toClosedDExpr (syn.expandedRoot j c) = some r ∧ DExpr.peelPis b.params r = some out := by
    by_cases hnil : syn.registry = []
    · exact hout_nil hnil
    · obtain ⟨r, body, hr, hpeel, hget⟩ := hexpR.2 hnil
      rw [hout_cons hnil] at hget; injection hget with hEq; subst hEq
      exact ⟨r, hr, hpeel⟩
  obtain ⟨r, hr, hpeel⟩ := hrBody
  have hrOpen : openAtDepth 0 List.nil (dexprToOpen r) =
      OpenTermH.bindRaw false (syn.ctorParams j c) (OpenTermH.bindRaw false (syn.fields j c) (syn.ret j c)) := by
    rw [openAtDepth_nil_cv, ← hrootEq]
    exact openTerm_ofDExpr_toClosedDExpr hr
  obtain ⟨_, body_d, hpeel_d, hbody_open⟩ :=
    bindRaw_peel_extract (syn.ctorParams j c) (OpenTermH.bindRaw false (syn.fields j c) (syn.ret j c)) List.nil r
      hpCl (bindRaw_closedAt hfCl hretCl) hrOpen
  have hparamsLen : (syn.ctorParams j c).length = b.params := by
    have h1 := congrArg List.length hpmap
    simp only [List.length_map] at h1; omega
  rw [hparamsLen] at hpeel_d
  rw [hpeel] at hpeel_d; injection hpeel_d with hEq; subst hEq
  rw [List.nil_append, hpmap] at hbody_open
  exact bindRaw_peel_extract (syn.fields j c) (syn.ret j c) (syn.P.map Prod.fst) out hfCl hretCl hbody_open

private theorem containerFn_cat_facts {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) :
    (∀ n ∈ b.types.map (·.sig.name), syn.containerFn (.name n) = none) ∧
    (∀ hd ci, syn.containerFn hd = some ci → hd = .name ci.occ ∧ ci.occ ∉ b.types.map (·.sig.name)) ∧
    (∀ hd ci, syn.containerFn hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ) := by
  have hcat := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcatOcc : ∀ hd ci, syn.containerFn hd = some ci →
      hd = .name ci.occ ∧ ci.occ ∉ b.types.map (·.sig.name) ∧ ci.siblingOccs[ci.sortIdx]? = some ci.occ := by
    intro hd ci hci
    obtain ⟨n, rfl, hmem⟩ := containerFn_mem_containers hci
    have hspec := hcat.2.2.1 (n, ci) hmem
    dsimp only at hspec
    refine ⟨by rw [hspec.1], ?_, ?_⟩
    · intro hn
      exact hcat.2.1 ci.occ hn (hspec.1 ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
    · rw [hspec.1]; exact hspec.2.2.2.2.2.1
  refine ⟨?_, fun hd ci h => ⟨(hcatOcc hd ci h).1, (hcatOcc hd ci h).2.1⟩, fun hd ci h => (hcatOcc hd ci h).2.2⟩
  intro n hn
  cases h : syn.containerFn (.name n) with
  | none => rfl
  | some ci =>
    obtain ⟨heq, hnot⟩ := (hcatOcc (.name n) ci h).1, (hcatOcc (.name n) ci h).2.1
    injection heq with hne; exact absurd (hne ▸ hn) hnot

private theorem openTerm_closedAt_of_close {priv : Nat → Name} :
    ∀ {t : OpenTerm} {n : Nat}, (OpenTerm.close priv t).ClosedAt n → t.ClosedAt n := by
  intro t
  induction t with
  | bound _ => intro _ h; exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro _ ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro _ h; exact ih h

private theorem entry_absParams_closedAt {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    ∀ p ∈ (syn.registry[a]).key.abstractedParams, (dexprToOpen p).ClosedAt syn.P.length := by
  have hPLen : syn.P.length = bev.fe.np := by
    have h1 : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq; omega
  obtain ⟨hargsLen, hargsRd⟩ := (bev.reads.2.2.2.2.2.1 a).2.2
  have hdsLen : (syn.registry[a]).key.abstractedParams.length = (bev.entry a).J.nparams := by
    simpa [List.length_map] using hargsLen
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hi' : i < (bev.entry a).J.nparams := by omega
  have hrd := (hargsRd ⟨i, hi'⟩).1
  have hcl : (dexprToOpen ((syn.registry[a]).key.abstractedParams[i]'hi)).ClosedAt bev.fe.np :=
    openTerm_closedAt_of_close (reads_closedAt (by simpa [List.getElem_map] using hrd))
  rwa [hPLen]

private theorem installed_fields_length_eq_aux {P₀ : Pred} {bK : BlockDecl} {synK : BlockSyn bK}
    (bevK : BlockEv P₀ bK synK) {J : IndSig} (sig_eq : blockSig P₀ bK synK bevK = J)
    (s : Fin J.nsorts) (c : Fin (J.nctors s)) :
    let s_K : Fin bK.types.length := s.cast (congrArg IndSig.nsorts sig_eq.symm)
    let c_K : Fin (bK.types[s_K]).ctors.length := c.cast (by subst sig_eq; rfl)
    (synK.fields (Fin.castAdd synK.registry.length s_K) (c_K.cast (bevK.dims_prim_ctors s_K))).length =
      J.allCtorArity (.inl s) c := by
  subst sig_eq
  dsimp only [Fin.cast_refl, id_eq]
  rw [← bevK.dims_ctor, ← CtorEv.ordFields_add_recFields]
  rfl

private theorem installed_fields_length_eq {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let s_K : Fin inst.b.types.length := (bev.entry a).sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst (bev.entry a).sort)
    (inst.syn.fields (Fin.castAdd inst.syn.registry.length s_K) (c_K.cast (inst.bev.dims_prim_ctors s_K))).length =
      (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length := by
  rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
  have h1 := installed_fields_length_eq_aux bevK sig_eq (bev.entry a).sort c
  have h2 : (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length =
      (bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c := by
    rw [← bev.dims_ctor]; exact bev.dims_aux_nf a c
  exact h1.trans h2.symm

/-- Unpacked version of `specOrigin_init` avoiding dependent casts across `inst.sig_eq`. -/
private theorem specOrigin_init_unpacked
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length)
    {P₀ : Pred} {bK : BlockDecl} {synK : BlockSyn bK} {rsK : List Row} {bevK : BlockEv P₀ bK synK}
    {extK : (P₀.E.snoc (.inductive (blockOf P₀ bK synK bevK))).as ⟶ P.E.as}
    (sig_eq : blockSig P₀ bK synK bevK = (bev.entry a).J)
    (layoutK : BlockLayoutPos P₀.rows bK synK rsK)
    (rows_subK : ∀ r ∈ P₀.rows ++ rsK, r ∈ P.rows)
    (head_eqK : sig_eq ▸ (Head.here.map extK.sigs) = (bev.entry a).η)
    (rolesK : Roles.Extends (blockRoles P₀ bK synK bevK) P.ρ extK)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat) :
    let inst : Installed P (bev.entry a).η :=
      ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
    let key := (syn.registry[a]).key
    let N := bK.types.map (·.sig.name)
    let us := key.rawLevels.map ULevel.ofRaw
    let ps := key.abstractedParams.map (dexprOpenAt syn.P)
    let hitHead (a₁ : Fin synK.registry.length) := (synK.registry[a₁]).key.containerOcc
    let hitLs (a₁ : Fin synK.registry.length) :=
      (specOrigin_hitData a inst a₁).choose.map ULevel.ofRaw
    let hitPs (a₁ : Fin synK.registry.length) :=
      (specOrigin_hitData a inst a₁).choose_spec.choose.map (dexprOpenAt syn.P)
    let s_K : Fin bK.types.length := (bev.entry a).sort.cast (congrArg IndSig.nsorts sig_eq.symm)
    let c_K : Fin (bK.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst (bev.entry a).sort)
    let c_K_out : Fin (ctorsOfT synK.outss s_K.val) := c_K.cast (bevK.dims_prim_ctors s_K)
    let c_aux : Fin (ctorsOfT syn.outss (b.types.length + a.val)) := c.cast (bev.dims_aux_ctors a)
    let fields_K := synK.fields (Fin.castAdd synK.registry.length s_K) c_K_out
    let fields_b := syn.fields (Fin.natAdd b.types.length a) c_aux
    let P_K := synK.P.map Prod.fst
    let extra_K := (fields_K.take g.val).map Prod.fst
    let extra_b := (fields_b.take g.val).map Prod.fst
    (∀ q : Fin P_K.length, θ P_K[q] = some (ps[q.val]'(by
      have h1 : ps.length = (bev.entry a).J.nparams := by
        simpa [ps, key, List.length_map] using (bev.reads.2.2.2.2.2.1 a).2.2.1
      have h2 : P_K.length = bK.params := by
        simpa [P_K, List.length_map] using layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 : (bev.entry a).J.nparams = bK.params := by
        rw [← sig_eq]; exact bevK.np_eq
      omega))) →
    (∀ x ∈ extra_K, θ x = none) →
    (∀ j : Fin extra_K.length, fl extra_K[j] = extra_b[j.val]'(by
      have hlenK : fields_K.length = fields_b.length := installed_fields_length_eq bev a inst c
      have hj : j.val < extra_K.length := j.isLt
      simp only [extra_K, extra_b, List.length_map, List.length_take] at hj ⊢; omega)) →
    ∃ (hgK : g.val < fields_K.length) (specDom_g : DExpr SessionHead),
      (∃ hspecLen : c_K.val < (syn.registry[a]).specializedCtorBodies.length,
        DExpr.piDomainAt ((syn.registry[a]).specializedCtorBodies[c_K.val]'hspecLen) g.val = some specDom_g) ∧
      let s_0 := openAtDepth 0 (syn.P.map Prod.fst ++ extra_b) (dexprToOpen specDom_g)
      PartialRepl syn.P (syn.universes.map .param) syn.registry s_0 (fields_b[g]).2 ∧
      SpecOrigin N synK.universes us θ fl P_K ps hitHead hitLs hitPs (fields_K[g.val]'hgK).2 s_0 := by
  intro inst key N us ps hitHead hitLs hitPs s_K c_K c_K_out c_aux fields_K fields_b P_K extra_K extra_b
    hθ_P hθ_ex hfl_ex
  have hlenFields : fields_K.length = fields_b.length := installed_fields_length_eq bev a inst c
  have hgB : g.val < fields_b.length := g.isLt
  have hgK : g.val < fields_K.length := by omega
  have hexLen : extra_K.length = extra_b.length := by
    simp only [extra_K, extra_b, List.length_map, List.length_take, hlenFields]
  have hlenK : synK.universes.length = key.rawLevels.length := by
    have h1 : key.rawLevels.length = (bev.entry a).J.nlevels := by
      simpa [key, List.length_map] using (bev.reads.2.2.2.2.2.1 a).2.1.1
    have h2 : synK.universes.length = (bev.entry a).J.nlevels := congrArg IndSig.nlevels sig_eq
    omega
  have hPKlen : P_K.length = bK.params := by
    simpa [P_K, List.length_map] using layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hps_len : key.abstractedParams.length = P_K.length := by
    have h1 : key.abstractedParams.length = (bev.entry a).J.nparams := by
      simpa [key, List.length_map] using (bev.reads.2.2.2.2.2.1 a).2.2.1
    have h2 : (bev.entry a).J.nparams = bK.params := by rw [← sig_eq]; exact bevK.np_eq
    omega
  have habs_cl : ∀ p ∈ key.abstractedParams, (dexprToOpen p).ClosedAt syn.P.length :=
    entry_absParams_closedAt hlay bev a
  obtain ⟨_, _, hspecLen, hctLink⟩ := entry_installed_ctor_link hlay bev a inst
  obtain ⟨seed_K, copied, out_b, σ₁, τ₁, hseedK_get, hseedK_bind, hcopy_seed, hspecEq,
    hout_b_get, hσ1_pre, hτ1_pre, hrb_b⟩ := hctLink c
  -- Extract `dom_out_b` from `out_b` and `dom_spec` from `specCtor`
  have hreg_ne : syn.registry ≠ [] := by intro h; rw [h] at a; exact Fin.elim0 a
  obtain ⟨hdoms_b, _⟩ := expandedRoot_field_extract hlay (Fin.natAdd b.types.length a) c_aux
    (fun h => absurd h hreg_ne) (fun _ => hout_b_get)
  obtain ⟨dom_out_b, hdom_out_b, hopen_b⟩ := hdoms_b g
  obtain ⟨specDom_g, σ_g, τ_g, hspecDom, hσg, hτg, hrb_g⟩ := replaceBodyAt_piDomainAt_bwd g.val hrb_b hdom_out_b
  -- `PartialRepl` on `s_0` and `fields_b[g].2`
  have hPR : PartialRepl syn.P (syn.universes.map .param) syn.registry
      (openAtDepth 0 (syn.P.map Prod.fst ++ extra_b) (dexprToOpen specDom_g)) (fields_b[g]).2 := by
    have hPLenB : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcatB := containerFn_cat_facts hlay
    have hlsRaw : (syn.universes.map ULevel.param).map ULevel.toRaw = syn.universes.map RawUniv.param := by
      simp [List.map_map, Function.comp_def, ULevel.toRaw]
    have hrb_g' : ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
        sessionLitSupport b.params ((syn.universes.map ULevel.param).map ULevel.toRaw) g.val
        specDom_g σ_g dom_out_b τ_g := by
      simpa only [Nat.zero_add, hlsRaw] using hrb_g
    have hpr0 := PartialRepl.of_replaceBodyAt (reg := syn.registry) (P := syn.P) (lsB := syn.universes.map .param)
      hPLenB (fun hd ci h => ⟨(hcatB.2.1 hd ci h).1, hcatB.2.2 hd ci h⟩) hrb_g'
      ((replaceBodyAt_reg_prefix_cv hrb_g).trans (hτg.trans hτ1_pre))
      (hτg.trans hτ1_pre)
    have hregCl : ∀ a' : Fin syn.registry.length, ∀ p ∈ syn.registry[a'].key.abstractedParams,
        (dexprOpenAt syn.P p).ClosedAt 0 :=
      fun a' p hp => dexprOpenAt_closedAt (entry_absParams_closedAt hlay bev a' p hp)
    have hpr1 := partialRepl_openAtDepth_aux hregCl 0 extra_b hpr0
    have hexBLen : extra_b.length = g.val := by
      simp only [extra_b, List.length_map, List.length_take]; omega
    rw [← hopen_b, openAtDepth_append_cv, openAtDepth_append_cv, Nat.zero_add, hexBLen]
    exact hpr1
  -- Now extract `dom_seed_K` and `dom_out_K` on `inst` side
  obtain ⟨seed_K', out_K, σK, τK, hseedK'_get, houtK_get, hσK_pre, hτK_pre, hrb_K⟩ :=
    prim_seed_replaceBodyAt layoutK s_K c_K
  have hseedEq : seed_K' = seed_K := by
    have h1 : (synK.seeds[s_K.val]?.bind (·[c_K.val]?)) = some seed_K := hseedK_get
    rw [hseedK'_get] at h1; exact Option.some.inj h1
  subst seed_K'
  -- `UniformOccsOK` gives `DExprUnif N synK.universes P_K.length 0 seed_K`
  have hseedUnif : DExprUnif N synK.universes P_K.length 0 seed_K := by
    obtain ⟨bodyT, hbodyEq, hbodyU⟩ := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s_K c_K
    rw [hseedK_bind] at hbodyEq
    have hu := dexprUnif_of_term hbodyU hbodyEq.symm
    rwa [← hPKlen] at hu
  -- `seed_K` is closed at `P_K.length`
  have hseedCl : (dexprToOpen seed_K).ClosedAt P_K.length := by
    have hpub := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s_K c_K
    have hroot : synK.pubRoot s_K c_K = ((bK.types[s_K]).ctors[c_K]).sig.type :=
      layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s_K c_K
    have hrootCl : (((bK.types[s_K]).ctors[c_K]).sig.type).toOpen.ClosedAt 0 := by
      rw [← hroot, hpub.2.1]
      exact bindRaw_closedAt hpub.2.2.2.2.1 (bindRaw_closedAt hpub.2.2.2.2.2.1 hpub.2.2.2.2.2.2)
    cases hto : OpenTerm.toClosedDExpr (((bK.types[s_K]).ctors[c_K]).sig.type).toOpen with
    | none => rw [hto] at hseedK_bind; cases hseedK_bind
    | some droot =>
      rw [hto, Option.bind_some] at hseedK_bind
      have hdrootCl : (dexprToOpen droot).ClosedAt 0 := by
        unfold dexprToOpen; rwa [openTerm_ofDExpr_toClosedDExpr hto]
      have h := dexpr_peelPis_closedAt bK.params hdrootCl hseedK_bind
      simpa [hPKlen] using h
  -- Split on `synK.registry = []` vs `synK.registry ≠ []`
  refine ⟨hgK, specDom_g, ⟨by rw [hspecLen]; exact c_K.isLt, hspecDom⟩, hPR, ?_⟩
  by_cases hnilK : synK.registry = []
  · -- When `synK.registry = []`, `out_K_eff = seed_K`!
    have hnil_ext : synK.registry = [] → ∃ r,
        OpenTerm.toClosedDExpr (synK.expandedRoot (Fin.castAdd synK.registry.length s_K) c_K_out) = some r ∧
        DExpr.peelPis bK.params r = some seed_K := by
      intro hnil
      have hexp0 := (layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Fin.castAdd synK.registry.length s_K) c_K_out).1 hnil
      have hc_lt : c_K.val < (bK.types[s_K.val]'s_K.isLt).ctors.length := c_K.isLt
      simp only [c_K_out, Fin.val_castAdd, Fin.val_cast, List.getElem?_eq_getElem s_K.isLt,
        Option.bind_some, List.getElem?_eq_getElem hc_lt, Option.map_some] at hexp0
      injection hexp0 with hexpEq
      rw [← hexpEq]
      cases hto : OpenTerm.toClosedDExpr ((bK.types[s_K]).ctors[c_K]).sig.type.toOpen with
      | none => rw [hto] at hseedK_bind; cases hseedK_bind
      | some r => rw [hto, Option.bind_some] at hseedK_bind; exact ⟨r, rfl, hseedK_bind⟩
    obtain ⟨hdoms_K, _⟩ := expandedRoot_field_extract layoutK (Fin.castAdd synK.registry.length s_K) c_K_out
      hnil_ext (fun h => absurd hnilK h)
    obtain ⟨dom_seed_K, hdom_seed_K, hopen_K⟩ := hdoms_K ⟨g.val, hgK⟩
    obtain ⟨dom_copied, hdom_copied, hcopy_dom⟩ := dexpr_copyLevels_piDomainAt g.val hcopy_seed hdom_seed_K
    have hspecDom' := dexpr_instTerms_piDomainAt key.abstractedParams 0 g.val hdom_copied
    rw [← hspecEq, Nat.zero_add] at hspecDom'
    rw [hspecDom] at hspecDom'; injection hspecDom' with hEq; subst hEq
    have hexKLen : extra_K.length = g.val := by
      simp only [extra_K, List.length_map, List.length_take]; omega
    have hdomUnif := dexprUnif_piDomainAt hseedUnif hdom_seed_K
    have hdomCl := dexpr_piDomainAt_closedAt g.val hseedCl hdom_seed_K
    simp only [Fin.getElem_fin] at hopen_K
    rw [← hopen_K]
    simpa only [Nat.add_zero, hexKLen] using
      specOrigin_of_dexprUnif (N := N) (kLevels := synK.universes) (ls := key.rawLevels) (us := us)
        (θ := θ) (fl := fl) (P_K := P_K) (extra_K := extra_K) (extra_b := extra_b) (P := syn.P)
        (absParams := key.abstractedParams) (ps := ps)
        (hitHead := hitHead) (hitLs := hitLs) (hitPs := hitPs)
        bevK.universes_nodup hlenK rfl hps_len rfl habs_cl hexLen hθ_P hθ_ex hfl_ex
        (inner := 0)
        (by simpa [hexKLen] using hdomUnif)
        (by simpa [hexKLen, Nat.add_comm] using hdomCl)
        hcopy_dom
  · -- When `synK.registry ≠ []`, `out_K` comes from `ReplaceBodyAt ... 0 seed_K σK out_K τK`!
    obtain ⟨hdoms_K, _⟩ := expandedRoot_field_extract layoutK (Fin.castAdd synK.registry.length s_K) c_K_out
      (fun h => absurd h hnilK) (fun _ => by
        change (synK.outss[s_K.val]?.bind (·[c_K.val]?)) = some out_K; exact houtK_get)
    obtain ⟨dom_out_K, hdom_out_K, hopen_K⟩ := hdoms_K ⟨g.val, hgK⟩
    obtain ⟨dom_seed_K, σK_g, τK_g, hdom_seed_K, hσKg, hτKg, hrb_Kg⟩ :=
      replaceBodyAt_piDomainAt_bwd g.val hrb_K hdom_out_K
    obtain ⟨dom_copied, hdom_copied, hcopy_dom⟩ := dexpr_copyLevels_piDomainAt g.val hcopy_seed hdom_seed_K
    have hspecDom' := dexpr_instTerms_piDomainAt key.abstractedParams 0 g.val hdom_copied
    rw [← hspecEq, Nat.zero_add] at hspecDom'
    rw [hspecDom] at hspecDom'; injection hspecDom' with hEq; subst hEq
    have hexKLen : extra_K.length = g.val := by
      simp only [extra_K, List.length_map, List.length_take]; omega
    have hdomUnif := dexprUnif_piDomainAt hseedUnif hdom_seed_K
    have hdomCl := dexpr_piDomainAt_closedAt g.val hseedCl hdom_seed_K
    have hcatK := containerFn_cat_facts layoutK
    have hrb_Kg' : ReplaceBodyAt synK.containerFn (N.map .name) SessionHead.priv sessionLitSupport
        P_K.length (synK.universes.map RawUniv.param) (extra_K.length + 0) dom_seed_K σK_g dom_out_K τK_g := by
      simpa only [hPKlen, hexKLen, Nat.zero_add, Nat.add_zero] using hrb_Kg
    simp only [Fin.getElem_fin] at hopen_K
    rw [← hopen_K]
    simpa only [Nat.add_zero, hexKLen] using
      specOrigin_of_replaceBodyAt (containers := synK.containerFn) (N := N) (kLevels := synK.universes)
        (ls := key.rawLevels) (us := us) (θ := θ) (fl := fl) (P_K := P_K) (extra_K := extra_K)
        (extra_b := extra_b) (P := syn.P) (absParams := key.abstractedParams) (ps := ps)
        (regK := synK.registry) (hitHead := hitHead) (hitLs := hitLs) (hitPs := hitPs)
        bevK.universes_nodup hlenK rfl hps_len rfl habs_cl hexLen hθ_P hθ_ex hfl_ex
        hcatK.1 hcatK.2.1 hcatK.2.2
        (fun _ => rfl)
        (fun a₁ => ⟨(specOrigin_hitData a inst a₁).choose,
          (specOrigin_hitData a inst a₁).choose_spec.choose_spec.1, rfl⟩)
        (fun a₁ => ⟨(specOrigin_hitData a inst a₁).choose_spec.choose,
          (specOrigin_hitData a inst a₁).choose_spec.choose_spec.2, rfl⟩)
        hrb_Kg'
        ((replaceBodyAt_reg_prefix_cv hrb_Kg).trans (hτKg.trans hτK_pre))
        (hτKg.trans hτK_pre)
        (by simpa [hexKLen] using hdomUnif)
        (by simpa [hexKLen, Nat.add_comm] using hdomCl)
        hcopy_dom

/-- Entry from `inst.syn` (`ctor-valid.md` §3.1): the opened field `g` of `inst.syn.outss[e.sort][c]`
is `SpecOrigin`-related to `s_0` (from `syn.registry[a].specializedCtorBodies[c]`), and `s_0` is
`PartialRepl`-related to the written field `syn.fields (Fin.natAdd p a) c_aux [g]`. -/
theorem specOrigin_init {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat) :
    let key := (syn.registry[a]).key
    let N := inst.b.types.map (·.sig.name)
    let us := key.rawLevels.map ULevel.ofRaw
    let ps := key.abstractedParams.map (dexprOpenAt syn.P)
    let hitHead (a₁ : Fin inst.syn.registry.length) := (inst.syn.registry[a₁]).key.containerOcc
    let hitLs (a₁ : Fin inst.syn.registry.length) :=
      (specOrigin_hitData a inst a₁).choose.map ULevel.ofRaw
    let hitPs (a₁ : Fin inst.syn.registry.length) :=
      (specOrigin_hitData a inst a₁).choose_spec.choose.map (dexprOpenAt syn.P)
    let s_K : Fin inst.b.types.length := (bev.entry a).sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst (bev.entry a).sort)
    let c_K_out : Fin (ctorsOfT inst.syn.outss s_K.val) := c_K.cast (inst.bev.dims_prim_ctors s_K)
    let c_aux : Fin (ctorsOfT syn.outss (b.types.length + a.val)) := c.cast (bev.dims_aux_ctors a)
    let fields_K := inst.syn.fields (Fin.castAdd inst.syn.registry.length s_K) c_K_out
    let fields_b := syn.fields (Fin.natAdd b.types.length a) c_aux
    let P_K := inst.syn.P.map Prod.fst
    let extra_K := (fields_K.take g.val).map Prod.fst
    let extra_b := (fields_b.take g.val).map Prod.fst
    (∀ q : Fin P_K.length, θ P_K[q] = some (ps[q.val]'(by
      have h1 : ps.length = (bev.entry a).J.nparams := by
        simpa [ps, key, List.length_map] using (bev.reads.2.2.2.2.2.1 a).2.2.1
      have h2 : P_K.length = inst.b.params := by
        simpa [P_K, List.length_map] using inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 : (bev.entry a).J.nparams = inst.b.params := by
        have h4 := congrArg IndSig.nparams inst.sig_eq
        rw [← h4]; exact inst.bev.np_eq
      omega))) →
    (∀ x ∈ extra_K, θ x = none) →
    (∀ j : Fin extra_K.length, fl extra_K[j] = extra_b[j.val]'(by
      have hlenK : fields_K.length = fields_b.length := installed_fields_length_eq bev a inst c
      have hj : j.val < extra_K.length := j.isLt
      simp only [extra_K, extra_b, List.length_map, List.length_take] at hj ⊢; omega)) →
    ∃ (hgK : g.val < fields_K.length) (specDom_g : DExpr SessionHead),
      (∃ hspecLen : c_K.val < (syn.registry[a]).specializedCtorBodies.length,
        DExpr.piDomainAt ((syn.registry[a]).specializedCtorBodies[c_K.val]'hspecLen) g.val = some specDom_g) ∧
      let s_0 := openAtDepth 0 (syn.P.map Prod.fst ++ extra_b) (dexprToOpen specDom_g)
      PartialRepl syn.P (syn.universes.map .param) syn.registry s_0 (fields_b[g]).2 ∧
      SpecOrigin N inst.syn.universes us θ fl P_K ps hitHead hitLs hitPs (fields_K[g.val]'hgK).2 s_0 := by
  rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
  exact specOrigin_init_unpacked hlay bev a sig_eq layoutK rows_subK head_eqK rolesK c g θ fl

end Model
