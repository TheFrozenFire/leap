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

end Model
