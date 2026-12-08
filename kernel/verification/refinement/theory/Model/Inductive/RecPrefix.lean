/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.RecBuild

/-!
# Recursor minor & prefix builders (`RecPrefix`)

Builds the remaining pieces needed to restore the full recursor prefix `pre = P ++ M ++ m`:
- Section 1: `apps_congr_of_typed`, `var_applyBound_eq_apps`, `publicCtorApp`,
  `restore_ctor_term`, and `restore_result_indices`.
- Section 2: `allIhType_subst_fieldPerm` and `restore_minor_term`.
- Section 3: `restore_m_tele` and `restore_prefix_tele`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (head_map_trans CtxEquivNoRec ctx_lam_wkClosed_apps_beta_R)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)

section MinorAndPrefixBuilders

/-! ### 1. `apps_congr_of_typed`, `restore_ctor_term`, and `restore_result_indices` -/

/-- Generic congruence for iterated application `f.apps xs ≡ f.apps ys : T`, assuming the RHS
is typed at `T` and each argument `xs i` is convertible to `ys i` at some type. -/
theorem apps_congr_of_typed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {k : Nat} {f : Expr ζ ℓ n} {xs ys : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n},
      (E[Γ] ⊢ f.apps ys : T) →
      (∀ i : Fin k, ∃ T_i, E[Γ] ⊢ xs i ≡ ys i : T_i) →
      (E[Γ] ⊢ f.apps xs ≡ f.apps ys : T)
  | 0, f, xs, ys, T, hty, _ => by
    rw [Expr.apps_zero] at hty ⊢; exact hty
  | k + 1, f, xs, ys, T, hty, hargs => by
    rw [Expr.apps_last] at hty
    rw [Expr.apps_last, Expr.apps_last]
    obtain ⟨A, B, hf, hy, hTy⟩ := Defeq.app_inv hty
    have hfn := apps_congr_of_typed hE hΓ hf (fun i => hargs i.castSucc)
    obtain ⟨T_last, hlast⟩ := hargs (Fin.last k)
    have hATy : E[Γ] ⊢ T_last ≡ A typ := Defeq.uniqTy hE hΓ hlast.right hy
    have hx_eq : E[Γ] ⊢ xs (Fin.last k) ≡ ys (Fin.last k) : A := TypeEq.conv hATy hlast
    obtain ⟨_, hPiSort⟩ := hf.regular
    obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hPiSort
    have hBconv : E[Γ] ⊢ B.inst (xs (Fin.last k)) ≡ B.inst (ys (Fin.last k)) : .sort uB :=
      Defeq.inst_congr hB hx_eq
    have happ := Defeq.appDF hA hB hfn hx_eq hBconv
    have hEqT : E[Γ] ⊢ B.inst (xs (Fin.last k)) ≡ T typ :=
      (TypeEqR.ofDefEq hBconv).trans hTy.symm
    exact TypeEq.conv hEqT happ

/-- `(.var v).applyBound k` is `(.var (v.castAdd k)).apps (fun i => .var (Fin.natAdd n i))`. -/
theorem var_applyBound_eq_apps {ζ : Sigs} {ℓ n : Nat} (v : Var n) :
    ∀ (k : Nat),
      ((Expr.var v : Expr ζ ℓ n).applyBound k) =
        (Expr.var (v.castAdd k)).apps (fun i : Fin k => Expr.var (Fin.natAdd n i))
  | 0 => by rw [Expr.applyBound, Expr.apps_zero]; rfl
  | k + 1 => by
    rw [Expr.applyBound, var_applyBound_eq_apps v k, Expr.apps_last]
    have hwk : (((Expr.var (v.castAdd k) : Expr ζ ℓ (n + k)).apps
        (fun i : Fin k => Expr.var (Fin.natAdd n i))).wk) =
        (Expr.var (v.castAdd (k + 1))).apps (fun i : Fin k => Expr.var (Fin.natAdd n i.castSucc)) := by
      have hwk_apps : ∀ {m : Nat} (g : Expr ζ ℓ (n + k)) (xs : Fin m → Expr ζ ℓ (n + k)),
          (g.apps xs).wk = g.wk.apps (fun i => (xs i).wk) := by
        intro m g xs; induction m with
        | zero => simp [Expr.apps_zero]
        | succ m ihm =>
          rw [Expr.apps_last, Expr.apps_last]
          change ((g.apps fun i => xs i.castSucc).wk).app (xs (Fin.last m)).wk = _
          rw [ihm (fun i => xs i.castSucc)]
      rw [hwk_apps]
      congr 1
      · exact congrArg Expr.var (Fin.ext (by simp [Ren.wkFrom, show v.val < n + k by omega]))
      · funext i; exact congrArg Expr.var (Fin.ext (by simp [Ren.wkFrom, show n + i.val < n + k by omega]))
    rw [hwk]
    rfl

/-- Canonical public constructor application term matching `publicCaseType`. -/
def publicCtorApp {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  match s, c, fds, recFds with
  | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps fds recFds
  | .inr a, c, fds, recFds =>
    let I := (E.get η).block
    let aux := I.auxSorts a
    let h := aux.ctorArity_eq c
    .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
      (I.auxLevels a ls) (I.auxParams η a ls ps)
      (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))

/-- Restore `cv = OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)`
to `publicCtorApp` for both primary and auxiliary constructors. -/
theorem restore_ctor_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    {n_ctx n_base : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hndPref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_base)
    (hfields_le : n_base + (blockSig P b syn bev).allCtorArity sSort c ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) =
      (syn.genP[q.val]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact q.isLt)).1)
    (hprefF : ∀ f : Fin ((blockSig P b syn bev).allCtorArity sSort c), pref[n_base + f.val]'(by omega) =
      (gc.fields[f.val]'(by
        have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
          (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
        have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubPub : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity sSort c) =>
        if hv : v.val < (blockSig P b syn bev).nparams then
          .var ⟨v.val, by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩
        else
          .var ⟨n_base + (v.val - (blockSig P b syn bev).nparams), by
            have _hlt := v.isLt; have _hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩) ⊣
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        ((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let arity := ι.allCtorArity sSort c
    let blockLs := syn.universes.map ULevel.param
    let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun f => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsVar : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun r => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    ∃ (g_cv : GenTerm) (t_cv : Term)
      (e_cv T_cv : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName cv = some g_cv ∧
      g_cv.ClosedAt 0 ∧
      GenTerm.toTerm? g_cv = some t_cv ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx) t_cv e_cv ∧
      (E₁[Γ_tgt] ⊢ e_cv ≡ publicCtorApp E₁ .here rLs psVar sSort c fdsVar recFdsVar : T_cv) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec M arity blockLs cv psVar fdsVar recFdsVar
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  have ⟨⟨hfl0, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  have hnf : arity = (bev.ctor j c_exp).nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hFlen : gc.fields.length = arity := hfl0.trans hnf.symm
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ := hgen
  have hctorNm : some gc.name = ctorHead b syn j.val c_exp.val :=
    ((hgenSorts j).2.2.2.2 c_exp gc hgc).1
  have hcvCl : cv.ClosedAt 0 := by
    have hgo : ∀ (hd : GenTerm) (xs : List GenTerm), hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) →
        (hd.apps xs).ClosedAt 0 := by
      intro hd xs; induction xs generalizing hd with
      | nil => intro h _; exact h
      | cons x xs ih =>
        intro hhd hxs
        exact ih (.app hd x) ⟨hhd, hxs x List.mem_cons_self⟩ (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
    refine hgo _ _ trivial (fun x hx => ?_)
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; trivial
  have hpsRd : ∀ q : Fin bev.fe.np,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        (.free (syn.genP[q.val]'(by omega)).1) (psVar q) := by
    intro q
    have hlm := localMapT_getElem_nodup hndPref hlen ⟨q.val, by have := q.isLt; omega⟩
    rw [hprefP q] at hlm
    simpa [localTele_ofCtx_letSubst, Expr.subst_id, psVar] using
      Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses) (hnd := hnd_rec)
        (Ξ := LocalTele.ofCtx Γ) (φ := localMapT pref n_ctx) hlm
  let pubFieldsVar : Fin arity → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
    fun f => .var ⟨n_base + f.val, by have hf := f.isLt; dsimp only [arity, ι] at hf ⊢; omega⟩
  have hfRd : ∀ f : Fin arity,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        (.free (gc.fields[f.val]'(by omega)).1) (pubFieldsVar f) := by
    intro f
    have hf := f.isLt
    have hlm := localMapT_getElem_nodup hndPref hlen ⟨n_base + f.val, by dsimp only [arity, ι] at hf ⊢; omega⟩
    rw [hprefF f] at hlm
    simpa [localTele_ofCtx_letSubst, Expr.subst_id, pubFieldsVar] using
      Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses) (hnd := hnd_rec)
        (Ξ := LocalTele.ofCtx Γ) (φ := localMapT pref n_ctx) hlm
  have hSubPubEq : (fun v : Var (ι.nparams + arity) =>
        if hv : v.val < ι.nparams then
          (.var ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx)
        else
          .var ⟨n_base + (v.val - ι.nparams), by have hlt := v.isLt; have hnp : ι.nparams = bev.fe.np := rfl; dsimp only [arity, ι] at hlt ⊢; omega⟩) =
      Fin.append psVar pubFieldsVar := by
    funext v; cases v using Fin.addCases with
    | left q => simp [Fin.append_left, psVar, q.isLt]
    | right f =>
      have hnot : ¬(ι.nparams + f.val < ι.nparams) := by omega
      simp [Fin.append_right, pubFieldsVar, hnot]
  have hSubPub' : E₁[Γ_tgt] ⊢ Fin.append psVar pubFieldsVar ⊣
      ((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}) := by
    rwa [hSubPubEq] at hSubPub
  cases sSort with
  | inl s =>
    have hcLt : c.val < (b.types[s.val]'s.isLt).ctors.length := c.isLt
    have hgcNm : gc.name = .name ((b.types[s]).ctors[c.val]'hcLt).sig.name := by
      have h1 := hctorNm
      simp only [ctorHead, j, fromSortIdx, Fin.val_castAdd, s.isLt, ↓reduceDIte, c_exp, toExpCtorIdx,
        Fin.val_cast] at h1
      rw [List.getElem?_eq_getElem hcLt] at h1
      simpa using h1
    have hnoPriv : genTermNoPriv cv := by
      dsimp only [cv]; rw [hgcNm, genTermNoPriv_apps_iff]
      refine ⟨trivial, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h1 | h1 <;>
      · simp only [OpenTermH.vars, List.mem_map] at h1
        obtain ⟨_, _, rfl⟩ := h1; trivial
    have hrestEq : restoreExprT syn.genP M.template M.recName cv = some cv :=
      restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) hnoPriv
    have hhdTerm : GenTerm.toTerm? (.const gc.name blockLs) =
        some (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs) := by rw [hgcNm]; rfl
    have hargsTerm : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).mapM GenTerm.toTerm? =
        some ((syn.genP.map fun p => Term.free p.1) ++ (gc.fields.map fun p => Term.free p.1)) := by
      rw [list_mapM_append_iff]
      exact ⟨_, _, genTerm_toTerm?_mapM_free_vars syn.genP, genTerm_toTerm?_mapM_free_vars gc.fields, rfl⟩
    have htoT : GenTerm.toTerm? cv =
        some (((syn.genP.map fun p => Term.free p.1) ++ (gc.fields.map fun p => Term.free p.1)).foldl
          Term.app (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs)) :=
      genTerm_toTerm?_apps hhdTerm hargsTerm
    let H := ctorHeadSpec E₁ .here s c rLs (dec.ctorPerm (.inl s) c) ((dec.srcFields (.inl s) c){rLs})
    have hco : ρ₁.coord ((b.types[s]).ctors[c.val]'hcLt).sig.name = some (.ctor .here s c) :=
      blockRoles_coord_ctor P b syn bev hlay s c
    have hdec1 : ρ₁.indDecor .here = some dec := blockRoles_indDecor_here P b syn bev
    have hhd : ρ₁.head ((b.types[s]).ctors[c.val]'hcLt).sig.name (List.ofFn rLs) = some H.term := by
      simp only [Roles.head, Bind.bind, Option.bind, hco, Roles.denote, hdec1, listToFinFun,
        List.length_ofFn, ↓reduceDIte, pure, Option.some.injEq]
      dsimp only [H]
      have hls : (fun i : Fin (blockSig P b syn bev).nlevels => (List.ofFn rLs)[i.val]'(by simp)) = rLs := by
        funext i; simp
      rw [hls]
    have hhdRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs) H.term.wkClosed :=
      .const (blockLevels_denotes P b syn bev hlay) hhd
    have hargsRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        (((syn.genP.map fun p => Term.free p.1) ++ (gc.fields.map fun p => Term.free p.1)).foldl
          Term.app (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs))
        (H.term.wkClosed.apps (Fin.append psVar pubFieldsVar)) := by
      rw [List.foldl_append, Expr.apps_append]
      have h1 := reads_apps_fin (ts := syn.genP.map fun p => Term.free p.1) (es := psVar)
        (by rw [List.length_map]; exact hPlen) hhdRd (fun q => by
        rw [List.getElem_map]; exact hpsRd q)
      exact reads_apps_fin (ts := gc.fields.map fun p => Term.free p.1) (es := pubFieldsVar)
        (by rw [List.length_map]; exact hFlen) h1 (fun f => by
        rw [List.getElem_map]; exact hfRd f)
    have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay (.inl s) c
    have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_rfe hE₁ .here dec s c rLs hrfe
    have hsat := headSpec_saturate_beta H (Fin.append psVar pubFieldsVar) hHtele hHbody hSubPub'
    have hbodyEq : H.body.subst (Fin.append psVar pubFieldsVar) =
        publicCtorApp E₁ .here rLs psVar (.inl s) c fdsVar recFdsVar := by
      simp only [H, ctorHeadSpec, publicCtorApp, Expr.subst]
      congr 1
      · funext q
        have hq : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Fin (ι.nparams + arity)) = Fin.castAdd arity q := Fin.ext rfl
        change Fin.append psVar pubFieldsVar _ = psVar q
        rw [hq, Fin.append_left]
      · funext f
        let idx := (dec.ctorPerm (.inl s) c).toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩
        have hidxLt : idx.val < arity := idx.isLt
        have hf' : (⟨ι.nparams + idx.val, Nat.add_lt_add_left hidxLt ι.nparams⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams idx := Fin.ext rfl
        change Fin.append psVar pubFieldsVar ⟨ι.nparams + idx.val, _⟩ = fdsVar f
        rw [hf', Fin.append_right]
      · funext r
        let idx := (dec.ctorPerm (.inl s) c).toLean ⟨ι.allCtorNfields (.inl s) c + r.val, Nat.add_lt_add_left r.isLt _⟩
        have hidxLt : idx.val < arity := idx.isLt
        have hr' : (⟨ι.nparams + idx.val, Nat.add_lt_add_left hidxLt ι.nparams⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams idx := Fin.ext rfl
        change Fin.append psVar pubFieldsVar ⟨ι.nparams + idx.val, _⟩ = recFdsVar r
        rw [hr', Fin.append_right]
    exact ⟨cv, _, _, _, hrestEq, hcvCl, htoT, hargsRd, hbodyEq ▸ hsat⟩
  | inr a =>
    let e := bev.entry a
    let dec_aux := (bev.entryDecor a).map (Env.Prefix.step (entry := .inductive I) .refl)
    let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
    let H := ctorHeadSpec E₁ (.there e.η) e.sort c us'
      (dec_aux.ctorPerm (.inl e.sort) c) ((dec_aux.srcFields (.inl e.sort) c){us'})
    have hgcNm : gc.name = .privCtor a.val c.val := by
      have h1 := hctorNm
      have hnot : ¬(b.types.length + a.val < b.types.length) := by omega
      simp only [ctorHead, j, fromSortIdx, Fin.val_natAdd, hnot, ↓reduceDIte,
        Nat.add_sub_cancel_left, a.isLt, ↓reduceIte, c_exp, toExpCtorIdx, Fin.val_cast,
        Option.some.injEq] at h1
      exact h1
    have hPsub_Γ : E₁[(LocalTele.ofCtx Γ).toCtx] ⊢
        (fun q => (psVar q).subst (LocalTele.ofCtx Γ).letSubst) ⊣ (E₁.get .here).block.params{rLs} := by
      rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst]
      intro q
      have h1 := hSubPub' (Fin.castAdd arity q)
      rw [Fin.append_left] at h1
      have hget : ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs}).get (Fin.castAdd arity q) =
          (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castAdd arity) := by
        have hL := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs})
          (Fin.castAdd arity q) q.val (by have := q.isLt; omega) rfl
        have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
        rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Expr.rename_rename]; congr 1
      rw [hget, Expr.rename_subst] at h1
      have hpre : Subst.precomp (Fin.append psVar pubFieldsVar) (Fin.castAdd arity) = psVar := by
        funext u; simp [Subst.precomp, Fin.append_left]
      rw [hpre] at h1
      simpa only [Expr.subst_id] using ctxEquiv_toLeft hEq h1
    obtain ⟨hcLen, _, hauxRd⟩ := auxTemplate_reads_ctor P b syn bev hlay ctorNames hctorRows a c
    have hpsRd_aux : ∀ q : Fin bev.fe.np,
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
          ((syn.genP.map fun p => Term.free p.1)[q.val]'(by simp [hPlen])) (psVar q) := fun q => by
      simpa using hpsRd q
    obtain ⟨g_hd, t_hd, hinst, ht_hd, hrd_hd⟩ := hauxRd
      (Ξ := LocalTele.ofCtx Γ) (φ := localMapT pref n_ctx)
      (vs := OpenTermH.vars syn.genP) (ts := syn.genP.map fun p => Term.free p.1)
      (by simp [OpenTermH.vars, hPlen]) (genTerm_toTerm?_free_vars syn.genP)
      (by rwa [localTele_ofCtx_toCtx]) hpsRd_aux hPsub_Γ
    have hsp : cv.spine = (.const (.privCtor a.val c.val) blockLs,
        OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields) := by
      dsimp only [cv]; rw [hgcNm]
      exact openTerm_spine_apps_rb (.const (GenHead.privCtor a.val c.val) blockLs) rfl
        (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
    have hrestEq : restoreExprT syn.genP M.template M.recName cv =
        some (g_hd.apps (OpenTermH.vars gc.fields)) := by
      rw [restoreExprT_const_spine syn.genP M.template M.recName hsp]
      have hmapM : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).mapM
          (restoreExprT syn.genP M.template M.recName) =
          some (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields) := by
        rw [list_mapM_append_iff]
        exact ⟨_, _, restoreExprT_free_vars .., restoreExprT_free_vars .., rfl⟩
      have hrecN : M.recName (.privCtor a.val c.val) = none := rfl
      have htplA : M.template (.privCtor a.val c.val) =
          some (auxTemplate syn.genP (syn.registry[a]).key ((ctorNames a)[c.val]'hcLen)) := by
        simp [M, restoreMaps, a.isLt, List.getElem?_eq_getElem hcLen]
      rw [hrecN, htplA]
      simp only [OpenTermH.vars, List.length_append, List.length_map, Nat.le_add_right, ↓reduceIte]
      change Option.bind ((OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).mapM
        (restoreExprT syn.genP M.template M.recName)) _ = _
      rw [hmapM, Option.bind_some]
      have htake : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).take syn.genP.length =
          OpenTermH.vars syn.genP := by simp [OpenTermH.vars]
      have hdrop : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).drop syn.genP.length =
          OpenTermH.vars gc.fields := by simp [OpenTermH.vars]
      rw [htake, hdrop, hinst]; rfl
    have hcl_res : (g_hd.apps (OpenTermH.vars gc.fields)).ClosedAt 0 :=
      restoreExprT_closedAt syn.genP M.template M.recName
        (restoreMaps_template_props P b syn bev ctorNames)
        cv.treeSize (Nat.le_refl _) hrestEq hcvCl
    have htoT : GenTerm.toTerm? (g_hd.apps (OpenTermH.vars gc.fields)) =
        some ((gc.fields.map fun p => Term.free p.1).foldl Term.app t_hd) :=
      genTerm_toTerm?_apps ht_hd (genTerm_toTerm?_mapM_free_vars gc.fields)
    let auxPs : Fin e.J.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => ((auxParams P b syn bev a q){rLs}).subst psVar
    have hrd_all : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx)
        ((gc.fields.map fun p => Term.free p.1).foldl Term.app t_hd)
        (H.term.wkClosed.apps (Fin.append auxPs pubFieldsVar)) := by
      rw [Expr.apps_append]
      exact reads_apps_fin (by simp [hFlen]) hrd_hd (fun f => by simpa using hfRd f)
    -- Container `RowFieldExchange` and `ctorHeadSpec_wf_of_rfe`:
    obtain ⟨rC, hrCmem, hrCnm, _, _, _, _, _, _, _, _, hrCkind⟩ := hctorRows a
    obtain ⟨_, _, _, _, hrco, _, _, _, _, _, hrf, _, _, _⟩ := P.denotes.reads rC hrCmem
    obtain ⟨ιC, ηC, sC, decC, hrcEq, hdecC, _, _, _, _, _, hrfeC, _, _⟩ :=
      hrf _ _ _ _ _ _ _ _ _ hrCkind
    have hcoE := (bev.reads.2.2.2.2.2.1 a).1
    rw [← hrCnm, hrco, hrcEq] at hcoE
    cases hcoE
    have hdecEq : decC = bev.entryDecor a := by
      have h1 := bev.entryDecor_eq a; rw [hdecC] at h1; exact Option.some.inj h1
    subst hdecEq
    have hrfe1 : RowFieldExchange E₁ (.there e.η) dec_aux (.inl e.sort) c :=
      Leap.SessionTheory.rowFieldExchange_map (Env.Prefix.step (entry := .inductive I) .refl) (hrfeC c)
    have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_rfe hE₁ (.there e.η) dec_aux e.sort c us' hrfe1
    -- Build `SubstWF` for `Fin.append auxPs pubFieldsVar` into `H.tele`:
    have hauxPsEq : (E₁.get .here).block.auxParams .here a rLs psVar = auxPs :=
      funext fun q => Layered.Check.auxParams_here_var P.E I a rLs psVar q
    have hpsTy : ∀ q : Fin ι.nparams, E₁[Γ_tgt] ⊢ psVar q : (E₁.get .here).block.paramType rLs psVar q := by
      intro q
      have h1 := hSubPub' (Fin.castAdd arity q)
      rw [Fin.append_left] at h1
      have hget : ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs}).get (Fin.castAdd arity q) =
          (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castAdd arity) := by
        have hL := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs})
          (Fin.castAdd arity q) q.val (Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)) rfl
        have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
        rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Expr.rename_rename]; congr 1
      rw [hget, Expr.rename_subst] at h1
      have hpre : Subst.precomp (Fin.append psVar pubFieldsVar) (Fin.castAdd arity) = psVar := by
        funext u; simp [Subst.precomp, Fin.append_left]
      rw [hpre] at h1
      unfold Inductive.paramType
      rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, ← Ctx.entry_instL, Expr.rename_subst] at h1
      convert h1 using 2
      rfl
    have hauxSub : E₁[Γ_tgt] ⊢ auxPs ⊣ (E₁.get (.there e.η)).block.params{us'} := by
      apply params_substWF; intro q
      have h := hB.auxParams_typed a q hpsTy
      have hauxL : (E₁.get .here).block.auxLevels a rLs = us' := rfl
      rwa [hauxPsEq, hauxL] at h
    have hargSub : E₁[Γ_tgt] ⊢ Fin.append auxPs pubFieldsVar ⊣ H.tele := by
      intro v; cases v using Fin.addCases with
      | left q =>
        simp only [Fin.append_left]
        have hv := hauxSub q
        have hget : H.tele.get (Fin.castAdd arity q) =
            (((E₁.get (.there e.η)).block.params{us'}).get q).rename (Fin.castAdd arity) := by
          dsimp only [H, ctorHeadSpec]
          have hL := Ctx.get_eq_entry_rename ((E₁.get (.there e.η)).block.params{us'} ++ (dec_aux.srcFields (.inl e.sort) c){us'})
            (Fin.castAdd arity q) q.val (Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)) rfl
          have hR := Ctx.get_eq_entry_rename ((E₁.get (.there e.η)).block.params{us'}) q q.val q.isLt rfl
          rw [hL, hR, Ctx.entry_append_left ((E₁.get (.there e.η)).block.params{us'})
            ((dec_aux.srcFields (.inl e.sort) c){us'}) (Nat.zero_le _) q.isLt, Expr.rename_rename]
          congr 1
        change E₁[Γ_tgt] ⊢ auxPs q : (H.tele.get (Fin.castAdd arity q)).subst (Fin.append auxPs pubFieldsVar)
        rw [hget, Expr.rename_subst]
        convert hv using 2
        funext u; simp [Subst.precomp, Fin.append_left]
      | right f =>
        simp only [Fin.append_right]
        have hf := hSubPub' (Fin.natAdd ι.nparams f)
        rw [Fin.append_right] at hf
        have hsrcEq : (dec.srcFields (.inr a) c){rLs} =
            Ctx.substN (fun q => (auxParams P b syn bev a q){rLs}) arity ((dec_aux.srcFields (.inl e.sort) c){us'}) := by
          change (Ctx.substN (auxParams P b syn bev a) arity ((dec_aux.srcFields (.inl e.sort) c){e.us})){rLs} = _
          rw [Ctx.instL_substN, Ctx.instL_instL]; rfl
        have hget1 : ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs}).get (Fin.natAdd ι.nparams f) =
            ((Ctx.entry ((dec_aux.srcFields (.inl e.sort) c){us'}) (p := e.J.nparams + f.val)
              (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _)).subst
              (Subst.liftN (fun q => (auxParams P b syn bev a q){rLs}) f.val)).rename
              (Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)) := by
          rw [Ctx.get_eq_entry_rename _ (Fin.natAdd ι.nparams f) (ι.nparams + f.val) (Nat.add_lt_add_left f.isLt _) rfl,
            Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _),
            hsrcEq]
          exact congrArg (Expr.rename _) (Ctx.entry_substN (σ := fun q => (auxParams P b syn bev a q){rLs})
            (k := arity) (Γ := (dec_aux.srcFields (.inl e.sort) c){us'})
            (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left f.isLt _)
            (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left f.isLt _))
        have hget2 : H.tele.get (Fin.natAdd e.J.nparams f) =
            (Ctx.entry ((dec_aux.srcFields (.inl e.sort) c){us'}) (p := e.J.nparams + f.val)
              (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _)).rename
              (Fin.castLE (Nat.add_le_add_left f.isLt.le e.J.nparams)) := by
          dsimp only [H, ctorHeadSpec]
          rw [Ctx.get_eq_entry_rename _ (Fin.natAdd e.J.nparams f) (e.J.nparams + f.val) (Nat.add_lt_add_left f.isLt _) rfl,
            Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _)]
        rw [hget1, Expr.rename_subst, Expr.subst_subst] at hf
        change E₁[Γ_tgt] ⊢ pubFieldsVar f : (H.tele.get (Fin.natAdd e.J.nparams f)).subst (Fin.append auxPs pubFieldsVar)
        rw [hget2, Expr.rename_subst]
        convert hf using 2
        funext w; cases w using Fin.addCases with
        | left q =>
          simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Expr.wkN_eq_rename,
            Expr.rename_subst]
          have hpre2 : Subst.precomp (Subst.precomp (Fin.append psVar pubFieldsVar)
              (Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams))) (Ren.wkN f.val) = psVar := by
            funext u
            simp only [Subst.precomp, Ren.wkN]
            have hu1 : Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams) (Fin.castAdd f.val u) =
                Fin.castAdd arity u := Fin.ext rfl
            rw [hu1, Fin.append_left]
          rw [hpre2]
          have hq1 : Fin.castLE (Nat.add_le_add_left f.isLt.le e.J.nparams) (Fin.castAdd f.val q) =
              Fin.castAdd arity q := Fin.ext rfl
          rw [hq1, Fin.append_left]
        | right r =>
          have hliftR : ∀ {x y : Nat} (σ : Subst (P.ζ.snoc (.inductive ι)) syn.recUniverses.length x y)
              (m' : Nat) (u : Fin m'), σ.liftN m' (Fin.natAdd x u) = .var (Fin.natAdd y u) := by
            intro x y σ m'; induction m' with
            | zero => intro u; exact Fin.elim0 u
            | succ m' ihm =>
              intro u; rw [Subst.liftN]; cases u using Fin.lastCases with
              | last =>
                have h1 : Fin.natAdd x (Fin.last m') = Fin.last (x + m') := Fin.ext (by simp)
                have h2 : Fin.natAdd y (Fin.last m') = Fin.last (y + m') := Fin.ext (by simp)
                rw [h1, h2, Subst.lift_last]
              | cast w =>
                have h1 : Fin.natAdd x w.castSucc = (Fin.natAdd x w).castSucc := Fin.ext (by simp)
                have h2 : Fin.natAdd y w.castSucc = (Fin.natAdd y w).castSucc := Fin.ext (by simp)
                rw [h1, h2, Subst.lift_castSucc, ihm w]; simp [Expr.wk]
          simp only [Subst.comp, Subst.precomp]
          rw [hliftR]
          simp only [Expr.subst, Subst.precomp]
          have hr1 : Fin.castLE (Nat.add_le_add_left f.isLt.le e.J.nparams) (Fin.natAdd e.J.nparams r) =
              Fin.natAdd e.J.nparams (r.castLE f.isLt.le) := Fin.ext (by simp)
          have hr2 : Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams) (Fin.natAdd ι.nparams r) =
              Fin.natAdd ι.nparams (r.castLE f.isLt.le) := Fin.ext (by simp)
          rw [hr1, hr2, Fin.append_right, Fin.append_right]
    have hsat := headSpec_saturate_beta H (Fin.append auxPs pubFieldsVar) hHtele hHbody hargSub
    have hbodyEq : H.body.subst (Fin.append auxPs pubFieldsVar) =
        publicCtorApp E₁ .here rLs psVar (.inr a) c fdsVar recFdsVar := by
      simp only [H, ctorHeadSpec, publicCtorApp, Expr.subst]
      rw [hauxPsEq]
      congr 1
      · funext q
        have hq : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Fin (e.J.nparams + arity)) = Fin.castAdd arity q := Fin.ext rfl
        change Fin.append auxPs pubFieldsVar _ = auxPs q
        rw [hq, Fin.append_left]
      · funext f
        let idx := (dec_aux.ctorPerm (.inl e.sort) c).toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩
        have hidxLt : idx.val < arity := idx.isLt
        have hf' : (⟨e.J.nparams + idx.val, Nat.add_lt_add_left hidxLt e.J.nparams⟩ : Fin (e.J.nparams + arity)) = Fin.natAdd e.J.nparams idx := Fin.ext rfl
        change Fin.append auxPs pubFieldsVar ⟨e.J.nparams + idx.val, _⟩ = fdsVar _
        rw [hf', Fin.append_right]; rfl
      · funext r
        let idx := (dec_aux.ctorPerm (.inl e.sort) c).toLean ⟨e.J.allCtorNfields (.inl e.sort) c + r.val, Nat.add_lt_add_left r.isLt _⟩
        have hidxLt : idx.val < arity := idx.isLt
        have hr' : (⟨e.J.nparams + idx.val, Nat.add_lt_add_left hidxLt e.J.nparams⟩ : Fin (e.J.nparams + arity)) = Fin.natAdd e.J.nparams idx := Fin.ext rfl
        change Fin.append auxPs pubFieldsVar ⟨e.J.nparams + idx.val, _⟩ = recFdsVar _
        rw [hr', Fin.append_right]; rfl
    exact ⟨g_hd.apps (OpenTermH.vars gc.fields), _, _, _, hrestEq, hcl_res, htoT, hrd_all, hbodyEq ▸ hsat⟩

/-- Restore `gc.resultIndices` in any well-formed context `Γ` equivalent to `Γ_tgt` whose
parameters and public constructor fields appear at `0..np-1` and `n_base..n_base+arity-1`. -/
theorem restore_result_indices (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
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
    (resIdx' : List GenTerm)
    (hresIdx_rest : gc.resultIndices.mapM
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName) = some resIdx')
    {n_ctx n_base : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hndPref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_base)
    (hfields_le : n_base + (blockSig P b syn bev).allCtorArity sSort c ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) =
      (syn.genP[q.val]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact q.isLt)).1)
    (hprefF : ∀ f : Fin ((blockSig P b syn bev).allCtorArity sSort c), pref[n_base + f.val]'(by omega) =
      (gc.fields[f.val]'(by
        have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
          (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
        have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubPub : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity sSort c) =>
        if hv : v.val < (blockSig P b syn bev).nparams then
          .var ⟨v.val, by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩
        else
          .var ⟨n_base + (v.val - (blockSig P b syn bev).nparams), by
            have _hlt := v.isLt; have _hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩) ⊣
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        ((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun f => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    ∃ (hlen' : resIdx'.length = ι.allNindices sSort),
      ∀ i : Fin (ι.allNindices sSort),
        ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
          (resIdx'[i.val]'(by omega)).ClosedAt 0 ∧
          GenTerm.toTerm? (resIdx'[i.val]'(by omega)) = some t_i ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalTele.ofCtx Γ) (localMapT pref n_ctx) t_i e_i ∧
          (E₁[Γ_tgt] ⊢ e_i ≡ E₁.allTargetIndex .here rLs psVar sSort c fdsVar i : T_i) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec arity psVar fdsVar
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let ev := bev.ctor j c_exp
  have hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hnidx : ι.allNindices sSort = bev.fe.nidx j := by
    have h := blockSig_allNindices_toSortIdx P b syn bev j
    rw [toSortIdx_fromSortIdx] at h; exact h
  obtain ⟨⟨hfl0, _⟩, ⟨hriLen, hriRd⟩, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  obtain ⟨_, hriAv, _⟩ := genCtor_avoidsPriv P b syn bev hlay j c_exp gc hgc
  obtain ⟨hresMapLen, hresMapGet⟩ := list_mapM_getElem hresIdx_rest
  obtain ⟨Δ_f_small, hfNames, _, hEq_f_small, hEq_pub⟩ :=
    restore_ctor_fields_small P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hPubWF : E₁[(E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}] ⊢ ok := by
    have h1 := hrfe.1.instLevel rLs; rwa [Ctx.instL_append] at h1
  have hSmallCastWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_f_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)] ⊢ ok :=
    ctxEquiv_wf_left hEq_pub hPubWF
  have hSmallWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_f_small] ⊢ ok := by
    have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length bev.fe.np m₁),
        (E₁[(E₁.get .here).block.params{rLs} ++ D.castEnd hm] ⊢ ok) →
        (E₁[(E₁.get .here).block.params{rLs} ++ D] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; exact h
    exact hcast _ _ hSmallCastWF
  have hExpMapFull : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ)){rLs} =
      (E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev ev.Φ){rLs} := by
    unfold extMapCtx; rw [axMapCtx_append, Ctx.instL_append]
    exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
  have hAppsExpTy : ∃ uBody,
      bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢
        ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
          (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) : .sort uBody := by
    have h1 := pi_body_isType_rb (E := bev.fe.expEnv) (Γ := (Ctx.nil : Ctx _ _ 0 0))
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ) ev.ty_conv.right
    rwa [Tele.nil_append] at h1
  obtain ⟨uBody, hAppsExpTy⟩ := hAppsExpTy
  let r_f : Ren (ι.nparams + arity) n_ctx := fun v =>
    if hv : v.val < ι.nparams then ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩
    else ⟨n_base + (v.val - ι.nparams), by have hlt := v.isLt; have hnp : ι.nparams = bev.fe.np := rfl; dsimp only [arity, ι] at hlt ⊢; omega⟩
  have hSubRf_tgt : E₁[Γ_tgt] ⊢ (fun v => .var (r_f v)) ⊣
      ((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}) := by
    convert hSubPub using 1; funext v; dsimp only [r_f]; split <;> rfl
  have hSubRf_Γ : E₁[Γ] ⊢ (fun v => .var (r_f v)) ⊣
      ((E₁.get .here).block.params{rLs} ++ Δ_f_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)) := by
    intro u
    have h1 := ctxEquiv_toLeft hEq (hSubRf_tgt u)
    have hEqU := ctxEquiv_get_eq (ctxEquiv_symm hEq_pub) u
    have hEqU_sub := hEqU.substitution (fun v => ctxEquiv_toLeft hEq (hSubRf_tgt v))
    exact TypeEq.conv hEqU_sub h1
  let r_f_ev : Ren (bev.fe.np + ev.nf) n_ctx := r_f.comp (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))
  have hmap_rf : ∀ (id : Nat) (v : Var (bev.fe.np + ev.nf)),
      localMapT (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) (bev.fe.np + ev.nf) id = some v →
      localMapT pref n_ctx id = some (r_f_ev v) := by
    intro id v hlm
    simp only [localMapT] at hlm ⊢
    cases hidx : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).idxOf? id with
    | none => rw [hidx] at hlm; simp at hlm
    | some pos =>
      rw [hidx] at hlm; dsimp only at hlm
      split at hlm
      · rename_i hposLt; cases hlm
        have ⟨hposLen, hgetPos, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        by_cases hlt : pos < bev.fe.np
        · have hgetP : (syn.genP[pos]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact hlt)).1 = id := by
            rw [List.getElem_append_left (by omega), List.getElem_map] at hgetPos; exact hgetPos
          have hlm' := localMapT_getElem_nodup hndPref hlen ⟨pos, by omega⟩
          rw [hprefP ⟨pos, hlt⟩, hgetP] at hlm'
          simp only [localMapT] at hlm'
          have hrEq : r_f_ev ⟨pos, hposLt⟩ = ⟨pos, by omega⟩ := by
            simp [r_f_ev, Ren.comp, r_f, show pos < ι.nparams from hlt]
          rwa [hrEq]
        · have hfLt : pos - bev.fe.np < arity := by dsimp only [ev] at hposLt hnf; omega
          have hgetF : (gc.fields[pos - bev.fe.np]'(by dsimp only [ev] at hfl0 hnf; omega)).1 = id := by
            rw [List.getElem_append_right (by omega)] at hgetPos
            simp only [hPlen, List.getElem_map] at hgetPos; exact hgetPos
          have hbasePos : n_base + (pos - bev.fe.np) < n_ctx := by
            have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
            dsimp only [arity, ι] at hfields_le hfLt ⊢; omega
          have hlm' := localMapT_getElem_nodup hndPref hlen ⟨n_base + (pos - bev.fe.np), hbasePos⟩
          rw [hprefF ⟨pos - bev.fe.np, hfLt⟩, hgetF] at hlm'
          simp only [localMapT] at hlm'
          have hnot : ¬(pos < ι.nparams) := hlt
          have hrEq : r_f_ev ⟨pos, hposLt⟩ = ⟨n_base + (pos - bev.fe.np), hbasePos⟩ := by
            simp [r_f_ev, Ren.comp, r_f, hnot]; rfl
          rwa [hrEq]
      · simp at hlm
  have hStageIdx := blockOf_stage_targetIndex_defeq P b syn bev hlay sSort c
  refine ⟨by omega, fun i => ?_⟩
  let i_ev : Fin (bev.fe.nidx j) := i.cast hnidx
  obtain ⟨it, hitEq, hitCl, hitPl, hitRd⟩ := hriRd i_ev
  have hitAv : it.AvoidsPriv bev.priv := hriAv i.val (by omega) it hitEq
  have hrestI : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (OpenTerm.toGen it) = some (resIdx'[i.val]'(by omega)) := by
    rw [← hitEq]; exact hresMapGet i.val (by omega) (by omega)
  have ⟨T_exp, hIdxExpTy⟩ : ∃ T_exp,
      bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢ ev.is i_ev : T_exp := by
    obtain ⟨T_i, hTi⟩ := apps_arg_typed_rb hAppsExpTy (Fin.natAdd bev.fe.np i_ev)
    change bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢
      Fin.append (Leap.SessionTheory.paramVars bev.fe.np _) ev.is (Fin.natAdd bev.fe.np i_ev) : T_i at hTi
    rw [Fin.append_right] at hTi
    exact ⟨T_i, hTi⟩
  have hIdxExtTy : E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev ev.Φ){rLs}] ⊢
      (extMap P b syn bev (ev.is i_ev)){rLs} : (extMap P b syn bev T_exp){rLs} := by
    have h1 := ((extMap_defeq P b syn bev hlay hIdxExpTy).mono (K₂ := .all) (fun _ _ _ => trivial)).instLevel rLs
    rwa [hExpMapFull] at h1
  have hIdxTySmall : E₁[(E₁.get .here).block.params{rLs} ++ Δ_f_small] ⊢
      (extMap P b syn bev (ev.is i_ev)){rLs} : (extMap P b syn bev T_exp){rLs} :=
    ctxEquiv_toLeft hEq_f_small hIdxExtTy
  obtain ⟨t_i, e_i_small, ht_i, hrd_i_small, hconv_i_small⟩ :=
    restoreExpr_reads_conv_ofCtx P b syn bev hlay ctorNames
      (Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ)
      (Γ := (E₁.get .here).block.params{rLs} ++ Δ_f_small)
      hrestI hitPl hitAv hSmallWF (hExpMapFull.symm ▸ hEq_f_small) hitRd hIdxTySmall
  have hcl_i : (resIdx'[i.val]'(by omega)).ClosedAt 0 :=
    restoreExprT_closedAt syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (restoreMaps_template_props P b syn bev ctorNames)
      (OpenTerm.toGen it).treeSize (Nat.le_refl _) hrestI
      (openTerm_closedAt_mapHead SessionHead.toGen hitCl)
  have hSubRfEv : E₁[Γ] ⊢ (fun v => .var (r_f_ev v)) ⊣ ((E₁.get .here).block.params{rLs} ++ Δ_f_small) := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length bev.fe.np m₁)
        (r : Ren m₂ n_ctx),
        (E₁[Γ] ⊢ (fun v => .var (r v)) ⊣ ((E₁.get .here).block.params{rLs} ++ D.castEnd hm)) →
        (E₁[Γ] ⊢ (fun v => .var ((r.comp (Fin.cast hm)) v)) ⊣ ((E₁.get .here).block.params{rLs} ++ D)) := by
      intro _ _ hm _ _ h; subst hm; exact h
    exact hgo (congrArg (bev.fe.np + ·) hnf.symm) Δ_f_small r_f hSubRf_Γ
  have hrd_i_ren := reads_rename_ofCtx hE₁ r_f_ev (genTerm_toTerm?_closedAt_rb ht_i hcl_i)
    hSmallWF hSubRfEv hmap_rf hrd_i_small hconv_i_small.left
  have hconv_i_ren : E₁[Γ_tgt] ⊢ e_i_small.rename r_f_ev ≡
      ((extMap P b syn bev (ev.is i_ev)){rLs}).rename r_f_ev :
      ((extMap P b syn bev T_exp){rLs}).rename r_f_ev := by
    have h1 := ctxEquiv_toRight hEq (hconv_i_small.substitution hSubRfEv)
    rwa [Expr.subst_vars, Expr.subst_vars, Expr.subst_vars] at h1
  obtain ⟨T_stage, hStageI⟩ := hStageIdx i
  have hStageI_rLs := hStageI.instLevel rLs
  rw [Ctx.instL_append] at hStageI_rLs
  have hStageI_sub := hStageI_rLs.substitution hSubRf_tgt
  rw [Env.allTargetIndex_instL, Env.allTargetIndex_subst, Expr.subst_vars] at hStageI_sub
  have hpsEq : (fun q : Fin ι.nparams => (Expr.var ⟨q.val, by have := q.isLt; omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.nparams + arity)).subst (fun v => .var (r_f v))) = psVar := by
    funext q; simp [r_f, psVar, q.isLt]
  have hfdsEq : (fun f : Fin (ι.allCtorNfields sSort c) =>
      (Expr.var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩ :
          Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.nparams + arity)).subst (fun v => .var (r_f v))) = fdsVar := by
    funext f
    have hnot : ¬(ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val < ι.nparams) := by omega
    simp [r_f, fdsVar, hnot]
  have hLhsEq : (((extMap P b syn bev (ev.is i_ev)).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))){rLs}).rename r_f =
      ((extMap P b syn bev (ev.is i_ev)){rLs}).rename r_f_ev := by
    rw [Expr.instL_rename, Expr.rename_rename]
  dsimp only [InstLevel.inst, Expr.instL] at hStageI_sub
  rw [hpsEq, hfdsEq] at hStageI_sub
  have hStageI_sub' : E₁[Γ_tgt] ⊢ ((extMap P b syn bev (ev.is i_ev)){rLs}).rename r_f_ev ≡
      E₁.allTargetIndex .here rLs psVar sSort c fdsVar i : (T_stage{rLs}).rename r_f := by
    have hcastEq : i.cast (by have h := blockSig_allNindices_toSortIdx P b syn bev j; rw [toSortIdx_fromSortIdx] at h; exact h) = i_ev :=
      Fin.ext rfl
    have hlsEq : (fun i : Fin ι.nlevels => Level.inst rLs (Level.param i)) = rLs := funext fun _ => rfl
    rw [hcastEq, hlsEq] at hStageI_sub
    change E₁[Γ_tgt] ⊢ (((extMap P b syn bev (ev.is i_ev)).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))){rLs}).rename r_f ≡
      E₁.allTargetIndex .here rLs psVar sSort c fdsVar i : (T_stage{rLs}).subst (fun v => .var (r_f v)) at hStageI_sub
    rw [hLhsEq, Expr.subst_vars] at hStageI_sub
    exact hStageI_sub
  have hTyEq : E₁[Γ_tgt] ⊢ ((extMap P b syn bev T_exp){rLs}).rename r_f_ev ≡ (T_stage{rLs}).rename r_f typ :=
    Defeq.uniqTy hE₁ hΓ_tgt hconv_i_ren.right hStageI_sub'.left
  exact ⟨t_i, e_i_small.rename r_f_ev, (T_stage{rLs}).rename r_f, hcl_i, ht_i, hrd_i_ren,
    (TypeEq.conv hTyEq hconv_i_ren).trans hStageI_sub'⟩

end MinorAndPrefixBuilders

end Model
