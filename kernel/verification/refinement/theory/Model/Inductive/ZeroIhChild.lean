module

public import Model.Inductive.ZeroIh
public import Model.Inductive.IhExchange

/-!
# Auxiliary IH children (`Model.Inductive.ZeroIhChild`)

`zero_ihChild`: every IH slot of an auxiliary constructor of `blockOf` is backed by a child field
(`NestedPosField`) or a native recursive field of its container state, with agreeing telescopes
and indices at `.noRec`. The comparison between the collapsed exit (the positive field's data)
and the block's IH telescope (`extMap` of the same exit) is `clean_extMap_eq_collapse_at`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.SessionTheory Leap.EndStatement

/-! ### 1. The ordinary prefix of an auxiliary field context -/

section Prefix

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

theorem ctx_entry_castEnd_zc {ζ : Sigs} {ℓ a b₁ b₂ p : Nat} (h : b₁ = b₂) (Γ : Ctx ζ ℓ a b₁)
    (ha : a ≤ p) (hp : p < b₂) :
    Ctx.entry (Γ.castEnd h) ha hp = Γ.entry ha (h ▸ hp) := by
  subst h; rfl

/-- The auxiliary field context of `I` at `(a, c)` as the container's field telescope at the
auxiliary state (copy of the `NestedSound` helper of the same shape). -/
theorem allFieldTele_here_eq_fieldTele_zc (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    let st := NestedState.ofAux (E₀ := E₀) I a
    let aux := I.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    let E' := E₀.snoc (.inductive I)
    let I_a := (E'.get (.there st.head)).block
    I.params.map (.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c =
    (I.params.map (.step (sig := .inductive ι) .refl) ++
      (I_a.ctors st.sort c').fieldTele I_a (.there st.head) st.levels st.params).castEnd
      (by rcases aux.ctorArity_eq c with ⟨h1, h2⟩
          dsimp only [st, NestedState.ofAux, aux, c', IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h1 h2 ⊢; omega) := by
  intro st aux c' E' I_a
  have hAr := aux.ctorArity_eq c
  dsimp only [Env.allFieldTele, st, NestedState.ofAux, aux, c', E', I_a] at hAr ⊢
  have hgen : ∀ (n₁ n₂ m₁ m₂ : Nat) (h1 : n₁ = m₁) (h2 : n₂ = m₂)
      (Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams (ι.nparams + n₁ + n₂)),
      Δ₁ = Δ₂ →
      I.params.map (.step (sig := .inductive ι) .refl) ++
        Δ₁.castEnd (by omega : ι.nparams + n₁ + n₂ = ι.nparams + m₁ + m₂) =
      (I.params.map (.step (sig := .inductive ι) .refl) ++ Δ₂).castEnd (by omega) := by
    intro n₁ n₂ m₁ m₂ h1 h2 Δ₁ Δ₂ hΔ; subst h1; subst h2; subst hΔ; rfl
  refine hgen _ _ _ _ hAr.1 hAr.2 _ _ ?_
  change (I_a.ctors st.sort c').fieldTele I_a (.there st.head)
      ((I.map (.step (sig := .inductive ι) .refl)).auxLevels a Level.param)
      ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a Level.param .var) =
    (I_a.ctors st.sort c').fieldTele I_a (.there st.head) st.levels st.params
  congr 1
  · funext j; exact Level.inst_id _
  · funext q
    exact (Expr.subst_id _).trans ((Expr.instL_param _).trans (Expr.instSelf_liftSelf_step _))

/-- The first `ι.nparams + k` entries of the auxiliary field context are those of the container
state's ordinary-field context `ctorOrdCtx c k`. -/
theorem auxField_entry_ord_zc (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (k : Nat) (hk : k ≤ ((NestedState.ofAux (E₀ := E₀) I a).sig.ctors (NestedState.ofAux (E₀ := E₀) I a).sort
      (c.cast (I.auxSorts a).nctors_eq.symm)).nfields)
    (p : Nat) (hp₁ : p < ι.nparams + k)
    (hp₂ : p < ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :
    (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c).entry (Nat.zero_le p) hp₂ =
      ((NestedState.ofAux (E₀ := E₀) I a).ctorOrdCtx (c.cast (I.auxSorts a).nctors_eq.symm) k hk).entry
        (Nat.zero_le p) hp₁ := by
  rw [allFieldTele_here_eq_fieldTele_zc, ctx_entry_castEnd_zc]
  unfold NestedState.ctorOrdCtx
  by_cases hpn : p < ι.nparams
  · rw [Ctx.entry_append_left _ _ _ hpn, Ctx.entry_append_left _ _ _ hpn]
  · have hpn' : ι.nparams ≤ p := Nat.le_of_not_lt hpn
    rw [Ctx.entry_append_right _ _ _ hpn', Ctx.entry_append_right _ _ _ hpn']
    obtain ⟨f, rfl⟩ : ∃ f : Fin k, p = ι.nparams + f.val := ⟨⟨p - ι.nparams, by omega⟩, by simp; omega⟩
    unfold Ctor.fieldTele
    erw [Ctx.entry_append_left _ _ hpn' (Nat.lt_of_lt_of_le (Nat.add_lt_add_left f.isLt _) (Nat.add_le_add_left hk _))]
    unfold Ctor.ordinaryFieldTele
    erw [Ctor.ordinaryFieldTeleAux_entry (f := f.castLE hk)]
    have hblk : ((E₀.snoc (.inductive I)).get (.there (NestedState.ofAux (E₀ := E₀) I a).head)).block =
        (E₀.get (NestedState.ofAux (E₀ := E₀) I a).head).block.map (.step .refl) :=
      Entry.block_map _ (.step .refl)
    rw [Ctor.ordinaryTeleAux_map]
    erw [show ∀ (ctor : Ctor (ζ₀.snoc (.inductive ι)) (NestedState.ofAux (E₀ := E₀) I a).sig
          (NestedState.ofAux (E₀ := E₀) I a).sort
          ((NestedState.ofAux (E₀ := E₀) I a).sig.ctors (NestedState.ofAux (E₀ := E₀) I a).sort
            (c.cast (I.auxSorts a).nctors_eq.symm))),
        Ctx.substN (NestedState.ofAux (E₀ := E₀) I a).params k
          ((ctor.ordinaryTeleAux k hk){(NestedState.ofAux (E₀ := E₀) I a).levels}) =
        ctor.ordinaryFieldTeleAux (.there (NestedState.ofAux (E₀ := E₀) I a).head)
          (NestedState.ofAux (E₀ := E₀) I a).levels (NestedState.ofAux (E₀ := E₀) I a).params k hk
        from fun _ => rfl]
    erw [Ctor.ordinaryFieldTeleAux_entry (f := f), hblk]
    rfl

theorem ctxWF_of_teleWF_nil_zc {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, (E[Γ] ⊢ ok) → TeleWF E (fun _ => True) .nil Γ
  | 0, .nil, _ => .nil
  | _ + 1, .snoc _ _, .snoc hΓ ⟨u, ht⟩ =>
    .snoc (ctxWF_of_teleWF_nil_zc hΓ) ⟨u, trivial, by simpa [Tele.nil_append] using ht⟩

/-- The auxiliary field context of `blockOf` at `(a, c)` is well formed at `.noRec`. -/
theorem auxField_ctxWF_noRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[
        (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec] ok := by
  let I := blockOf P b syn bev
  let E' := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let e := bev.entry a
  let preStep : P.E.as ⟶ E'.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
    fun _ _ _ => trivial
  have hrfe := (aux_container_ctor_spec P b syn bev hlay a c).1
  have hauxP : E'[I.params.map (.step .refl)] ⊢[.noRec] auxParams P b syn bev a ⊣
      ((P.E.get e.η).block.params.map (.step .refl)){e.us} := by
    have hdPub := entryEv_d_substWF P b syn bev a
    intro q
    have hq := primMap_defeq P b syn bev (hdPub q)
    have hG : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map (.step .refl) := by
      simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix (.step .refl) (primTerm P b syn bev) bev.fe.params
    have hT : primMap P b syn bev
        (((((bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params){e.us}).get q).subst e.d) =
        ((((P.E.get e.η).block.params.map (.step .refl)){e.us}).get q).subst (auxParams P b syn bev a) := by
      have hblkP : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
          (P.E.get e.η).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
        rw [axEnvAux_get_base]; exact Entry.block_map _ _
      rw [hblkP, primMap, ← axMap_subst]
      congr 1
      change axMap stepSig (primTerm P b syn bev)
          (Ctx.get q ((Ctx.map (famAxPrefix P.ζ syn.universes.length b.types.length) (P.E.get e.η).block.params){e.us})) =
        Ctx.get q ((Ctx.map stepSig (P.E.get e.η).block.params){e.us})
      rw [← Ctx.get_instL, ← Ctx.get_instL, Ctx.get_map, Ctx.get_map,
        ← Expr.map_instL, axMap_of_prefix, Expr.map_instL]
    rw [hG, hT] at hq
    exact hq
  have hPosTele : TeleWFR E' .noRec (fun _ => True)
      (((P.E.get e.η).block.params.map (.step .refl)){e.us})
      (((posFields P.E e.η (.inl e.sort) c).map (.step .refl)){e.us}) := by
    have h1 : TeleWF P.E (fun _ => True) (P.E.get e.η).block.params (posFields P.E e.η (.inl e.sort) c) := by
      simpa [Tele.nil_append] using (teleWF_append_inv (ctxWF_of_teleWF_nil_zc hrfe.2.1)).2
    have h2 := (TeleWFR.map (K₂ := .noRec) preStep hMaps h1).instLevel (Q := fun _ => True) e.us fun _ => trivial
    simpa [preStep, Env.Prefix.sigs] using h2
  have hIparamsWF : E'[I.params.map stepSig] ⊢[.noRec] ok := by
    have h1 := (TeleWFR.map (K₂ := .noRec) preStep hMaps bev.fe.params_wf).appendCtxWF .nil
    have hps : preStep.sigs = stepSig := rfl
    simpa [hps, Tele.nil_append, I, blockOf] using h1
  have hok := (hPosTele.substitution hauxP).appendCtxWF hIparamsWF
  rw [aux_allFieldTele_eq_substN_posFields P b syn bev a c]
  have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
      (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
      E'[G₁ ++ G₂] ⊢[.noRec] ok → E'[G₁ ++ G₂.castEnd hn] ⊢[.noRec] ok := by
    intro _ _ hn _ _ h; subst hn; exact h
  rw [← Ctx.map_instL] at hok
  exact hcastApp _ _ _ hok

/-- Weakening from the container state's ordinary-field context `ctorOrdCtx c k` into the
auxiliary field context. -/
theorem ctorOrdCtx_auxField_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
      (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nfields)
    (h : bev.fe.np + k ≤ bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[
        (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec]
      (fun v : Var (bev.fe.np + k) => .var (Fin.castLE h v)) ⊣
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).ctorOrdCtx
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm) k hk := by
  intro v
  have hΓ := auxField_ctxWF_noRec P b syn bev hlay a c
  have hvar := hΓ.var (Fin.castLE h v)
  have hget : Ctx.get (Fin.castLE h v)
      ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c) =
      (Ctx.get v ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).ctorOrdCtx
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm) k hk)).subst
        (fun w : Var (bev.fe.np + k) => .var (Fin.castLE h w)) := by
    rw [Ctx.get_eq_entry_rename _ _ v.val (Nat.lt_of_lt_of_le v.isLt h) rfl,
      Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, Expr.subst_vars, Expr.rename_rename]
    erw [auxField_entry_ord_zc (E₀ := P.E) (I := blockOf P b syn bev) a c k hk v.val v.isLt]
    rfl
  rw [hget] at hvar
  exact hvar

end Prefix

/-! ### 2. Readings of an exit telescope and its indices -/

/-- The written recursive field `ev.recFields[r]` of any member's constructor exits recursively
in the syntax, and the exit's binders and indices are `Reads` of the walked binder and index
trees (generalization of the primary-constructor extraction in `PrimaryExchange`). -/
theorem recExit_reads_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length)) (cExp : Fin (ctorsOfT syn.outss j.val))
    (r : Fin (bev.ctor j cExp).recFields.length) :
    let ev := bev.ctor j cExp
    let g := ev.recFields[r]
    let arityR := ev.recArity r
    let t' := ev.recTargetFin r
    ∃ tSyn idxSyn,
      syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .recursive tSyn idxSyn ∧
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length = arityR ∧
      (match tSyn with | .inl s₀ => s₀.val | .inr a₀ => b.types.length + a₀.val) = t'.val ∧
      (∀ (i : Fin arityR) (hi : i.val < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) i.val i.isLt.le))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take i.val).map Prod.fst)
            (bev.fe.np + g.val + i.val))
          (OpenTerm.close bev.priv ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[i.val]'hi).2)
          (teleAt (ev.recTele r) i)) ∧
      (∀ (i : Fin (bev.fe.nidx t')) (hi : i.val < idxSyn.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
            (bev.fe.np + g.val + arityR))
          (OpenTerm.close bev.priv (idxSyn[i.val]'hi)) (ev.recIndices r i)) := by
  intro ev g arityR t'
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
  | ordinary =>
    rw [hs] at hExRead
    cases he : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
    | recursive _ _ _ _ _ _ => simp [ev, he] at hExRead
  | recursive tSyn idxSyn =>
    rw [hs] at hExRead
    cases he : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
    | recursive a0 Δ0 t0 κ0 _ _ =>
      simp only [ev, he] at hExRead
      have h1 : arityR = a0 := by
        dsimp only [arityR, CtorEv.recArity, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h2 : t' = t0 := by
        dsimp only [t', CtorEv.recTargetFin, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h3 : HEq (ev.recTele r) Δ0 := by
        dsimp only [CtorEv.recTele, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h4 : HEq (ev.recIndices r) κ0 := by
        dsimp only [CtorEv.recIndices, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      subst h1; subst h2; cases h3; cases h4
      exact ⟨tSyn, idxSyn, rfl, hExRead.1, hExRead.2.1, fun i hi => (hExRead.2.2.1 i hi).1,
        fun i hi => (hExRead.2.2.2 i hi).1⟩

/-! ### Telescope helpers -/

private theorem axMapCtx_entry_zc {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a b : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → ∀ {ℓ' : Nat}, (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) {p : Nat} (hap : a ≤ p) (hpb : p < b) :
    (axMapCtx pre target Δ).entry hap hpb = axMap pre target (Δ.entry hap hpb) := by
  induction Δ with
  | nil => omega
  | @snoc m Δ' A ih =>
    by_cases h : p = m
    · subst h; simp [axMapCtx, Ctx.entry]
    · have hlt : p < m := by omega
      change Ctx.entry ((axMapCtx pre target Δ').snoc (axMap pre target A)) hap hpb = _
      simp only [Ctx.entry, h, ↓reduceDIte]
      exact ih hlt

private theorem teleAt_eq_entry_zc {ζ : Sigs} {ℓ a n : Nat} (Δ : Ctx ζ ℓ a (a + n)) (k : Fin n) :
    teleAt Δ k = Δ.entry (Nat.le_add_right a k.val) (by omega) :=
  teleTake_entry Δ k

private theorem axMapCtx_teleTake_zc {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + n)) (m : Nat) (hm : m ≤ n) :
    axMapCtx pre target (teleTake Δ m hm) = teleTake (axMapCtx pre target Δ) m hm := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (c + d)),
      axMapCtx pre target (Tele.split hac d Ψ).1 = (Tele.split hac d (axMapCtx pre target Ψ)).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ih hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a n₁),
      axMapCtx pre target (Ψ.castEnd hn) = (axMapCtx pre target Ψ).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake
  rw [hsplit (n - m) (Nat.le_add_right a m), hcast]

private theorem teleAt_substN_zc {ζ : Sigs} {ℓ a b n : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + n)) (i : Fin n) :
    teleAt (Ctx.substN σ n Δ) i = (teleAt Δ i).subst (σ.liftN i.val) := by
  rw [teleAt_eq_entry_zc, teleAt_eq_entry_zc]
  have hgo : ∀ (k : Nat) (Φ : Ctx ζ ℓ a (a + k)) (j : Fin k),
      (Ctx.substN σ k Φ).entry (Nat.le_add_right b j.val) (Nat.add_lt_add_left j.isLt b) =
        (Φ.entry (Nat.le_add_right a j.val) (Nat.add_lt_add_left j.isLt a)).subst (σ.liftN j.val) := by
    intro k; induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ihk =>
      intro Φ j
      cases Φ with | snoc Φ₀ A =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Ctx.substN, Ctx.entry, Fin.val_last,
          show b + k = b.add k from rfl, show a + k = a.add k from rfl, ↓reduceDIte]
      | cast j' =>
        simp only [Ctx.substN, Ctx.entry, Fin.val_castSucc,
          show ¬ (b + j'.val = b.add k) by change ¬ (b + j'.val = b + k); omega,
          show ¬ (a + j'.val = a.add k) by change ¬ (a + j'.val = a + k); omega, ↓reduceDIte]
        exact ihk Φ₀ j'
  exact hgo n Δ i

private theorem teleTake_substN_zc {ζ : Sigs} {ℓ a b n : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + n)) (k : Nat) (hk : k ≤ n) :
    teleTake (Ctx.substN σ n Δ) k hk = Ctx.substN σ k (teleTake Δ k hk) := by
  induction k with
  | zero => simp [teleTake_zero, Ctx.substN]
  | succ k ih =>
    rw [teleTake_succ _ ⟨k, hk⟩, teleTake_succ _ ⟨k, hk⟩, Ctx.substN, ih (Nat.le_of_succ_le hk), teleAt_substN_zc]

private theorem axMapCtx_teleAt_zc {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + n)) (i : Fin n) :
    teleAt (axMapCtx pre target Δ) i = axMap pre target (teleAt Δ i) := by
  rw [teleAt_eq_entry_zc, teleAt_eq_entry_zc, axMapCtx_entry_zc]

private theorem ctx_map_teleTake_zc {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) :
    Ctx.map pre (teleTake Φ m hm) = teleTake (Ctx.map pre Φ) m hm := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ₁ ℓ a (c + d)),
      Ctx.map pre (Tele.split hac d Ψ).1 = (Tele.split hac d (Ctx.map pre Ψ)).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ihd hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ₁ ℓ a n₁),
      Ctx.map pre (Ψ.castEnd hn) = (Ctx.map pre Ψ).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake; rw [hsplit, hcast]

private theorem teleAt_map_zc {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (g : Fin n) :
    (teleAt Φ g).map pre = teleAt (Φ.map pre) g := by
  have h1 := teleTake_succ Φ g
  have h2 := teleTake_succ (Φ.map pre) g
  have h3 := congrArg (Ctx.map pre) h1
  rw [ctx_map_teleTake_zc] at h3
  change teleTake (Φ.map pre) (g.val + 1) _ =
    ((teleTake Φ g.val g.isLt.le).map pre).snoc ((teleAt Φ g).map pre) at h3
  rw [ctx_map_teleTake_zc, h2] at h3
  exact congrArg (fun (Ψ : Ctx ζ₂ ℓ a (a + g.val + 1)) => match Ψ with | .snoc _ A => A) h3.symm

/-! ### 3. The two renamings of an ordinary prefix agree -/

/-- On the collapsed ordinary prefix before the written position of an ordinary container field
`fd`, the written-to-positional renaming after `toPubPrefix` is the ordinal renaming
`ordToDefAuxRen` (weakened into the full field context). -/
theorem toPubPrefix_auxToPos_zc {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (hbase : bev.fe.np + fd.val ≤ bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let g := evPos bev a c fd
    let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
          (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm perm
    ∀ v : Var (bev.fe.np + (ev.ordBefore g.val).length),
      ((toPubPrefix ev g.val g.isLt.le v).subst
          (fun w => (.var (ρ_g w) : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (Fin.castLE hbase (ordToDefAuxRen hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
          (v.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c fd).symm)))) := by
  intro ev g perm ρ_g v
  have hcutEq : ev.ordBefore (ordCut bev a c fd.val (Nat.le_of_lt fd.isLt)) = ev.ordBefore g.val :=
    congrArg ev.ordBefore (ordCut_eq_evPos_cv bev a c fd)
  have hmap := ordBefore_ordCut hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
  rw [hcutEq] at hmap
  unfold toPubPrefix
  by_cases hv : v.val < bev.fe.np
  · simp only [hv, ↓reduceDIte, Expr.subst]
    congr 1
    apply Fin.ext
    simp [ρ_g, auxToPosRen, Perm.invRen, ordToDefAuxRen, hv]
  · simp only [hv, ↓reduceDIte, Expr.subst]
    congr 1
    apply Fin.ext
    have hi : v.val - bev.fe.np < (ev.ordBefore g.val).length := by omega
    have hiN : v.val - bev.fe.np < (nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt)).length := by
      have := congrArg List.length hmap; simp only [List.length_map] at this; omega
    have hget : ((ev.ordBefore g.val)[v.val - bev.fe.np]'hi).val =
        (wr bev a c (((nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt))[v.val - bev.fe.np]'hiN).castLE
          (Nat.le_of_lt fd.isLt))).val := by
      have h1 := congrArg (fun l => l[v.val - bev.fe.np]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiN,
        Option.map_some, Option.some.injEq] at h1
      exact h1
    simp only [ρ_g, auxToPosRen, Perm.invRen, ordToDefAuxRen, Fin.val_cast, Fin.val_castLE]
    have hge : ¬ (bev.fe.np + ((ev.ordBefore g.val)[v.val - bev.fe.np]'hi).val < bev.fe.np) := by omega
    simp only [hge, ↓reduceDIte, hv, Nat.add_sub_cancel_left]
    congr 1
    have key : ∀ (x y : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)),
        x = perm.toLean y → (perm.toMeta x).val = y.val := by
      intro x y h; rw [h, perm.right_inv]
    exact key _ ⟨((nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt))[v.val - bev.fe.np]'hiN).val, by
        have := ((nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt))[v.val - bev.fe.np]'hiN).isLt
        dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
      (Fin.ext (by rw [hget]; rfl))

end Model
