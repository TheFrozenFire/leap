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

/-! ### more helpers -/

private theorem teleWF_teleTake_zc {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) :
    ∀ (m : Nat) (hm : m ≤ n), TeleWF E (fun _ => True) Γ (teleTake Δ m hm) := by
  have hgo : ∀ (d : Nat) {c : Nat} {Ψ : Ctx ζ ℓ a (c + d)} (hac : a ≤ c),
      TeleWF E (fun _ => True) Γ Ψ → TeleWF E (fun _ => True) Γ (Tele.split hac d Ψ).1 := by
    intro d; induction d with
    | zero => intro _ _ _ h; exact h
    | succ d ihd =>
      intro _ Ψ hac h; cases Ψ with
      | nil => omega
      | snoc Ψ' _ => cases h with | snoc h' _ => exact ihd hac h'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {Ψ : Ctx ζ ℓ a n₁},
      TeleWF E (fun _ => True) Γ Ψ → TeleWF E (fun _ => True) Γ (Ψ.castEnd hn) := by
    intro _ _ hn _ h; subst hn; exact h
  intro m hm; exact hgo (n - m) (Nat.le_add_right a m) (hcast (by omega) hΔ)

private theorem teleWF_teleAt_zc {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) (i : Fin n) :
    ∃ uA, E[Γ ++ teleTake Δ i.val i.isLt.le] ⊢ teleAt Δ i : .sort uA := by
  have h1 := teleWF_teleTake_zc hΔ (i.val + 1) i.isLt
  have h2 := teleTake_succ Δ i
  have hgo : ∀ {b : Nat} (Ψ₁ : Ctx ζ ℓ a (b + 1)) (Ψ₂ : Ctx ζ ℓ a b) (A : Expr ζ ℓ b),
      TeleWF E (fun _ => True) Γ Ψ₁ → Ψ₁ = Ψ₂.snoc A →
      ∃ uA, E[Γ ++ Ψ₂] ⊢ A : .sort uA := by
    intro b Ψ₁ Ψ₂ A hΨ hEq
    cases hΨ with
    | nil => exact absurd hEq (by intro h; cases h)
    | snoc _ hty =>
      cases hEq; obtain ⟨uA, _, huA⟩ := hty; exact ⟨uA, huA⟩
  exact hgo _ _ _ h1 h2

private theorem ctx_substN_toSubst_eq_renameN_zc {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => Expr.var (ρ v)) k Δ = Ctx.renameN ρ Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    change (Ctx.substN (fun v => Expr.var (ρ v)) k Δ).snoc
        (A.subst (Subst.liftN (fun v => Expr.var (ρ v)) k)) =
      (Ctx.renameN ρ Δ).snoc (A.rename (ρ.liftN k))
    rw [ih, Subst.liftN_vars, Expr.subst_vars]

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

/-! ### 4. The collapsed and `extMap` exit telescopes agree at `.noRec` -/

/-- Lifting a pointwise-composed substitution through `liftN`. -/
theorem subst_liftN_comp_zc {ζ : Sigs} {ℓ m₁ m₂ m₃ : Nat}
    (σ₁ : Subst ζ ℓ m₁ m₂) (σ₂ : Subst ζ ℓ m₂ m₃) (k : Nat) (v : Var (m₁ + k)) :
    (σ₁.liftN k v).subst (σ₂.liftN k) = Subst.liftN (fun w => (σ₁ w).subst σ₂) k v :=
  congrFun (Subst.liftN_comp σ₁ σ₂ k) v

/-- For a written recursive exit `r` of auxiliary constructor `(a, c)` and any ordinal renaming
`r_ord` of the collapsed ordinary prefix into the auxiliary field context that agrees with the
written-to-positional renaming after `toPubPrefix`, the collapsed exit telescope and the `extMap`
exit telescope are binder-wise convertible at `.noRec`. -/
theorem aux_exit_teleEquiv_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (r_ord : Ren (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).val).length)
      (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
        ((blockSig P b syn bev).auxCtors a c).ctorNrecFields))
    (hσ : (P.E.snoc (.inductive (blockOf P b syn bev)))[
        (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec]
      (fun v => .var (r_ord v)) ⊣
      (ordCtx P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).val
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).isLt.le).map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
    (hag : ∀ v, ((toPubPrefix (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).val
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).isLt.le v).subst
          (fun w => (.var (auxToPosRen
            (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq
              ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).isLt
              (bev.dims_aux_nf a c)))
            (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c) w) :
              Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (r_ord v)) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let g := ev.recFields[r]
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
          ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c)
    Layered.Check.TeleEquivNoRec P.E (blockOf P b syn bev)
      ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c)
      (Ctx.substN (fun v => .var (r_ord v)) (ev.recArity r)
        ((collapseTele P ev g.val g.isLt.le (ev.recTele r)).map
          (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)))
      (Ctx.substN (fun v => .var (ρ_g v)) (ev.recArity r) (extMapCtx P b syn bev (ev.recTele r))) := by
  intro ev g ρ_g
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
    fun _ _ _ => trivial
  let Γ_F := I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c
  let j := Fin.natAdd b.types.length a
  let cExp := c.cast (bev.dims_aux_ctors a)
  let arity := ev.recArity r
  let Δ := ev.recTele r
  let σ₁ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (r_ord v)
  let σ₂ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (ρ_g v)
  have hΓF : E₁[Γ_F] ⊢[.noRec] ok := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele : TeleWFR E₁ .noRec (fun _ => True) .nil Γ_F := by
    have hgo : ∀ {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        E₁[Γ] ⊢[.noRec] ok → TeleWFR E₁ .noRec (fun _ => True) .nil Γ := by
      intro n Γ h
      induction Γ with
      | nil => exact .nil
      | snoc Γ' t ih =>
        cases h with
        | snoc h' ht =>
          obtain ⟨u, hu⟩ := ht
          exact .snoc (ih h') ⟨u, trivial, by simpa [Tele.nil_append] using hu⟩
    exact hgo hΓF
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have ⟨hΔ, _⟩ := recExit_spec ev g hrecG
  obtain ⟨tSyn, idxSyn, hsRec, hArgsLen, htSynVal, hArgsRd, hIdxRd⟩ := recExit_reads_zc P b syn bev j cExp r
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨hArgsCl, _⟩ := fieldWalk_closedAt P b syn hlay j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hArgsAv := ((syn_ctor_avoidsPriv P b syn bev hlay j cExp).2.2.2 ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).1
  have hStage := aux_stagePrefix_substWF P b syn bev hlay a c g
  have hTakeCol : ∀ (k : Nat) (hk : k ≤ arity),
      teleTake ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) k hk =
        (collapseTele P ev g.val g.isLt.le (teleTake Δ k hk)).map stepSig := by
    intro k hk
    rw [← ctx_map_teleTake_zc]
    unfold collapseTele
    rw [teleTake_substN_zc, ← axMapCtx_teleTake_zc]
  have hTakeExt : ∀ (k : Nat) (hk : k ≤ arity),
      teleTake (extMapCtx P b syn bev Δ) k hk = extMapCtx P b syn bev (teleTake Δ k hk) := by
    intro k hk
    unfold extMapCtx
    rw [axMapCtx_teleTake_zc]
  have key : ∀ (k : Nat) (hk : k ≤ arity),
      Layered.Check.TeleEquivNoRec P.E I Γ_F
        (Ctx.substN σ₁ k (teleTake ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) k hk))
        (Ctx.substN σ₂ k (teleTake (extMapCtx P b syn bev Δ) k hk)) := by
    intro k
    induction k with
    | zero => intro hk; rw [teleTake_zero, teleTake_zero]; exact .nil
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      let i : Fin arity := ⟨k, hk⟩
      rw [teleTake_succ _ i, teleTake_succ _ i]
      refine .snoc ihk ?_
      -- the binder `i`
      have hAt₁ : teleAt ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) i =
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt Δ i)).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN k)).map stepSig := by
        rw [← teleAt_map_zc]
        unfold collapseTele
        rw [teleAt_substN_zc, axMapCtx_teleAt_zc]
      have hAt₂ : teleAt (extMapCtx P b syn bev Δ) i = extMap P b syn bev (teleAt Δ i) := by
        unfold extMapCtx
        rw [axMapCtx_teleAt_zc]; rfl
      rw [hAt₁, hAt₂, hTakeCol k (Nat.le_of_succ_le hk)]
      have hiArgs : k < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length := by
        rw [hArgsLen]; exact hk
      let tA : OpenTerm := ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[k]'hiArgs).2
      have htA_cl : (OpenTerm.close bev.priv tA).ClosedAt 0 :=
        openTerm_close_closedAt bev.priv (hArgsCl _ (List.getElem_mem hiArgs))
      have htA_avP : tA.AvoidsPriv bev.priv := hArgsAv _ (List.getElem_mem hiArgs)
      have ⟨htA_men, htA_indep⟩ := openTerm_fieldWalk_avoid_indep hWalk.1 _ (List.getElem_mem hiArgs)
      have htA_av := avoidsPriv_close_avoidsNames P b syn bev tA htA_avP htA_men
      have hNdK : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Nodup := by
        have hNdFull := hWalk.2.2.1
        have hsub : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Sublist
            (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
              (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) :=
          List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k _).map _)
        exact hNdFull.sublist hsub
      have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay (j := j) (cExp := cExp) g.val g.isLt.le k
        (((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst)
        tA hNdK htA_indep
      have hΔK_wf := teleWF_teleTake_zc hΔ k (Nat.le_of_succ_le hk)
      obtain ⟨uA, huA⟩ := teleWF_teleAt_zc hΔ i
      -- contexts
      have hcolWF := collapse_teleWF P ev g.val g.isLt.le hΔK_wf
      have hcolMap : TeleWFR E₁ .noRec (fun _ => True) ((ordCtx P ev g.val g.isLt.le).map stepSig)
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig) :=
        TeleWFR.map (K₂ := .noRec) preStep hMaps hcolWF
      have hΓ : E₁[Γ_F ++ Ctx.substN σ₁ k
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)] ⊢[.noRec] ok :=
        (TeleWFR.substitution hσ hcolMap).appendCtxWF hΓF
      have hσc := SubstWFR.liftN hcolMap hσ
      have hextWF := extMap_teleWF P b syn bev hlay hΔK_wf
      have hρ₀ := SubstWFR.liftN hextWF hStage
      have hCE : Layered.Check.CtxEquivNoRec P.E I
          (Γ_F ++ Ctx.substN σ₂ k (extMapCtx P b syn bev (teleTake Δ k (Nat.le_of_succ_le hk))))
          (Γ_F ++ Ctx.substN σ₁ k
            ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)) := by
        have h1 := Layered.Check.TeleEquivNoRec.toCtxEquiv (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) ihk
        rw [hTakeCol, hTakeExt] at h1
        exact ctxEquivNoRec_symm h1
      have hρ : E₁[Γ_F ++ Ctx.substN σ₁ k
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)] ⊢[.noRec]
          σ₂.liftN k ⊣ extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake Δ k (Nat.le_of_succ_le hk)) := by
        have h1 := SubstWFR.comp hρ₀ hCE.substId
        have hid : Subst.comp (σ₂.liftN k) Subst.id = σ₂.liftN k := funext fun v => Expr.subst_id _
        rw [hid] at h1
        unfold extMapCtx
        rw [axMapCtx_append]
        exact h1
      have hσc' : E₁[Γ_F ++ Ctx.substN σ₁ k
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)] ⊢[.noRec]
          σ₁.liftN k ⊣ (ordCtx P ev g.val g.isLt.le ++
            collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map (.step .refl) := by
        rw [Ctx.map_append]; exact hσc
      have hclean := clean_extMap_eq_collapse_at P b syn bev hlay (j := j) (c := cExp) g.val g.isLt.le
        (d := 0) (k := k) (Δ := teleTake Δ k (Nat.le_of_succ_le hk))
        (ρ_exp := σ₂.liftN k) (σ_col := σ₁.liftN k)
        (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst) (bev.fe.np + g.val + k))
        (φ₂ := ordLocalMap ev g.val g.isLt.le k (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst))
        (t := OpenTerm.close bev.priv tA) (e := teleAt Δ i) (T := .sort uA)
        hΓ hΔK_wf hρ hσc'
        (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
        htA_cl hFrCol
        (fun x v₁ v₂ h1 h2 => Or.inl (by
          have hv := hPhiEq x v₁ v₂ h1 h2
          change (σ₂.liftN k v₁) = (σ₁.liftN k v₂)
          have e1 : σ₂.liftN k v₁ = (Expr.var v₁).subst (σ₂.liftN k) := rfl
          rw [e1, hv, subst_liftN_comp_zc]
          congr 1
          funext w
          exact hag w))
        htA_av (hArgsRd i hiArgs) huA
      exact .single ⟨_, by simpa [extMap, axMap, Expr.subst] using hclean.symm⟩
  have hfin := key arity le_rfl
  rwa [teleTake_full, teleTake_full] at hfin

/-! ### 5. Index agreement along a convertible prefix -/

/-- `Ctx.get` of an appended telescope at a position in the suffix. -/
theorem ctx_get_append_natAdd_zc {ζ : Sigs} {ℓ a m : Nat} (Θ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a (a + m))
    (j : Fin m) :
    (Θ ++ Δ).get (Fin.natAdd a j) = (Δ.proj j).rename (Fin.castLE (by omega)) := by
  rw [Ctx.get_eq_entry_rename _ _ (a + j.val) (by omega) (by simp),
    Ctx.entry_append_right _ _ _ (Nat.le_add_right a j.val), Ctx.proj_eq_entry]

/-- Indices that agree, each at the index type of its own prefix in the second tuple, agree at
the index types of the first tuple (`TeleIdxEqNoRec`), by substitution congruence along the
already-agreeing prefix. -/
theorem teleIdxEqNoRec_of_conv_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n ℓ₀ a : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Θ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ 0 a} {ls : Fin ℓ₀ → Level ℓ}
    {ps : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ps ⊣ Θ{ls}) :
    ∀ {m : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)),
      TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) .nil (Θ ++ Δ) →
      ∀ (is₁ is₂ : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, DefeqNoRec E₀ I Γ (is₁ i) (is₂ i)
          (((Δ.proj i){ls}).subst (Fin.append ps fun prev => is₂ (prev.castLE i.isLt.le)))) →
        TeleIdxEqNoRec E₀ I Γ Δ ls ps is₁ is₂ := by
  intro m Δ
  induction Δ using Tele.addInduction with
  | nil => intro _ _ _ _ i; exact i.elim0
  | snoc m Δ' A ih =>
    intro hΘΔ is₁ is₂ h
    have .snoc hΘΔ' hA := hΘΔ
    obtain ⟨u, _, hA⟩ := hA
    have ih' := ih hΘΔ' (fun j => is₁ j.castSucc) (fun j => is₂ j.castSucc) (fun j => by
      have hj := h j.castSucc
      simp only [Ctx.proj_castSucc] at hj
      exact hj)
    intro i
    cases i using Fin.lastCases with
    | cast j =>
      have hj := ih' j
      simp only [Ctx.proj_castSucc]
      exact hj
    | last =>
      have hl := h (Fin.last m)
      simp only [Ctx.proj_last] at hl ⊢
      have hσ : SubstEqR (E₀.snoc (.inductive I)) .noRec ((Θ ++ Δ'){ls}) Γ
          (Fin.append ps fun prev => is₁ (prev.castLE (Fin.last m).isLt.le))
          (Fin.append ps fun prev => is₂ (prev.castLE (Fin.last m).isLt.le)) := by
        intro v
        cases v using Fin.addCases with
        | left p =>
          simp only [Fin.append_left]
          have hp := hps p
          have e1 : ((Θ ++ Δ'){ls}).get (Fin.castAdd m p) = ((Θ{ls}).get p).rename (Fin.castAdd m) := by
            rw [Ctx.instL_append, Ctx.get_eq_entry_rename (Θ{ls} ++ Δ'{ls}) (Fin.castAdd m p) p.val (by omega) rfl,
              Ctx.get_eq_entry_rename (Θ{ls}) p p.val p.isLt rfl, Ctx.entry_append_left _ _ _ p.isLt, Expr.rename_rename]
            rfl
          rw [e1, Expr.rename_subst]
          have e2 : Subst.precomp (Fin.append ps fun prev => is₁ (prev.castLE (Fin.last m).isLt.le))
              (Fin.castAdd m) = ps := funext fun w => by
            show Fin.append ps _ (Fin.castAdd m w) = ps w
            exact Fin.append_left _ _ _
          convert hp using 2
          all_goals first | exact e2 | rfl
        | right j =>
          simp only [Fin.append_right]
          have hj := ih' j
          have e1 : ((Θ ++ Δ'){ls}).get (Fin.natAdd a j) = ((Ctx.proj j Δ'){ls}).rename (Fin.castLE (by omega)) := by
            rw [← Ctx.get_instL, ctx_get_append_natAdd_zc, Expr.instL_rename]
          rw [e1, Expr.rename_subst]
          have e2 : Subst.precomp (Fin.append ps fun prev => is₁ (prev.castLE (Fin.last m).isLt.le))
              (Fin.castLE (by omega) : Fin (a + j.val) → Fin (a + m)) =
              Fin.append ps fun prev => is₁ ((prev.castLE j.isLt.le).castSucc) := by
            funext w
            cases w using Fin.addCases with
            | left q => simp [Subst.precomp]
            | right q =>
              simp only [Subst.precomp, Fin.append_right]
              have hw : (Fin.castLE (by omega) (Fin.natAdd a q) : Fin (a + m)) = Fin.natAdd a (q.castLE j.isLt.le) :=
                Fin.ext rfl
              rw [hw, Fin.append_right]
              rfl
          convert hj using 2
          all_goals first | exact Fin.ext rfl | exact e2
      have hΓ₁ : (E₀.snoc (.inductive I))[(Θ ++ Δ'){ls}] ⊢[.noRec] ok := by
        have h1 := (TeleWFR.instLevel (Q := fun _ => True) ls (fun _ => trivial)
          (show TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) .nil (Θ ++ Δ') from hΘΔ')).appendCtxWF .nil
        simpa [Tele.nil_append] using h1
      have hT := TypeEqR.substitution_congr (HeadRuleSet.noRec_quotRegular) hΓ₁ hσ
        (.single ⟨u{ls}, by
          have h := hA.instLevel ls
          simp only [Tele.nil_append] at h
          exact h⟩)
      exact (Layered.Check.typeEqNoRec_symm hT).conv hl

theorem aux_exit_idx_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (r_ord : Ren (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).val).length)
      (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
        ((blockSig P b syn bev).auxCtors a c).ctorNrecFields))
    (hσ : (P.E.snoc (.inductive (blockOf P b syn bev)))[
        (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec]
      (fun v => .var (r_ord v)) ⊣
      (ordCtx P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).val
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).isLt.le).map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
    (hag : ∀ v, ((toPubPrefix (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).val
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).isLt.le v).subst
          (fun w => (.var (auxToPosRen
            (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq
              ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r]).isLt
              (bev.dims_aux_nf a c)))
            (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c) w) :
              Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (r_ord v)) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let g := ev.recFields[r]
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
          ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c)
    ∀ i : Fin (bev.fe.nidx (ev.recTargetFin r)),
      ∃ T, DefeqNoRec P.E (blockOf P b syn bev)
        ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
          (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c ++
          Ctx.substN (fun v => .var (r_ord v)) (ev.recArity r)
            ((collapseTele P ev g.val g.isLt.le (ev.recTele r)).map
              (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)))
        ((extMap P b syn bev (ev.recIndices r i)).subst
          (Subst.liftN (fun v => .var (ρ_g v)) (ev.recArity r)))
        ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recIndices r i)).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity r))).map
            (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)).subst
          (Subst.liftN (fun v => .var (r_ord v)) (ev.recArity r)))
        T := by
  intro ev g ρ_g i
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
    fun _ _ _ => trivial
  let Γ_F := I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c
  let j := Fin.natAdd b.types.length a
  let cExp := c.cast (bev.dims_aux_ctors a)
  let arity := ev.recArity r
  let t' := ev.recTargetFin r
  let Δ := ev.recTele r
  let σ₁ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (r_ord v)
  let σ₂ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (ρ_g v)
  have hΓF : E₁[Γ_F] ⊢[.noRec] ok := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele : TeleWFR E₁ .noRec (fun _ => True) .nil Γ_F := by
    have hgo : ∀ {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        E₁[Γ] ⊢[.noRec] ok → TeleWFR E₁ .noRec (fun _ => True) .nil Γ := by
      intro n Γ h
      induction Γ with
      | nil => exact .nil
      | snoc Γ' t ih =>
        cases h with
        | snoc h' ht =>
          obtain ⟨u, hu⟩ := ht
          exact .snoc (ih h') ⟨u, trivial, by simpa [Tele.nil_append] using hu⟩
    exact hgo hΓF
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have ⟨hΔ, hconv⟩ := recExit_spec ev g hrecG
  obtain ⟨tSyn, idxSyn, hsRec, hArgsLen, htSynVal, hArgsRd, hIdxRd⟩ := recExit_reads_zc P b syn bev j cExp r
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨_, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hTailAv := ((syn_ctor_avoidsPriv P b syn bev hlay j cExp).2.2.2 ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).2.1
  have hTailExit := hWalk.2.1; rw [hsRec] at hTailExit
  obtain ⟨hdTail, _, hTailSp, hIdxLen, hIdxClean⟩ := hTailExit
  have hStage := aux_stagePrefix_substWF P b syn bev hlay a c g
  have hTE := aux_exit_teleEquiv_zc P b syn bev hlay a c r r_ord hσ hag
  -- contexts and substitutions
  have hcolWF := collapse_teleWF P ev g.val g.isLt.le hΔ
  have hcolMap : TeleWFR E₁ .noRec (fun _ => True) ((ordCtx P ev g.val g.isLt.le).map stepSig)
      ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) :=
    TeleWFR.map (K₂ := .noRec) preStep hMaps hcolWF
  have hΓ : E₁[Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)] ⊢[.noRec] ok :=
    (TeleWFR.substitution hσ hcolMap).appendCtxWF hΓF
  have hσc : E₁[Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)] ⊢[.noRec]
      σ₁.liftN arity ⊣ (ordCtx P ev g.val g.isLt.le ++ collapseTele P ev g.val g.isLt.le Δ).map (.step .refl) := by
    rw [Ctx.map_append]; exact SubstWFR.liftN hcolMap hσ
  have hCE : Layered.Check.CtxEquivNoRec P.E I
      (Γ_F ++ Ctx.substN σ₂ arity (extMapCtx P b syn bev Δ))
      (Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)) :=
    ctxEquivNoRec_symm (Layered.Check.TeleEquivNoRec.toCtxEquiv (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) hTE)
  have hρ : E₁[Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)] ⊢[.noRec]
      σ₂.liftN arity ⊣ extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ Δ) := by
    unfold extMapCtx
    rw [axMapCtx_append]
    intro v
    exact Layered.Check.defeqNoRec_ctxEquiv hCE (SubstWFR.liftN (extMap_teleWF P b syn bev hlay hΔ) hStage v)
  -- index syntax
  have hiLen : i.val < idxSyn.length := by
    have h1 := i.isLt; have h2 := bev.dims_idx t'
    have h3 : idxSyn.length = syn.arity t'.val := by
      cases tSyn with
      | inl s₀ =>
        have hv : s₀.val = t'.val := htSynVal
        rw [← hv]; exact hIdxLen
      | inr a₀ =>
        have hv : b.types.length + a₀.val = t'.val := htSynVal
        rw [← hv]; exact hIdxLen
    rw [h3, ← h2]; exact h1
  let tI : OpenTerm := idxSyn[i.val]'hiLen
  have hSubArg : tI ∈ (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).spine.2 := by
    rw [hTailSp]; exact List.mem_append_right _ (List.getElem_mem hiLen)
  have htI_cl : (OpenTerm.close bev.priv tI).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hTailCl).2 tI hSubArg)
  have htI_avP : tI.AvoidsPriv bev.priv := (avoidsPriv_spine hTailAv).2 tI hSubArg
  have ⟨htI_men, htI_indep⟩ := hIdxClean tI (List.getElem_mem hiLen)
  have htI_av := avoidsPriv_close_avoidsNames P b syn bev tI htI_avP htI_men
  have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay (j := j) (cExp := cExp) g.val g.isLt.le arity
    ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
    tI hWalk.2.2.1 htI_indep
  -- expanded typing of the index
  have hΓΔ_exp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ Δ] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ).appendCtxWF (bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le))
  have ⟨uBody, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_exp_wf t'
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) hBody
  have hiExpTy := bev.fe.tele_to_exp (hArgs_tele (Fin.natAdd bev.fe.np i))
  simp only [Fin.append_right] at hiExpTy
  have hclean := clean_extMap_eq_collapse_at P b syn bev hlay (j := j) (c := cExp) g.val g.isLt.le
    (d := 0) (k := arity) (Δ := Δ)
    (ρ_exp := σ₂.liftN arity) (σ_col := σ₁.liftN arity)
    (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) (bev.fe.np + g.val + arity))
    (φ₂ := ordLocalMap ev g.val g.isLt.le arity (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst))
    (t := OpenTerm.close bev.priv tI) (e := ev.recIndices r i)
    hΓ hΔ hρ hσc
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    htI_cl hFrCol
    (fun x v₁ v₂ h1 h2 => Or.inl (by
      have hv := hPhiEq x v₁ v₂ h1 h2
      change (σ₂.liftN arity v₁) = (σ₁.liftN arity v₂)
      have e1 : σ₂.liftN arity v₁ = (Expr.var v₁).subst (σ₂.liftN arity) := rfl
      rw [e1, hv, subst_liftN_comp_zc]
      congr 1
      funext w
      exact hag w))
    htI_av (hIdxRd i hiLen) hiExpTy
  exact ⟨_, hclean⟩

end Model
