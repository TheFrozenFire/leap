import Probe.Assembly

/-!
# Middle Link: Deriving Outside-Mutual Checker Specifications

Connects the 53-component mutual contract (`StepOneContract`) and the lower outside-mutual
specifications up through `nbe.diagnostic.verdict`, `check.check_typed` (including the
`check.rs:85–90` retry arm and the `check.rs:92–94` `read_back` mismatch path), and
`check.check_declaration` (`CheckDeclSpec`) by unfolding the extracted `Kernel.*` bodies.
-/

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory
  Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms Leap.Refinement.Models
open Probe.Mutual Probe.Tactics

namespace Probe

/-! ### 1. Arena / World Reflection & Root Environment Helpers -/

theorem TermsPrefixStable.refl (t : Kernel.term.Terms) : TermsPrefixStable t t :=
  ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem EvalWorld.withArenas_self {W : EvalWorld} {t : Kernel.term.Terms}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hm : ∀ i, arenaCell t.scope.meta i = W.meta i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i) :
    W.withArenas t = W := by
  cases W
  simp only [EvalWorld.withArenas]
  congr 1 <;> exact funext (by assumption)

theorem WorldCompat.ofEngineTerms {W : EvalWorld} {en : Kernel.nbe.Engine}
    {t' : Kernel.term.Terms} (hen : SliceEngineWF W en) (ht : TermsPrefixStable en.t t') :
    WorldCompat W (W.withArenas t') :=
  WorldCompat.ofTermsExtends hen.1.arenaNodesAgree hen.1.arenaMetaAgree
    hen.1.srcLevelsAgree ht.1 ht.2.1 ht.2.2

theorem rawUnivDenotes_reflect_wf {a₁ a₂ : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hwf : LevelArenaWF a₁) (hext : ArenaExtends a₁ a₂)
    {ps : List U32} {hnd : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (hden : RawUnivDenotes (arenaCell a₂) ps hnd l r)
    (hin : ∃ u, arenaCell a₁ l.val = some u) :
    RawUnivDenotes (arenaCell a₁) ps hnd l r := by
  have cellOfLt : ∀ {i : Nat}, i < arenaLen a₁ → ∃ u, arenaCell a₁ i = some u := fun {i} hlt => by
    rw [arenaCell_eq_append hwf.mem]
    have hlen : i < (a₁.base.values.val ++ a₁.tail.val).length := by
      simpa [arenaLen, hwf.mem.baseLen] using hlt
    exact ⟨_, List.getElem?_eq_getElem hlen⟩
  have ltOfCell : ∀ {i : Nat} {u}, arenaCell a₁ i = some u → i < arenaLen a₁ := fun h1 => by
    rw [arenaCell_eq_append hwf.mem] at h1
    simpa [arenaLen, hwf.mem.baseLen] using (List.getElem?_eq_some_iff.mp h1).1
  induction hden with
  | @zero l h2 =>
    rcases hin with ⟨u, h1⟩
    have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    exact .zero h1
  | @param l p idx h2 hidx =>
    rcases hin with ⟨u, h1⟩
    have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    exact .param h1 hidx
  | @succ l a r h2 _ ih =>
    rcases hin with ⟨u, h1⟩
    have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    exact .succ h1 (ih (cellOfLt (Nat.lt_trans (hwf.earlier l.val (.Succ a) h1) (ltOfCell h1))))
  | @max l a b ra rb h2 _ _ iha ihb =>
    rcases hin with ⟨u, h1⟩
    have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    obtain ⟨ha, hb⟩ := hwf.earlier l.val (.Max a b) h1
    exact .max h1 (iha (cellOfLt (Nat.lt_trans ha (ltOfCell h1))))
      (ihb (cellOfLt (Nat.lt_trans hb (ltOfCell h1))))
  | @imax l a b ra rb h2 _ _ iha ihb =>
    rcases hin with ⟨u, h1⟩
    have := hext _ _ h1; rw [h2] at this; cases Option.some.inj this
    obtain ⟨ha, hb⟩ := hwf.earlier l.val (.IMax a b) h1
    exact .imax h1 (iha (cellOfLt (Nat.lt_trans ha (ltOfCell h1))))
      (ihb (cellOfLt (Nat.lt_trans hb (ltOfCell h1))))

theorem ExprDenotes.reflect_arenas_of_infer {W : EvalWorld} {t t' : Kernel.term.Terms}
    {env : Kernel.env.Environment}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (hlwf : LevelArenaWF t.u.levels)
    (hnl : NodesLevelsWF t)
    (ht : TermsPrefixStable t t')
    {e : U32} (hinf : StepOneInferExpr W env e) :
    ∀ {m n : Nat} (Δ : LocalTele W.ζ W.ps.length m n) (fv : U32 → Option (Var m))
      (e' : Expr W.ζ W.ps.length m),
      ExprDenotes W.E W.K W.B (W.withArenas t').nodes (W.withArenas t').srcLevels
        W.ps W.hnodup Δ fv e e' →
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup Δ fv e e' := by
  have hnodes : ∀ i nd, W.nodes i = some nd → (W.withArenas t').nodes i = some nd := fun i nd h =>
    ht.1 i nd ((hn i).trans h)
  induction hinf with
  | @bound e idx hnd =>
    intro m n Δ fv e' hden; cases hden with
    | bound hlt hn2 => rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2; exact .bound hlt hnd
    | _ => simp_all [hnodes _ _ hnd]
  | @sort e l hnd =>
    intro m n Δ fv e' hden; cases hden with
    | sort hn2 hu =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      rcases hu with ⟨r, hr, rfl⟩
      have hr1 := rawUnivDenotes_reflect_wf hlwf ht.2.2 hr (hnl.1 _ _ ((hn _).trans hnd))
      exact .sort hnd ⟨r, by simpa only [funext hl] using hr1, rfl⟩
    | _ => simp_all [hnodes _ _ hnd]
  | @constMono e cname hnd =>
    intro m n Δ fv e' hden; cases hden with
    | const hn2 hres hcoord hls hlen =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      cases hls with | nil => exact .const hnd hres hcoord .nil hlen
    | _ => simp_all [hnodes _ _ hnd]
  | @lam e d b hnd _ _ _ _ ihd ihb =>
    intro m n Δ fv e' hden; cases hden with
    | lam hn2 hd hb =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      exact .lam hnd (ihd _ _ _ hd) (ihb _ _ _ hb)
    | _ => simp_all [hnodes _ _ hnd]
  | @pi e d b hnd _ _ _ _ ihd ihb =>
    intro m n Δ fv e' hden; cases hden with
    | pi hn2 hd hb =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      exact .pi hnd (ihd _ _ _ hd) (ihb _ _ _ hb)
    | _ => simp_all [hnodes _ _ hnd]
  | @app e f a hnd _ _ _ _ _ ihf iha =>
    intro m n Δ fv e' hden; cases hden with
    | app hn2 hf ha =>
      rw [hnodes _ _ hnd] at hn2; cases Option.some.inj hn2
      exact .app hnd (ihf _ _ _ hf) (iha _ _ _ ha)
    | _ => simp_all [hnodes _ _ hnd]

theorem ExprDenotes.mono_arenas {W : EvalWorld} {t t' : Kernel.term.Terms}
    (hn : ∀ i, arenaCell t.scope.nodes i = W.nodes i)
    (hl : ∀ i, arenaCell t.u.levels i = W.srcLevels i)
    (ht : TermsPrefixStable t t')
    {m n : Nat} {Δ : LocalTele W.ζ W.ps.length m n} {fv : U32 → Option (Var m)}
    {e : U32} {e' : Expr W.ζ W.ps.length m}
    (hden : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup Δ fv e e') :
    ExprDenotes W.E W.K W.B (W.withArenas t').nodes (W.withArenas t').srcLevels
      W.ps W.hnodup Δ fv e e' := by
  have hnodes : ∀ i nd, W.nodes i = some nd → (W.withArenas t').nodes i = some nd := fun i nd h =>
    ht.1 i nd ((hn i).trans h)
  have hlevs : ∀ i u, W.srcLevels i = some u → (W.withArenas t').srcLevels i = some u := fun i u h =>
    ht.2.2 i u ((hl i).trans h)
  induction hden with
  | bound hlt h1 => exact .bound hlt (hnodes _ _ h1)
  | free h1 hfv => exact .free (hnodes _ _ h1) hfv
  | sort h1 hu => exact .sort (hnodes _ _ h1) (univDenotes_mono_fn hlevs hu)
  | const h1 hres hcoord hls hlen =>
    exact .const (hnodes _ _ h1) hres hcoord
      (List.Forall₂.imp (fun _ _ hu => univDenotes_mono_fn hlevs hu) hls) hlen
  | app h1 _ _ ihf iha => exact .app (hnodes _ _ h1) ihf iha
  | lam h1 _ _ ihd ihb => exact .lam (hnodes _ _ h1) ihd ihb
  | pi h1 _ _ ihd ihb => exact .pi (hnodes _ _ h1) ihd ihb
  | letE h1 _ _ _ iht ihv ihb => exact .letE (hnodes _ _ h1) iht ihv ihb
  | proj h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11 ih =>
    exact .proj (hnodes _ _ h1) h2 h3 h4 h5 h6 h7 ih h9 h10 h11
  | natLit h1 h2 => exact .natLit (hnodes _ _ h1) h2
  | strLit h1 h2 => exact .strLit (hnodes _ _ h1) h2

theorem envDenotes_root {W : EvalWorld} {s : Kernel.nbe.Store} (hc : StoreCore W s) :
    EnvDenotes s ROOT_ENV 0 NONE_U32 (fun _ => none) := by
  obtain ⟨h0, hp, _, hlen, hsub, hfs, hb, hpr⟩ := hc.envsNonEmpty
  have := EnvDenotes.root (s := s) (id := ROOT_ENV) h0 hp hlen hfs hb hpr
  simpa [ROOT_ENV, hsub] using this

theorem envRepOn_root (W : EvalWorld) {s : Kernel.nbe.Store} (hc : StoreCore W s)
    (P : Nat → Prop) :
    EnvRepOn W s .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param Fin.elim0 P :=
  ⟨NONE_U32, fun _ => none, envDenotes_root hc, SubstDenotes.none_self W s,
    fun i h _ => (Nat.not_lt_zero i h).elim⟩

theorem envTypedOn_nil (W : EvalWorld) (P : Nat → Prop) :
    EnvTypedOn W .nil (Fin.elim0 : Subst W.ζ W.ps.length 0 0) P :=
  fun i h _ => (Nat.not_lt_zero i h).elim

theorem stepOneEnvEntries_root {W : EvalWorld} {s : Kernel.nbe.Store} {e : U32}
    (hclosed : ∀ i, ¬ LooseIn W.nodes e i) :
    StepOneEnvEntries W s ROOT_ENV e :=
  fun _ _ _ _ i _ hloose _ => (hclosed i hloose).elim

/-- Combine `InferFullPost`, `EvalPost`, and `StrongConvPost` at `ROOT_ENV` into `CheckValuePost`. -/
theorem checkValuePost_of_infer_eval_conv {W : EvalWorld} {s : Kernel.nbe.Store}
    {value ty vt tyv : U32}
    (hc : StoreCore W s)
    (hinf : InferFullPost W s ROOT_ENV value vt)
    (heval : EvalPost W s ROOT_ENV ty tyv)
    (hconv : StrongConvPost W s vt tyv) :
    CheckValuePost W value ty := by
  intro ty' u htrTy
  have hsub0 : (Fin.elim0 : Subst W.ζ W.ps.length 0 0) = Subst.id := funext fun x => x.elim0
  have hCtxNil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := .nil
  have hTyTyped : W.E[.nil] ⊢[W.K] ty' : .sort u := by
    have h := htrTy.2.1
    simp only [LocalTele.toCtx, LocalTele.letSubst, hsub0, Expr.subst_id] at h
    exact h
  have hTySubst : Expr.subst Fin.elim0 (ty'{(Level.param : Param W.ps.length → Level W.ps.length)}) = ty' := by
    rw [Expr.instL_param, hsub0, Expr.subst_id]
  obtain ⟨rTy, hRepTy, hEqTy⟩ :=
    heval.2.2 W s (WorldCompat.refl W) (StoreExtends.refl s) hc
      .nil (fun _ => none) W.ps W.hnodup 0 Level.param Fin.elim0 ty'
      hCtxNil htrTy.1 (envRepOn_root W hc _)
  have hEqTy' : W.E[.nil] ⊢[W.K] ty' ≡ rTy : .sort u := by
    rw [← hTySubst]; exact hEqTy (.sort u) (by rw [hTySubst]; exact hTyTyped)
  obtain ⟨v', T, hDenV, hRepT, hTypV, hUniqV⟩ :=
    hinf.2.2 W s (WorldCompat.refl W) rfl rfl rfl (StoreExtends.refl s) hc
      .nil (fun _ => none) Fin.elim0 hCtxNil (envRepOn_root W hc _) (envTypedOn_nil W _)
  have hvSubst : Expr.subst Fin.elim0 v' = v' := by rw [hsub0, Expr.subst_id]
  rw [hvSubst] at hTypV
  have hK := W.hK
  have hTypV_all : W.E[.nil] ⊢ v' : T := by rwa [hK] at hTypV
  have hEqTy_all : W.E[.nil] ⊢ ty' ≡ rTy : .sort u := by rwa [hK] at hEqTy'
  obtain ⟨uT, hT_wf⟩ := hTypV_all.regular
  have hrTy_wf : W.E[.nil] ⊢ rTy : .sort u := hEqTy_all.right
  have hConvTR :=
    hconv W s (WorldCompat.refl W) (StoreExtends.refl s) hc
      .nil (fun _ => none) T rTy (.sort uT) (.sort u)
      hCtxNil hRepT hRepTy (by rwa [hK]) (by rwa [hK])
  have hConvTR_all : W.E[.nil] ⊢ T ≡ rTy : .sort uT := by rwa [hK] at hConvTR
  have hSortEq := Defeq.uniqTy W.hE .nil hrTy_wf hConvTR_all.right
  obtain ⟨_, hSortEq'⟩ := hSortEq.sort_uniq W.hE .nil
  have h1' : W.E[.nil] ⊢ rTy ≡ ty' : .sort uT := hSortEq'.defeqDF hEqTy_all.symm
  have hConvT_ty' : W.E[.nil] ⊢ T ≡ ty' : .sort uT := hConvTR_all.trans h1'
  have hv_ty' : W.E[.nil] ⊢[W.K] v' : ty' := by
    rw [hK]
    exact hConvT_ty'.defeqDF hTypV_all
  refine ⟨v', hDenV, ?_, fun r' hr' => ?_⟩
  · simp only [LocalTele.toCtx, LocalTele.letSubst, hsub0, Expr.subst_id]; exact hv_ty'
  · have hEqV := hUniqV r' hr'
    simp only [LocalTele.toCtx, LocalTele.letSubst]
    rw [hK] at hEqV ⊢
    exact hConvT_ty'.defeqDF hEqV

/-! ### 2. `limit_recursion`, `is_level_zero`, and `nbe.diagnostic.verdict` -/

/-- Unconditional proof of `LimitRecursionSpec W` by unfolding `nbe.Engine.limit_recursion`. -/
theorem limit_recursion_spec (W : EvalWorld) : LimitRecursionSpec W := by
  intro en maxRec en' hen hrun
  unfold Kernel.nbe.Engine.limit_recursion at hrun
  obtain ⟨lim, _, hret⟩ := bind_eq_ok hrun
  have heq := Result.ok_injective hret
  subst heq
  exact ⟨⟨{ hen.1 with }, hen.2.1, hen.2.2⟩, StoreExtends.refl en.s, rfl, rfl, rfl⟩

/-- Proof of `IsLevelZeroSpec W` from `LevelEqSpec W`. -/
theorem is_level_zero_spec {W : EvalWorld} (hLeq : LevelEqSpec W) : IsLevelZeroSpec W := by
  intro en l hen hl res en' hrun
  unfold Kernel.nbe.Engine.is_level_zero at hrun
  have h0 : (0#u32).val < arenaLen en.s.u.levels := by
    have hz := hen.1.store.uLevelsWF.zeroAt0
    rw [arenaCell_eq_append hen.1.store.uLevelsWF.mem] at hz
    simpa [arenaLen, hen.1.store.uLevelsWF.mem.baseLen] using (List.getElem?_eq_some_iff.mp hz).1
  obtain ⟨hpres, heq⟩ := hLeq en l 0#u32 hen hl h0 res en' hrun
  refine ⟨hpres, fun htrue ps' hnd' u hu => ?_⟩
  exact heq htrue ps' hnd' u .zero hu (hpres.1.1.store.uLevelsWF.zero_denotes hnd')

/-- Minimal helper specification for `nbe.diagnostic.exception`: preserves `TermsPrefixStable`,
`en'.env = en.env`, `SliceEngineWF (W.withArenas en'.t) en'`, and `StoreExtends en.s en'.s`. -/
def DiagnosticExceptionSpec (W : EvalWorld) : Prop :=
  ∀ en failure err en',
    SliceEngineWF W en →
    Kernel.nbe.diagnostic.exception en failure = Result.ok (err, en') →
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
      SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s

/-- Specification of `nbe.diagnostic.verdict`: identity on `Ok`, preserves invariants on `Err`. -/
theorem verdict_spec {W : EvalWorld} {T : Type}
    (hExc : DiagnosticExceptionSpec W)
    {en : Kernel.nbe.Engine} {res : core.result.Result T Kernel.nbe.Failure}
    {r : core.result.Result T (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {en' : Kernel.nbe.Engine}
    (hen : SliceEngineWF W en)
    (hrun : Kernel.nbe.diagnostic.verdict en res = Result.ok (r, en')) :
    TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
    SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s ∧
    (∀ v, res = .Ok v → r = .Ok v ∧ en' = en) ∧
    (∀ v, r = .Ok v → res = .Ok v ∧ en' = en) := by
  unfold Kernel.nbe.diagnostic.verdict at hrun
  cases res with
  | Ok value =>
    rcases Prod.mk.inj (Result.ok_injective hrun) with ⟨rfl, rfl⟩
    have hW : W.withArenas en.t = W :=
      EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
    exact ⟨TermsPrefixStable.refl _, rfl, hW.symm ▸ hen, StoreExtends.refl _,
      fun _ h => ⟨by cases h; rfl, rfl⟩, fun _ h => ⟨by cases h; rfl, rfl⟩⟩
  | Err failure =>
    obtain ⟨⟨error1, engine1⟩, hex, h1⟩ := bind_eq_ok hrun
    obtain ⟨ht, henv, hwf, hse⟩ := hExc en failure error1 engine1 hen hex
    obtain ⟨⟨o, back⟩, _, h2⟩ := bind_eq_ok h1
    cases o with
    | none =>
      obtain ⟨error3, _, h3⟩ := bind_eq_ok h2
      rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
      exact ⟨ht, henv, hwf, hse, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some lctx =>
      obtain ⟨lc, _, h3⟩ := bind_eq_ok h2
      obtain ⟨error3, _, h4⟩ := bind_eq_ok h3
      rcases Prod.mk.inj (Result.ok_injective h4) with ⟨rfl, rfl⟩
      exact ⟨ht, henv, hwf, hse, (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-! ### 3. The Six `verdict` Wrappers (`eval_term`, `infer_term`, `types_agree`, `read_back`,
`check_decl_type`, `check_decl_value`) -/

theorem eval_term_spec {W : EvalWorld}
    (hCon : StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual)
    (hExc : DiagnosticExceptionSpec W) :
    EvalTermSpec W := by
  intro en e hen he hnf hnfr r en' hrun
  unfold Kernel.nbe.Engine.eval_term at hrun
  obtain ⟨⟨r0, en1⟩, hev, h1⟩ := bind_eq_ok hrun
  have hroot : ROOT_ENV.val < en.s.envs.val.length := hen.1.store.envsNonEmpty.1
  have hrootEq : Kernel.nbe.ROOT = ROOT_ENV := by unfold Kernel.nbe.ROOT ROOT_ENV; rfl
  rw [hrootEq, ← proj_eval_mutual] at hev
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hCon.eval en ROOT_ENV e hen hroot he hnf hnfr r0 en1 hev
  obtain ⟨ht, henv, hwf, hse, _, hok⟩ := verdict_spec hExc hen1 h1
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok v =>
    obtain ⟨rfl, rfl⟩ := hok v rfl
    exact ⟨hext1.tEq, hpost⟩

theorem infer_term_spec {W : EvalWorld}
    (hCon : StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual)
    (hExc : DiagnosticExceptionSpec W) :
    InferTermSpec W := by
  intro en check e hen he hnf hnfr hcl r en' hrun
  unfold Kernel.nbe.Engine.infer_term at hrun
  obtain ⟨⟨r0, en1⟩, hin, h1⟩ := bind_eq_ok hrun
  have hroot : ROOT_ENV.val < en.s.envs.val.length := hen.1.store.envsNonEmpty.1
  have hrootEq : Kernel.nbe.ROOT = ROOT_ENV := by unfold Kernel.nbe.ROOT ROOT_ENV; rfl
  rw [hrootEq, ← proj_infer_mutual] at hin
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ :=
    hCon.infer en check ROOT_ENV e hen hroot he hnf hnfr (stepOneEnvEntries_root hcl) r0 en1 hin
  obtain ⟨ht, henv, hwf, hse, _, hok⟩ := verdict_spec hExc hen1 h1
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok vt =>
    obtain ⟨rfl, rfl⟩ := hok vt rfl
    exact ⟨hext1.tEq, hpost⟩

theorem types_agree_spec {W : EvalWorld}
    (hCon : StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual)
    (hExc : DiagnosticExceptionSpec W) :
    TypesAgreeSpec W := by
  intro en x y hen hx hy r en' hrun
  unfold Kernel.nbe.Engine.types_agree at hrun
  obtain ⟨⟨r0, en1⟩, hc, h1⟩ := bind_eq_ok hrun
  rw [← proj_conv_types_mutual] at hc
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hCon.conv_types en x y hen hx hy r0 en1 hc
  obtain ⟨ht, henv, hwf, hse, _, hok⟩ := verdict_spec hExc hen1 h1
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok b =>
    obtain ⟨rfl, rfl⟩ := hok b rfl
    exact ⟨hext1.tEq, fun hb => hpost (by rw [hb])⟩

theorem read_back_spec {W : EvalWorld}
    (hQuote : QuoteSpec W) (hExc : ∀ W', DiagnosticExceptionSpec W') :
    ReadBackSpec W := by
  intro en v hen hv r en' hrun
  unfold Kernel.nbe.Engine.read_back at hrun
  obtain ⟨⟨r0, en1⟩, hq, h1⟩ := bind_eq_ok hrun
  obtain ⟨ht1, henv1, hwf1, hse1⟩ := hQuote en v hen hv r0 en1 hq
  obtain ⟨ht2, henv2, hwf2, hse2, _, _⟩ := verdict_spec (hExc (W.withArenas en1.t)) hwf1 h1
  exact ⟨ht1.trans ht2, henv2.trans henv1, hwf2, hse1.trans hse2⟩

theorem check_decl_type_spec {W : EvalWorld}
    (hTel : CheckTelescopeSpec W) (hExc : DiagnosticExceptionSpec W) :
    CheckDeclTypeSpec W := by
  intro en ty hen he hi hnf hnfr hcl r en' hrun
  unfold Kernel.nbe.Engine.check_decl_type at hrun
  obtain ⟨⟨r0, en1⟩, hct, h1⟩ := bind_eq_ok hrun
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ := hTel en ty hen he hi hnf hnfr hcl r0 en1 hct
  obtain ⟨ht, henv, hwf, hse, _, hok⟩ := verdict_spec hExc hen1 h1
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := hok l rfl
    exact ⟨hext1.tEq, hpost⟩

theorem check_decl_value_spec {W : EvalWorld}
    (hVal : CheckValueSpec W) (hExc : DiagnosticExceptionSpec W) :
    CheckDeclValueSpec W := by
  intro en value ty hen hi he hnfv hnft hnfrv hnfrt hclv hclt r en' hrun
  unfold Kernel.nbe.Engine.check_decl_value at hrun
  obtain ⟨⟨r0, en1⟩, hcv, h1⟩ := bind_eq_ok hrun
  obtain ⟨⟨hen1, hext1⟩, hpost⟩ :=
    hVal en value ty hen hi he hnfv hnft hnfrv hnfrt hclv hclt r0 en1 hcv
  obtain ⟨ht, henv, hwf, hse, _, hok⟩ := verdict_spec hExc hen1 h1
  refine ⟨hext1.tEq ▸ ht, henv.trans hext1.envEq, hwf, hext1.storeExt.trans hse, ?_⟩
  cases r with
  | Err _ => trivial
  | Ok b =>
    obtain ⟨rfl, rfl⟩ := hok b rfl
    exact ⟨hext1.tEq, fun hb => hpost (by rw [hb])⟩

/-! ### 4. `check.check_typed` (Normal Path, Retry Arm `check.rs:85–90`, and Mismatch `read_back`) -/

private theorem check_typed_mismatch_ok {W : EvalWorld}
    {en : Kernel.nbe.Engine} {d : Kernel.env.Decl} {value1 : U32} {thm : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {en' : Kernel.nbe.Engine}
    (hInf : InferTermSpec W) (hRB : ∀ W', ReadBackSpec W')
    (hen : SliceEngineWF W en)
    (hValI : StepOneInferExpr W en.env value1)
    (hValNF : ¬ HasFree W.nodes value1)
    (hValNFR : NoFutureRefs W en.env value1)
    (hValCl : ∀ i, ¬ LooseIn W.nodes value1 i)
    (hrun : (do
      let (r3, en5) ← Kernel.nbe.Engine.infer_term en true value1
      match r3 with
      | .Ok val1 =>
        let (r4, en6) ← Kernel.nbe.Engine.read_back en5 val1
        match r4 with
        | .Ok val2 =>
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
          let (en7, declaration1) ←
            if thm then
              Result.ok (en6, Kernel.declaration.Declaration.Theorem
                { «name» := d.name, params := v, ty := d.ty } value1)
            else
              match d.kind with
              | .Definition _ hints =>
                do
                let (e, s2) ←
                  if d.partial then Result.ok (en6, Kernel.declaration.Safety.Partial)
                  else do
                    let s3 ← if d.unsafe_ then Result.ok Kernel.declaration.Safety.Unsafe
                             else Result.ok Kernel.declaration.Safety.Safe
                    Result.ok (en6, s3)
                Result.ok (e, Kernel.declaration.Declaration.Definition
                  { «name» := d.name, params := v, ty := d.ty } value1 hints s2)
              | _ =>
                Result.ok (en6, Kernel.declaration.Declaration.Opaque
                  { «name» := d.name, params := v, ty := d.ty } value1 d.unsafe_)
          let e ← Kernel.error.ErrorDiagnostic.structured (core.convert.IntoFrom
            Kernel.alloc.string.String.Insts.CoreConvertFromShared0Str)
            (Kernel.error.KernelException.DeclTypeMismatch declaration1 val2)
            (toStr "value does not have the declared type")
          Result.ok (core.result.Result.Err e, en7)
        | .Err e => Result.ok (core.result.Result.Err e, en6)
      | .Err e => Result.ok (core.result.Result.Err e, en5)) = Result.ok (r, en')) :
    TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧
    SliceEngineWF (W.withArenas en'.t) en' ∧ StoreExtends en.s en'.s ∧
    r ≠ .Ok () := by
  obtain ⟨⟨r3, en5⟩, h3, h3'⟩ := bind_eq_ok hrun
  obtain ⟨ht5, henv5, hwf5, hse5, hpost5⟩ :=
    hInf en true value1 hen hValI hValNF hValNFR hValCl r3 en5 h3
  cases r3 with
  | Err e =>
    rcases Prod.mk.inj (Result.ok_injective h3') with ⟨rfl, rfl⟩
    exact ⟨ht5, henv5, hwf5, hse5, by intro h; cases h⟩
  | Ok val1 =>
    obtain ⟨_, hio5, _⟩ := hpost5
    obtain ⟨⟨r4, en6⟩, h4, h4'⟩ := bind_eq_ok h3'
    obtain ⟨ht6, henv6, hwf6, hse6⟩ :=
      hRB (W.withArenas en5.t) en5 val1 hwf5 hio5.1 r4 en6 h4
    cases r4 with
    | Err e =>
      rcases Prod.mk.inj (Result.ok_injective h4') with ⟨rfl, rfl⟩
      exact ⟨ht5.trans ht6, henv6.trans henv5, hwf6, hse5.trans hse6, by intro h; cases h⟩
    | Ok val2 =>
      obtain ⟨v, _, h5⟩ := bind_eq_ok h4'
      obtain ⟨⟨en7, decl1⟩, hbr, h6⟩ := bind_eq_ok h5
      have heq7 : en7 = en6 := by
        split at hbr
        · exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
        · cases hdk : d.kind with
          | Definition _ hints =>
            simp only [hdk] at hbr
            obtain ⟨⟨e, s2⟩, hs2, hbr'⟩ := bind_eq_ok hbr
            have he7 : en7 = e := (Prod.mk.inj (Result.ok_injective hbr')).1.symm
            split at hs2
            · exact he7.trans (Prod.mk.inj (Result.ok_injective hs2)).1.symm
            · obtain ⟨s3, _, hs2'⟩ := bind_eq_ok hs2
              exact he7.trans (Prod.mk.inj (Result.ok_injective hs2')).1.symm
          | _ =>
            simp only [hdk] at hbr
            exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
      subst heq7
      obtain ⟨err, _, h7⟩ := bind_eq_ok h6
      rcases Prod.mk.inj (Result.ok_injective h7) with ⟨rfl, rfl⟩
      exact ⟨ht5.trans ht6, henv6.trans henv5, hwf6, hse5.trans hse6, by intro h; cases h⟩

/-- Proof of `CheckTypedSpec W` by unfolding `check.check_typed`, covering the normal path,
the `check.rs:85–90` retry arm (reflecting `TypedRead` from `W.withArenas en₃.t` back to `W`),
and the `check.rs:92–94` `read_back` mismatch path. -/
theorem check_typed_spec {W : EvalWorld}
    (hTy : CheckDeclTypeSpec W)
    (hZero : IsLevelZeroSpec W)
    (hVal : CheckDeclValueSpec W)
    (hInf : ∀ W', InferTermSpec W')
    (hEv : ∀ W', EvalTermSpec W')
    (hAgree : ∀ W', TypesAgreeSpec W')
    (hRB : ∀ W', ReadBackSpec W') :
    CheckTypedSpec W := by
  intro en d value thm hen hTyE hTyI hTyNF hTyNFR hTyCl hValG r en' hrun
  unfold Kernel.check.check_typed at hrun
  obtain ⟨⟨r0, en1⟩, h1, h1'⟩ := bind_eq_ok hrun
  obtain ⟨ht1, henv1, hwf1, hse1, hpost1⟩ :=
    hTy en d.ty hen hTyE hTyI hTyNF hTyNFR hTyCl r0 en1 h1
  obtain ⟨r1, hmap, h2'⟩ := bind_eq_ok h1'
  cases r0 with
  | Err e0 =>
    unfold core.result.Result.map_err at hmap
    obtain ⟨mapped, _, hmap'⟩ := bind_eq_ok hmap
    have hr1 := Result.ok_injective hmap'; subst hr1
    rcases Prod.mk.inj (Result.ok_injective h2') with ⟨rfl, rfl⟩
    exact ⟨ht1, henv1, hwf1, hse1, fun h => by cases h⟩
  | Ok lTy =>
    unfold core.result.Result.map_err at hmap
    have hr1 := Result.ok_injective hmap; subst hr1
    obtain ⟨htEq1, hlBound, ty', uTy, huDen, htrTy⟩ := hpost1
    have hW1 : W.withArenas en1.t = W := by
      rw [htEq1]; exact EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
    have hen1 : SliceEngineWF W en1 := hW1 ▸ hwf1
    obtain ⟨sv, hsv, h3'⟩ := bind_eq_ok h2'
    -- Theorem level-zero check
    have hThm : match sv with
        | Sum.inl en2 =>
          en2.t = en.t ∧ en2.env = en.env ∧ SliceEngineWF W en2 ∧ StoreExtends en.s en2.s ∧
          (thm = true → uTy = .zero)
        | Sum.inr (rErr, en2) =>
          en2.t = en.t ∧ en2.env = en.env ∧ SliceEngineWF W en2 ∧ StoreExtends en.s en2.s ∧
          rErr ≠ .Ok () := by
      by_cases hthm : thm = true
      · simp only [hthm, ↓reduceIte] at hsv
        obtain ⟨⟨b, en2⟩, hz, hz'⟩ := bind_eq_ok hsv
        obtain ⟨⟨hen2, hext2⟩, hzeq⟩ := hZero en1 lTy hen1 hlBound b en2 hz
        cases b with
        | true =>
          have := Result.ok_injective hz'; subst this
          have huDen2 := univDenotes_mono_fn hext2.storeExt.uLevelsExt huDen
          exact ⟨hext2.tEq.trans htEq1, hext2.envEq.trans henv1, hen2,
            hse1.trans hext2.storeExt, fun _ => hzeq rfl W.ps W.hnodup uTy huDen2⟩
        | false =>
          obtain ⟨err, _, herr⟩ := bind_eq_ok hz'
          have := Result.ok_injective herr; subst this
          exact ⟨hext2.tEq.trans htEq1, hext2.envEq.trans henv1, hen2,
            hse1.trans hext2.storeExt, by intro h; cases h⟩
      · simp only [hthm] at hsv
        have := Result.ok_injective hsv; subst this
        exact ⟨htEq1, henv1, hen1, hse1, fun h => (hthm h).elim⟩
    cases sv with
    | inr pErr =>
      rcases pErr with ⟨rErr, en2⟩
      rcases Prod.mk.inj (Result.ok_injective h3') with ⟨rfl, rfl⟩
      obtain ⟨ht2, henv2, hen2, hse2, hne⟩ := hThm
      have hW2 : W.withArenas en2.t = W := by
        rw [ht2]; exact EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
      exact ⟨ht2 ▸ TermsPrefixStable.refl _, henv2, hW2.symm ▸ hen2, hse2, fun h => (hne h).elim⟩
    | inl en2 =>
      obtain ⟨ht2, henv2, hen2, hse2, hthmZero⟩ := hThm
      cases value with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h3') with ⟨rfl, rfl⟩
        have hW2 : W.withArenas en2.t = W := by
          rw [ht2]; exact EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
        exact ⟨ht2 ▸ TermsPrefixStable.refl _, henv2, hW2.symm ▸ hen2, hse2,
          fun _ => ⟨ty', uTy, htrTy, hthmZero, fun _ h => by cases h⟩⟩
      | some value1 =>
        obtain ⟨hValI, hValNF, hValNFR, hValCl⟩ := hValG value1 rfl
        obtain ⟨⟨r2, en3⟩, h2, h4'⟩ := bind_eq_ok h3'
        obtain ⟨ht3, henv3, hwf3, hse3, hpost3⟩ :=
          hVal en2 value1 d.ty hen2 (henv2.symm ▸ hValI) (henv2.symm ▸ hTyE) hValNF hTyNF
            (henv2.symm ▸ hValNFR) (henv2.symm ▸ hTyNFR) hValCl hTyCl r2 en3 h2
        have ht03 : TermsPrefixStable en.t en3.t := ht2 ▸ ht3
        have henv03 : en3.env = en.env := henv3.trans henv2
        have hse03 : StoreExtends en.s en3.s := hse2.trans hse3
        obtain ⟨s1v, hs1, h5'⟩ := bind_eq_ok h4'
        cases r2 with
        | Ok b =>
          obtain ⟨htEq3, hcvPost⟩ := hpost3
          cases b with
          | true =>
            simp only [↓reduceIte] at hs1
            have := Result.ok_injective hs1; subst this
            rcases Prod.mk.inj (Result.ok_injective h5') with ⟨rfl, rfl⟩
            refine ⟨ht03, henv03, hwf3, hse03, fun _ => ⟨ty', uTy, htrTy, hthmZero, fun val hv => ?_⟩⟩
            cases Option.some.inj hv
            exact hcvPost rfl ty' uTy htrTy
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            have := Result.ok_injective hs1; subst this
            dsimp only at h5'
            have hW3 : W.withArenas en3.t = W := by
              rw [htEq3, ht2]
              exact EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
            obtain ⟨htM, henvM, hwfM, hseM, hneM⟩ :=
              check_typed_mismatch_ok (hInf W) hRB (hW3 ▸ hwf3) (henv03.symm ▸ hValI) hValNF
                (henv03.symm ▸ hValNFR) hValCl h5'
            exact ⟨ht03.trans htM, henvM.trans henv03, hwfM, hse03.trans hseM, fun h => (hneM h).elim⟩
        | Err e2 =>
          cases e2 with
          | Unsupported d2 =>
            have := Result.ok_injective hs1; subst this
            rcases Prod.mk.inj (Result.ok_injective h5') with ⟨rfl, rfl⟩
            exact ⟨ht03, henv03, hwf3, hse03, fun h => by cases h⟩
          | Invalid d2 =>
            -- Retry arm (`check.rs:85–90`) in extended arena world `W₃ := W.withArenas en3.t`
            set W₃ := W.withArenas en3.t
            have hW03 : WorldCompat W W₃ := WorldCompat.ofEngineTerms hen ht03
            have hValI3 : StepOneInferExpr W₃ en3.env value1 := henv03.symm ▸ hValI.monoWorld hW03
            have hValNF3 : ¬ HasFree W₃.nodes value1 := fun hf =>
              hValNF (hValI.hasFree_reflect hW03 hf)
            have hValNFR3 : NoFutureRefs W₃ en3.env value1 := fun n hc hd =>
              hValNFR n (hValI.constIn_reflect hW03 hc) (henv03 ▸ hd)
            have hValCl3 : ∀ i, ¬ LooseIn W₃.nodes value1 i := fun i hl =>
              hValCl i (hValI.looseIn_reflect hW03 hl)
            have hTyE3 : StepOneEvalExpr W₃ en3.env d.ty := henv03.symm ▸ hTyE.monoWorld hW03
            have hTyNF3 : ¬ HasFree W₃.nodes d.ty := fun hf =>
              hTyNF (hTyE.hasFree_reflect hW03 hf)
            have hTyNFR3 : NoFutureRefs W₃ en3.env d.ty := fun n hc hd =>
              hTyNFR n (hTyE.constIn_reflect hW03 hc) (henv03 ▸ hd)
            obtain ⟨⟨r3, en4⟩, h3, hs1'⟩ := bind_eq_ok hs1
            obtain ⟨ht4, henv4, hwf4, hse4, hpost4⟩ :=
              hInf W₃ en3 true value1 hwf3 hValI3 hValNF3 hValNFR3 hValCl3 r3 en4 h3
            cases r3 with
            | Err e3 =>
              have := Result.ok_injective hs1'; subst this
              rcases Prod.mk.inj (Result.ok_injective h5') with ⟨rfl, rfl⟩
              exact ⟨ht03.trans ht4, henv4.trans henv03, hwf4, hse03.trans hse4, fun h => by cases h⟩
            | Ok val1 =>
              obtain ⟨htEq4, _, hif4⟩ := hpost4
              have hif4' := hif4 rfl
              have hW4 : W₃.withArenas en4.t = W₃ := by
                rw [htEq4]; exact EvalWorld.withArenas_self hwf3.1.arenaNodesAgree
                  hwf3.1.arenaMetaAgree hwf3.1.srcLevelsAgree
              have hen4 : SliceEngineWF W₃ en4 := hW4 ▸ hwf4
              obtain ⟨⟨r4, en5⟩, h4, hs1''⟩ := bind_eq_ok hs1'
              obtain ⟨ht5, henv5, hwf5, hse5, hpost5⟩ :=
                hEv W₃ en4 d.ty hen4 (henv4.symm ▸ hTyE3) hTyNF3 (henv4.symm ▸ hTyNFR3) r4 en5 h4
              cases r4 with
              | Err e4 =>
                have := Result.ok_injective hs1''; subst this
                rcases Prod.mk.inj (Result.ok_injective h5') with ⟨rfl, rfl⟩
                exact ⟨(ht03.trans ht4).trans ht5, (henv5.trans henv4).trans henv03,
                  hwf5, (hse03.trans hse4).trans hse5, fun h => by cases h⟩
              | Ok val2 =>
                obtain ⟨htEq5, hev5⟩ := hpost5
                have hW5 : W₃.withArenas en5.t = W₃ := by
                  rw [htEq5, htEq4]; exact EvalWorld.withArenas_self hwf3.1.arenaNodesAgree
                    hwf3.1.arenaMetaAgree hwf3.1.srcLevelsAgree
                have hen5 : SliceEngineWF W₃ en5 := hW5 ▸ hwf5
                have hif5 : InferFullPost W₃ en5.s ROOT_ENV value1 val1 := hif4'.mono hse5
                obtain ⟨⟨r5, en6⟩, h5, hs1'''⟩ := bind_eq_ok hs1''
                obtain ⟨ht6, henv6, hwf6, hse6, hpost6⟩ :=
                  hAgree W₃ en5 val1 val2 hen5 hif5.1 hev5.1 r5 en6 h5
                cases r5 with
                | Err e5 =>
                  have := Result.ok_injective hs1'''; subst this
                  rcases Prod.mk.inj (Result.ok_injective h5') with ⟨rfl, rfl⟩
                  exact ⟨((ht03.trans ht4).trans ht5).trans ht6,
                    ((henv6.trans henv5).trans henv4).trans henv03,
                    hwf6, ((hse03.trans hse4).trans hse5).trans hse6, fun h => by cases h⟩
                | Ok ok1 =>
                  have := Result.ok_injective hs1'''; subst this
                  obtain ⟨htEq6, hconv6⟩ := hpost6
                  have hW6 : W₃.withArenas en6.t = W₃ := by
                    rw [htEq6, htEq5, htEq4]
                    exact EvalWorld.withArenas_self hwf3.1.arenaNodesAgree
                      hwf3.1.arenaMetaAgree hwf3.1.srcLevelsAgree
                  have hen6 : SliceEngineWF W₃ en6 := hW6 ▸ hwf6
                  cases ok1 with
                  | true =>
                    dsimp only at h5'
                    rcases Prod.mk.inj (Result.ok_injective h5') with ⟨rfl, rfl⟩
                    refine ⟨((ht03.trans ht4).trans ht5).trans ht6,
                      ((henv6.trans henv5).trans henv4).trans henv03,
                      hwf6, ((hse03.trans hse4).trans hse5).trans hse6, fun _ => ?_⟩
                    have hcvW3 : CheckValuePost W₃ value1 d.ty :=
                      checkValuePost_of_infer_eval_conv hen6.1.store.toStoreCore
                        (hif5.mono hse6) (hev5.mono hse6) (hconv6 rfl)
                    have htrTy3 : TypedRead W₃.E W₃.K W₃.B W₃.nodes W₃.srcLevels
                        W₃.ps W₃.hnodup .nil (fun _ => none) d.ty ty' (.sort uTy) :=
                      ⟨ExprDenotes.mono_arenas hen.1.arenaNodesAgree hen.1.srcLevelsAgree
                        ht03 htrTy.1, htrTy.2.1,
                       fun r' hr' => htrTy.2.2 r' (ExprDenotes.reflect_arenas_of_infer
                         hen.1.arenaNodesAgree hen.1.srcLevelsAgree hen.1.srcLevelsWF
                         hen.1.nodesLevelsWF ht03 hTyI _ _ _ hr')⟩
                    obtain ⟨v', htrV3⟩ := hcvW3 ty' uTy htrTy3
                    have hdenV : ExprDenotes W.E W.K W.B W.nodes W.srcLevels
                        W.ps W.hnodup .nil (fun _ => none) value1 v' :=
                      ExprDenotes.reflect_arenas_of_infer hen.1.arenaNodesAgree
                        hen.1.srcLevelsAgree hen.1.srcLevelsWF hen.1.nodesLevelsWF
                        ht03 hValI _ _ _ htrV3.1
                    refine ⟨ty', uTy, htrTy, hthmZero, fun val hv => ?_⟩
                    cases Option.some.inj hv
                    exact ⟨v', hdenV, htrV3.2.1,
                      fun r' hr' => htrV3.2.2 r' (ExprDenotes.mono_arenas
                        hen.1.arenaNodesAgree hen.1.srcLevelsAgree ht03 hr')⟩
                  | false =>
                    dsimp only at h5'
                    have henv63 : en6.env = en3.env := (henv6.trans henv5).trans henv4
                    obtain ⟨htM, henvM, hwfM, hseM, hneM⟩ :=
                      check_typed_mismatch_ok (hInf W₃) hRB hen6
                        (henv63.symm ▸ hValI3) hValNF3 (henv63.symm ▸ hValNFR3) hValCl3 h5'
                    exact ⟨(((ht03.trans ht4).trans ht5).trans ht6).trans htM,
                      (henvM.trans henv63).trans henv03,
                      hwfM, (((hse03.trans hse4).trans hse5).trans hse6).trans hseM,
                      fun h => (hneM h).elim⟩

/-! ### 5. `check.check_declaration` (`CheckDeclSpec`) -/

private theorem cloneVec_u32_val (v v' : alloc.vec.Vec U32)
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') :
    v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, hret⟩ := bind_eq_ok h
  have hveq := Result.ok_injective hret; subst hveq
  unfold Slice.clone at hs
  obtain ⟨s', hs', hret'⟩ := bind_eq_ok hs
  have hseq := Result.ok_injective hret'; subst hseq
  have hlist : ∀ (l : List U32) (l' : { l' : List U32 // l'.length = l.length }),
      List.clone (liftFun1 core.clone.impls.CloneU32.clone) l = Result.ok l' → l'.val = l := by
    intro l; induction l with
    | nil =>
      intro l' hl
      have := Result.ok_injective hl; subst this; rfl
    | cons a tl ih =>
      intro l' hl
      unfold List.clone at hl
      obtain ⟨tl', htl', hl1⟩ := bind_eq_ok hl
      obtain ⟨x, hx, hcons⟩ := bind_eq_ok hl1
      have hxa : x = a := (Result.ok_injective hx).symm
      have := Result.ok_injective hcons; subst this
      exact congrArg₂ List.cons hxa (ih tl' htl')
  have h := hlist v.slice.val s' hs'
  change (Slice.from s'.val _).val = v.slice.val
  rw [Slice.from_val]
  exact h

/-- Proof of `CheckDeclSpec W` from `EngineNewSpec W`, `LimitRecursionSpec W`, and
`CheckTypedSpec W` (zero extra helper specs: `Terms.frozen`, `limits.Budget.{from,finish}`,
`Engine.into_parts`, and `CloneVec.clone` unfold directly). -/
theorem check_decl_spec {W : EvalWorld}
    (hNew : EngineNewSpec W)
    (hLim : LimitRecursionSpec W)
    (hTyped : CheckTypedSpec W) :
    CheckDeclSpec W := by
  intro t env context store d value thm limits hStore hSlice hDecl hDecls hNodesWF hMetaArenaWF
    hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF hParams hUnsafe hPartial
    hTyE hTyI hTyNF hTyNFR hTyCl hValG t' store' r hrun
  unfold Kernel.check.check_declaration at hrun
  obtain ⟨_, _, hrun⟩ := bind_eq_ok hrun
  obtain ⟨_, _, hrun⟩ := bind_eq_ok hrun
  obtain ⟨frozen, hfrz, hrun⟩ := bind_eq_ok hrun
  unfold Kernel.term.Terms.frozen at hfrz
  obtain ⟨bn, hbn, hfrz⟩ := bind_eq_ok hfrz
  obtain ⟨bm, hbm, hfrz⟩ := bind_eq_ok hfrz
  unfold Kernel.verified_arena.Arena.shared_base at hbn hbm
  obtain ⟨_, _, hbn⟩ := bind_eq_ok hbn
  obtain ⟨_, _, hbm⟩ := bind_eq_ok hbm
  have hbnEq : bn = t.scope.nodes.base := by simpa [alloc.sync.Arc.clone] using (Result.ok_injective hbn).symm
  have hbmEq : bm = t.scope.meta.base := by simpa [alloc.sync.Arc.clone] using (Result.ok_injective hbm).symm
  have hfrzEq : frozen = { nodes := bn, «meta» := bm } := (Result.ok_injective hfrz).symm
  subst hfrzEq; subst hbnEq; subst hbmEq
  simp only [Kernel.term.Frozen.impl.nodes, Kernel.term.Frozen.impl.meta,
    alloc.sync.Arc.deref, bind_ok] at hrun
  obtain ⟨v, hcl, h1⟩ := bind_eq_ok hrun
  have hv : v.val = W.ps := (cloneVec_u32_val d.params v hcl).trans hParams
  have hBaseNodes : ∀ b, some t.scope.nodes.base = some b →
      b.flat = none ∧ ∀ i, i < b.values.val.length → b.values.val[i]? = W.nodes i := by
    intro b hb; cases Option.some.inj hb
    refine ⟨hNodesWF.unpacked, fun i hi => ?_⟩
    rw [← hNodes i, arenaCell_eq_append hNodesWF, List.getElem?_append_left hi]
  have hBaseMeta : ∀ b, some t.scope.meta.base = some b →
      b.flat = none ∧ ∀ i, i < b.values.val.length → b.values.val[i]? = W.meta i := by
    intro b hb; cases Option.some.inj hb
    refine ⟨hMetaArenaWF.unpacked, fun i hi => ?_⟩
    rw [← hMeta i, arenaCell_eq_append hMetaArenaWF, List.getElem?_append_left hi]
  obtain ⟨en, hnew, h2⟩ := bind_eq_ok h1
  obtain ⟨hen, hse0, htEq0, henv0, _⟩ :=
    hNew t (some t.scope.nodes.base) (some t.scope.meta.base) env context store v d.unsafe_ d.partial
      hStore hSlice hDecl hDecls hNodesWF hMetaArenaWF hBaseNodes hBaseMeta
      hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF hv hUnsafe hPartial en hnew
  simp only [Kernel.limits.Limits.impl.max_rec_depth, bind_ok] at h2
  obtain ⟨en1, hlr, h3⟩ := bind_eq_ok h2
  obtain ⟨hen1, hse1, htEq1, henv1, _⟩ := hLim en limits.max_rec_depth en1 hen hlr
  simp only [Kernel.limits.Budget.from, bind_ok] at h3
  set en1b : Kernel.nbe.Engine :=
    { en1 with budget := { left := limits.heartbeats, cancel := limits.cancel, reached := none } }
  have hen1b : SliceEngineWF W en1b := ⟨{ hen1.1 with }, hen1.2.1, hen1.2.2⟩
  have henv1b : en1b.env = env := henv1.trans henv0
  obtain ⟨⟨r0, en2⟩, hct, h4⟩ := bind_eq_ok h3
  obtain ⟨ht2, henv2, hwf2, hse2, hpost2⟩ :=
    hTyped en1b d value thm hen1b (henv1b.symm ▸ hTyE) (henv1b.symm ▸ hTyI)
      hTyNF (henv1b.symm ▸ hTyNFR) hTyCl
      (fun val hv => by
        obtain ⟨a, b, c, e⟩ := hValG val hv
        exact ⟨henv1b.symm ▸ a, b, henv1b.symm ▸ c, e⟩)
      r0 en2 hct
  obtain ⟨r1, hfin, h5⟩ := bind_eq_ok h4
  simp only [Kernel.nbe.Engine.into_parts, bind_ok] at h5
  have ht02 : TermsPrefixStable t en2.t := (htEq1.trans htEq0) ▸ ht2
  have henv02 : en2.env = env := henv2.trans henv1b
  have hse02 : StoreExtends store en2.s := (hse0.trans hse1).trans hse2
  cases r1 with
  | Ok u1 =>
    simp only [bind_ok] at h5
    rcases Prod.mk.inj (Result.ok_injective h5) with ⟨rfl, h5'⟩
    rcases Prod.mk.inj h5' with ⟨rfl, rfl⟩
    have hr0 : r0 = .Ok () := by
      unfold Kernel.limits.Budget.finish at hfin
      cases hre : en2.budget.reached with
      | none =>
        simp only [hre] at hfin
        have := Result.ok_injective hfin; subst this; cases u1; rfl
      | some lim =>
        simp only [hre] at hfin
        obtain ⟨ex, _, hfin'⟩ := bind_eq_ok hfin
        cases Result.ok_injective hfin'
    exact ⟨ht02, hwf2.1.nodesArenaWF, hwf2.1.metaArenaWF, hwf2.1.srcLevelsWF,
      hwf2.1.nodesLevelsWF, hwf2.1.metaWF, hse02, hwf2.1.store,
      henv02 ▸ hwf2.2.1, fun _ => hpost2 hr0⟩
  | Err err1 =>
    obtain ⟨r2, hr2, h6⟩ := bind_eq_ok h5
    obtain ⟨err2, _, hr2'⟩ := bind_eq_ok hr2
    obtain ⟨err3, _, hr2''⟩ := bind_eq_ok hr2'
    have := Result.ok_injective hr2''; subst this
    rcases Prod.mk.inj (Result.ok_injective h6) with ⟨rfl, h6'⟩
    rcases Prod.mk.inj h6' with ⟨rfl, rfl⟩
    exact ⟨ht02, hwf2.1.nodesArenaWF, hwf2.1.metaArenaWF, hwf2.1.srcLevelsWF,
      hwf2.1.nodesLevelsWF, hwf2.1.metaWF, hse02, hwf2.1.store,
      henv02 ▸ hwf2.2.1, fun h => by cases h⟩

/-! ### 6. Unconditional Lower Outside-Mutual Specs (`level_eq`, `check_constant`, `subst_root`,
`Engine.new`) -/

private theorem eqSpec_pair_u32 :
    KernelModel.EqSpec
      (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq, bind_ok]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;>
    simp [core.cmp.impls.PartialEqU32.eq, liftFun2, h1, h2]

private theorem partialEqVec_u32_spec (v₁ v₂ : alloc.vec.Vec U32) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v₁ v₂ =
      Result.ok (decide (v₁ = v₂)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  have hall : ∀ (l₁ l₂ : List U32), l₁.length = l₂.length →
      List.allM (fun x : U32 × U32 => core.cmp.PartialEqU32.eq x.1 x.2) (l₁.zip l₂) =
        Result.ok (decide (l₁ = l₂)) := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ hl; cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons a ta ih =>
      intro l₂ hl; cases l₂ with
      | nil => simp at hl
      | cons b tb =>
        rw [List.zip_cons_cons, List.allM]
        have heq : core.cmp.PartialEqU32.eq a b = Result.ok (decide (a = b)) := by
          simp [core.cmp.impls.PartialEqU32.eq, liftFun2]
        rw [heq]
        by_cases hab : a = b
        · simp [hab, ih tb (by simpa using hl)]
        · simp [hab]; rfl
  by_cases hlen : v₁.length = v₂.length
  · simp only [hlen, ↓reduceIte, hall v₁.val v₂.val hlen]
    congr 1; apply decide_eq_decide.mpr
    exact ⟨alloc.vec.Vec.ext v₁ v₂, congrArg alloc.vec.Vec.val⟩
  · simp only [hlen, ↓reduceIte]
    symm; congr 1; exact decide_eq_false (fun h => hlen (congrArg alloc.vec.Vec.length h))

private theorem eqSpec_scope_key :
    KernelModel.EqSpec
      (Kernel.TupleVUT.Insts.CoreCmpEq
        (Kernel.alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU32)
        Kernel.Bool.Insts.CoreCmpEq Kernel.Bool.Insts.CoreCmpEq) := by
  intro ⟨v₁, u₁, p₁⟩ ⟨v₂, u₂, p₂⟩
  change TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
      (core.cmp.PartialEqVec core.cmp.PartialEqU32)
      core.cmp.PartialEqBool core.cmp.PartialEqBool (v₁, u₁, p₁) (v₂, u₂, p₂) = _
  unfold TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  have hvEq : (core.cmp.PartialEqVec core.cmp.PartialEqU32).eq v₁ v₂ =
      Result.ok (decide (v₁ = v₂)) := partialEqVec_u32_spec v₁ v₂
  rw [hvEq, bind_ok]
  by_cases hv : v₁ = v₂
  · simp only [hv, decide_true, ↓reduceIte]
    by_cases hu : u₁ = u₂
    · simp only [hu, core.cmp.impls.PartialEqBool.eq, decide_true, bind_ok, ↓reduceIte]
      by_cases hp : p₁ = p₂ <;> simp [hp]
    · simp only [core.cmp.impls.PartialEqBool.eq, decide_eq_false hu, bind_ok,
        Bool.false_eq_true, ↓reduceIte]
      simp [hu]
  · simp [hv]

private theorem mem_entries_of_lookup {K V : Type}
    {m : KernelModel.FiniteMap K V} {k : K} {v : V}
    (h : m.lookup k = some v) : (k, v) ∈ m.entries := by
  classical
  unfold KernelModel.FiniteMap.lookup at h
  cases hf : m.entries.find? (fun p => decide (p.1 = k)) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hk : p.1 = k := by simpa using List.find?_some hf
    have hv : p.2 = v := Option.some.inj h
    rcases p with ⟨pk, pv⟩; subst hk; subst hv; exact hmem

private theorem lookup_of_mem_entries {K V : Type}
    {m : KernelModel.FiniteMap K V} {k : K} {v : V}
    (h : (k, v) ∈ m.entries) : m.lookup k = some v := by
  classical
  have hrec : ∀ (xs : List (K × V)), (xs.map Prod.fst).Nodup → (k, v) ∈ xs →
      (xs.find? (fun p => decide (p.1 = k))).map Prod.snd = some v := by
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons p tl ih =>
      intro hnd hm
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : p.1 ≠ k := fun heq =>
          hnd.1 (heq ▸ List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
        simp [hne, ih hnd.2 htl]
  exact hrec m.entries m.unique h

/-- Shared builder when `s'` agrees with `s` on every core arena (`u`, `vals`, `envs`,
`frame_values`, `spines`, `spine_args`, `lists`, `substs`, `nats`, `locals`, `imported`,
`sorts`, `vars`, `prop_val`, `subst_ids`, `insts`). Used across cache-only updates
(`level_eq`, `Engine.new`, and later memoization steps). -/
structure SameCoreArenas (s s' : Kernel.nbe.Store) : Prop where
  u : s'.u = s.u
  vals : s'.vals = s.vals
  envs : s'.envs = s.envs
  frame_values : s'.frame_values = s.frame_values
  spines : s'.spines = s.spines
  spine_args : s'.spine_args = s.spine_args
  lists : s'.lists = s.lists
  substs : s'.substs = s.substs
  nats : s'.nats = s.nats
  locals : s'.locals = s.locals
  imported : s'.imported = s.imported
  sorts : s'.sorts = s.sorts
  vars : s'.vars = s.vars
  prop_val : s'.prop_val = s.prop_val
  extended : s'.extended = s.extended
  subst_ids : s'.subst_ids = s.subst_ids
  insts : s'.insts = s.insts

theorem SameCoreArenas.symm {s s' : Kernel.nbe.Store} (h : SameCoreArenas s s') :
    SameCoreArenas s' s :=
  ⟨h.u.symm, h.vals.symm, h.envs.symm, h.frame_values.symm, h.spines.symm, h.spine_args.symm,
   h.lists.symm, h.substs.symm, h.nats.symm, h.locals.symm, h.imported.symm, h.sorts.symm,
   h.vars.symm, h.prop_val.symm, h.extended.symm, h.subst_ids.symm, h.insts.symm⟩

theorem SameCoreArenas.toStoreExtends {s s' : Kernel.nbe.Store} (h : SameCoreArenas s s') :
    StoreExtends s s' := by
  cases s; cases s'
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨ArenaExtends.refl _, le_rfl, fun _ _ => rfl, le_rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
    le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl⟩

theorem SameCoreArenas.storeCore {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hc : SameCoreArenas s s') (h : StoreCore W s) (hSc : ScopesInv s') : StoreCore W s' := by
  have hse := hc.toStoreExtends
  have hseB := hc.symm.toStoreExtends
  cases s; cases s'
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine {
    uLevelsWF := h.uLevelsWF, srcZeroLevel := h.srcZeroLevel, valsNonEmpty := h.valsNonEmpty,
    envsNonEmpty := h.envsNonEmpty, listsNonEmpty := h.listsNonEmpty, spinesNonEmpty := h.spinesNonEmpty,
    acyclic := ?_, envIndexInv := fun i hi hne => by
      obtain ⟨he, h1, h2, hp, hlen, hsub, hden⟩ := h.envIndexInv i hi hne
      exact ⟨he, h1, h2, hp, hlen, hsub, fun k sub getP hd =>
        let ⟨getE, hdE, hg⟩ := hden k sub getP (hd.mono hseB)
        ⟨getE, hdE.mono hse, hg⟩⟩, instsWF := h.instsWF, scopesInv := hSc,
    sortsInv := h.sortsInv, varsInv := h.varsInv, importedInv := h.importedInv,
    propValInv := h.propValInv, substIdsInv := h.substIdsInv }
  refine ⟨fun i hi => ?_, fun e he => ?_, h.acyclic.2.2.1, h.acyclic.2.2.2.1, h.acyclic.2.2.2.2⟩
  · have ha := h.acyclic.1 i hi
    dsimp only at ha ⊢
    split
    all_goals
      rename_i hmatch
      try simp only [hmatch] at ha
    · exact ha
    · exact ha
    · exact ha
    · exact ha
    · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hd.mono hseB)⟩
    · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hd.mono hseB)⟩
    · exact ⟨ha.1, ha.2.1, fun k sub get hd => ha.2.2 k sub get (hd.mono hseB)⟩
    · exact ha
    · exact ha
    · exact ha
    · exact ha
  · obtain ⟨k, sub, get, hd⟩ := h.acyclic.2.1 e he
    exact ⟨k, sub, get, hd.mono hse⟩

theorem SameCoreArenas.sliceStore {W : EvalWorld} {env : Kernel.env.Environment}
    {s s' : Kernel.nbe.Store} (hc : SameCoreArenas s s') (h : SliceStore W env s) :
    SliceStore W env s' := by
  have hseB := hc.symm.toStoreExtends
  cases s; cases s'
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro i hi
  have h0 := h i hi
  dsimp only at h0 ⊢
  split
  all_goals
    rename_i hmatch
    try simp only [hmatch] at h0
    try exact h0
  exact ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd => h0.2.2.2 k sub get (hd.mono hseB)⟩

theorem SameCoreArenas.cachesInv_sameCaches {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hc : SameCoreArenas s s') (h : CachesInv W s)
    (heval : s'.eval = s.eval) (hconsts : s'.consts = s.consts)
    (hinfer : s'.infer = s.infer) (hcinfer : s'.const_infer = s.const_infer)
    (hcty : s'.const_types = s.const_types)
    (htypes : s'.types = s.types) (hprops : s'.props = s.props)
    (heq : s'.equal = s.equal)
    (hInferSc : ∀ i (hi : i < s.infer.slots.val.length) (_hne : (s.infer.slots.val[i]'hi).key ≠ EMPTY_KEY),
      let p := (s.infer.slots.val[i]'hi).value
      (p.2 ≠ 0#u32 → p.2 ≠ ANY_SCOPE → ∃ k, (k, p.2) ∈ s'.scopes.contents.entries) ∧
      ∀ W', WorldCompat W W' →
        ((p.2 = ANY_SCOPE ∧ W'.unsafe_ = false) ∨ (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches s' p.2 W'.ps W'.unsafe_ W'.partial_)) →
        ((p.2 = ANY_SCOPE ∧ W'.unsafe_ = false) ∨ (p.2 ≠ 0#u32 ∧ p.2 ≠ ANY_SCOPE ∧ ScopeMatches s p.2 W'.ps W'.unsafe_ W'.partial_)))
    (hCInferSc : ∀ i (hi : i < s.const_infer.slots.val.length) (_hne : (s.const_infer.slots.val[i]'hi).key ≠ EMPTY_KEY),
      let p := (s.const_infer.slots.val[i]'hi).value
      (p.2.2 ≠ 0#u32 → ∃ k, (k, p.2.2) ∈ s'.scopes.contents.entries) ∧
      ∀ W', WorldCompat W W' →
        (p.2.2 ≠ 0#u32 ∧ ScopeMatches s' p.2.2 W'.ps W'.unsafe_ W'.partial_) →
        (p.2.2 ≠ 0#u32 ∧ ScopeMatches s p.2.2 W'.ps W'.unsafe_ W'.partial_))
    (hLevEqs : HashMapInv s'.level_eqs fun p b =>
      p.1.val < arenaLen s'.u.levels ∧ p.2.val < arenaLen s'.u.levels ∧
      (b = true → ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
        UnivDenotes (arenaCell s'.u.levels) ps' hnd' p.1 u₁ →
        UnivDenotes (arenaCell s'.u.levels) ps' hnd' p.2 u₂ → u₁ = u₂)) :
    CachesInv W s' := by
  have hse := hc.toStoreExtends
  cases s; cases s'
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at heval hconsts hinfer hcinfer hcty htypes hprops heq hInferSc hCInferSc hLevEqs
  subst heval hconsts hinfer hcinfer hcty htypes hprops heq
  refine {
    evalInv := fun i hi hne => (h.evalInv i hi hne).mono hse
    constsInv := fun i hi hne env' he => (h.constsInv i hi hne env' he).mono hse
    inferInv := fun i hi hne =>
      let ⟨hio, _, hif⟩ := h.inferInv i hi hne
      let ⟨hreg', hback⟩ := hInferSc i hi hne
      ⟨hio.mono hse, hreg', fun W' hW' hsc =>
        (hif W' hW' (by simpa only [ScopeMatches] using hback W' hW' (by simpa only [ScopeMatches] using hsc))).mono hse⟩
    constInferInv := fun i hi hne =>
      let ⟨cn, us, hnd, hlm, hct, _, hcc⟩ := h.constInferInv i hi hne
      let ⟨hreg', hback⟩ := hCInferSc i hi hne
      ⟨cn, us, hnd, ⟨hlm.1, fun W' s'' hW' hs'' => hlm.2 W' s'' hW' (hse.trans hs'')⟩,
        hct.mono hse, hreg', fun W' hW' hsc =>
          hcc W' hW' (by simpa only [ScopeMatches] using hback W' hW' (by simpa only [ScopeMatches] using hsc))⟩
    constTypesInv := fun k vt hmem => (h.constTypesInv k vt hmem).mono hse
    instsInv := fun i hi heq' k₀ k₁ hkey => (h.instsInv i hi heq' k₀ k₁ hkey).mono hse
    whnfOrDomainInv := fun v hv hne => by
      have h0 := h.whnfOrDomainInv v hv hne
      dsimp only at h0 ⊢
      split
      all_goals
        rename_i hmatch
        try simp only [hmatch] at h0
      · exact h0.mono hse
      · exact h0.mono hse
      · exact h0.mono hse
      · exact h0.mono hse
      · trivial
    redInv := fun v hv h1 h2 => (h.redInv v hv h1 h2).mono hse
    typesInv := fun v vt hmem => (h.typesInv v vt hmem).mono hse
    propsInv := fun ty bv hmem hb => (h.propsInv ty bv hmem hb).mono hse
    equalInv := fun idx i hi hne => (h.equalInv idx i hi hne).mono hse
    levelEqsInv := hLevEqs }

/-- Unconditional proof of `LevelEqSpec W` (reusing `hashMap_get_spec`, `hashMap_insert_spec`,
and `Leap.Refinement.Levels.equivalent_sound`). -/
theorem level_eq_spec (W : EvalWorld) : LevelEqSpec W := by
  intro en a b hen ha hb res en' hrun
  unfold Kernel.nbe.Engine.level_eq at hrun
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte] at hrun
    rcases Prod.mk.inj (Result.ok_injective hrun) with ⟨rfl, rfl⟩
    exact ⟨⟨hen, EngineExtends.refl en⟩, fun _ _ _ _ _ hu₁ hu₂ => UnivDenotes.functional hu₁ hu₂⟩
  · simp only [hab, ↓reduceIte, lift, bind_ok] at hrun
    set lo := core.cmp.impls.OrdU32.min a b
    set hi := core.cmp.impls.OrdU32.max a b
    have hget := hashMap_get_spec
      (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Kernel.Pair.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash)
      Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      eqSpec_pair_u32 en.s.level_eqs (lo, hi)
    have hborrow : Kernel.core.borrow.Borrow.Blanket (U32 × U32) = ⟨fun x => Result.ok x⟩ := rfl
    rw [hborrow] at hrun
    obtain ⟨o, ho, h1⟩ := bind_eq_ok hrun
    rw [hget] at ho
    have hoeq := Result.ok_injective ho
    have hminmax : (lo = a ∧ hi = b) ∨ (lo = b ∧ hi = a) := by
      simp only [lo, hi, core.cmp.impls.OrdU32.min, core.cmp.impls.OrdU32.max]
      by_cases hlt : b < a
      · right; simp [hlt]
      · left; simp [hlt]
    cases o with
    | some r =>
      rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, rfl⟩
      refine ⟨⟨hen, EngineExtends.refl en⟩, fun hr ps' hnd' u₁ u₂ hu₁ hu₂ => ?_⟩
      subst hr
      have hmem := mem_entries_of_lookup hoeq
      have hinv := (hen.1.store.levelEqsInv (lo, hi) true hmem).2.2 rfl ps' hnd'
      rcases hminmax with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact hinv u₁ u₂ (hlo.symm ▸ hu₁) (hhi.symm ▸ hu₂)
      · exact (hinv u₂ u₁ (hlo.symm ▸ hu₂) (hhi.symm ▸ hu₁)).symm
    | none =>
      obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
      obtain ⟨⟨prev, hm⟩, hins, h3⟩ := bind_eq_ok h2
      rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
      obtain ⟨_, hlookSame, hlookOther⟩ := hashMap_insert_spec
        (Kernel.Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
        (Kernel.Pair.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash)
        Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        eqSpec_pair_u32 en.s.level_eqs hm (lo, hi) r prev hins
      have hrSound : r = true →
          ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
            UnivDenotes (arenaCell en.s.u.levels) ps' hnd' a u₁ →
            UnivDenotes (arenaCell en.s.u.levels) ps' hnd' b u₂ → u₁ = u₂ := by
        intro hrt ps' hnd' u₁ u₂ hu₁ hu₂
        subst hrt
        exact equivalent_sound hen.1.store.uLevelsWF.mem hu₁ hu₂ hr
      have hLevEqsInv' : HashMapInv hm fun p b =>
          p.1.val < arenaLen en.s.u.levels ∧ p.2.val < arenaLen en.s.u.levels ∧
          (b = true → ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
            UnivDenotes (arenaCell en.s.u.levels) ps' hnd' p.1 u₁ →
            UnivDenotes (arenaCell en.s.u.levels) ps' hnd' p.2 u₂ → u₁ = u₂) := by
        intro p bv hmem
        have hlk := lookup_of_mem_entries hmem
        by_cases hp : p = (lo, hi)
        · subst hp
          rw [hlookSame, Option.some.injEq] at hlk
          rcases hminmax with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · refine ⟨hlo ▸ ha, hhi ▸ hb, fun hbv ps' hnd' u₁ u₂ hu₁ hu₂ =>
              hrSound (hlk.trans hbv) ps' hnd' u₁ u₂ (hlo ▸ hu₁) (hhi ▸ hu₂)⟩
          · refine ⟨hlo ▸ hb, hhi ▸ ha, fun hbv ps' hnd' u₁ u₂ hu₁ hu₂ =>
              (hrSound (hlk.trans hbv) ps' hnd' u₂ u₁ (hhi ▸ hu₂) (hlo ▸ hu₁)).symm⟩
        · rw [hlookOther p hp] at hlk
          exact hen.1.store.levelEqsInv p bv (mem_entries_of_lookup hlk)
      have hSame : SameCoreArenas en.s { en.s with level_eqs := hm } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hCore' := hSame.storeCore hen.1.store.toStoreCore hen.1.store.scopesInv
      have hCaches' := hSame.cachesInv_sameCaches hen.1.store.toCachesInv
        rfl rfl rfl rfl rfl rfl rfl rfl
        (fun i hi hne => ⟨(hen.1.store.inferInv i hi hne).2.1, fun _ _ h => h⟩)
        (fun i hi hne =>
          let ⟨_, _, _, _, _, hreg, _⟩ := hen.1.store.constInferInv i hi hne
          ⟨hreg, fun _ _ h => h⟩)
        hLevEqsInv'
      have hSlice' := hSame.sliceStore hen.2.1
      refine ⟨⟨⟨{ hen.1 with store := ⟨hCore', hCaches'⟩ }, hSlice', hen.2.2⟩,
        { EngineExtends.refl en with storeExt := hSame.toStoreExtends }⟩, hrSound⟩

/-- Unconditional proof of `CheckConstantSpec W` by unfolding `nbe.Engine.check_constant`. -/
theorem check_constant_spec (W : EvalWorld) : CheckConstantSpec W := by
  intro en cname lsIdx hen hls hres r en' hrun
  unfold Kernel.nbe.Engine.check_constant at hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨rDecl, hdecl, h1⟩ := bind_eq_ok hrun
  unfold Kernel.nbe.View.decl at hdecl
  obtain ⟨rGet, hget, hdecl'⟩ := bind_eq_ok hdecl
  cases rGet with
  | Err e =>
    obtain ⟨e1, _, hdecl''⟩ := bind_eq_ok hdecl'
    have := Result.ok_injective hdecl''; subst this
    rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, rfl⟩
    exact ⟨⟨hen, EngineExtends.refl en⟩, fun h => by cases h⟩
  | Ok val =>
    have := Result.ok_injective hdecl'; subst this
    obtain ⟨sl, hsl, h2⟩ := bind_eq_ok h1
    unfold Kernel.nbe.View.levels at hsl
    simp only [lift, bind_ok] at hsl
    have hslVal : sl = en.s.lists.val[lsIdx.val]'hls := by
      have hidx := vec_index_val hsl
      simpa [U32.cast_Usize_val_eq] using hidx.2
    -- Every branch leaves `en` unchanged; `Ok ()` only exits after checking arity!
    by_cases harity : alloc.vec.Vec.len val.params != Slice.len sl
    · simp only [harity, ↓reduceIte] at h2
      obtain ⟨_, _, h2a⟩ := bind_eq_ok h2
      obtain ⟨_, _, h2b⟩ := bind_eq_ok h2a
      obtain ⟨_, _, h2c⟩ := bind_eq_ok h2b
      rcases Prod.mk.inj (Result.ok_injective h2c) with ⟨rfl, rfl⟩
      exact ⟨⟨hen, EngineExtends.refl en⟩, fun h => by cases h⟩
    · simp only [harity, Bool.false_eq_true, ↓reduceIte] at h2
      have hlenEq : val.params.val.length = sl.val.length := by
        have heq : alloc.vec.Vec.len val.params = Slice.len sl := by
          by_contra hne; exact harity (by simp [bne, hne])
        simpa [alloc.vec.Vec.len, Slice.len] using congrArg UScalar.val heq
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hs1_en : ∀ p, s1 = Sum.inr p → p.1 ≠ .Ok () ∧ p.2 = en := by
        intro p hp; subst hp
        by_cases hu : val.unsafe_ = true
        · simp only [hu, ↓reduceIte] at hs1
          by_cases heu : en.unsafe_ = true
          · simp only [heu, ↓reduceIte] at hs1; cases Result.ok_injective hs1
          · simp only [heu] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            have := Sum.inr.inj (Result.ok_injective hs1); subst this
            exact ⟨(by intro h; cases h), rfl⟩
        · simp only [hu] at hs1; cases Result.ok_injective hs1
      cases s1 with
      | inr p =>
        obtain ⟨hne, hpe⟩ := hs1_en p rfl
        have hpEq := Result.ok_injective h3
        rcases p with ⟨pr, pen⟩
        rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
        dsimp only at hpe; subst hpe
        exact ⟨⟨hen, EngineExtends.refl pen⟩, fun h => (hne h).elim⟩
      | inl _ =>
        have hunsSafe : val.unsafe_ = true → en.unsafe_ = true := by
          intro hu
          by_contra heu
          simp only [hu, ↓reduceIte, heu] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
        obtain ⟨s2, hs2, h4⟩ := bind_eq_ok h3
        have hs2_en : ∀ p, s2 = Sum.inr p → p.1 ≠ .Ok () ∧ p.2 = en := by
          intro p hp; subst hp
          by_cases hp1 : val.partial = true
          · simp only [hp1, ↓reduceIte] at hs2
            by_cases heu : en.unsafe_ = true
            · simp only [heu, ↓reduceIte] at hs2; cases Result.ok_injective hs2
            · simp only [heu] at hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              have := Sum.inr.inj (Result.ok_injective hs2); subst this
              exact ⟨(by intro h; cases h), rfl⟩
          · simp only [hp1] at hs2; cases Result.ok_injective hs2
        cases s2 with
        | inr p =>
          obtain ⟨hne, hpe⟩ := hs2_en p rfl
          have hpEq := Result.ok_injective h4
          rcases p with ⟨pr, pen⟩
          rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
          dsimp only at hpe; subst hpe
          exact ⟨⟨hen, EngineExtends.refl pen⟩, fun h => (hne h).elim⟩
        | inl _ =>
          have hparSafe : val.partial = true → en.unsafe_ = true := by
            intro hp1
            by_contra heu
            simp only [hp1, ↓reduceIte, heu] at hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
          obtain ⟨_, _, h5⟩ := bind_eq_ok h4
          obtain ⟨_, _, h6⟩ := bind_eq_ok h5
          obtain ⟨⟨b, _⟩, _, h7⟩ := bind_eq_ok h6
          cases b with
          | true =>
            obtain ⟨_, _, h7⟩ := bind_eq_ok h7
            obtain ⟨_, _, h7⟩ := bind_eq_ok h7
            obtain ⟨_, _, h7⟩ := bind_eq_ok h7
            obtain ⟨_, _, h7⟩ := bind_eq_ok h7
            obtain ⟨_, _, h7⟩ := bind_eq_ok h7
            obtain ⟨_, _, h7⟩ := bind_eq_ok h7
            rcases Prod.mk.inj (Result.ok_injective h7) with ⟨rfl, rfl⟩
            exact ⟨⟨hen, EngineExtends.refl en⟩, fun h => by cases h⟩
          | false =>
            rcases Prod.mk.inj (Result.ok_injective h7) with ⟨rfl, rfl⟩
            refine ⟨⟨hen, EngineExtends.refl en⟩, fun _ => ?_⟩
            obtain ⟨occ, hocc⟩ := hres ⟨val, hget⟩
            obtain ⟨hvalP, _, _⟩ := hen.2.2.2 cname val occ hget hocc
            have hunsW : W.unsafe_ = false → val.unsafe_ = false := fun hw => by
              cases hv : val.unsafe_
              · rfl
              · have := hen.1.unsafeEq.symm.trans (hunsSafe hv); rw [hw] at this; cases this
            have hparW : W.unsafe_ = false → val.partial = false := fun hw => by
              cases hv : val.partial
              · rfl
              · have := hen.1.unsafeEq.symm.trans (hparSafe hv); rw [hw] at this; cases this
            obtain ⟨rc, hnd, ty₀, u, hco, _, _, hinst⟩ :=
              hen.1.declSound cname val occ hget hocc hunsW hparW
            obtain ⟨t, ht, _⟩ := hinst [] (by simp [hvalP])
            have hslNil : (en.s.lists.val[lsIdx.val]'hls).val = [] := by
              rw [← hslVal, List.eq_nil_iff_length_eq_zero, ← hlenEq, hvalP]; rfl
            exact ⟨occ, rc, [], t, hocc, hco, ⟨hls, by rw [hslNil]; exact .nil⟩, ht⟩

/-- Unconditional proof of `SubstRootSpec W` by unfolding `nbe.Engine.subst_root` and
`nbe.View.identity_levels` on empty monomorphic parameter lists. -/
theorem subst_root_spec (W : EvalWorld) : SubstRootSpec W := by
  intro en cname lsIdx hen hls0 hres r en' hrun
  subst hls0
  unfold Kernel.nbe.Engine.subst_root at hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨rDecl, hdecl, h1⟩ := bind_eq_ok hrun
  unfold Kernel.nbe.View.decl at hdecl
  obtain ⟨rGet, hget, hdecl'⟩ := bind_eq_ok hdecl
  cases rGet with
  | Err e =>
    obtain ⟨e1, _, hdecl''⟩ := bind_eq_ok hdecl'
    have := Result.ok_injective hdecl''; subst this
    rcases Prod.mk.inj (Result.ok_injective h1) with ⟨rfl, rfl⟩
    exact ⟨⟨hen, EngineExtends.refl en⟩, trivial⟩
  | Ok val =>
    have := Result.ok_injective hdecl'; subst this
    obtain ⟨occ, hocc⟩ := hres ⟨val, hget⟩
    obtain ⟨hvalP, _, _⟩ := hen.2.2.2 cname val occ hget hocc
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have htrue : b = true := by
      unfold Kernel.nbe.View.identity_levels at hb
      obtain ⟨sl, hsl, hb1⟩ := bind_eq_ok hb
      unfold Kernel.nbe.View.levels at hsl
      simp only [lift, bind_ok] at hsl
      obtain ⟨h0, hlist0⟩ := hen.1.store.listsNonEmpty
      have hslVal : sl.val = [] := by
        have hidx := vec_index_val hsl
        have heq : sl = en.s.lists.val[0]'h0 := by simpa [U32.cast_Usize_val_eq] using hidx.2
        rw [heq]; exact hlist0
      have hlen1 : (Slice.len (alloc.vec.Vec.deref val.params)).val = 0 := by
        simpa [Slice.len, alloc.vec.Vec.deref] using congrArg List.length hvalP
      have hlen2 : (Slice.len sl).val = 0 := by
        simpa [Slice.len] using congrArg List.length hslVal
      have heqLen : Slice.len (alloc.vec.Vec.deref val.params) = Slice.len sl :=
        UScalar.eq_of_val_eq (hlen1.trans hlen2.symm)
      simp only [heqLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hb1
      obtain ⟨it1, hit1, hb2⟩ := bind_eq_ok hb1
      obtain ⟨zipIt, hzip, hb3⟩ := bind_eq_ok hb2
      obtain ⟨sRes, hsRes, hb4⟩ := bind_eq_ok hb3
      have hit1Eq : it1 = { slice := alloc.vec.Vec.deref val.params, i := 0 } :=
        (Result.ok_injective hit1).symm
      rw [Kernel.nbe.View.identity_levels_loop.eq_def] at hsRes
      obtain ⟨⟨o, _⟩, hnext, hsRes'⟩ := bind_eq_ok hsRes
      have honone : o = none := by
        subst hit1Eq
        unfold core.iter.traits.iterator.Iterator.zip.trait_default at hzip
        obtain ⟨it2, hit2, hzip'⟩ := bind_eq_ok hzip
        have hzipEq := Result.ok_injective hzip'; subst hzipEq
        unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
        obtain ⟨⟨o1, _⟩, hn1, hnext'⟩ := bind_eq_ok hnext
        change core.slice.iter.IteratorSliceIter.next { slice := alloc.vec.Vec.deref val.params, i := 0 } = _ at hn1
        unfold core.slice.iter.IteratorSliceIter.next at hn1
        simp only [hlen1, Nat.not_lt_zero, ↓reduceDIte] at hn1
        have ho1 : o1 = none := (Prod.mk.inj (Result.ok_injective hn1)).1.symm
        subst ho1
        exact (Prod.mk.inj (Result.ok_injective hnext')).1.symm
      subst honone
      have hsInl := Result.ok_injective hsRes'; subst hsInl
      exact (Result.ok_injective hb4).symm
    subst htrue
    simp only [↓reduceIte] at h2
    rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, rfl⟩
    exact ⟨⟨hen, EngineExtends.refl en⟩, by unfold Kernel.nbe.ROOT ROOT_ENV; rfl⟩

/-- Unconditional proof of `EngineNewSpec W` by unfolding `nbe.Engine.new` and reusing
`KernelModel.Collections` (`HashMap.len`, `HashMap.entry`, `Entry.or_insert`). -/
theorem engine_new_spec (W : EvalWorld) : EngineNewSpec W := by
  intro t nodes «meta» env context store params unsafe_ partial_
    hStore hSlice hDecl hDecls hNodesWF hMetaWF_a hNodesB hMetaB
    hNodes hMeta hLevWF hSrcLev hNodesLev hMetaWF hParams hUnsafe hPartial en hrun
  unfold Kernel.nbe.Engine.new at hrun
  rcases hls : store.last_scope with ⟨lv, lb, lb1, lscope⟩
  rw [hls] at hrun
  obtain ⟨s1, hs1, h1⟩ := bind_eq_ok hrun
  obtain ⟨⟨nodes1, meta1, env2, ctx1, s2, scope1⟩, hscopeStep, h2⟩ := bind_eq_ok h1
  -- Analyze the scope resolution (`s1 = inr` fast hit on `last_scope`, or `s1 = inl` lookup/insert)
  have hScopeRes :
      nodes1 = nodes ∧ meta1 = «meta» ∧ env2 = env ∧
      StoreInv W s2 ∧ SliceStore W env s2 ∧ StoreExtends store s2 ∧
      scope1 ≠ 0#u32 ∧ scope1 ≠ ANY_SCOPE ∧
      ScopeMatches s2 scope1 W.ps W.unsafe_ W.partial_ := by
    cases s1 with
    | inr t1 =>
      have ht1 := Result.ok_injective hscopeStep; subst ht1
      -- Fast path: `lscope ≠ 0 ∧ lb = unsafe_ ∧ lb1 = partial_ ∧ lv = params`
      by_cases hsc0 : lscope != 0#u32
      · simp only [hsc0, ↓reduceIte] at hs1
        obtain ⟨s2v, hs2v, hs1'⟩ := bind_eq_ok hs1
        cases s2v with
        | inl _ => cases Result.ok_injective hs1'
        | inr t1' =>
          have := Sum.inr.inj (Result.ok_injective hs1'); subst this
          by_cases hbu : lb = unsafe_
          · simp only [hbu, ↓reduceIte] at hs2v
            obtain ⟨s3v, hs3v, hs2v'⟩ := bind_eq_ok hs2v
            cases s3v with
            | inl _ => cases Result.ok_injective hs2v'
            | inr t1'' =>
              have := Sum.inr.inj (Result.ok_injective hs2v'); subst this
              by_cases hbp : lb1 = partial_
              · simp only [hbp, ↓reduceIte] at hs3v
                obtain ⟨b2, hb2, hs3v'⟩ := bind_eq_ok hs3v
                rw [partialEqVec_u32_spec] at hb2
                have hb2Eq := Result.ok_injective hb2
                cases b2 with
                | false => cases Result.ok_injective hs3v'
                | true =>
                  have hlv : lv = params := of_decide_eq_true hb2Eq
                  have htEq := Sum.inr.inj (Result.ok_injective hs3v')
                  rcases Prod.mk.inj htEq with ⟨hN, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨hM, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨hE, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨_, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨hS, hSc⟩
                  subst hN hM hE hS hSc
                  have hne0 : lscope ≠ 0#u32 := by intro h; simp [h] at hsc0
                  have hmem : ((lv, lb, lb1), lscope) ∈ store.scopes.contents.entries := by
                    have h := hStore.scopesInv.2.2; rw [hls] at h; exact h hne0
                  have hbd := hStore.scopesInv.1 _ _ hmem
                  refine ⟨rfl, rfl, rfl, hStore, hSlice, StoreExtends.refl store,
                    hbd.1, hbd.2.1, ⟨lv, hlv ▸ hParams, ?_⟩⟩
                  rw [← hUnsafe, ← hPartial, ← hbu, ← hbp]; exact hmem
              · simp only [hbp, ↓reduceIte] at hs3v; cases Result.ok_injective hs3v
          · simp only [hbu, ↓reduceIte] at hs2v; cases Result.ok_injective hs2v
      · simp only [hsc0, Bool.false_eq_true, ↓reduceIte] at hs1; cases Result.ok_injective hs1
    | inl _ =>
      -- Slow path: `HashMap.len`, `nbe.id`, `next = i1 + 1`, `HashMap.entry`, `Entry.or_insert`
      obtain ⟨lenU, hlenU, ha1⟩ := bind_eq_ok hscopeStep
      obtain ⟨i1, hi1, ha2⟩ := bind_eq_ok ha1
      obtain ⟨next, hnext, ha3⟩ := bind_eq_ok ha2
      obtain ⟨v1, hv1, ha4⟩ := bind_eq_ok ha3
      obtain ⟨⟨ent, entry_back⟩, hent, ha5⟩ := bind_eq_ok ha4
      obtain ⟨⟨scope2, or_insert_back⟩, hor, ha6⟩ := bind_eq_ok ha5
      obtain ⟨v2, hv2, ha7⟩ := bind_eq_ok ha6
      obtain ⟨v3, hv3, ha8⟩ := bind_eq_ok ha7
      have hresEq := Result.ok_injective ha8
      rcases Prod.mk.inj hresEq with ⟨hN, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hM, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hE, hrest⟩
      rcases Prod.mk.inj hrest with ⟨_, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hS, hSc⟩
      subst hN hM hE hS hSc
      have hv1Eq : v1 = params := alloc.vec.Vec.ext v1 params (cloneVec_u32_val params v1 hv1)
      rw [hv1Eq] at hent
      have hv2Val : v2.val = [] := by
        have := Result.ok_injective hv2; subst this; rfl
      have hv3Eq : v3 = params := by
        unfold alloc.vec.Vec.extend_from_slice at hv3
        split at hv3
        · obtain ⟨s', hs', hv3'⟩ := bind_eq_ok hv3
          have hveq := Result.ok_injective hv3'; subst hveq
          have hlist : ∀ (l : List U32) (l' : { l' : List U32 // l'.length = l.length }),
              List.clone (liftFun1 core.clone.impls.CloneU32.clone) l = Result.ok l' → l'.val = l := by
            intro l; induction l with
            | nil => intro l' hl; have := Result.ok_injective hl; subst this; rfl
            | cons a tl ih =>
              intro l' hl; unfold List.clone at hl
              obtain ⟨tl', htl', hl1⟩ := bind_eq_ok hl
              obtain ⟨x, hx, hcons⟩ := bind_eq_ok hl1
              have hxa : x = a := (Result.ok_injective hx).symm
              have := Result.ok_injective hcons; subst this
              exact congrArg₂ List.cons hxa (ih tl' htl')
          apply alloc.vec.Vec.ext
          have h := hlist (alloc.vec.Vec.deref params).val s' hs'
          change (alloc.vec.Vec.from (v2.val ++ s'.val) _).val = params.val
          rw [alloc.vec.Vec.from_val, hv2Val, List.nil_append]
          simpa [alloc.vec.Vec.deref] using h
        · exact (vis_not_ok hv3).elim
      rw [hv3Eq]
      have hlenVal : lenU.val = store.scopes.contents.entries.length := by
        unfold std.collections.hash.map.HashMap.len at hlenU
        have := Result.ok_injective hlenU; subst this; rfl
      have hi1Val : i1.val = store.scopes.contents.entries.length ∧ i1.val < STUCK_U32.val := by
        unfold Kernel.nbe.id at hi1
        obtain ⟨rTry, hrTry, hi1'⟩ := bind_eq_ok hi1
        cases rTry with
        | Err _ => exact (vis_not_ok hi1').elim
        | Ok iTry =>
          obtain ⟨iSt, hiSt, hi1''⟩ := bind_eq_ok hi1'
          obtain ⟨_, hassert, hi1'''⟩ := bind_eq_ok hi1''
          have := Result.ok_injective hi1'''; subst this
          have hst : iSt = STUCK_U32 := by
            unfold Kernel.nbe.STUCK at hiSt; unfold STUCK_U32
            have := Result.ok_injective hiSt; subst this; rfl
          have hlt : iTry.val < STUCK_U32.val := by
            unfold massert at hassert
            split at hassert
            · next h => rw [hst] at h; exact h
            · exact (vis_not_ok hassert).elim
          have htry : iTry.val = lenU.val := by
            unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
              core.num.tryFromUScalar at hrTry
            split at hrTry
            · next hle =>
              have hiEq := core.result.Result.Ok.inj (Result.ok_injective hrTry); subst hiEq
              rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
              simp only [UScalar.max, UScalarTy.numBits] at hle ⊢
              omega
            · cases Result.ok_injective hrTry
          exact ⟨htry.trans hlenVal, hlt⟩
      have hnextVal : next.val = store.scopes.contents.entries.length + 1 := by
        have hstV : STUCK_U32.val = 4294967294 := rfl
        have h1V : (1#u32).val = 1 := rfl
        have hmaxV : UScalar.max .U32 = 4294967295 := by
          simp [U32.max, U32.numBits, UScalarTy.numBits]
        have hsp := UScalar.add_spec (ty := .U32) (x := i1) (y := 1#u32) (by omega)
        rw [hnext] at hsp
        simp only [WP.spec_ok] at hsp
        omega
      have hnextNe0 : next ≠ 0#u32 := by
        intro h; have h0 : (0#u32).val = 0 := rfl; have := congrArg UScalar.val h; omega
      have hnextNeAny : next ≠ ANY_SCOPE := by
        intro h; have := congrArg UScalar.val h
        have h1 : STUCK_U32.val = 4294967294 := rfl
        have h2 : ANY_SCOPE.val = 4294967295 := rfl
        omega
      -- Unfold `HashMap.entry` + `Entry.or_insert`
      unfold std.collections.hash.map.HashMap.entry at hent
      rw [KernelModel.search_identity _ eqSpec_scope_key, bind_ok] at hent
      split at hent
      · next stored oldStamp hf =>
        rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
        unfold std.collections.hash.map.Entry.or_insert at hor
        rcases Prod.mk.inj (Result.ok_injective hor) with ⟨hScEq, rfl⟩
        subst hScEq
        have hmemOld : (stored, oldStamp) ∈ store.scopes.contents.entries :=
          List.mem_of_find?_eq_some hf
        have hstEq : stored = (params, unsafe_, partial_) := by
          simpa using List.find?_some hf
        subst hstEq
        -- `updateValue` at `(stored, oldStamp)` with `oldStamp` leaves `entries` identical!
        have hentriesEq :
            (KernelModel.updateValue store.scopes.contents (params, unsafe_, partial_) oldStamp).entries =
            store.scopes.contents.entries := by
          classical
          unfold KernelModel.updateValue
          dsimp only
          have hmap : ∀ (xs : List _),
              (∀ p ∈ xs, p.1 = (params, unsafe_, partial_) → p.2 = oldStamp) →
              xs.map (fun p => (p.1, if p.1 = (params, unsafe_, partial_) then oldStamp else p.2)) = xs := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons a tl ih =>
              intro hall
              rcases a with ⟨ak, av⟩
              simp only [List.map_cons]
              have ha := hall (ak, av) (List.mem_cons_self ..)
              have htl := ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
              rw [htl]
              by_cases he : ak = (params, unsafe_, partial_)
              · have hav : av = oldStamp := ha he; simp [he, hav]
              · simp [he]
          convert hmap _ (fun p hp heq => by
            rcases p with ⟨pk, pv⟩; dsimp at heq ⊢; subst heq
            exact Option.some.inj ((lookup_of_mem_entries hp).symm.trans (lookup_of_mem_entries hmemOld)))
        dsimp only
        let s2' : Kernel.nbe.Store :=
          { store with
            scopes := { contents := KernelModel.updateValue store.scopes.contents (params, unsafe_, partial_) oldStamp,
                        sizeBound := by simpa [KernelModel.updateValue] using store.scopes.sizeBound },
            last_scope := (params, unsafe_, partial_, oldStamp) }
        have hSame : SameCoreArenas store s2' :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hbd := hStore.scopesInv.1 _ _ hmemOld
        have hScopes' : ScopesInv s2' := by
          refine ⟨fun k st hmem => ?_, fun k₁ k₂ st h1 h2 => ?_, fun _ => ?_⟩
          · dsimp only [s2'] at hmem ⊢; rw [hentriesEq] at hmem ⊢; exact hStore.scopesInv.1 k st hmem
          · dsimp only [s2'] at h1 h2; rw [hentriesEq] at h1 h2; exact hStore.scopesInv.2.1 k₁ k₂ st h1 h2
          · dsimp only [s2']; rw [hentriesEq]; exact hmemOld
        have hCore' := hSame.storeCore hStore.toStoreCore hScopes'
        have hCaches' := hSame.cachesInv_sameCaches hStore.toCachesInv
          rfl rfl rfl rfl rfl rfl rfl rfl
          (fun i hi hne => ⟨fun h1 h2 => by
              dsimp only [s2']; rw [hentriesEq]; exact (hStore.inferInv i hi hne).2.1 h1 h2,
            fun W' _ hsc => by
              rcases hsc with h | ⟨h1, h2, pv, hpv, hmem⟩
              · exact Or.inl h
              · dsimp only [s2'] at hmem; rw [hentriesEq] at hmem; exact Or.inr ⟨h1, h2, pv, hpv, hmem⟩⟩)
          (fun i hi hne => ⟨fun h1 => by
              let ⟨_, _, _, _, _, hreg, _⟩ := hStore.constInferInv i hi hne
              dsimp only [s2']; rw [hentriesEq]; exact hreg h1,
            fun W' _ ⟨h1, pv, hpv, hmem⟩ => by
              dsimp only [s2'] at hmem; rw [hentriesEq] at hmem; exact ⟨h1, pv, hpv, hmem⟩⟩)
          hStore.levelEqsInv
        exact ⟨rfl, rfl, rfl, ⟨hCore', hCaches'⟩, hSame.sliceStore hSlice, hSame.toStoreExtends,
          hbd.1, hbd.2.1, ⟨params, hParams, by
            dsimp only [s2']; rw [hentriesEq]; exact hUnsafe ▸ hPartial ▸ hmemOld⟩⟩
      · next hf =>
        split at hent
        · next hsz =>
          rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
          unfold std.collections.hash.map.Entry.or_insert at hor
          rcases Prod.mk.inj (Result.ok_injective hor) with ⟨hScEq, rfl⟩
          dsimp only
          rw [← hScEq]
          set newKey := (params, unsafe_, partial_)
          have hNotMem : ∀ p ∈ store.scopes.contents.entries, p.1 ≠ newKey := fun p hp heq => by
            have := List.find?_eq_none.mp hf p hp
            exact this (by simp [heq])
          have herase : (store.scopes.contents.erase newKey).entries = store.scopes.contents.entries := by
            unfold KernelModel.FiniteMap.erase
            exact List.filter_eq_self.mpr fun p hp => by simp [hNotMem p hp]
          have hEntriesNew : (store.scopes.contents.put newKey next).entries =
              (newKey, next) :: store.scopes.contents.entries := by
            change (newKey, next) :: (store.scopes.contents.erase newKey).entries = _
            rw [herase]
          have hLenNew : (store.scopes.contents.put newKey next).entries.length =
              store.scopes.contents.entries.length + 1 := by
            rw [hEntriesNew, List.length_cons]
          have hOldNotNext : ∀ st, (∃ k, (k, st) ∈ store.scopes.contents.entries) → st ≠ next := by
            intro st ⟨k, hk⟩ heq
            have := (hStore.scopesInv.1 k st hk).2.2; rw [heq] at this; omega
          let s2' : Kernel.nbe.Store :=
            { store with
              scopes := { contents := store.scopes.contents.put newKey next,
                          sizeBound := by rw [hLenNew]; omega },
              last_scope := (params, unsafe_, partial_, next) }
          have hSame : SameCoreArenas store s2' :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hScopes' : ScopesInv s2' := by
            refine ⟨fun k st hmem => ?_, fun k₁ k₂ st h1 h2 => ?_, fun _ => ?_⟩
            · dsimp only [s2'] at hmem ⊢; rw [hEntriesNew] at hmem; rw [hLenNew]
              rcases List.mem_cons.mp hmem with hhead | htail
              · rcases Prod.mk.inj hhead with ⟨_, rfl⟩
                exact ⟨hnextNe0, hnextNeAny, by omega⟩
              · obtain ⟨a, b, c⟩ := hStore.scopesInv.1 k st htail
                exact ⟨a, b, by omega⟩
            · dsimp only [s2'] at h1 h2; rw [hEntriesNew] at h1 h2
              rcases List.mem_cons.mp h1 with h1h | h1t <;> rcases List.mem_cons.mp h2 with h2h | h2t
              · rcases Prod.mk.inj h1h with ⟨rfl, _⟩; rcases Prod.mk.inj h2h with ⟨rfl, _⟩
                exact ⟨rfl, rfl, rfl⟩
              · rcases Prod.mk.inj h1h with ⟨_, hst⟩
                have hle := (hStore.scopesInv.1 k₂ st h2t).2.2; rw [hst] at hle; omega
              · rcases Prod.mk.inj h2h with ⟨_, hst⟩
                have hle := (hStore.scopesInv.1 k₁ st h1t).2.2; rw [hst] at hle; omega
              · exact hStore.scopesInv.2.1 k₁ k₂ st h1t h2t
            · dsimp only [s2']; rw [hEntriesNew]; exact List.mem_cons_self ..
          have hCore' := hSame.storeCore hStore.toStoreCore hScopes'
          have hCaches' := hSame.cachesInv_sameCaches hStore.toCachesInv
            rfl rfl rfl rfl rfl rfl rfl rfl
            (fun i hi hne => ⟨fun h1 h2 => by
                obtain ⟨k, hk⟩ := (hStore.inferInv i hi hne).2.1 h1 h2
                exact ⟨k, by dsimp only [s2']; rw [hEntriesNew]; exact List.mem_cons_of_mem _ hk⟩,
              fun W' _ hsc => by
                rcases hsc with h | ⟨h1, h2, pv, hpv, hmem⟩
                · exact Or.inl h
                · dsimp only [s2'] at hmem; rw [hEntriesNew] at hmem
                  rcases List.mem_cons.mp hmem with hhead | htail
                  · exact (hOldNotNext _ ((hStore.inferInv i hi hne).2.1 h1 h2) (Prod.mk.inj hhead).2).elim
                  · exact Or.inr ⟨h1, h2, pv, hpv, htail⟩⟩)
            (fun i hi hne => ⟨fun h1 => by
                let ⟨_, _, _, _, _, hreg, _⟩ := hStore.constInferInv i hi hne
                obtain ⟨k, hk⟩ := hreg h1
                exact ⟨k, by dsimp only [s2']; rw [hEntriesNew]; exact List.mem_cons_of_mem _ hk⟩,
              fun W' _ ⟨h1, pv, hpv, hmem⟩ => by
                let ⟨_, _, _, _, _, hreg, _⟩ := hStore.constInferInv i hi hne
                dsimp only [s2'] at hmem; rw [hEntriesNew] at hmem
                rcases List.mem_cons.mp hmem with hhead | htail
                · exact (hOldNotNext _ (hreg h1) (Prod.mk.inj hhead).2).elim
                · exact ⟨h1, pv, hpv, htail⟩⟩)
            hStore.levelEqsInv
          exact ⟨rfl, rfl, rfl, ⟨hCore', hCaches'⟩, hSame.sliceStore hSlice, hSame.toStoreExtends,
            hnextNe0, hnextNeAny, ⟨params, hParams, by
              dsimp only [s2']; rw [hEntriesNew]; exact hUnsafe ▸ hPartial ▸ List.mem_cons_self ..⟩⟩
        · exact (vis_not_ok hent).elim
  obtain ⟨hn1, hm1, he1, hStore2, hSlice2, hse2, hscNe0, hscNeAny, hscMatch⟩ := hScopeRes
  subst hn1 hm1 he1
  obtain ⟨known, _, h3⟩ := bind_eq_ok h2
  obtain ⟨s3, hs3, h3'⟩ := bind_eq_ok h3
  obtain ⟨s4, hs4, h4⟩ := bind_eq_ok h3'
  obtain ⟨s5, hs5, h4'⟩ := bind_eq_ok h4
  obtain ⟨s6, hs6, h5⟩ := bind_eq_ok h4'
  obtain ⟨adm, _, h6⟩ := bind_eq_ok h5
  obtain ⟨t1, _, h7⟩ := bind_eq_ok h6
  obtain ⟨b2, _, h8⟩ := bind_eq_ok h7
  have henEq := Result.ok_injective h8; subst henEq
  have hNodesAgree : ∀ i, i < s4.val.length → s4.val[i]? = W.nodes i := by
    unfold core.option.Option.map_or at hs4
    cases nodes1 with
    | none =>
      have := Result.ok_injective hs4; subst this
      have := Result.ok_injective hs3; subst this
      intro i hi; change i < 0 at hi; omega
    | some b =>
      unfold Kernel.nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BaseNodeShared2SliceNode at hs4
      unfold Kernel.nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BaseNodeShared2SliceNode.call_once
        Kernel.storage.Base.contiguous at hs4
      have := Result.ok_injective hs4; subst this
      simpa [alloc.vec.Vec.deref] using (hNodesB b rfl).2
  have hMetaAgree : ∀ i, i < s6.val.length → s6.val[i]? = W.meta i := by
    unfold core.option.Option.map_or at hs6
    cases meta1 with
    | none =>
      have := Result.ok_injective hs6; subst this
      have := Result.ok_injective hs5; subst this
      intro i hi; change i < 0 at hi; omega
    | some b =>
      unfold Kernel.nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1BaseMetaShared2SliceMeta at hs6
      unfold Kernel.nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1BaseMetaShared2SliceMeta.call_once
        Kernel.storage.Base.contiguous at hs6
      have := Result.ok_injective hs6; subst this
      simpa [alloc.vec.Vec.deref] using (hMetaB b rfl).2
  refine ⟨⟨{
    store := hStore2
    declSound := hDecl
    nodesArenaWF := hNodesWF
    nodesAgree := hNodesAgree
    arenaNodesAgree := hNodes
    metaArenaWF := hMetaWF_a
    metaAgree := hMetaAgree
    arenaMetaAgree := hMeta
    srcLevelsWF := hLevWF
    srcLevelsAgree := hSrcLev
    nodesLevelsWF := hNodesLev
    metaWF := hMetaWF
    paramsEq := hParams
    unsafeEq := hUnsafe
    scopeValid := ⟨hscNe0, hscNeAny, hscMatch⟩
    noTrial := by unfold Kernel.nbe.NONE NONE_U32; rfl
    noLocals := rfl
  }, hSlice2, hDecls⟩, hse2, rfl, rfl, rfl⟩

/-! ### 5. View / Engine Structural Helpers and `OutsideHelpers` -/

abbrev MutualContract (W : EvalWorld) : Prop :=
  StepOneContract W Kernel.nbe.reduction.Engine.scoped_whnf.mutual

private theorem MutualContract.evalSpec {W} (h : MutualContract W) :
    EvalSpec W Kernel.nbe.Engine.eval := proj_eval_mutual ▸ h.eval

private theorem MutualContract.whnfSpec {W} (h : MutualContract W) :
    WhnfSpec W Kernel.nbe.Engine.whnf := proj_whnf_mutual ▸ h.whnf

private theorem MutualContract.inferSpec {W} (h : MutualContract W) :
    InferSpec W Kernel.nbe.Engine.infer := proj_infer_mutual ▸ h.infer

private theorem MutualContract.convTypesSpec {W} (h : MutualContract W) :
    ConvTypesSpec W Kernel.nbe.Engine.conv_types := proj_conv_types_mutual ▸ h.conv_types

private theorem MutualContract.sourceSortLevelSpec {W} (h : MutualContract W) :
    SourceSortLevelSpec W Kernel.nbe.Engine.source_sort_level := proj_source_sort_level_mutual ▸ h.source_sort_level

private theorem MutualContract.sortLevelSpec {W} (h : MutualContract W) :
    SortLevelSpec W Kernel.nbe.Engine.sort_level := proj_sort_level_mutual ▸ h.sort_level

private theorem MutualContract.piApplySpec {W} (h : MutualContract W) :
    PiApplySpec W Kernel.nbe.Engine.pi_apply := proj_pi_apply_mutual ▸ h.pi_apply

private theorem MutualContract.instantiateSpec {W} (h : MutualContract W) :
    InstantiateSpec W Kernel.nbe.Engine.instantiate := proj_instantiate_mutual ▸ h.instantiate

private theorem MutualContract.lamDomainSpec {W} (h : MutualContract W) :
    LamDomainSpec W Kernel.nbe.Engine.lam_domain := proj_lam_domain_mutual ▸ h.lam_domain

private theorem EngineExtends.toAnyD {e₁ e₂ : Kernel.nbe.Engine} (h : EngineExtends e₁ e₂) :
    EngineExtendsAnyD e₁ e₂ :=
  { tEq := h.tEq, nodesEq := h.nodesEq, metaEq := h.metaEq, envEq := h.envEq,
    paramsEq := h.paramsEq, unsafeEq := h.unsafeEq, scopeEq := h.scopeEq,
    depthEq := h.depthEq, depthLimitEq := h.depthLimitEq, firstTrialEq := h.firstTrialEq,
    localsEq := h.localsEq, storeExt := h.storeExt }

private theorem EngineExtendsAnyD.refl (en : Kernel.nbe.Engine) : EngineExtendsAnyD en en :=
  (EngineExtends.refl en).toAnyD

private theorem EngineExtendsAnyD.withD_right {e₁ e₂ : Kernel.nbe.Engine}
    (h : EngineExtendsAnyD e₁ e₂) : EngineExtends e₁ { e₂ with d := e₁.d } :=
  { tEq := h.tEq, nodesEq := h.nodesEq, metaEq := h.metaEq, envEq := h.envEq,
    paramsEq := h.paramsEq, unsafeEq := h.unsafeEq, scopeEq := h.scopeEq, dEq := rfl,
    depthEq := h.depthEq, depthLimitEq := h.depthLimitEq, firstTrialEq := h.firstTrialEq,
    localsEq := h.localsEq, storeExt := h.storeExt }

private theorem EngineExtendsAnyD.withD_left {e₁ e₂ : Kernel.nbe.Engine} {d' : U32}
    (h : EngineExtendsAnyD { e₁ with d := d' } e₂) : EngineExtendsAnyD e₁ e₂ :=
  { tEq := h.tEq, nodesEq := h.nodesEq, metaEq := h.metaEq, envEq := h.envEq,
    paramsEq := h.paramsEq, unsafeEq := h.unsafeEq, scopeEq := h.scopeEq,
    depthEq := h.depthEq, depthLimitEq := h.depthLimitEq, firstTrialEq := h.firstTrialEq,
    localsEq := h.localsEq, storeExt := h.storeExt }

private theorem PreservesEngine.toAnyD {W : EvalWorld} {e₁ e₂ : Kernel.nbe.Engine}
    (h : PreservesEngine W e₁ e₂) : PreservesEngineAnyD W e₁ e₂ :=
  ⟨h.1, h.2.toAnyD⟩

private theorem PreservesEngine.trans {W : EvalWorld} {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁₂ : PreservesEngine W e₁ e₂) (h₂₃ : PreservesEngine W e₂ e₃) :
    PreservesEngine W e₁ e₃ :=
  ⟨h₂₃.1, h₁₂.2.trans h₂₃.2⟩

private theorem EngineExtendsAnyD.trans {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁₂ : EngineExtendsAnyD e₁ e₂) (h₂₃ : EngineExtendsAnyD e₂ e₃) :
    EngineExtendsAnyD e₁ e₃ :=
  { tEq := h₂₃.tEq.trans h₁₂.tEq, nodesEq := h₂₃.nodesEq.trans h₁₂.nodesEq,
    metaEq := h₂₃.metaEq.trans h₁₂.metaEq, envEq := h₂₃.envEq.trans h₁₂.envEq,
    paramsEq := h₂₃.paramsEq.trans h₁₂.paramsEq, unsafeEq := h₂₃.unsafeEq.trans h₁₂.unsafeEq,
    scopeEq := h₂₃.scopeEq.trans h₁₂.scopeEq, depthEq := h₂₃.depthEq.trans h₁₂.depthEq,
    depthLimitEq := h₂₃.depthLimitEq.trans h₁₂.depthLimitEq,
    firstTrialEq := h₂₃.firstTrialEq.trans h₁₂.firstTrialEq,
    localsEq := h₂₃.localsEq.trans h₁₂.localsEq,
    storeExt := h₁₂.storeExt.trans h₂₃.storeExt }

private theorem PreservesEngineAnyD.trans {W : EvalWorld} {e₁ e₂ e₃ : Kernel.nbe.Engine}
    (h₁₂ : PreservesEngineAnyD W e₁ e₂) (h₂₃ : PreservesEngineAnyD W e₂ e₃) :
    PreservesEngineAnyD W e₁ e₃ :=
  ⟨h₂₃.1, h₁₂.2.trans h₂₃.2⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hhd _ ih => exact .cons hhd ih

private theorem EnvDenotes.ofRoot {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s) :
    EnvDenotes s ROOT_ENV 0 NONE_U32 (fun _ => none) := by
  obtain ⟨h0, hpar, _, hlen, hsub, hfs, hbase, hpr⟩ := hCore.envsNonEmpty
  have h1 := EnvDenotes.root (s := s) (id := ROOT_ENV) h0 hpar hlen hfs hbase hpr
  simpa [ROOT_ENV, hsub] using h1

/-- Every entry bound in `envId` is a fresh neutral variable with empty spine. -/
private def EnvAllVars (s : Kernel.nbe.Store) (envId : U32) : Prop :=
  ∀ k sub get, EnvDenotes s envId k sub get →
    ∀ i u, get i = some u → ∃ lvl ty, slotVal s u = some (.Neutral (.Var lvl ty) 0#u32)

private theorem EnvAllVars.root {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s) :
    EnvAllVars s ROOT_ENV := by
  intro k sub get hden i u hgu
  obtain ⟨_, _, hgetEq⟩ := EnvDenotes.functional hden (EnvDenotes.ofRoot hCore)
  rw [hgetEq] at hgu; cases hgu

private theorem EnvAllVars.mono {W : EvalWorld} {s s' : Kernel.nbe.Store} {envId : U32}
    (hCore : StoreCore W s) (hse : StoreExtends s s') (heLt : envId.val < s.envs.val.length)
    (h : EnvAllVars s envId) : EnvAllVars s' envId := by
  intro k sub get hden i u hgu
  obtain ⟨k0, sub0, get0, hden0⟩ := hCore.acyclic.2.1 envId heLt
  obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional (hden0.mono hse) hden
  obtain ⟨lvl, ty, hsl⟩ := h k0 sub0 get0 hden0 i u (by rw [hgetEq]; exact hgu)
  exact ⟨lvl, ty, slotVal_mono hse hsl⟩

private theorem EnvAllVars.snoc_var {W : EvalWorld} {s : Kernel.nbe.Store}
    {envId envId' x lvl ty : U32} (hCore : StoreCore W s)
    (heLt : envId.val < s.envs.val.length)
    (h : EnvAllVars s envId)
    (hx : slotVal s x = some (.Neutral (.Var lvl ty) 0#u32))
    (hExt : ∀ k sub get, EnvDenotes s envId k sub get → EnvDenotes s envId' (k + 1) sub (extendGet get x)) :
    EnvAllVars s envId' := by
  intro k' sub' get' hden' i u hgu
  obtain ⟨k0, sub0, get0, hden0⟩ := hCore.acyclic.2.1 envId heLt
  obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional (hExt k0 sub0 get0 hden0) hden'
  rw [← hgetEq] at hgu
  cases i with
  | zero =>
    have : u = x := Option.some.inj hgu.symm; subst this
    exact ⟨lvl, ty, hx⟩
  | succ j =>
    exact h k0 sub0 get0 hden0 j u hgu

private theorem EnvAllVars.toStepOneEnvEntries {W : EvalWorld} {s : Kernel.nbe.Store} {envId e : U32}
    (h : EnvAllVars s envId) : StepOneEnvEntries W s envId e :=
  fun k sub get hden i u _ hgu => h k sub get hden i u hgu

private theorem root_env_entries {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s)
    (e : U32) : StepOneEnvEntries W s ROOT_ENV e :=
  (EnvAllVars.root hCore).toStepOneEnvEntries

theorem view_val_spec {en : Kernel.nbe.Engine} {v : Kernel.nbe.V} {vl : Kernel.nbe.Val}
    (h : Kernel.nbe.View.val (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) v = Result.ok vl) :
    v.val < en.s.vals.val.length ∧ slotVal en.s v = some vl := by
  unfold Kernel.nbe.View.val at h
  simp only [lift, bind_ok] at h
  obtain ⟨sl, hsl, hok⟩ := bind_eq_ok h
  have hvEq := Result.ok_injective hok; subst hvEq
  have hidx := vec_index_val hsl
  simp only [U32.cast_Usize_val_eq] at hidx
  refine ⟨hidx.1, ?_⟩
  simp [slotVal, hidx.1, hidx.2]

private theorem arena_index_val {α : Type} {a : Kernel.verified_arena.Arena α} {i : U32} {x : α}
    (hwf : InMemoryArenaWF a)
    (h : Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a (UScalar.cast .Usize i) = Result.ok x) :
    arenaCell a i.val = some x := by
  unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index at h
  simpa [U32.cast_Usize_val_eq] using arena_get h hwf

theorem view_node_spec {W : EvalWorld} {en : Kernel.nbe.Engine} (hen : EngineWF W en)
    {e : U32} {nd : Kernel.expr_ast.Node}
    (h : Kernel.nbe.View.node (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) e = Result.ok nd) :
    W.nodes e.val = some nd := by
  unfold Kernel.nbe.View.node at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  cases o with
  | some n =>
    have := Result.ok_injective h1; subst this
    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at ho
    have hgetOpt : en.nodes.val[e.val]? = some n := by
      simpa [U32.cast_Usize_val_eq] using Result.ok_injective ho
    have hlt : e.val < en.nodes.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetOpt
      cases hgetOpt
    have hget := hen.nodesAgree e.val hlt
    rw [← hget, hgetOpt]
  | none =>
    obtain ⟨sc, hsc, h2⟩ := bind_eq_ok h1
    have hscEq : sc = en.t.scope := (Result.ok_injective hsc).symm; subst hscEq
    rw [← hen.arenaNodesAgree e.val]
    exact arena_index_val hen.nodesArenaWF h2

theorem view_meta_spec {W : EvalWorld} {en : Kernel.nbe.Engine} (hen : EngineWF W en)
    {e : U32} {m : Kernel.scope_backend.Meta}
    (h : Kernel.nbe.View.impl.meta (Kernel.nbe.View.mk en.t en.s en.nodes en.3 en.env en.context
      (alloc.vec.Vec.deref en.locals) en.known) e = Result.ok m) :
    W.meta e.val = some m := by
  unfold Kernel.nbe.View.impl.meta at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  cases o with
  | some n =>
    have := Result.ok_injective h1; subst this
    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at ho
    have hgetOpt : en.3.val[e.val]? = some n := by
      simpa [U32.cast_Usize_val_eq] using Result.ok_injective ho
    have hlt : e.val < en.3.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetOpt
      cases hgetOpt
    have hget := hen.metaAgree e.val hlt
    rw [← hget, hgetOpt]
  | none =>
    obtain ⟨sc, hsc, h2⟩ := bind_eq_ok h1
    have hscEq : sc = en.t.scope := (Result.ok_injective hsc).symm; subst hscEq
    rw [← hen.arenaMetaAgree e.val]
    exact arena_index_val hen.metaArenaWF h2

private theorem exprDenotes_mono_fn {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {n₁ n₂ : Nat → Option Kernel.expr_ast.Node}
    {l₁ l₂ : Nat → Option Kernel.level_ast.Univ}
    (hn : ∀ i nd, n₁ i = some nd → n₂ i = some nd)
    (hl : ∀ i u, l₁ i = some u → l₂ i = some u)
    {ps : List U32} {hnd : ps.Nodup} {m n : Nat} {Δ : LocalTele ζ ps.length m n}
    {fv : U32 → Option (Var m)} {e : U32} {e' : Expr ζ ps.length m}
    (hden : ExprDenotes E K B n₁ l₁ ps hnd Δ fv e e') :
    ExprDenotes E K B n₂ l₂ ps hnd Δ fv e e' := by
  induction hden with
  | bound hlt h1 => exact .bound hlt (hn _ _ h1)
  | free h1 hfv => exact .free (hn _ _ h1) hfv
  | sort h1 hu => exact .sort (hn _ _ h1) (univDenotes_mono_fn hl hu)
  | const h1 hres hcoord hls hlen =>
    exact .const (hn _ _ h1) hres hcoord (List.Forall₂.imp (fun _ _ hu => univDenotes_mono_fn hl hu) hls) hlen
  | app h1 _ _ ihf iha => exact .app (hn _ _ h1) ihf iha
  | lam h1 _ _ ihd ihb => exact .lam (hn _ _ h1) ihd ihb
  | pi h1 _ _ ihd ihb => exact .pi (hn _ _ h1) ihd ihb
  | letE h1 _ _ _ iht ihv ihb => exact .letE (hn _ _ h1) iht ihv ihb
  | natLit h1 h2 => exact .natLit (hn _ _ h1) h2
  | strLit h1 h2 => exact .strLit (hn _ _ h1) h2
  | proj h1 h2 h3 h4 h5 h6 h7 _ h8 h9 h10 ihs => exact .proj (hn _ _ h1) h2 h3 h4 h5 h6 h7 ihs h8 h9 h10

private theorem envDeclSound_withArenas {W : EvalWorld} {en : Kernel.nbe.Engine}
    {t' : Kernel.term.Terms} (hen : SliceEngineWF W en) (ht : TermsPrefixStable en.t t') :
    EnvDeclSound (W.withArenas t') en.env := by
  have hW := WorldCompat.ofEngineTerms hen ht
  intro c d occ hget hres hU hP
  obtain ⟨rc, hnd, ty₀, u, hco, hden, htyp, hinst⟩ := hen.1.declSound c d occ hget hres hU hP
  exact ⟨rc, hnd, ty₀, u, hco, exprDenotes_mono_fn hW.nodesExt hW.srcLevelsExt hden, htyp, hinst⟩

private theorem stepOneEnvDecls_withArenas {W : EvalWorld} {en : Kernel.nbe.Engine}
    {t' : Kernel.term.Terms} (hen : SliceEngineWF W en) (ht : TermsPrefixStable en.t t') :
    StepOneEnvDecls (W.withArenas t') en.env := by
  have hW := WorldCompat.ofEngineTerms hen ht
  refine ⟨hen.2.2.1, fun c d occ hget hres => ?_⟩
  obtain ⟨hp, hev, hkind⟩ := hen.2.2.2 c d occ hget hres
  exact ⟨hp, hev.monoWorld hW, hkind⟩

theorem SliceEngineWF.withTerms {W : EvalWorld} {en : Kernel.nbe.Engine} {t' : Kernel.term.Terms}
    (hen : SliceEngineWF W en) (ht : TermsPrefixStable en.t t')
    (hnWF : InMemoryArenaWF t'.scope.nodes) (hmWF : InMemoryArenaWF t'.scope.meta)
    (hlWF : LevelArenaWF t'.u.levels) (hnlWF : NodesLevelsWF t')
    (hMetaWF : MetaWF (W.withArenas t')) :
    SliceEngineWF (W.withArenas t') { en with t := t' } := by
  have hW : WorldCompat W (W.withArenas t') := WorldCompat.ofEngineTerms hen ht
  refine ⟨{
    store := hen.1.store.transport hW
    declSound := envDeclSound_withArenas (en := en) hen ht
    nodesArenaWF := hnWF
    nodesAgree := fun i hi => by
      have h0 := hen.1.nodesAgree i hi
      cases hval : en.nodes.val[i]? with
      | none => rw [List.getElem?_eq_getElem hi] at hval; cases hval
      | some nd => rw [hval] at h0; exact (hW.nodesExt i nd h0.symm).symm
    arenaNodesAgree := fun _ => rfl
    metaArenaWF := hmWF
    metaAgree := fun i hi => by
      have h0 := hen.1.metaAgree i hi
      cases hval : en.«meta».val[i]? with
      | none => rw [List.getElem?_eq_getElem hi] at hval; cases hval
      | some md => rw [hval] at h0; exact (hW.metaExt i md h0.symm).symm
    arenaMetaAgree := fun _ => rfl
    srcLevelsWF := hlWF
    srcLevelsAgree := fun _ => rfl
    nodesLevelsWF := hnlWF
    metaWF := hMetaWF
    paramsEq := hen.1.paramsEq
    unsafeEq := hen.1.unsafeEq
    scopeValid := hen.1.scopeValid
    noTrial := hen.1.noTrial
    noLocals := hen.1.noLocals
  }, hen.2.1.transport hW, stepOneEnvDecls_withArenas (en := en) hen ht⟩

theorem SliceEngineWF.withD {W : EvalWorld} {en : Kernel.nbe.Engine} {d' : U32}
    (hen : SliceEngineWF W en) : SliceEngineWF W { en with d := d' } :=
  ⟨{ hen.1 with }, hen.2.1, hen.2.2⟩

theorem SliceEngineWF.withDepth {W : EvalWorld} {en : Kernel.nbe.Engine} {depth' : U32}
    (hen : SliceEngineWF W en) : SliceEngineWF W { en with depth := depth' } :=
  ⟨{ hen.1 with }, hen.2.1, hen.2.2⟩

/-- Predicate on a newly allocated `expr_ast.Node`: every level handle inside it exists in `t.u.levels`. -/
def TermsNodeWF (t : Kernel.term.Terms) : Kernel.expr_ast.Node → Prop
  | .«Sort» l => ∃ u, arenaCell t.u.levels l.val = some u
  | .Const _ us => ∀ l ∈ UniverseArgs.toList us, ∃ u, arenaCell t.u.levels l.val = some u
  | _ => True

/-- Minimal low-level helper specifications outside the 53-component mutual block:
- diagnostic exception mapping (`verdict`),
- source term arena allocation and level export (`quote`),
- store value/environment/sort allocation (`quote`, `check_telescope`, `check_value`),
- `s.infer` table lookup and insertion (`check_telescope`). -/
structure OutsideHelpers : Prop where
  diagEx : ∀ W, DiagnosticExceptionSpec W
  termsNode : ∀ (W : EvalWorld) (t : Kernel.term.Terms) (nd : Kernel.expr_ast.Node) (id : U32) (t' : Kernel.term.Terms),
    InMemoryArenaWF t.scope.nodes → InMemoryArenaWF t.scope.meta →
    LevelArenaWF t.u.levels → NodesLevelsWF t → MetaWF (W.withArenas t) →
    TermsNodeWF t nd →
    Kernel.term.Terms.node t nd = Result.ok (id, t') →
      TermsPrefixStable t t' ∧ InMemoryArenaWF t'.scope.nodes ∧ InMemoryArenaWF t'.scope.meta ∧
      LevelArenaWF t'.u.levels ∧ NodesLevelsWF t' ∧ MetaWF (W.withArenas t')
  termsConst : ∀ (W : EvalWorld) (t : Kernel.term.Terms) (n : U32) (ls : Slice U32) (id : U32) (t' : Kernel.term.Terms),
    InMemoryArenaWF t.scope.nodes → InMemoryArenaWF t.scope.meta →
    LevelArenaWF t.u.levels → NodesLevelsWF t → MetaWF (W.withArenas t) →
    ls.val = [] →
    Kernel.term.Terms.constant t n ls = Result.ok (id, t') →
      TermsPrefixStable t t' ∧ InMemoryArenaWF t'.scope.nodes ∧ InMemoryArenaWF t'.scope.meta ∧
      LevelArenaWF t'.u.levels ∧ NodesLevelsWF t' ∧ MetaWF (W.withArenas t')
  exportLevel : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (l l1 : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → l.val < arenaLen en.s.u.levels →
    Kernel.nbe.Engine.export_level en l = Result.ok (l1, en') →
      let W' := W.withArenas en'.t
      TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
      SliceEngineWF W' en' ∧ StoreExtends en.s en'.s ∧
      ∃ u, arenaCell en'.t.u.levels l1.val = some u
  fresh : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (lvl ty x : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → ty.val < en.s.vals.val.length →
    Kernel.nbe.Engine.fresh en lvl ty = Result.ok (x, en') →
      PreservesEngine W en en' ∧ x.val < en'.s.vals.val.length ∧
      slotVal en'.s x = some (.Neutral (.Var lvl ty) 0#u32) ∧ ty.val < x.val
  extend : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (env v env' : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → env.val < en.s.envs.val.length → v.val < en.s.vals.val.length →
    Kernel.nbe.Engine.extend en env v = Result.ok (env', en') →
      PreservesEngine W en en' ∧ env'.val < en'.s.envs.val.length ∧
      ∀ k sub get, EnvDenotes en'.s env k sub get →
        EnvDenotes en'.s env' (k + 1) sub (extendGet get v)
  sort : ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (l v : U32) (en' : Kernel.nbe.Engine),
    SliceEngineWF W en → l.val < arenaLen en.s.u.levels →
    Kernel.nbe.Engine.sort en l = Result.ok (v, en') →
      PreservesEngine W en en' ∧ v.val < en'.s.vals.val.length ∧
      slotVal en'.s v = some (.«Sort» l)
  tableInferGet : ∀ (tbl : Kernel.table.Table (Kernel.nbe.V × U32)) (k0 k1 : U32) (key : U64)
      (res : Kernel.nbe.V × U32),
    Kernel.table.pack k0 k1 = Result.ok key →
    Kernel.table.Table.get (BuiltinCopy (Kernel.nbe.V × U32))
      (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault
        core.default.DefaultU32) tbl key = Result.ok (some res) →
      ∃ (i : Nat) (hi : i < tbl.slots.val.length),
        let sl := tbl.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY ∧ slotKey0 sl = k0 ∧ slotKey1 sl = k1 ∧ sl.value = res
  tableInferInsert : ∀ (tbl tbl' : Kernel.table.Table (Kernel.nbe.V × U32)) (k0 k1 : U32) (key : U64)
      (val : Kernel.nbe.V × U32),
    Kernel.table.pack k0 k1 = Result.ok key →
    Kernel.table.Table.insert (BuiltinCopy (Kernel.nbe.V × U32))
      (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault
        core.default.DefaultU32) tbl key val = Result.ok tbl' →
      ∀ (i : Nat) (hi : i < tbl'.slots.val.length),
        let sl := tbl'.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY →
          (slotKey0 sl = k0 ∧ slotKey1 sl = k1 ∧ sl.value = val) ∨
          ∃ (j : Nat) (hj : j < tbl.slots.val.length),
            let sl0 := tbl.slots.val[j]'hj
            sl0.key ≠ EMPTY_KEY ∧ slotKey0 sl0 = slotKey0 sl ∧
            slotKey1 sl0 = slotKey1 sl ∧ sl0.value = sl.value

/-! ### 6. Mutual Fixpoint Induction for `quote` and `quote_body` -/

private theorem u32_add_one_sub_one {a b c : U32}
    (h1 : a + 1#u32 = Result.ok b) (h2 : b - 1#u32 = Result.ok c) : c = a := by
  have hb : b.val = a.val + 1 := by
    have hs := UScalar.add_equiv a 1#u32
    rw [h1] at hs; simp only [Result.match.ok] at hs; exact hs.2.1
  have hc : b.val = c.val + 1 := by
    have hs := UScalar.sub_equiv b 1#u32
    rw [h2] at hs; simp only [Result.match.ok] at hs; exact hs.2.1
  exact UScalar.eq_of_val_eq (by omega)

private theorem range_next_empty {n : Usize} :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := n, «end» := n } = Result.ok (none, { start := n, «end» := n }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  simp

private theorem quote_and_body_mutual
    (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    (∀ W en v r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      Kernel.nbe.Engine.quote en v = Result.ok (r, en') →
        let W' := W.withArenas en'.t
        TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
        SliceEngineWF W' en' ∧ StoreExtends en.s en'.s) ∧
    (∀ W en v x r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      x.val < en.s.vals.val.length →
      ((∃ d e b, slotVal en.s v = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s v = some (.LamType d e b))) →
      (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
      Kernel.nbe.Engine.quote_body en v x = Result.ok (r, en') →
        let W' := W.withArenas en'.t
        TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
        SliceEngineWF W' en' ∧ StoreExtends en.s en'.s) := by
  let P1 : (Kernel.nbe.Engine → Kernel.nbe.V →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en v r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      f en v = Result.ok (r, en') →
        let W' := W.withArenas en'.t
        TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
        SliceEngineWF W' en' ∧ StoreExtends en.s en'.s
  let P2 : (Kernel.nbe.Engine.quote.closure → Kernel.nbe.Engine →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en v r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      f v en = Result.ok (r, en') →
        let W' := W.withArenas en'.t
        TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
        SliceEngineWF W' en' ∧ StoreExtends en.s en'.s
  let P3 : (Kernel.nbe.Engine → Kernel.nbe.V → Kernel.nbe.V →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en v x r en', SliceEngineWF W en → v.val < en.s.vals.val.length →
      x.val < en.s.vals.val.length →
      ((∃ d e b, slotVal en.s v = some (.Pi d e b)) ∨ (∃ d e b, slotVal en.s v = some (.LamType d e b))) →
      (∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) →
      f en v x = Result.ok (r, en') →
        let W' := W.withArenas en'.t
        TermsPrefixStable en.t en'.t ∧ en'.env = en.env ∧ en'.d = en.d ∧
        SliceEngineWF W' en' ∧ StoreExtends en.s en'.s
  let P4 : (core.ops.range.Range Usize → Kernel.nbe.Engine → U32 → U32 →
      Result (_root_.Sum (Kernel.nbe.Engine × U32) ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine))) → Prop :=
    fun f => ∀ iter en e1 start res, iter.start = iter.«end» →
      f iter en e1 start = Result.ok res → res = Sum.inl (en, e1)
  have hmut : P1 Kernel.nbe.Engine.quote ∧ P3 Kernel.nbe.Engine.quote_body := by
    have hA1 : Lean.Order.admissible P1 := by admissible_spec
    have hA2 : Lean.Order.admissible P2 := by admissible_spec
    have hA3 : Lean.Order.admissible P3 := by admissible_spec
    have hA4 : Lean.Order.admissible P4 := by admissible_spec
    have hComb := fun s1 s2 s3 s4 =>
      And.intro
        (Kernel.nbe.Engine.quote.fixpoint_induct P1 P2 P3 P4 hA1 hA2 hA3 hA4 s1 s2 s3 s4)
        (Kernel.nbe.Engine.quote_body.fixpoint_induct P1 P2 P3 P4 hA1 hA2 hA3 hA4 s1 s2 s3 s4)
    refine hComb ?_ ?_ ?_ ?_
    · -- Step 1: `quote` (unfold `guarded`)
      intro call_once ih2 W en v r en' hen hv hrun
      unfold Kernel.nbe.Engine.guarded at hrun
      obtain ⟨i, hi, h1⟩ := bind_eq_ok hrun
      split at h1
      · obtain ⟨i1, _, h2⟩ := bind_eq_ok h1
        obtain ⟨d, _, h3⟩ := bind_eq_ok h2
        obtain ⟨f1, _, h4⟩ := bind_eq_ok h3
        rcases Prod.mk.inj (Result.ok_injective h4) with ⟨rfl, rfl⟩
        rw [EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree]
        exact ⟨TermsPrefixStable.refl _, rfl, rfl, hen.withDepth, StoreExtends.refl _⟩
      · obtain ⟨⟨r1, en1⟩, hcall, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, _, h3⟩ := bind_eq_ok h2
        rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
        obtain ⟨ht, henv, hd, hen1, hse⟩ := ih2 W { en with depth := i } v r1 en1 hen.withDepth hv hcall
        exact ⟨ht, henv, hd, hen1.withDepth, hse⟩
    · -- Step 2: `quote...call_once`
      intro q qb loop1 ihQ ihQB ihL1 W en c r en' hen hc hrun
      simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
      obtain ⟨vl, hvl, h1⟩ := bind_eq_ok hrun
      obtain ⟨hclt, hslot⟩ := view_val_spec hvl
      have hslice := hen.2.1 c.val hclt
      have hvlEq : (en.s.vals.val[c.val]'hclt).val = vl := by
        simp only [slotVal, List.getElem?_eq_getElem hclt, Option.map_some, Option.some.injEq] at hslot
        exact hslot
      rw [hvlEq] at hslice
      cases vl with
      | Neutral hd sp =>
        obtain ⟨sRes, hsRes, h2⟩ := bind_eq_ok h1
        have hstep :
            (∀ en1 hd1 sp1 e1, sRes = Sum.inl (en1, hd1, sp1, e1) →
              TermsPrefixStable en.t en1.t ∧ en1.env = en.env ∧ en1.d = en.d ∧
              SliceEngineWF (W.withArenas en1.t) en1 ∧ StoreExtends en.s en1.s ∧ sp1 = 0#u32) ∧
            (∀ p, sRes = Sum.inr p → p.2 = en) := by
          cases hd with
          | Var lvl ty =>
            have hsp0 : sp = 0#u32 := hslice
            by_cases hge : lvl >= en.d
            · simp only [hge, ↓reduceIte] at hsRes
              obtain ⟨f, _, hs'⟩ := bind_eq_ok hsRes
              have hEq := Result.ok_injective hs'; subst hEq
              refine ⟨fun _ _ _ _ h => ?_, fun p h => ?_⟩
              · cases h
              · cases Sum.inr.inj h; rfl
            · simp only [hge, ↓reduceIte] at hsRes
              obtain ⟨i, _, ha⟩ := bind_eq_ok hsRes
              obtain ⟨i1, _, hb⟩ := bind_eq_ok ha
              obtain ⟨⟨e, t'⟩, hnode, hc'⟩ := bind_eq_ok hb
              have hEq := Result.ok_injective hc'; subst hEq
              have hWself := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
              obtain ⟨ht, hnWF, hmWF, hlWF, hnlWF, hMWF⟩ := hH.termsNode W en.t (.Bound i1) e t'
                hen.1.nodesArenaWF hen.1.metaArenaWF hen.1.srcLevelsWF hen.1.nodesLevelsWF
                (hWself.symm ▸ hen.1.metaWF) trivial hnode
              refine ⟨fun en1 hd1 sp1 e1 h => ?_, fun _ h => by cases h⟩
              rcases Sum.inl.inj h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨ht, rfl, rfl, hen.withTerms ht hnWF hmWF hlWF hnlWF hMWF, StoreExtends.refl _, hsp0⟩
          | Local _ => exact hslice.elim
          | Proj _ _ _ => exact hslice.elim
          | Const cname lsIdx cls =>
            cases cls with
            | Opaque =>
              obtain ⟨hsp0, hls0, _⟩ := hslice; subst hls0
              obtain ⟨sl, hsl, ha⟩ := bind_eq_ok hsRes
              obtain ⟨levels, hlev, hb⟩ := bind_eq_ok ha
              obtain ⟨⟨en1, levels1⟩, hl0, hc'⟩ := bind_eq_ok hb
              obtain ⟨⟨e1, t'⟩, hconst, hd'⟩ := bind_eq_ok hc'
              have hEq := Result.ok_injective hd'; subst hEq
              have hslVal : sl.val = [] := by
                unfold Kernel.nbe.View.levels at hsl; simp only [lift, bind_ok] at hsl
                obtain ⟨h0, hlist0⟩ := hen.1.store.listsNonEmpty
                have hidx := vec_index_val hsl
                have heq : sl = en.s.lists.val[0]'h0 := by simpa [U32.cast_Usize_val_eq] using hidx.2
                rw [heq]; exact hlist0
              have hlevVal : levels.val = [] := by
                unfold alloc.slice.Slice.to_vec at hlev
                obtain ⟨s', hs', hok⟩ := bind_eq_ok hlev
                have := Result.ok_injective hok; subst this
                unfold Slice.clone at hs'
                obtain ⟨s'', _, hret''⟩ := bind_eq_ok hs'
                have h2 := Result.ok_injective hret''; subst h2
                have hlen' : s''.val.length = sl.val.length := s''.property
                have hnil : s''.val = [] := List.eq_nil_of_length_eq_zero (hlen'.trans (congrArg List.length hslVal))
                change (Slice.from s''.val _).val = []
                rw [Slice.from_val]; exact hnil
              have hlen0 : alloc.vec.Vec.len levels = 0#usize := by
                apply UScalar.eq_of_val_eq
                simp [alloc.vec.Vec.len, hlevVal]
              rw [hlen0, Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0.eq_def,
                range_next_empty, bind_ok] at hl0
              rcases Prod.mk.inj (Result.ok_injective hl0) with ⟨rfl, rfl⟩
              have hWself := EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree
              obtain ⟨ht, hnWF, hmWF, hlWF, hnlWF, hMWF⟩ := hH.termsConst W en.t cname (alloc.vec.Vec.deref levels) e1 t'
                hen.1.nodesArenaWF hen.1.metaArenaWF hen.1.srcLevelsWF hen.1.nodesLevelsWF
                (hWself.symm ▸ hen.1.metaWF) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hlevVal) hconst
              refine ⟨fun en2 hd1 sp1 e2 h => ?_, fun _ h => by cases h⟩
              rcases Sum.inl.inj h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨ht, rfl, rfl, hen.withTerms ht hnWF hmWF hlWF hnlWF hMWF, StoreExtends.refl _, hsp0⟩
            | _ => exact hslice.elim
        cases sRes with
        | inr p =>
          have hEq := Result.ok_injective h2; subst hEq
          have hp2 := hstep.2 (r, en') rfl
          dsimp only at hp2; subst hp2
          rw [EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree]
          exact ⟨TermsPrefixStable.refl _, rfl, rfl, hen, StoreExtends.refl _⟩
        | inl tup =>
          rcases tup with ⟨en1, hd1, sp1, e1⟩
          obtain ⟨ht1, henv1, hd1Eq, hen1, hse1, hsp0⟩ := hstep.1 en1 hd1 sp1 e1 rfl
          subst hsp0
          simp only [lift, bind_ok] at h2
          obtain ⟨spRec, hspRec, h3⟩ := bind_eq_ok h2
          obtain ⟨s2Res, hs2Res, h4⟩ := bind_eq_ok h3
          have hspLen0 : spRec.len = 0#u32 := by
            obtain ⟨h0, hsp0Len⟩ := hen1.1.store.spinesNonEmpty
            have hidx := vec_index_val hspRec
            have heq : spRec = en1.s.spines.val[0]'h0 := by simpa [U32.cast_Usize_val_eq] using hidx.2
            rw [heq]; exact hsp0Len.2
          have hcast0 : UScalar.cast .Usize spRec.len = 0#usize := by
            apply UScalar.eq_of_val_eq
            simp [hspLen0, U32.cast_Usize_val_eq]
          have hs2Eq : s2Res = Sum.inl (en1, e1) :=
            ihL1 { start := 0#usize, «end» := UScalar.cast .Usize spRec.len } en1 e1 spRec.start s2Res
              hcast0.symm hs2Res
          subst hs2Eq
          rcases Prod.mk.inj (Result.ok_injective h4) with ⟨rfl, rfl⟩
          exact ⟨ht1, henv1, hd1Eq, hen1, hse1⟩
      | «Sort» l =>
        have hlLt : l.val < arenaLen en.s.u.levels := by
          have ha := hen.1.store.acyclic.1 c.val hclt; rw [hvlEq] at ha; exact ha
        obtain ⟨⟨l1, en1⟩, hexp, h2⟩ := bind_eq_ok h1
        obtain ⟨⟨id, t'⟩, hnode, h3⟩ := bind_eq_ok h2
        rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
        obtain ⟨ht1, henv1, hd1, hen1, hse1, hu1⟩ := hH.exportLevel W en l l1 en1 hen hlLt hexp
        have hW1 := EvalWorld.withArenas_self hen1.1.arenaNodesAgree hen1.1.arenaMetaAgree hen1.1.srcLevelsAgree
        obtain ⟨ht2, hnWF, hmWF, hlWF, hnlWF, hMWF⟩ := hH.termsNode (W.withArenas en1.t) en1.t (.«Sort» l1) id t'
          hen1.1.nodesArenaWF hen1.1.metaArenaWF hen1.1.srcLevelsWF hen1.1.nodesLevelsWF
          (hW1.symm ▸ hen1.1.metaWF) hu1 hnode
        have hW2Eq : (W.withArenas en1.t).withArenas t' = W.withArenas t' := rfl
        have hhen2 := hen1.withTerms ht2 hnWF hmWF hlWF hnlWF hMWF
        rw [hW2Eq] at hhen2
        exact ⟨ht1.trans ht2, henv1, hd1, hhen2, hse1⟩
      | Nat _ => exact hslice.elim
      | Str _ => exact hslice.elim
      | Unused =>
        obtain ⟨f, _, h2⟩ := bind_eq_ok h1
        rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, rfl⟩
        rw [EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree]
        exact ⟨TermsPrefixStable.refl _, rfl, rfl, hen, StoreExtends.refl _⟩
      | Lam _ _ _ => exact hslice.elim
      | Pi dom env body | LamType dom env body =>
        obtain ⟨⟨rDom, en1⟩, hdom, h2⟩ := bind_eq_ok h1
        have hPiOrLT : (∃ d e b, slotVal en.s c = some (.Pi d e b)) ∨
            (∃ d e b, slotVal en.s c = some (.LamType d e b)) := by
          first | exact Or.inl ⟨dom, env, body, hslot⟩ | exact Or.inr ⟨dom, env, body, hslot⟩
        obtain ⟨⟨hen1, hext1⟩, hdomPost⟩ := (hC W).lamDomainSpec en c hen hclt hPiOrLT rDom en1 hdom
        cases rDom with
        | Err f =>
          rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, rfl⟩
          rw [hext1.tEq, EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree]
          exact ⟨TermsPrefixStable.refl _, hext1.envEq, hext1.dEq, hen1, hext1.storeExt⟩
        | Ok domV =>
          obtain ⟨hdvLt, _, _⟩ := hdomPost
          obtain ⟨⟨rQ, en2⟩, hq1, h3⟩ := bind_eq_ok h2
          obtain ⟨ht2, henv2, hd2, hen2, hse2⟩ := ihQ W en1 domV rQ en2 hen1 hdvLt hq1
          cases rQ with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
            rw [hext1.tEq] at ht2
            exact ⟨ht2, henv2.trans hext1.envEq, hd2.trans hext1.dEq, hen2, hext1.storeExt.trans hse2⟩
          | Ok val1 =>
            have hdvLt2 : domV.val < en2.s.vals.val.length := lt_of_lt_of_le hdvLt hse2.valsLen
            obtain ⟨⟨x, en3⟩, hfr, h4⟩ := bind_eq_ok h3
            obtain ⟨⟨hen3, hext3⟩, hxLt, hxSlot, _⟩ := hH.fresh (W.withArenas en2.t) en2 en2.d domV x en3 hen2 hdvLt2 hfr
            obtain ⟨iD, hiD, h5⟩ := bind_eq_ok h4
            obtain ⟨⟨resB, en4⟩, hqb, h6⟩ := bind_eq_ok h5
            have hse13 : StoreExtends en.s en3.s := hext1.storeExt.trans (hse2.trans hext3.storeExt)
            have hcLt3 : c.val < en3.s.vals.val.length := lt_of_lt_of_le hclt hse13.valsLen
            have hPiOrLT3 : (∃ d e b, slotVal en3.s c = some (.Pi d e b)) ∨
                (∃ d e b, slotVal en3.s c = some (.LamType d e b)) := by
              rcases hPiOrLT with ⟨d, e, b, hs⟩ | ⟨d, e, b, hs⟩
              · exact Or.inl ⟨d, e, b, slotVal_mono hse13 hs⟩
              · exact Or.inr ⟨d, e, b, slotVal_mono hse13 hs⟩
            obtain ⟨ht4, henv4, hd4, hen4, hse4⟩ := ihQB (W.withArenas en2.t) { en3 with d := iD } c x resB en4
              hen3.withD hcLt3 hxLt hPiOrLT3 ⟨en2.d, domV, hxSlot⟩ hqb
            obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
            rw [hd4] at hi1
            have hi1Eq : i1 = en3.d := u32_add_one_sub_one hiD hi1
            have hW4Eq : (W.withArenas en2.t).withArenas en4.t = W.withArenas en4.t := rfl
            rw [hW4Eq] at hen4
            cases resB with
            | Err failure =>
              obtain ⟨f, _, h8⟩ := bind_eq_ok h7
              rcases Prod.mk.inj (Result.ok_injective h8) with ⟨rfl, rfl⟩
              exact ⟨(hext1.tEq ▸ ht2).trans (hext3.tEq ▸ ht4),
                henv4.trans (hext3.envEq.trans (henv2.trans hext1.envEq)),
                hi1Eq.trans (hext3.dEq.trans (hd2.trans hext1.dEq)),
                hen4.withD, hse13.trans hse4⟩
            | Ok body =>
              simp only [Kernel.nbe.Engine.view, bind_ok] at h7
              obtain ⟨v3, _, h8⟩ := bind_eq_ok h7
              obtain ⟨bLam, hbLam, h9⟩ := bind_eq_ok h8
              have hNodeStep : ∀ nd, TermsNodeWF en4.t nd →
                  ∀ id t', Kernel.term.Terms.node en4.t nd = Result.ok (id, t') →
                    TermsPrefixStable en.t t' ∧ en4.env = en.env ∧ i1 = en.d ∧
                    SliceEngineWF (W.withArenas t') { en4 with t := t', d := i1 } ∧
                    StoreExtends en.s en4.s := by
                intro nd hndWF id t' hnd
                have hW4s := EvalWorld.withArenas_self hen4.1.arenaNodesAgree hen4.1.arenaMetaAgree hen4.1.srcLevelsAgree
                obtain ⟨ht5, hnWF, hmWF, hlWF, hnlWF, hMWF⟩ := hH.termsNode (W.withArenas en4.t) en4.t nd id t'
                  hen4.1.nodesArenaWF hen4.1.metaArenaWF hen4.1.srcLevelsWF hen4.1.nodesLevelsWF
                  (hW4s.symm ▸ hen4.1.metaWF) hndWF hnd
                have hen5 := (hen4.withTerms ht5 hnWF hmWF hlWF hnlWF hMWF).withD (d' := i1)
                exact ⟨((hext1.tEq ▸ ht2).trans (hext3.tEq ▸ ht4)).trans ht5,
                  henv4.trans (hext3.envEq.trans (henv2.trans hext1.envEq)),
                  hi1Eq.trans (hext3.dEq.trans (hd2.trans hext1.dEq)),
                  hen5, hse13.trans hse4⟩
              cases bLam with
              | true =>
                simp only [↓reduceIte] at h9
                obtain ⟨⟨i2, t'⟩, hnd, h10⟩ := bind_eq_ok h9
                rcases Prod.mk.inj (Result.ok_injective h10) with ⟨rfl, rfl⟩
                exact hNodeStep (.Lam val1 body) trivial i2 t' hnd
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h9
                obtain ⟨⟨i2, t'⟩, hnd, h10⟩ := bind_eq_ok h9
                rcases Prod.mk.inj (Result.ok_injective h10) with ⟨rfl, rfl⟩
                exact hNodeStep (.Pi val1 body) trivial i2 t' hnd
    · -- Step 3: `quote_body`
      intro q ihQ W en v x r en' hen hv hx hvS hxV hrun
      simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
      obtain ⟨vl, hvl, h1⟩ := bind_eq_ok hrun
      obtain ⟨_, hslot⟩ := view_val_spec hvl
      obtain ⟨bLam, hbLam, h2⟩ := bind_eq_ok h1
      have hbf : bLam = false := by
        rcases hvS with ⟨d, e, b, hs⟩ | ⟨d, e, b, hs⟩ <;>
        · have := Option.some.inj (hslot.symm.trans hs); subst this
          exact (Result.ok_injective hbLam).symm
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨⟨rInst, en1⟩, hinst, h3⟩ := bind_eq_ok h2
      have hvS' : (∃ dom env body, slotVal en.s v = some (.Pi dom env body)) ∨
          ∃ dv env body, slotVal en.s v = some (.LamType dv env body) ∧
            (x = UNUSED_V → ¬ LooseIn W.nodes body 0) ∧
            (x ≠ UNUSED_V → ∃ lvl ty, slotVal en.s x = some (.Neutral (.Var lvl ty) 0#u32)) := by
        rcases hvS with hpi | ⟨dv, env, body, hlt⟩
        · exact Or.inl hpi
        · refine Or.inr ⟨dv, env, body, hlt, fun hxU => ?_, fun _ => hxV⟩
          exfalso
          obtain ⟨_, _, hxSl⟩ := hxV
          obtain ⟨h0, hv0⟩ := hen.1.store.valsNonEmpty
          have hUn : slotVal en.s UNUSED_V = some .Unused := by
            simp [slotVal, UNUSED_V, h0, hv0]
          rw [hxU, hUn] at hxSl; cases hxSl
      obtain ⟨⟨hen1, hext1⟩, hinstPost⟩ := (hC W).instantiateSpec en v x hen hv hx hvS' rInst en1 hinst
      cases rInst with
      | Err e =>
        rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
        rw [hext1.tEq, EvalWorld.withArenas_self hen.1.arenaNodesAgree hen.1.arenaMetaAgree hen.1.srcLevelsAgree]
        exact ⟨TermsPrefixStable.refl _, hext1.envEq, hext1.dEq, hen1, hext1.storeExt⟩
      | Ok val =>
        obtain ⟨hvalLt, _, _⟩ := hinstPost
        obtain ⟨ht2, henv2, hd2, hen2, hse2⟩ := ihQ W en1 val r en' hen1 hvalLt h3
        exact ⟨hext1.tEq ▸ ht2, henv2.trans hext1.envEq, hd2.trans hext1.dEq, hen2, hext1.storeExt.trans hse2⟩
    · -- Step 4: `quote...call_once_loop1` (0 iterations when `iter.start = iter.end`)
      intro _ _ _ _ iter en e1 start res heq hrun
      cases iter with
      | mk st ed =>
        simp only at heq; subst heq
        dsimp only at hrun
        rw [range_next_empty, bind_ok] at hrun
        exact (Result.ok_injective hrun).symm
  exact hmut

/-- `QuoteSpec W` derived from `StepOneContract` and `OutsideHelpers`. -/
theorem quote_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) :
    QuoteSpec W := by
  intro en v hen hv r en' hrun
  obtain ⟨ht, henv, _, hen', hse⟩ := (quote_and_body_mutual hC hH).1 W en v r en' hen hv hrun
  exact ⟨ht, henv, hen', hse⟩

/-- `QuoteBodySpec W` derived from `StepOneContract` and `OutsideHelpers`. -/
theorem quote_body_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) :
    QuoteBodySpec W := by
  intro en v x hen hv hx hvS hxV r en' hrun
  obtain ⟨ht, henv, _, hen', hse⟩ := (quote_and_body_mutual hC hH).2 W en v x r en' hen hv hx hvS hxV hrun
  exact ⟨ht, henv, hen', hse⟩

/-! ### 7. Universe Arena Extension (`StoreInv.with_u_ext`, `Universes.imax`) and `EnvRepOn` Helpers -/

private theorem list_getElem_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : Nat} (hi : i < l₁.length) : l₂[i]'(h ▸ hi) = l₁[i]'hi := by
  subst h; rfl

private theorem EnvDenotes.same_envs_frames {s s' : Kernel.nbe.Store}
    (henvs : s'.envs = s.envs) (hfr : s'.frame_values = s.frame_values)
    {id : U32} {k : Nat} {sub : U32} {get : Nat → Option U32}
    (h : EnvDenotes s id k sub get) : EnvDenotes s' id k sub get := by
  have heVal : s.envs.val = s'.envs.val := congrArg alloc.vec.Vec.val henvs.symm
  have hfVal : s.frame_values.val = s'.frame_values.val := congrArg alloc.vec.Vec.val hfr.symm
  induction h with
  | @root id hi hp hlen hfs hb hpr =>
    have hi' : id.val < s'.envs.val.length := heVal ▸ hi
    have hnd : s'.envs.val[id.val]'hi' = s.envs.val[id.val]'hi := list_getElem_eq heVal hi
    have h1 := EnvDenotes.root hi' (hnd ▸ hp) (hnd ▸ hlen) (hnd ▸ hfs) (hnd ▸ hb) (hnd ▸ hpr)
    simpa [hnd] using h1
  | @cons id _ _ _ hi hp hne hfs hlen hsub hb hpr _ ih =>
    have hi' : id.val < s'.envs.val.length := heVal ▸ hi
    have hnd : s'.envs.val[id.val]'hi' = s.envs.val[id.val]'hi := list_getElem_eq heVal hi
    have hp' : (s'.envs.val[id.val]'hi').parent.val < s'.envs.val.length := by rw [hnd, ← heVal]; exact hp
    have hndP : s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp' =
        s.envs.val[(s.envs.val[id.val]'hi).parent.val]'hp := by
      have h1 := list_getElem_eq heVal hp
      simpa [hnd] using h1
    have hb' : (s'.envs.val[id.val]'hi').base =
        if (s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').frame_start ≠ NONE_U32 ∨
           (s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').len = 0#u32
        then (s'.envs.val[id.val]'hi').parent
        else (s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').base := by
      simp only [hndP]; simp only [hnd]; exact hb
    have hpr' : (s'.envs.val[id.val]'hi').presence.val =
        ((s'.envs.val[(s'.envs.val[id.val]'hi').parent.val]'hp').presence.val * 2 + 1) % 2 ^ 64 := by
      simp only [hndP]; simp only [hnd]; exact hpr
    have h1 := EnvDenotes.cons hi' hp' (hnd ▸ hne) (hnd ▸ hfs) (hnd ▸ hlen)
      (hnd ▸ hsub) hb' hpr' (hnd ▸ ih)
    simpa [hnd] using h1
  | @dense id hi hd hb hpr hge hbound =>
    have hi' : id.val < s'.envs.val.length := heVal ▸ hi
    have hnd : s'.envs.val[id.val]'hi' = s.envs.val[id.val]'hi := list_getElem_eq heVal hi
    have hbound' : ((s'.envs.val[id.val]'hi').frame_start.val - DENSE_FRAME.val) +
        (s'.envs.val[id.val]'hi').len.val ≤ s'.frame_values.val.length := by
      rw [hnd, ← hfVal]; exact hbound
    have h1 := EnvDenotes.dense hi' (hnd ▸ hd) (hnd ▸ hb) (hnd ▸ hpr) (hnd ▸ hge) hbound'
    have hget : (fun i => if h : i < (s'.envs.val[id.val]'hi').len.val then
          some (s'.frame_values.val[((s'.envs.val[id.val]'hi').frame_start.val - DENSE_FRAME.val) + i]'(by omega))
        else none) =
        (fun i => if h : i < (s.envs.val[id.val]'hi).len.val then
          some (s.frame_values.val[((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) + i]'(by omega))
        else none) := by
      funext i
      by_cases hlt : i < (s.envs.val[id.val]'hi).len.val
      · have hlt' : i < (s'.envs.val[id.val]'hi').len.val := hnd ▸ hlt
        simp only [hlt, hlt', ↓reduceDIte, Option.some.injEq]
        have hidx : ((s'.envs.val[id.val]'hi').frame_start.val - DENSE_FRAME.val) + i =
            ((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) + i := by rw [hnd]
        have hf1 : ((s.envs.val[id.val]'hi).frame_start.val - DENSE_FRAME.val) + i < s.frame_values.val.length := by omega
        have hres := list_getElem_eq hfVal hf1
        simpa [hidx] using hres
      · have hlt' : ¬ i < (s'.envs.val[id.val]'hi').len.val := hnd ▸ hlt
        simp [hlt, hlt']
    rw [hget] at h1
    simpa [hnd] using h1
  | @sparse id kP subP getP hi hfs hnd hbase hpop hkP hsub _ ih =>
    have hi' : id.val < s'.envs.val.length := heVal ▸ hi
    have hnode : s'.envs.val[id.val]'hi' = s.envs.val[id.val]'hi := list_getElem_eq heVal hi
    have hpop' : (s'.envs.val[id.val]'hi').frame_start.val +
        popcountBelow (s'.envs.val[id.val]'hi').presence 64 ≤ s'.frame_values.val.length := by
      rw [hnode, ← hfVal]; exact hpop
    have h1 := EnvDenotes.sparse hi' (hnode ▸ hfs) (hnode ▸ hnd) (hnode ▸ hbase) hpop'
      (hnode ▸ hkP) (hnode ▸ hsub) (hnode ▸ ih)
    have hget : (fun i =>
          if i < (s'.envs.val[id.val]'hi').len.val then
            if i < 64 then
              if bitSet64 (s'.envs.val[id.val]'hi').presence i = true then
                s'.frame_values.val[(s'.envs.val[id.val]'hi').frame_start.val +
                  popcountBelow (s'.envs.val[id.val]'hi').presence i]?
              else none
            else
              let width := (s'.envs.val[id.val]'hi').len.val - kP
              if i < width then none else getP (i - width)
          else none) =
        (fun i =>
          if i < (s.envs.val[id.val]'hi).len.val then
            if i < 64 then
              if bitSet64 (s.envs.val[id.val]'hi).presence i = true then
                s.frame_values.val[(s.envs.val[id.val]'hi).frame_start.val +
                  popcountBelow (s.envs.val[id.val]'hi).presence i]?
              else none
            else
              let width := (s.envs.val[id.val]'hi).len.val - kP
              if i < width then none else getP (i - width)
          else none) := by
      funext i; rw [hnode, hfVal]
    rw [hget] at h1
    simpa [hnode] using h1

private theorem arenaExtends_len_le {α : Type} {a a' : Kernel.verified_arena.Arena α}
    (hw : InMemoryArenaWF a) (hw' : InMemoryArenaWF a') (hext : ArenaExtends a a') :
    arenaLen a ≤ arenaLen a' := by
  by_cases h0 : arenaLen a = 0
  · omega
  · have hlt : arenaLen a - 1 < arenaLen a := by omega
    have hget : (arenaCell a (arenaLen a - 1)).isSome := by
      rw [arenaCell_eq_append hw]
      have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by
        simp [arenaLen, hw.baseLen]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    rcases Option.isSome_iff_exists.mp hget with ⟨x, hx⟩
    have hx' := hext (arenaLen a - 1) x hx
    have hlt' := arenaCell_some_lt hw' hx'
    omega

private theorem arenaCell_eq_of_lt_extends {α : Type} {a a' : Kernel.verified_arena.Arena α}
    (hw : InMemoryArenaWF a) (hext : ArenaExtends a a') {i : Nat} (hi : i < arenaLen a) :
    arenaCell a' i = arenaCell a i := by
  have hget : (arenaCell a i).isSome := by
    rw [arenaCell_eq_append hw]
    have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by
      simp [arenaLen, hw.baseLen]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  rcases Option.isSome_iff_exists.mp hget with ⟨x, hx⟩
  rw [hext i x hx, hx]

private theorem rawUnivDenotes_reflect_of_lt
    {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : LevelArenaWF a) (hext : ArenaExtends a a')
    {ps : List U32} {hnd : ps.Nodup} {idx : U32} {r : RawLevel ps.length}
    (hlt : idx.val < arenaLen a)
    (h : RawUnivDenotes (arenaCell a') ps hnd idx r) :
    RawUnivDenotes (arenaCell a) ps hnd idx r := by
  induction h with
  | zero hi =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi
    exact .zero hi
  | param hi hp =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi
    exact .param hi hp
  | succ hi _ ih =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi
    have hch := hw.earlier _ _ hi
    exact .succ hi (ih (lt_trans hch hlt))
  | max hi _ _ ih1 ih2 =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi
    have hch := hw.earlier _ _ hi
    exact .max hi (ih1 (lt_trans hch.1 hlt)) (ih2 (lt_trans hch.2 hlt))
  | imax hi _ _ ih1 ih2 =>
    rw [arenaCell_eq_of_lt_extends hw.mem hext hlt] at hi
    have hch := hw.earlier _ _ hi
    exact .imax hi (ih1 (lt_trans hch.1 hlt)) (ih2 (lt_trans hch.2 hlt))

private theorem univDenotes_reflect_of_lt
    {a a' : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : LevelArenaWF a) (hext : ArenaExtends a a')
    {ps : List U32} {hnd : ps.Nodup} {idx : U32} {u : Level ps.length}
    (hlt : idx.val < arenaLen a)
    (h : UnivDenotes (arenaCell a') ps hnd idx u) :
    UnivDenotes (arenaCell a) ps hnd idx u :=
  let ⟨r, hr, heq⟩ := h
  ⟨r, rawUnivDenotes_reflect_of_lt hw hext hlt hr, heq⟩

/-- Preserving `StoreInv` and `SliceStore` when only `s.u` is extended monotonically. -/
theorem storeInv_with_u_ext {W : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store} {u' : Kernel.term.Universes}
    (hStore : StoreInv W s) (hSlice : SliceStore W env s)
    (huWF : LevelArenaWF u'.levels) (huExt : ArenaExtends s.u.levels u'.levels) :
    StoreExtends s { s with u := u' } ∧
    StoreInv W { s with u := u' } ∧
    SliceStore W env { s with u := u' } := by
  let s' : Kernel.nbe.Store := { s with u := u' }
  have hLenLe : arenaLen s.u.levels ≤ arenaLen u'.levels :=
    arenaExtends_len_le hStore.uLevelsWF.mem huWF.mem huExt
  have hse : StoreExtends s s' :=
    { uLevelsExt := huExt, valsLen := le_rfl, valsSame := fun _ _ => rfl,
      envsLen := le_rfl, envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      frameValsLen := le_rfl, frameValsSame := fun _ _ => rfl,
      spinesLen := le_rfl, spinesSame := fun _ _ => rfl,
      spineArgsLen := le_rfl, spineArgsSame := fun _ _ => rfl,
      listsLen := le_rfl, listsSame := fun _ _ => rfl,
      substsLen := le_rfl, substsSame := fun _ _ => rfl }
  have hEnvBack : ∀ {id k sub get}, EnvDenotes s' id k sub get → EnvDenotes s id k sub get :=
    fun h => EnvDenotes.same_envs_frames (s := s') (s' := s) rfl rfl h
  have hCore' : StoreCore W s' :=
    { uLevelsWF := huWF, srcZeroLevel := hStore.srcZeroLevel,
      valsNonEmpty := hStore.valsNonEmpty, envsNonEmpty := hStore.envsNonEmpty,
      listsNonEmpty := hStore.listsNonEmpty, spinesNonEmpty := hStore.spinesNonEmpty,
      acyclic := ⟨fun i hi => by
          have ha := hStore.acyclic.1 i hi
          dsimp only [s'] at ha ⊢
          cases hval : (s.vals.val[i]'hi).val with
          | Neutral hd sp =>
            simp only [hval] at ha ⊢
            cases hd <;> exact ha
          | Lam d e b =>
            simp only [hval] at ha ⊢
            exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hEnvBack hd)⟩
          | Pi d e b =>
            simp only [hval] at ha ⊢
            exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hEnvBack hd)⟩
          | LamType d e b =>
            simp only [hval] at ha ⊢
            exact ⟨ha.1, ha.2.1, fun k sub get hd => ha.2.2 k sub get (hEnvBack hd)⟩
          | «Sort» l =>
            simp only [hval] at ha ⊢
            exact lt_of_lt_of_le ha hLenLe
          | Nat _ =>
            simp only [hval] at ha ⊢
            exact ha
          | Str _ | Unused =>
            simp only [hval] at ha ⊢,
        fun e he => let ⟨k, sub, get, hd⟩ := hStore.acyclic.2.1 e he; ⟨k, sub, get, hd.mono hse⟩,
        hStore.acyclic.2.2.1, hStore.acyclic.2.2.2.1, hStore.acyclic.2.2.2.2⟩,
      envIndexInv := fun i hi hne => by
        obtain ⟨he, h1, h2, hp, hlen, hsub, hden⟩ := hStore.envIndexInv i hi hne
        exact ⟨he, h1, h2, hp, hlen, hsub, fun k sub getP hd =>
          let ⟨getE, hdE, hg⟩ := hden k sub getP (hEnvBack hd)
          ⟨getE, hdE.mono hse, hg⟩⟩,
      instsWF := hStore.instsWF, scopesInv := hStore.scopesInv,
      sortsInv := fun i hi hne =>
        let ⟨hsv, hlt⟩ := hStore.sortsInv i hi hne
        ⟨hsv, lt_of_lt_of_le hlt hLenLe⟩,
      varsInv := hStore.varsInv,
      importedInv := fun i hi hne =>
        let ⟨hdst, hsem⟩ := hStore.importedInv i hi hne
        ⟨lt_of_lt_of_le hdst hLenLe, fun W' hW' ps' hnd' r =>
          ⟨fun h => (hsem W' hW' ps' hnd' r).mp h |>.mono huExt,
           fun h => (hsem W' hW' ps' hnd' r).mpr (rawUnivDenotes_reflect_of_lt hStore.uLevelsWF huExt hdst h)⟩⟩,
      propValInv := hStore.propValInv, substIdsInv := hStore.substIdsInv }
  have hCaches' : CachesInv W s' :=
    { evalInv := fun i hi hne => (hStore.evalInv i hi hne).mono hse,
      constsInv := fun i hi hne env' he => (hStore.constsInv i hi hne env' he).mono hse,
      inferInv := fun i hi hne =>
        let ⟨hio, hreg, hif⟩ := hStore.inferInv i hi hne
        ⟨hio.mono hse, hreg, fun W' hW' hsc => (hif W' hW' hsc).mono hse⟩,
      constInferInv := fun i hi hne =>
        let ⟨cn, us, hnd, hlm, hct, hreg, hcc⟩ := hStore.constInferInv i hi hne
        ⟨cn, us, hnd, ⟨hlm.1, fun W' s'' hW' hs'' => hlm.2 W' s'' hW' (hse.trans hs'')⟩,
          hct.mono hse, hreg, fun W' hW' hsc =>
            let ⟨occ, rc, ls, t, hres, hco, hld, hdc⟩ := hcc W' hW' hsc
            ⟨occ, rc, ls, t, hres, hco, hld.mono hse, hdc⟩⟩,
      constTypesInv := fun k vt hmem => (hStore.constTypesInv k vt hmem).mono hse,
      instsInv := fun i hi heq' k₀ k₁ hkey => (hStore.instsInv i hi heq' k₀ k₁ hkey).mono hse,
      whnfOrDomainInv := fun v hv hne => by
        have h0 := hStore.whnfOrDomainInv v hv hne
        dsimp only [s'] at h0 ⊢
        cases hval : (s.vals.val[v.val]'hv).val <;> simp only [hval] at h0 ⊢
        · exact h0.mono hse
        · exact h0.mono hse
        · exact h0.mono hse
        · exact h0.mono hse,
      redInv := fun v hv h1 h2 => (hStore.redInv v hv h1 h2).mono hse,
      typesInv := fun v vt hmem => (hStore.typesInv v vt hmem).mono hse,
      propsInv := fun ty bv hmem hb => (hStore.propsInv ty bv hmem hb).mono hse,
      equalInv := fun idx i hi hne => (hStore.equalInv idx i hi hne).mono hse,
      levelEqsInv := fun p b hmem =>
        let ⟨h1, h2, hsem⟩ := hStore.levelEqsInv p b hmem
        ⟨lt_of_lt_of_le h1 hLenLe, lt_of_lt_of_le h2 hLenLe, fun hb ps' hnd' u₁ u₂ hu₁ hu₂ =>
          hsem hb ps' hnd' u₁ u₂
            (univDenotes_reflect_of_lt hStore.uLevelsWF huExt h1 hu₁)
            (univDenotes_reflect_of_lt hStore.uLevelsWF huExt h2 hu₂)⟩ }
  have hSlice' : SliceStore W env s' := fun i hi => by
    have h0 := hSlice i hi
    dsimp only [s'] at h0 ⊢
    cases hval : (s.vals.val[i]'hi).val with
    | LamType _ _ _ =>
      simp only [hval] at h0 ⊢
      exact ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd => h0.2.2.2 k sub get (hEnvBack hd)⟩
    | Neutral hd _ =>
      cases hd with
      | Const _ _ k =>
        cases k <;> (simp only [hval] at h0 ⊢; try exact h0)
      | Var _ _ | Local _ | Proj _ _ _ =>
        simp only [hval] at h0 ⊢; try exact h0
    | Pi _ _ _ | Lam _ _ _ | Nat _ | «Sort» _ | Str _ | Unused =>
      simp only [hval] at h0 ⊢; try exact h0
  exact ⟨hse, ⟨hCore', hCaches'⟩, hSlice'⟩

private theorem univDenotes_lt_arenaLen {a : Kernel.verified_arena.Arena Kernel.level_ast.Univ}
    (hw : InMemoryArenaWF a) {ps : List U32} {hnd : ps.Nodup} {idx : U32} {u : Level ps.length}
    (h : UnivDenotes (arenaCell a) ps hnd idx u) : idx.val < arenaLen a := by
  rcases h with ⟨r, hr, _⟩
  cases hr with
  | zero hi | param hi _ | succ hi _ | max hi _ _ | imax hi _ _ =>
    exact arenaCell_some_lt hw hi

private theorem universes_imax_engine_spec {W : EvalWorld} {en : Kernel.nbe.Engine}
    {a b l' : U32} {u' : Kernel.term.Universes} {ua ub : Level W.ps.length}
    (hen : SliceEngineWF W en)
    (ha : UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup a ua)
    (hb : UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup b ub)
    (h : Kernel.term.Universes.imax en.s.u a b = Result.ok (l', u')) :
    PreservesEngine W en { en with s := { en.s with u := u' } } ∧
    l'.val < arenaLen u'.levels ∧
    UnivDenotes (arenaCell u'.levels) W.ps W.hnodup l' (ua.imax ub) ∧
    ∀ (ps' : List U32) (hnd' : ps'.Nodup) (u₁ u₂ : Level ps'.length),
      UnivDenotes (arenaCell en.s.u.levels) ps' hnd' a u₁ →
      UnivDenotes (arenaCell en.s.u.levels) ps' hnd' b u₂ →
      UnivDenotes (arenaCell u'.levels) ps' hnd' l' (u₁.imax u₂) := by
  unfold Kernel.term.Universes.imax at h
  obtain ⟨⟨o, lvls', map'⟩, hmk, h1⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, hexp, _⟩ := bind_eq_ok h1
    simp [core.option.Option.expect, core.option.Option.unwrap] at hexp
  | some idx =>
    obtain ⟨idx1, hidx1, h2⟩ := bind_eq_ok h1
    have hidxEq : idx1 = idx := (Result.ok_injective hidx1).symm; subst hidxEq
    rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, rfl⟩
    obtain ⟨huWF, huExt, hdenW⟩ := make_imax_spec hen.1.store.uLevelsWF ha hb hmk
    obtain ⟨hse, hStore', hSlice'⟩ :=
      storeInv_with_u_ext (u' := { levels := lvls', map := map' }) hen.1.store hen.2.1 huWF huExt
    refine ⟨⟨⟨{ hen.1 with store := hStore' }, hSlice', hen.2.2⟩,
      { EngineExtends.refl en with storeExt := hse }⟩,
      univDenotes_lt_arenaLen huWF.mem hdenW, hdenW,
      fun ps' hnd' u₁ u₂ hu₁ hu₂ => (make_imax_spec hen.1.store.uLevelsWF hu₁ hu₂ hmk).2.2⟩

/-! ### 8. `EnvRepOn` / `EnvRigidsBelow` Lifting Across `fresh` + `extend` -/

private theorem envRepOn_mono {W : EvalWorld} {s s' : Kernel.nbe.Store} (hse : StoreExtends s s')
    {n k : Nat} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    {env : U32} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level W.ps.length} {σ : Subst W.ζ W.ps.length k n}
    {supp : Nat → Prop}
    (h : EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ supp) :
    EnvRepOn W s' Γ ρ env ps₀ hnd₀ k ls σ supp := by
  obtain ⟨sub, get, hden, hsub, hget⟩ := h
  exact ⟨sub, get, hden.mono hse, hsub.mono hse, fun i hi hs =>
    let ⟨u, hu, hr⟩ := hget i hi hs; ⟨u, hu, hr.mono hse⟩⟩

private theorem envRigidsBelow_mono {s s' : Kernel.nbe.Store} (hse : StoreExtends s s')
    {d : Nat} {env : U32} (h : EnvRigidsBelow s d env) : EnvRigidsBelow s' d env := by
  cases h with
  | mk hden hall => exact .mk (hden.mono hse) fun i u hu => (hall i u hu).mono hse

private theorem valRigidsBelow_weaken {s : Kernel.nbe.Store} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {v : U32} (h : ValRigidsBelow s d₁ v) : ValRigidsBelow s d₂ v := by
  exact @ValRigidsBelow.rec s d₁
    (fun v _ => ValRigidsBelow s d₂ v)
    (fun env _ => EnvRigidsBelow s d₂ env)
    (fun hs => .unused hs) (fun hs => .sort hs) (fun hs => .nat hs) (fun hs => .str hs)
    (fun hs _ ih => .lam hs ih) (fun hs _ ih => .pi hs ih)
    (fun hs _ _ ih1 ih2 => .lamType hs ih1 ih2)
    (fun hs hlt _ hsp _ ihty ihargs => .neuVar hs (lt_of_lt_of_le hlt hle) ihty hsp ihargs)
    (fun hs hsp _ ihargs => .neuConst hs hsp ihargs)
    (fun hs hsp _ ihargs => .neuLocal hs hsp ihargs)
    (fun hs _ hsp _ ihmaj ihargs => .neuProj hs ihmaj hsp ihargs)
    (fun hden _ ih => .mk hden ih)
    v h

private theorem envRepOn_snoc_fresh {W : EvalWorld} {s : Kernel.nbe.Store}
    {n k : Nat} {d : U32} {Γ : Ctx W.ζ W.ps.length 0 n} {ρ : Nat → Option (Var n)}
    {env env' dv x : U32} {ps₀ : List U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level W.ps.length} {σ : Subst W.ζ W.ps.length k n}
    {D : Expr W.ζ W.ps.length n}
    (hSp0 : ∃ h0 : 0 < s.spines.val.length,
      (s.spines.val[0]'h0).start = 0#u32 ∧ (s.spines.val[0]'h0).len = 0#u32)
    (hEnv : EnvRepOn W s Γ ρ env ps₀ hnd₀ k ls σ (fun _ => True))
    (hRigE : EnvRigidsBelow s d.val env)
    (hRigD : ValRigidsBelow s d.val dv)
    (hRepD : RepR W s Γ ρ dv D)
    (hxSlot : slotVal s x = some (.Neutral (.Var d dv) 0#u32))
    (hExt : ∀ k' sub get, EnvDenotes s env k' sub get → EnvDenotes s env' (k' + 1) sub (extendGet get x)) :
    EnvRepOn W s (Γ.snoc D) (extendRigid ρ d.val) env' ps₀ hnd₀ (k + 1) ls σ.lift (fun _ => True) ∧
    EnvRigidsBelow s (d.val + 1) env' := by
  obtain ⟨sub, get, hden, hsub, hget⟩ := hEnv
  have hden' := hExt k sub get hden
  have hspArgs0 : spineArgs s 0#u32 = some [] := by
    obtain ⟨h0, hst0, hlen0⟩ := hSp0
    unfold spineArgs
    simp [h0, hst0, hlen0]
  have hxRig : ValRigidsBelow s (d.val + 1) x :=
    .neuVar hxSlot (by omega) (valRigidsBelow_weaken (by omega) hRigD) hspArgs0 (fun _ h => by cases h)
  have hxRep : RepR W s (Γ.snoc D) (extendRigid ρ d.val) x (.var (Fin.last n)) := by
    have hρx : extendRigid ρ d.val d.val = some (Fin.last n) := by simp [extendRigid]
    have hDwk : RepR W s (Γ.snoc D) (extendRigid ρ d.val) dv ((Γ.snoc D).get (Fin.last n)) := by
      simpa [Ctx.get] using RepR.wk_snoc D hRepD hRigD
    simpa [applySpineExpr] using
      RepR.neutral (argEs := List.nil) hxSlot (.var hρx hDwk) hspArgs0 rfl (fun i hi => by simp at hi)
  cases hRigE with
  | mk hdenR hallR =>
    obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional hden hdenR
    refine ⟨⟨sub, extendGet get x, hden', hsub, fun i hi _ => ?_⟩,
      .mk hden' fun i u hu => ?_⟩
    · cases i with
      | zero =>
        refine ⟨x, rfl, ?_⟩
        have hlast : (⟨k + 1 - 1 - 0, by omega⟩ : Var (k + 1)) = Fin.last k := Fin.ext (by simp)
        rw [hlast, Subst.lift_last]
        exact hxRep
      | succ j =>
        obtain ⟨u, hgu, hru⟩ := hget j (by omega) trivial
        have hrigU : ValRigidsBelow s d.val u := hallR j u (hgetEq ▸ hgu)
        refine ⟨u, hgu, ?_⟩
        have hcs : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Var (k + 1)) = (⟨k - 1 - j, by omega⟩ : Var k).castSucc :=
          Fin.ext (by simp; omega)
        rw [hcs, Subst.lift_castSucc]
        exact RepR.wk_snoc D hru hrigU
    · cases i with
      | zero =>
        have : u = x := Option.some.inj hu.symm; subst this; exact hxRig
      | succ j =>
        exact valRigidsBelow_weaken (by omega) (hallR j u (hgetEq ▸ hu))

/-! ### 9. `check_telescope_spec` (including `imax` fold, `ANY_SCOPE` insert, and retry arm) -/

/-- Shared postcondition for any `sorts.iter().rev()` `imax` fold loop in `check_telescope_inner`. -/
private def ImaxLoopSpec
    (loop : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → Kernel.nbe.Engine → U32 →
      Result (Kernel.nbe.Engine × U32)) : Prop :=
  ∀ (W : EvalWorld) (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
    (en en' : Kernel.nbe.Engine) (l l' : U32)
    (us : List (Level W.ps.length)) (uAcc : Level W.ps.length),
    SliceEngineWF W en →
    iter.iter.i = 0 →
    List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup) iter.iter.slice.val us →
    UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup l uAcc →
    loop iter en l = Result.ok (en', l') →
      PreservesEngine W en en' ∧
      l'.val < arenaLen en'.s.u.levels ∧
      UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l' (us.foldr Level.imax uAcc) ∧
      ∀ (ps' : List U32) (hnd' : ps'.Nodup) (us' : List (Level ps'.length)) (uAcc' : Level ps'.length),
        List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) ps' hnd') iter.iter.slice.val us' →
        UnivDenotes (arenaCell en.s.u.levels) ps' hnd' l uAcc' →
        UnivDenotes (arenaCell en'.s.u.levels) ps' hnd' l' (us'.foldr Level.imax uAcc')

private theorem forall₂_concat_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {x : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ ysInit yLast, ys = ysInit ++ [yLast] ∧ List.Forall₂ R xs ysInit ∧ R x yLast := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons hLast hNil =>
      cases hNil
      exact ⟨[], _, rfl, .nil, hLast⟩
  | cons a tl ih =>
    cases h with
    | cons hhd htl =>
      obtain ⟨ysInit, yLast, rfl, hInit, hLast⟩ := ih htl
      exact ⟨_ :: ysInit, yLast, rfl, .cons hhd hInit, hLast⟩

private theorem imax_loop_step
    {loop : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → Kernel.nbe.Engine → U32 →
      Result (Kernel.nbe.Engine × U32)}
    (ih : ImaxLoopSpec loop) :
    ImaxLoopSpec (fun iter self l => do
      let (o, iter1) ←
        core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
          (Kernel.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) iter
      match o with
      | none => Result.ok (self, l)
      | some l1 =>
        let (l2, u) ← Kernel.term.Universes.imax self.s.u l1 l
        loop iter1 { self with s := { self.s with u } } l2) := by
  intro W iter en en' l l' us uAcc hen hi0 hFor hAcc hrun
  obtain ⟨⟨o, iter1⟩, hnb, hrun⟩ := bind_eq_ok hrun
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at hnb
  dsimp only [Kernel.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at hnb
  unfold core.slice.iter.IteratorSliceIter.next_back at hnb
  split at hnb
  · next hlt =>
    simp only [bind_ok] at hnb
    rcases Prod.mk.inj (Result.ok_injective hnb) with ⟨rfl, hiter1⟩
    obtain ⟨⟨l2, u'⟩, himax, hrec⟩ := bind_eq_ok hrun
    have hlenPos : 0 < iter.iter.slice.val.length := by omega
    have hlast_eq : iter.iter.slice.val =
        iter.iter.slice.val.take (iter.iter.slice.val.length - 1) ++
          [iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega)] := by
      simpa [List.dropLast_eq_take, List.getLast_eq_getElem] using
        (List.dropLast_append_getLast (List.ne_nil_of_length_pos hlenPos)).symm
    have hForSplit : ∃ usInit uLast, us = usInit ++ [uLast] ∧
        List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup)
          (iter.iter.slice.val.take (iter.iter.slice.val.length - 1)) usInit ∧
        UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup
          (iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega)) uLast := by
      rw [hlast_eq] at hFor
      exact forall₂_concat_inv hFor
    obtain ⟨usInit, uLast, rfl, hForInit, hLastW⟩ := hForSplit
    have hSliceElem : iter.iter.slice[iter.iter.slice.val.length - 1]'(by omega) =
        iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega) := rfl
    rw [hSliceElem] at himax
    obtain ⟨hPres1, _, hden1, hdenAny⟩ := universes_imax_engine_spec hen hLastW hAcc himax
    have hForInit' : List.Forall₂ (UnivDenotes (arenaCell u'.levels) W.ps W.hnodup)
        iter1.iter.slice.val usInit := by
      rw [← hiter1]
      simpa [Slice.from_val] using hForInit.imp fun _ _ hu => hu.mono hPres1.2.storeExt.uLevelsExt
    have hi1_0 : iter1.iter.i = 0 := by rw [← hiter1]; exact hi0
    obtain ⟨hPres2, hl'Lt, hden2, hden2Any⟩ :=
      ih W iter1 { en with s := { en.s with u := u' } } en' l2 l' usInit (uLast.imax uAcc)
        hPres1.1 hi1_0 hForInit' hden1 hrec
    refine ⟨PreservesEngine.trans hPres1 hPres2, hl'Lt, ?_, fun ps' hnd' us' uAcc' hFor' hAcc' => ?_⟩
    · simpa [List.foldr_append] using hden2
    · rw [hlast_eq] at hFor'
      obtain ⟨usInit', uLast', hcat', h1', hLast'⟩ := forall₂_concat_inv hFor'
      rw [hcat', List.foldr_append]; dsimp only [List.foldr]
      have h1'' : List.Forall₂ (UnivDenotes (arenaCell u'.levels) ps' hnd') iter1.iter.slice.val usInit' := by
        rw [← hiter1]
        simpa [Slice.from_val] using h1'.imp fun _ _ hu => hu.mono hPres1.2.storeExt.uLevelsExt
      exact hden2Any ps' hnd' usInit' (uLast'.imax uAcc') h1''
        (hdenAny ps' hnd' uLast' uAcc' hLast' hAcc')
  · next hge =>
    simp only [bind_ok] at hnb
    rcases Prod.mk.inj (Result.ok_injective hnb) with ⟨rfl, rfl⟩
    rcases Prod.mk.inj (Result.ok_injective hrun) with ⟨rfl, rfl⟩
    have hnil : iter.iter.slice.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hFor
    cases hFor
    refine ⟨⟨hen, EngineExtends.refl en⟩, univDenotes_lt_arenaLen hen.1.store.uLevelsWF.mem hAcc, hAcc, ?_⟩
    intro ps' hnd' us' uAcc' hFor' hAcc'
    rw [hnil] at hFor'; cases hFor'; exact hAcc'

private theorem check_telescope_loop0_spec :
    ImaxLoopSpec Kernel.nbe.Engine.check_telescope_inner_loop0_loop0 :=
  Kernel.nbe.Engine.check_telescope_inner_loop0_loop0.fixpoint_induct ImaxLoopSpec
    (by admissible_spec)
    (fun _ ih => imax_loop_step ih)

private theorem check_telescope_loop2_spec :
    ImaxLoopSpec Kernel.nbe.Engine.check_telescope_inner_loop0_loop2 :=
  Kernel.nbe.Engine.check_telescope_inner_loop0_loop2.fixpoint_induct ImaxLoopSpec
    (by admissible_spec)
    (fun _ ih => imax_loop_step ih)

private theorem check_telescope_loop3_spec :
    ImaxLoopSpec Kernel.nbe.Engine.check_telescope_inner_loop0_loop3 :=
  Kernel.nbe.Engine.check_telescope_inner_loop0_loop3.fixpoint_induct ImaxLoopSpec
    (by admissible_spec)
    (fun _ ih => imax_loop_step ih)

private theorem check_telescope_inner_loop0_spec
    (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (e saved_d env1 : U32)
      (sorts : smallvec.SmallVec (Array U32 8#usize) U32)
      {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k))
      (us : List (Level W.ps.length)),
      SliceEngineWF W en →
      CtxWFR W.E W.K Γ →
      env1.val < en.s.envs.val.length →
      EnvRigidsBelow en.s en.d.val env1 →
      EnvAllVars en.s env1 →
      EnvRepOn W en.s Γ ρ env1 W.ps W.hnodup k Level.param Subst.id (fun _ => True) →
      List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup) sorts.data.val us →
      StepOneEvalExpr W en.env e →
      StepOneInferExpr W en.env e →
      ¬ HasFree W.nodes e →
      NoFutureRefs W en.env e →
      (∀ i, i ≥ k → ¬ LooseIn W.nodes e i) →
      ∀ r en', Kernel.nbe.Engine.check_telescope_inner_loop0 en e saved_d env1 sorts = Result.ok (r, en') →
        PreservesEngineAnyD W en en' ∧
        match r with
        | .Err _ => True
        | .Ok l =>
          l.val < arenaLen en'.s.u.levels ∧
          (∃ (e' : Expr W.ζ W.ps.length k) (u : Level W.ps.length),
            UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l (us.foldr Level.imax u) ∧
            ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e' ∧
            (W.E[Γ] ⊢[W.K] e' : .sort u)) ∧
          (∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
            WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
            ∀ {n : Nat} (Γ' : Ctx W'.ζ W'.ps.length 0 n) (ρ' : Nat → Option (Var n))
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup)
              (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
              (e' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n)
              (us' : List (Level W'.ps.length)),
              CtxWFR W'.E W'.K Γ' →
              EnvRepOn W' s' Γ' ρ' env1 ps₀ hnd₀ k ls σ (fun _ => True) →
              List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W'.ps W'.hnodup) sorts.data.val us' →
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
              (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : T) →
              ∃ u' : Level W'.ps.length,
                UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l (us'.foldr Level.imax u') ∧
                (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : .sort u')) := by
  intro W₀ en₀ e₀ saved_d
  let M : (Kernel.nbe.Engine → U32 → Kernel.nbe.EnvId →
      smallvec.SmallVec (Array U32 8#usize) U32 →
      Result ((core.result.Result U32 Kernel.nbe.Failure) × Kernel.nbe.Engine)) → Prop :=
    fun f => ∀ W en e env1 sorts {k} Γ ρ us,
      SliceEngineWF W en → CtxWFR W.E W.K Γ → env1.val < en.s.envs.val.length →
      EnvRigidsBelow en.s en.d.val env1 →
      EnvAllVars en.s env1 →
      EnvRepOn W en.s Γ ρ env1 W.ps W.hnodup k Level.param Subst.id (fun _ => True) →
      List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W.ps W.hnodup) sorts.data.val us →
      StepOneEvalExpr W en.env e → StepOneInferExpr W en.env e →
      ¬ HasFree W.nodes e → NoFutureRefs W en.env e → (∀ i, i ≥ k → ¬ LooseIn W.nodes e i) →
      ∀ r en', f en e env1 sorts = Result.ok (r, en') →
        PreservesEngineAnyD W en en' ∧
        match r with
        | .Err _ => True
        | .Ok l =>
          l.val < arenaLen en'.s.u.levels ∧
          (∃ (e' : Expr W.ζ W.ps.length k) (u : Level W.ps.length),
            UnivDenotes (arenaCell en'.s.u.levels) W.ps W.hnodup l (us.foldr Level.imax u) ∧
            ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e' ∧
            (W.E[Γ] ⊢[W.K] e' : .sort u)) ∧
          (∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
            WorldCompat W W' → StoreExtends en'.s s' → StoreCore W' s' →
            ∀ {n : Nat} (Γ' : Ctx W'.ζ W'.ps.length 0 n) (ρ' : Nat → Option (Var n))
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup)
              (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
              (e' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n)
              (us' : List (Level W'.ps.length)),
              CtxWFR W'.E W'.K Γ' →
              EnvRepOn W' s' Γ' ρ' env1 ps₀ hnd₀ k ls σ (fun _ => True) →
              List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W'.ps W'.hnodup) sorts.data.val us' →
              ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
              (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : T) →
              ∃ u' : Level W'.ps.length,
                UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l (us'.foldr Level.imax u') ∧
                (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : .sort u'))
  refine Kernel.nbe.Engine.check_telescope_inner_loop0.fixpoint_induct saved_d M
    (by admissible_spec)
    ?_ W₀ en₀ e₀
  intro rec ih W en e env1 sorts k Γ ρ us hen hΓ henvLt hRigE hAllVars hEnvRep hSorts
    hEval hInfer hNoFree hNoFut hClosed r en' hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨nd, hnd, h1⟩ := bind_eq_ok hrun
  have hNode := view_node_spec hen.1 hnd
  -- Shared leaf handler for `Bound`, `Sort`, `Const`
  have hLeaf : ∀ (lp : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → Kernel.nbe.Engine → U32 →
        Result (Kernel.nbe.Engine × U32)),
      ImaxLoopSpec lp →
      ∀ (rL : core.result.Result U32 Kernel.nbe.Failure) (enL : Kernel.nbe.Engine),
      (do
        let (r0, self1) ← Kernel.nbe.Engine.infer en true env1 e
        match r0 with
        | core.result.Result.Ok val =>
          let (r1, self2) ← Kernel.nbe.Engine.source_sort_level self1 val env1 e
          match r1 with
          | core.result.Result.Ok val1 =>
            let s ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
              (Kernel.ArrayT8.Insts.SmallvecArray U32) sorts
            let i ← core.slice.Slice.iter s
            let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
              (core.iter.traits.iterator.IteratorSliceIter U32)
              (Kernel.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) i
            let (e1, l) ← lp iter self2 val1
            Result.ok (core.result.Result.Ok l, e1)
          | core.result.Result.Err _ => Result.ok (r1, self2)
        | core.result.Result.Err e1 => Result.ok (core.result.Result.Err e1, self1)) = Result.ok (rL, enL) →
      PreservesEngineAnyD W en enL ∧
      match rL with
      | .Err _ => True
      | .Ok l =>
        l.val < arenaLen enL.s.u.levels ∧
        (∃ (e' : Expr W.ζ W.ps.length k) (u : Level W.ps.length),
          UnivDenotes (arenaCell enL.s.u.levels) W.ps W.hnodup l (us.foldr Level.imax u) ∧
          ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e e' ∧
          (W.E[Γ] ⊢[W.K] e' : .sort u)) ∧
        (∀ (W' : EvalWorld) (s' : Kernel.nbe.Store),
          WorldCompat W W' → StoreExtends enL.s s' → StoreCore W' s' →
          ∀ {n : Nat} (Γ' : Ctx W'.ζ W'.ps.length 0 n) (ρ' : Nat → Option (Var n))
            (ps₀ : List U32) (hnd₀ : ps₀.Nodup)
            (ls : Param ps₀.length → Level W'.ps.length) (σ : Subst W'.ζ W'.ps.length k n)
            (e' : Expr W'.ζ ps₀.length k) (T : Expr W'.ζ W'.ps.length n)
            (us' : List (Level W'.ps.length)),
            CtxWFR W'.E W'.K Γ' →
            EnvRepOn W' s' Γ' ρ' env1 ps₀ hnd₀ k ls σ (fun _ => True) →
            List.Forall₂ (UnivDenotes (arenaCell en.s.u.levels) W'.ps W'.hnodup) sorts.data.val us' →
            ExprDenotes W'.E W'.K W'.B W'.nodes W'.srcLevels ps₀ hnd₀ (varTele k) (fun _ => none) e e' →
            (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : T) →
            ∃ u' : Level W'.ps.length,
              UnivDenotes (arenaCell s'.u.levels) W'.ps W'.hnodup l (us'.foldr Level.imax u') ∧
              (W'.E[Γ'] ⊢[W'.K] (e'{ls}).subst σ : .sort u')) := by
    intro lp hlp rL enL hbody
    obtain ⟨⟨r0, en1⟩, hinf, hb1⟩ := bind_eq_ok hbody
    obtain ⟨hPres1, hInfPost⟩ := (hC W).inferSpec en true env1 e hen henvLt hInfer hNoFree hNoFut
      hAllVars.toStepOneEnvEntries r0 en1 hinf
    cases r0 with
    | Err e1 =>
      rcases Prod.mk.inj (Result.ok_injective hb1) with ⟨rfl, rfl⟩
      exact ⟨hPres1.toAnyD, trivial⟩
    | Ok vt =>
      obtain ⟨hIO, hIF⟩ := hInfPost
      have hIF' := hIF rfl
      obtain ⟨⟨r1, en2⟩, hssl, hb2⟩ := bind_eq_ok hb1
      obtain ⟨hPres2, hSLPost⟩ := (hC W).sourceSortLevelSpec en1 vt env1 e hPres1.1 hIO.1 r1 en2 hssl
      have hPres12 := PreservesEngine.trans hPres1 hPres2
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective hb2) with ⟨rfl, rfl⟩
        exact ⟨hPres12.toAnyD, trivial⟩
      | Ok l0 =>
        have hSLP := hSLPost
        obtain ⟨sl, hsl, hb3⟩ := bind_eq_ok hb2
        obtain ⟨it, hit, hb4⟩ := bind_eq_ok hb3
        obtain ⟨revIt, hrev, hb5⟩ := bind_eq_ok hb4
        obtain ⟨⟨en3, lOut⟩, hfold, hb6⟩ := bind_eq_ok hb5
        rcases Prod.mk.inj (Result.ok_injective hb6) with ⟨rfl, rfl⟩
        have hrevEq : revIt = ⟨{ slice := sorts.data.slice, i := 0 }⟩ := by
          have hsEq : sl = sorts.data.slice := (Result.ok_injective hsl).symm
          have hitEq : it = { slice := sl, i := 0 } := (Result.ok_injective hit).symm
          have hrEq : revIt = ⟨it⟩ := (Result.ok_injective hrev).symm
          rw [hrEq, hitEq, hsEq]
        subst hrevEq
        -- Obtain `e'` and `u0` at `W`
        have hEnv12 : EnvRepOn W en2.s Γ ρ env1 W.ps W.hnodup k Level.param Subst.id (LooseIn W.nodes e) := by
          obtain ⟨sub, get, hden, hsub, hget⟩ := envRepOn_mono hPres12.2.storeExt hEnvRep
          exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩
        have hEnvTyp : EnvTypedOn W Γ Subst.id (LooseIn W.nodes e) := fun i hi _ =>
          ⟨Γ.get ⟨k - 1 - i, by omega⟩, by rw [W.hK] at hΓ ⊢; exact hΓ.var ⟨k - 1 - i, by omega⟩⟩
        obtain ⟨e', T', hDenE, hRepT, hTypE, _⟩ := hIF'.2.2 W en2.s (WorldCompat.refl W) rfl rfl rfl
          hPres2.2.storeExt hPres2.1.1.store.toStoreCore Γ ρ Subst.id hΓ hEnv12 hEnvTyp
        rw [Expr.subst_id] at hTypE
        obtain ⟨lS, hTS⟩ : ∃ lS : Level W.ps.length, W.E[Γ] ⊢[W.K] T' : .sort lS := by
          rw [W.hK] at hTypE ⊢; exact hTypE.regular
        obtain ⟨u0, hDenL0, hEqSort⟩ := hSLP.2 W en2.s (WorldCompat.refl W) (StoreExtends.refl _)
          hPres2.1.1.store.toStoreCore Γ ρ T' (.sort lS) hΓ hRepT hTS
        have hTypSort : W.E[Γ] ⊢[W.K] e' : .sort u0 := by
          rw [W.hK] at hTypE hEqSort ⊢; exact hEqSort.defeqDF hTypE
        have hSorts2 : List.Forall₂ (UnivDenotes (arenaCell en2.s.u.levels) W.ps W.hnodup)
            sorts.data.slice.val us :=
          hSorts.imp fun _ _ hu => hu.mono hPres12.2.storeExt.uLevelsExt
        obtain ⟨hPres3, hlOutLt, hDenOutW, hDenOutAny⟩ := hlp W _ en2 en3 l0 lOut us u0
          hPres2.1 rfl hSorts2 hDenL0 hfold
        have hPres13 := PreservesEngine.trans hPres12 hPres3
        refine ⟨hPres13.toAnyD, hlOutLt, ⟨e', u0, hDenOutW, hDenE, hTypSort⟩, ?_⟩
        intro W' s' hW' hs' hCore' n Γ' ρ' ps₀ hnd₀ ls σ e'₁ T₁ us' hΓ' hEnv' hSorts' hDen' hTyp'
        have hEnvL' : EnvRepOn W' s' Γ' ρ' env1 ps₀ hnd₀ k ls σ (LooseIn W'.nodes e) := by
          obtain ⟨sub, get, hden, hsub, hget⟩ := hEnv'
          exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩
        obtain ⟨T₁', hRepT₁, hTyp₁'⟩ := hIO.2.2 W' s' hW' (hPres2.2.storeExt.trans (hPres3.2.storeExt.trans hs'))
          hCore' Γ' ρ' ps₀ hnd₀ k ls σ e'₁ T₁ hΓ' hDen' hEnvL' hTyp'
        obtain ⟨lS₁, hTS₁⟩ : ∃ lS₁ : Level W'.ps.length, W'.E[Γ'] ⊢[W'.K] T₁' : .sort lS₁ := by
          rw [W'.hK] at hTyp₁' ⊢; exact hTyp₁'.regular
        obtain ⟨u₁, hDenL0', hEqSort'⟩ := hSLP.2 W' s' hW' (hPres3.2.storeExt.trans hs')
          hCore' Γ' ρ' T₁' (.sort lS₁) hΓ' hRepT₁ hTS₁
        have hTypSort' : W'.E[Γ'] ⊢[W'.K] (e'₁{ls}).subst σ : .sort u₁ := by
          rw [W'.hK] at hTyp₁' hEqSort' ⊢; exact hEqSort'.defeqDF hTyp₁'
        have hDenL0_en2 : UnivDenotes (arenaCell en2.s.u.levels) W'.ps W'.hnodup l0 u₁ :=
          univDenotes_reflect_of_lt hPres2.1.1.store.uLevelsWF
            (hPres3.2.storeExt.uLevelsExt.trans hs'.uLevelsExt) hSLP.1 hDenL0'
        have hSorts2' : List.Forall₂ (UnivDenotes (arenaCell en2.s.u.levels) W'.ps W'.hnodup)
            sorts.data.slice.val us' :=
          hSorts'.imp fun _ _ hu => hu.mono hPres12.2.storeExt.uLevelsExt
        exact ⟨u₁, (hDenOutAny W'.ps W'.hnodup us' u₁ hSorts2' hDenL0_en2).mono hs'.uLevelsExt, hTypSort'⟩
  -- Dispatch on `nd`
  cases nd with
  | Bound _ => exact hLeaf _ check_telescope_loop0_spec r en' h1
  | «Sort» _ => exact hLeaf _ check_telescope_loop2_spec r en' h1
  | Const _ _ => exact hLeaf _ check_telescope_loop3_spec r en' h1
  | Free _ | App _ _ | Lam _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
    cases hEval with
    | bound hn | sort hn | constOpaque hn _ | pi hn _ _ _ => simp [hNode] at hn
  | Pi dom body =>
    cases hEval with
    | bound hn | sort hn | constOpaque hn _ => simp [hNode] at hn
    | pi hn _ hEvalD hEvalB =>
      cases Option.some.inj (hNode.symm.trans hn)
      cases hInfer with
      | bound hn' | sort hn' | constMono hn' | lam hn' _ _ _ _ | app hn' _ _ _ _ => simp [hNode] at hn'
      | pi hn' _ _ hInferD hInferB =>
        cases Option.some.inj (hNode.symm.trans hn')
        have hNoFreeD : ¬ HasFree W.nodes dom := fun hf => hNoFree (.piDom hNode hf)
        have hNoFreeB : ¬ HasFree W.nodes body := fun hf => hNoFree (.piBody hNode hf)
        have hNoFutD : NoFutureRefs W en.env dom := fun c hc hget =>
          hNoFut c (.piDom hNode hc) hget
        have hNoFutB : NoFutureRefs W en.env body := fun c hc hget =>
          hNoFut c (.piBody hNode hc) hget
        have hClosedB : ∀ i, i ≥ k + 1 → ¬ LooseIn W.nodes body i := by
          intro i hi hlb
          cases i with
          | zero => omega
          | succ j => exact hClosed j (by omega) (.piBody hNode hlb)
        obtain ⟨i0, _, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, _, h3⟩ := bind_eq_ok h2
        split at h3
        · obtain ⟨d, _, h4⟩ := bind_eq_ok h3
          obtain ⟨f, _, h5⟩ := bind_eq_ok h4
          rcases Prod.mk.inj (Result.ok_injective h5) with ⟨rfl, rfl⟩
          exact ⟨⟨hen, EngineExtendsAnyD.refl en⟩, trivial⟩
        · obtain ⟨⟨r0, en1⟩, hinf, h4⟩ := bind_eq_ok h3
          obtain ⟨hPres1, hInfPost⟩ := (hC W).inferSpec en true env1 dom hen henvLt hInferD hNoFreeD hNoFutD
            hAllVars.toStepOneEnvEntries r0 en1 hinf
          cases r0 with
          | Err e1 =>
            rcases Prod.mk.inj (Result.ok_injective h4) with ⟨rfl, rfl⟩
            exact ⟨hPres1.toAnyD, trivial⟩
          | Ok vt =>
            obtain ⟨hIO_D, hIF_D⟩ := hInfPost
            have hIF_D' := hIF_D rfl
            obtain ⟨⟨r1, en2⟩, hssl, h5⟩ := bind_eq_ok h4
            obtain ⟨hPres2, hSLPost⟩ := (hC W).sourceSortLevelSpec en1 vt env1 dom hPres1.1 hIO_D.1 r1 en2 hssl
            have hPres12 := PreservesEngine.trans hPres1 hPres2
            cases r1 with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h5) with ⟨rfl, rfl⟩
              exact ⟨hPres12.toAnyD, trivial⟩
            | Ok lDom =>
              have hSLP := hSLPost
              obtain ⟨sorts1, hsorts1, h6⟩ := bind_eq_ok h5
              obtain ⟨⟨r2, en3⟩, heval, h7⟩ := bind_eq_ok h6
              have henvLt2 : env1.val < en2.s.envs.val.length := lt_of_lt_of_le henvLt hPres12.2.storeExt.envsLen
              obtain ⟨hPres3, hEvPost⟩ := (hC W).evalSpec en2 env1 dom hPres2.1 henvLt2
                (hPres12.2.envEq.symm ▸ hEvalD) hNoFreeD (hPres12.2.envEq.symm ▸ hNoFutD) r2 en3 heval
              have hPres13 := PreservesEngine.trans hPres12 hPres3
              cases r2 with
              | Err e1 =>
                rcases Prod.mk.inj (Result.ok_injective h7) with ⟨rfl, rfl⟩
                exact ⟨hPres13.toAnyD, trivial⟩
              | Ok vDom =>
                have hEvP := hEvPost
                obtain ⟨⟨x, en4⟩, hfr, h8⟩ := bind_eq_ok h7
                obtain ⟨hPres4, hxLt, hxSlot, _⟩ := hH.fresh W en3 en3.d vDom x en4 hPres3.1 hEvP.1 hfr
                have hPres14 := PreservesEngine.trans hPres13 hPres4
                obtain ⟨i2, hi2, h9⟩ := bind_eq_ok h8
                have hi2Val : i2.val = en4.d.val + 1 := by
                  have hs := UScalar.add_equiv en4.d 1#u32
                  rw [hi2] at hs; simp only [Result.match.ok] at hs; exact hs.2.1
                obtain ⟨⟨env2, en5⟩, hextEnv, h10⟩ := bind_eq_ok h9
                have henvLt4 : env1.val < en4.s.envs.val.length := lt_of_lt_of_le henvLt hPres14.2.storeExt.envsLen
                obtain ⟨hPres5, henv2Lt, henv2Den⟩ := hH.extend W { en4 with d := i2 } env1 x env2 en5
                  hPres4.1.withD henvLt4 hxLt hextEnv
                have hPres15Any : PreservesEngineAnyD W en en5 :=
                  PreservesEngineAnyD.trans hPres14.toAnyD ⟨hPres5.1, hPres5.2.toAnyD.withD_left⟩
                have hse15 := hPres15Any.2.storeExt
                -- Type `dom` in `W.E[Γ]` and evaluate `vDom` to `D''` with `D' ≡ D'' : .sort uDom`
                have hEnv5 : EnvRepOn W en5.s Γ ρ env1 W.ps W.hnodup k Level.param Subst.id (fun _ => True) :=
                  envRepOn_mono hse15 hEnvRep
                have hEnv5L : EnvRepOn W en5.s Γ ρ env1 W.ps W.hnodup k Level.param Subst.id (LooseIn W.nodes dom) := by
                  obtain ⟨sub, get, hden, hsub, hget⟩ := hEnv5
                  exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩
                have hEnvTyp5 : EnvTypedOn W Γ Subst.id (LooseIn W.nodes dom) := fun i hi _ =>
                  ⟨Γ.get ⟨k - 1 - i, by omega⟩, by rw [W.hK] at hΓ ⊢; exact hΓ.var ⟨k - 1 - i, by omega⟩⟩
                obtain ⟨D', T_D, hDenD, hRepTD, hTypD, _⟩ := hIF_D'.2.2 W en5.s (WorldCompat.refl W) rfl rfl rfl
                  (hPres2.2.storeExt.trans (hPres3.2.storeExt.trans (hPres4.2.storeExt.trans hPres5.2.storeExt)))
                  hPres5.1.1.store.toStoreCore Γ ρ Subst.id hΓ hEnv5L hEnvTyp5
                rw [Expr.subst_id] at hTypD
                obtain ⟨lS_D, hTSD⟩ : ∃ lS_D : Level W.ps.length, W.E[Γ] ⊢[W.K] T_D : .sort lS_D := by
                  rw [W.hK] at hTypD ⊢; exact hTypD.regular
                obtain ⟨uDom, hDenLDom, hEqSortD⟩ := hSLP.2 W en5.s (WorldCompat.refl W)
                  (hPres3.2.storeExt.trans (hPres4.2.storeExt.trans hPres5.2.storeExt))
                  hPres5.1.1.store.toStoreCore Γ ρ T_D (.sort lS_D) hΓ hRepTD hTSD
                have hTypDSort : W.E[Γ] ⊢[W.K] D' : .sort uDom := by
                  rw [W.hK] at hTypD hEqSortD ⊢; exact hEqSortD.defeqDF hTypD
                obtain ⟨D'', hRepD'', hEqD'D''⟩ := hEvP.2.2 W en5.s (WorldCompat.refl W)
                  (hPres4.2.storeExt.trans hPres5.2.storeExt) hPres5.1.1.store.toStoreCore
                  Γ ρ W.ps W.hnodup k Level.param Subst.id D' hΓ hDenD hEnv5L
                have hD'EqD'' : W.E[Γ] ⊢[W.K] D' ≡ D'' : .sort uDom := by
                  simpa [Expr.instL_param, Expr.subst_id] using hEqD'D'' (.sort uDom) (by simpa [Expr.instL_param, Expr.subst_id] using hTypDSort)
                have hTypD''Sort : W.E[Γ] ⊢[W.K] D'' : .sort uDom := by
                  rw [W.hK] at hD'EqD'' ⊢; exact hD'EqD''.right
                have hΓ' : CtxWFR W.E W.K (Γ.snoc D'') := by
                  rw [W.hK] at hΓ hTypD''Sort ⊢; exact .snoc hΓ ⟨uDom, hTypD''Sort⟩
                have hd4Eq : en4.d = en.d := hPres14.2.dEq
                have hd5Eq : en5.d = i2 := hPres5.2.dEq
                have hRigE5 : EnvRigidsBelow en5.s en.d.val env1 := envRigidsBelow_mono hse15 hRigE
                have hRigD5 : ValRigidsBelow en5.s en.d.val vDom :=
                  hEvP.2.1 en5.s en.d.val (hPres4.2.storeExt.trans hPres5.2.storeExt)
                    (envRigidsBelow_mono hPres13.2.storeExt hRigE |> fun h => envRigidsBelow_mono (hPres4.2.storeExt.trans hPres5.2.storeExt) h)
                have hxSlot5 : slotVal en5.s x = some (.Neutral (.Var en.d vDom) 0#u32) := by
                  rw [← hPres13.2.dEq]; exact slotVal_mono hPres5.2.storeExt hxSlot
                obtain ⟨hEnv2Rep, hRigEnv2⟩ := envRepOn_snoc_fresh hPres5.1.1.store.spinesNonEmpty
                  hEnv5 hRigE5 hRigD5 hRepD'' hxSlot5 henv2Den
                have hRigEnv2' : EnvRigidsBelow en5.s en5.d.val env2 := by
                  rw [hd5Eq, hi2Val, hd4Eq]; exact hRigEnv2
                have hEnv2RepId : EnvRepOn W en5.s (Γ.snoc D'') (extendRigid ρ en.d.val) env2
                    W.ps W.hnodup (k + 1) Level.param Subst.id (fun _ => True) := by
                  simpa [Subst.lift_id] using hEnv2Rep
                have hsorts1Val : sorts1.data.val = sorts.data.val ++ [lDom] := by
                  unfold smallvec.SmallVec.push at hsorts1
                  obtain ⟨v', hv', hok⟩ := bind_eq_ok hsorts1
                  have := Result.ok_injective hok; subst this
                  exact vec_push_val hv'
                have hSorts1 : List.Forall₂ (UnivDenotes (arenaCell en5.s.u.levels) W.ps W.hnodup)
                    sorts1.data.val (us ++ [uDom]) := by
                  rw [hsorts1Val]
                  exact forall₂_append (hSorts.imp fun _ _ hu => hu.mono hse15.uLevelsExt)
                    (.cons hDenLDom .nil)
                have hAllVars2 : EnvAllVars en5.s env2 :=
                  EnvAllVars.snoc_var hPres5.1.1.store.toStoreCore
                    (lt_of_lt_of_le henvLt hse15.envsLen)
                    (hAllVars.mono hen.1.store.toStoreCore hse15 henvLt)
                    hxSlot5 henv2Den
                obtain ⟨hPresRec, hRecPost⟩ := ih W en5 body env2 sorts1 (Γ.snoc D'') (extendRigid ρ en.d.val)
                  (us ++ [uDom]) hPres5.1 hΓ' henv2Lt hRigEnv2' hAllVars2 hEnv2RepId hSorts1
                  (hPres15Any.2.envEq.symm ▸ hEvalB) (hPres15Any.2.envEq.symm ▸ hInferB)
                  hNoFreeB (hPres15Any.2.envEq.symm ▸ hNoFutB) hClosedB r en' h10
                refine ⟨PreservesEngineAnyD.trans hPres15Any hPresRec, ?_⟩
                cases r with
                | Err _ => trivial
                | Ok l =>
                  obtain ⟨hlLt, ⟨B', uBody, hDenL, hDenB, hTypB⟩, hAny⟩ := hRecPost
                  -- Convert `B' : .sort uBody` from `Γ.snoc D''` back to `Γ.snoc D'`!
                  have hCtxC : CtxConv W.E (Γ.snoc D') (Γ.snoc D'') := by
                    rw [W.hK] at hΓ hD'EqD''
                    exact .snoc (CtxConv.refl hΓ) (.ofDefEq hD'EqD'')
                  have hTypB' : W.E[Γ.snoc D'] ⊢[W.K] B' : .sort uBody := by
                    rw [W.hK] at hTypB ⊢; exact hCtxC.toLeft hTypB
                  have hTypPi : W.E[Γ] ⊢[W.K] .forallE D' B' : .sort (uDom.imax uBody) := by
                    rw [W.hK] at hTypDSort hTypB' ⊢; exact .forallEDF hTypDSort hTypB' hTypB'
                  have hDenPi : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup
                      (varTele k) (fun _ => none) e (.forallE D' B') :=
                    .pi hNode hDenD (ExprDenotes.retele_projFree hEvalB.projFree (Ξ₂ := (varTele k).snocVar D') hDenB)
                  refine ⟨hlLt, ⟨.forallE D' B', uDom.imax uBody, by simpa [List.foldr_append] using hDenL, hDenPi, hTypPi⟩, ?_⟩
                  -- Arbitrary future world `W'` (`InferOnlyPost` half)
                  intro W' s' hW' hs' hCore' n Γ₁ ρ₁ ps₀ hnd₀ ls σ e₁' T₁ us' hΓ₁ hEnv₁ hSorts' hDen₁ hTyp₁
                  cases hDen₁ with
                  | @pi _ _ _ _ _ _ _ d₁' b₁' hn₁ hDenD₁ hDenB₁ =>
                    cases Option.some.inj (hW'.nodesExt _ _ hNode |>.symm.trans hn₁)
                    have hSe_en1 : StoreExtends en1.s s' :=
                      (hPres2.2.storeExt.trans (hPres3.2.storeExt.trans (hPres4.2.storeExt.trans
                        (hPres5.2.storeExt.trans (hPresRec.2.storeExt.trans hs')))))
                    have hSe_en2 : StoreExtends en2.s s' :=
                      (hPres3.2.storeExt.trans (hPres4.2.storeExt.trans (hPres5.2.storeExt.trans (hPresRec.2.storeExt.trans hs'))))
                    have hSe_en3 : StoreExtends en3.s s' :=
                      (hPres4.2.storeExt.trans (hPres5.2.storeExt.trans (hPresRec.2.storeExt.trans hs')))
                    have hSe_en5 : StoreExtends en5.s s' := hPresRec.2.storeExt.trans hs'
                    have hPiTyp : W'.E[Γ₁] ⊢[W'.K] .forallE ((d₁'{ls}).subst σ) ((b₁'{ls}).subst σ.lift) : T₁ := by
                      simpa [Expr.instL, Expr.subst] using hTyp₁
                    have ⟨u₁D, u₁B, hTypD₁, hTypB₁⟩ :
                        ∃ u₁D u₁B, (W'.E[Γ₁] ⊢[W'.K] (d₁'{ls}).subst σ : .sort u₁D) ∧
                          (W'.E[Γ₁.snoc ((d₁'{ls}).subst σ)] ⊢[W'.K] (b₁'{ls}).subst σ.lift : .sort u₁B) := by
                      rw [W'.hK] at hPiTyp ⊢
                      obtain ⟨⟨u₁D, h1⟩, ⟨u₁B, h2⟩⟩ := hPiTyp.forallE_inv
                      exact ⟨u₁D, u₁B, h1, h2⟩
                    have hEnv₁L : EnvRepOn W' s' Γ₁ ρ₁ env1 ps₀ hnd₀ k ls σ (LooseIn W'.nodes dom) := by
                      obtain ⟨sub, get, hden, hsub, hget⟩ := hEnv₁
                      exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩
                    obtain ⟨T₁D, hRepT₁D, hTypD₁'⟩ := hIO_D.2.2 W' s' hW' hSe_en1 hCore' Γ₁ ρ₁ ps₀ hnd₀ k ls σ d₁' (.sort u₁D)
                      hΓ₁ hDenD₁ hEnv₁L hTypD₁
                    obtain ⟨lS₁D, hTS₁D⟩ : ∃ lS₁D : Level W'.ps.length, W'.E[Γ₁] ⊢[W'.K] T₁D : .sort lS₁D := by
                      rw [W'.hK] at hTypD₁' ⊢; exact hTypD₁'.regular
                    obtain ⟨u₁D', hDenLDom', hEqSortD₁⟩ := hSLP.2 W' s' hW' hSe_en2 hCore' Γ₁ ρ₁ T₁D (.sort lS₁D) hΓ₁ hRepT₁D hTS₁D
                    have hTypD₁Sort : W'.E[Γ₁] ⊢[W'.K] (d₁'{ls}).subst σ : .sort u₁D' := by
                      rw [W'.hK] at hTypD₁' hEqSortD₁ ⊢; exact hEqSortD₁.defeqDF hTypD₁'
                    obtain ⟨D₁'', hRepD₁'', hEqD₁⟩ := hEvP.2.2 W' s' hW' hSe_en3 hCore' Γ₁ ρ₁ ps₀ hnd₀ k ls σ d₁'
                      hΓ₁ hDenD₁ hEnv₁L
                    have hD₁Eq : W'.E[Γ₁] ⊢[W'.K] (d₁'{ls}).subst σ ≡ D₁'' : .sort u₁D' := hEqD₁ (.sort u₁D') hTypD₁Sort
                    have hΓ₁' : CtxWFR W'.E W'.K (Γ₁.snoc D₁'') := by
                      rw [W'.hK] at hΓ₁ hD₁Eq ⊢; exact .snoc hΓ₁ ⟨u₁D', hD₁Eq.right⟩
                    have hCtxC₁ : CtxConv W'.E (Γ₁.snoc ((d₁'{ls}).subst σ)) (Γ₁.snoc D₁'') := by
                      rw [W'.hK] at hΓ₁ hD₁Eq; exact .snoc (CtxConv.refl hΓ₁) (.ofDefEq hD₁Eq)
                    have hTypB₁'' : W'.E[Γ₁.snoc D₁''] ⊢[W'.K] (b₁'{ls}).subst σ.lift : .sort u₁B := by
                      rw [W'.hK] at hTypB₁ ⊢; exact hCtxC₁.toRight hTypB₁
                    -- Extend `EnvRepOn` in `W'` with `x`
                    have hRigE_s' : EnvRigidsBelow s' en.d.val env1 := envRigidsBelow_mono hSe_en5 hRigE5
                    have hRigD_s' : ValRigidsBelow s' en.d.val vDom := hEvP.2.1 s' en.d.val hSe_en3 hRigE_s'
                    have hxSlot_s' : slotVal s' x = some (.Neutral (.Var en.d vDom) 0#u32) :=
                      slotVal_mono hSe_en5 hxSlot5
                    have henv2Den_s' : ∀ k' sub get, EnvDenotes s' env1 k' sub get →
                        EnvDenotes s' env2 (k' + 1) sub (extendGet get x) := by
                      intro k' sub get hdenS'
                      obtain ⟨k0, sub0, get0, hden5⟩ := hPres5.1.1.store.acyclic.2.1 env1 (lt_of_lt_of_le henvLt hse15.envsLen)
                      obtain ⟨rfl, rfl, hgetEq⟩ := EnvDenotes.functional (hden5.mono hSe_en5) hdenS'
                      subst hgetEq
                      exact (henv2Den k0 sub0 get0 hden5).mono hSe_en5
                    obtain ⟨hEnv2Rep', _⟩ := envRepOn_snoc_fresh hCore'.spinesNonEmpty
                      hEnv₁ hRigE_s' hRigD_s' hRepD₁'' hxSlot_s' henv2Den_s'
                    have hDenLDom'_5 : UnivDenotes (arenaCell en5.s.u.levels) W'.ps W'.hnodup lDom u₁D' :=
                      univDenotes_reflect_of_lt hPres5.1.1.store.uLevelsWF hSe_en5.uLevelsExt
                        (lt_of_lt_of_le hSLP.1 (arenaExtends_len_le hPres2.1.1.store.uLevelsWF.mem
                          hPres5.1.1.store.uLevelsWF.mem
                          (hPres3.2.storeExt.uLevelsExt.trans (hPres4.2.storeExt.uLevelsExt.trans hPres5.2.storeExt.uLevelsExt))))
                        hDenLDom'
                    have hSorts1' : List.Forall₂ (UnivDenotes (arenaCell en5.s.u.levels) W'.ps W'.hnodup)
                        sorts1.data.val (us' ++ [u₁D']) := by
                      rw [hsorts1Val]
                      exact forall₂_append (hSorts'.imp fun _ _ hu => hu.mono hse15.uLevelsExt)
                        (.cons hDenLDom'_5 .nil)
                    have hDenB₁_vt := ExprDenotes.retele_projFree (hEvalB.projFree.mono_nodes hW'.nodesExt)
                      (Ξ₂ := varTele (k + 1)) hDenB₁
                    obtain ⟨u₁B', hDenL', hTypB₁'⟩ := hAny W' s' hW' hs' hCore' (Γ₁.snoc D₁'') (extendRigid ρ₁ en.d.val)
                      ps₀ hnd₀ ls σ.lift b₁' (.sort u₁B) (us' ++ [u₁D']) hΓ₁' hEnv2Rep' hSorts1' hDenB₁_vt hTypB₁''
                    have hTypB₁_back : W'.E[Γ₁.snoc ((d₁'{ls}).subst σ)] ⊢[W'.K] (b₁'{ls}).subst σ.lift : .sort u₁B' := by
                      rw [W'.hK] at hTypB₁' ⊢; exact hCtxC₁.toLeft hTypB₁'
                    have hPiFinal : W'.E[Γ₁] ⊢[W'.K] .forallE ((d₁'{ls}).subst σ) ((b₁'{ls}).subst σ.lift) : .sort (u₁D'.imax u₁B') := by
                      rw [W'.hK] at hTypD₁Sort hTypB₁_back ⊢; exact .forallEDF hTypD₁Sort hTypB₁_back hTypB₁_back
                    exact ⟨u₁D'.imax u₁B', by simpa [List.foldr_append] using hDenL', by simpa [Expr.instL, Expr.subst] using hPiFinal⟩
                  | _ => simp [hW'.nodesExt _ _ hNode] at *

private theorem root_env_rep {W : EvalWorld} {s : Kernel.nbe.Store} (hCore : StoreCore W s)
    {n : Nat} (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n)) :
    EnvRepOn W s Γ ρ ROOT_ENV W.ps W.hnodup 0 Level.param (fun x => x.elim0) (fun _ => True) ∧
    EnvRigidsBelow s 0 ROOT_ENV := by
  have hden : EnvDenotes s ROOT_ENV 0 NONE_U32 (fun _ => none) := EnvDenotes.ofRoot hCore
  have hsub : SubstDenotes W s NONE_U32 W.ps W.hnodup Level.param :=
    Or.inl ⟨rfl, rfl, fun _ => rfl⟩
  exact ⟨⟨NONE_U32, fun _ => none, hden, hsub, fun i hi => by omega⟩,
    .mk hden fun i u hu => by cases hu⟩

private theorem noParam_factor_eval {W : EvalWorld} {env : Kernel.env.Environment}
    (hConstCoords : ∀ o rc, W.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    {e : U32} (hev : StepOneEvalExpr W env e)
    (hnp : NoLevelParam W.nodes W.srcLevels e)
    {k : Nat} {r : Expr W.ζ W.ps.length k}
    (hden : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) e r) :
    ∃ r₀ : Expr W.ζ 0 k,
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels List.nil List.nodup_nil (varTele k) (fun _ => none) e r₀ ∧
      r = r₀{(Fin.elim0 : Param 0 → Level W.ps.length)} := by
  induction hev generalizing k r with
  | bound hn =>
    cases hden with | bound hlt hn' => cases Option.some.inj (hn.symm.trans hn'); exact ⟨.var _, .bound hlt hn, rfl⟩ | _ => simp [hn] at *
  | @sort _ l hn =>
    cases hnp with
    | sort hn' hlnp =>
      cases Option.some.inj (hn.symm.trans hn')
      cases hden with
      | sort hn'' hu =>
        cases Option.some.inj (hn.symm.trans hn'')
        obtain ⟨u₀, rfl, hAll⟩ := levelNoParam_factor hlnp hu
        have hfn : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun x => x.elim0
        have hu₀ : UnivDenotes W.srcLevels List.nil List.nodup_nil l u₀ := by
          simpa [hfn] using hAll W.srcLevels (fun _ _ h => h) List.nil List.nodup_nil
        exact ⟨.sort u₀, .sort hn hu₀, rfl⟩
      | _ => simp [hn] at *
    | _ => simp [hn] at *
  | constOpaque hn _ =>
    cases hden with
    | const hn' hres hco hls hdc =>
      cases Option.some.inj (hn.symm.trans hn')
      cases hls
      obtain ⟨ck, nl, η, rfl⟩ := hConstCoords _ _ hco
      simp only [denoteCoord, listToFinFun, List.length_nil] at hdc
      by_cases hlen : (0 : Nat) = nl
      · simp only [hlen, ↓reduceDIte, Option.map_some, Option.some.injEq] at hdc; subst hdc; subst hlen
        refine ⟨(Expr.const η (fun i => ([] : List (Level 0))[i.val]'(by omega))).wkClosed,
          .const hn hres hco .nil (by simp [denoteCoord, listToFinFun]), ?_⟩
        simp only [Expr.wkClosed_const, InstLevel.inst, Expr.instL]
        congr 1; funext i; exact Fin.elim0 i
      · simp only [hlen, ↓reduceDIte, Option.map_none] at hdc; cases hdc
    | _ => simp [hn] at *
  | pi hn _ hevD hevB ihd ihb =>
    cases hnp with
    | pi hn' hnpD hnpB =>
      cases Option.some.inj (hn.symm.trans hn')
      cases hden with
      | pi hn'' hd hb =>
        cases Option.some.inj (hn.symm.trans hn'')
        obtain ⟨d₀, hd₀, rfl⟩ := ihd hnpD hd
        have hb_vt := ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := varTele (k + 1)) hb
        obtain ⟨b₀, hb₀, rfl⟩ := ihb hnpB hb_vt
        exact ⟨.forallE d₀ b₀,
          .pi hn hd₀ (ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := (varTele k).snocVar d₀) hb₀), rfl⟩
      | _ => simp [hn] at *
    | _ => simp [hn] at *

/-- Transporting `ExprDenotes` from `(W₁, [])` along `EnvCompat W₁ W₂ ext` + monotone arenas
and instantiating levels to `W₂.ps` via `Fin.elim0` (using only `W₁.B`'s const-coord property). -/
private theorem exprDenotes_nil_mono_inst {W₁ W₂ : EvalWorld} {ext : W₁.E.as ⟶ W₂.E.as}
    {env : Kernel.env.Environment}
    (hEnv : EnvCompat W₁ W₂ ext)
    (hNodes : ∀ i nd, W₁.nodes i = some nd → W₂.nodes i = some nd)
    (hSrc : ∀ i lv, W₁.srcLevels i = some lv → W₂.srcLevels i = some lv)
    (hConstCoords : ∀ o rc, W₁.B.coord o = some rc → ∃ k nl η, rc = .const k nl η)
    {e : U32} (hev : StepOneEvalExpr W₁ env e) {k : Nat} {r₀ : Expr W₁.ζ 0 k}
    (hden : ExprDenotes W₁.E W₁.K W₁.B W₁.nodes W₁.srcLevels List.nil List.nodup_nil (varTele k) (fun _ => none) e r₀) :
    ExprDenotes W₂.E W₂.K W₂.B W₂.nodes W₂.srcLevels W₂.ps W₂.hnodup (varTele k) (fun _ => none) e
      ((r₀.map ext.sigs){(Fin.elim0 : Param 0 → Level W₂.ps.length)}) := by
  have hU : ∀ {idx : U32} {u₀ : Level 0},
      UnivDenotes W₁.srcLevels List.nil List.nodup_nil idx u₀ →
      UnivDenotes W₂.srcLevels W₂.ps W₂.hnodup idx (u₀{(Fin.elim0 : Param 0 → Level W₂.ps.length)}) := by
    intro idx u₀ ⟨rl, hrl, heqU⟩
    let fe : Param 0 → Level W₂.ps.length := Fin.elim0
    have hrec : ∀ {idx : U32} {rl : RawLevel ([] : List U32).length},
        RawUnivDenotes W₁.srcLevels ([] : List U32) List.nodup_nil idx rl →
        ∃ rl' : RawLevel W₂.ps.length, RawUnivDenotes W₂.srcLevels W₂.ps W₂.hnodup idx rl' ∧
          (⟦rl'⟧ : Level W₂.ps.length) = (⟦rl⟧ : Level 0){fe} := by
      intro idx rl hrl; induction hrl with
      | zero hi => exact ⟨.zero, .zero (hSrc _ _ hi), rfl⟩
      | param _ _ => exact Fin.elim0 ‹_›
      | succ hi _ ih =>
        obtain ⟨r', h', e'⟩ := ih
        exact ⟨.succ r', .succ (hSrc _ _ hi) h', by change Level.succ ⟦r'⟧ = (Level.succ ⟦_⟧){fe}; rw [e', Level.inst_succ]⟩
      | max hi _ _ i1 i2 =>
        obtain ⟨r1, h1, e1⟩ := i1; obtain ⟨r2, h2, e2⟩ := i2
        exact ⟨.max r1 r2, .max (hSrc _ _ hi) h1 h2, by change Level.max ⟦r1⟧ ⟦r2⟧ = (Level.max ⟦_⟧ ⟦_⟧){fe}; rw [e1, e2]; rfl⟩
      | imax hi _ _ i1 i2 =>
        obtain ⟨r1, h1, e1⟩ := i1; obtain ⟨r2, h2, e2⟩ := i2
        exact ⟨.imax r1 r2, .imax (hSrc _ _ hi) h1 h2, by change Level.imax ⟦r1⟧ ⟦r2⟧ = (Level.imax ⟦_⟧ ⟦_⟧){fe}; rw [e1, e2, Level.inst_imax]⟩
    obtain ⟨rl', hrl', heq⟩ := hrec hrl
    exact ⟨rl', hrl', by rw [heq, heqU]; rfl⟩
  induction hev generalizing k r₀ with
  | bound hn =>
    cases hden with | bound hlt hn' => cases Option.some.inj (hn.symm.trans hn'); exact .bound hlt (hNodes _ _ hn) | _ => simp [hn] at *
  | sort hn =>
    cases hden with
    | sort hn' hu => cases Option.some.inj (hn.symm.trans hn'); exact .sort (hNodes _ _ hn) (hU hu)
    | _ => simp [hn] at *
  | constOpaque hn _ =>
    cases hden with
    | const hn' hres hco hls hdc =>
      cases Option.some.inj (hn.symm.trans hn')
      cases hls
      obtain ⟨ck, nl, η, rfl⟩ := hConstCoords _ _ hco
      simp only [denoteCoord, listToFinFun, List.length_nil] at hdc
      by_cases hlen : (0 : Nat) = nl
      · simp only [hlen, ↓reduceDIte, Option.map_some, Option.some.injEq] at hdc; subst hdc; subst hlen
        have h : (((Expr.const η (fun i => ([] : List (Level 0))[i.val]'(by omega))).wkClosed.map ext.sigs :
            Expr W₂.ζ 0 k){(Fin.elim0 : Param 0 → Level W₂.ps.length)}) =
            (Expr.const (η.map ext.sigs) (fun i => ([] : List (Level W₂.ps.length))[i.val]'(by omega))).wkClosed := by
          simp only [Expr.wkClosed_const, Expr.map, InstLevel.inst, Expr.instL]
          congr 1; funext i; exact Fin.elim0 i
        rw [h]
        exact .const (hNodes _ _ hn) (hEnv.resolveExt _ _ hres) (hEnv.coordExt _ _ hco) .nil
          (by simp [denoteCoord, listToFinFun, RoleCoord.map])
      · simp only [hlen, ↓reduceDIte, Option.map_none] at hdc; cases hdc
    | _ => simp [hn] at *
  | pi hn _ _ hevB ihd ihb =>
    cases hden with
    | pi hn' hd hb =>
      cases Option.some.inj (hn.symm.trans hn')
      have hb_vt := ExprDenotes.retele_projFree hevB.projFree (Ξ₂ := varTele (k + 1)) hb
      have hpi := ExprDenotes.pi (hNodes _ _ hn) (ihd hd)
        (ExprDenotes.retele_projFree (hevB.projFree.mono_nodes hNodes)
          (Ξ₂ := (varTele k).snocVar ((_){(Fin.elim0 : Param 0 → Level W₂.ps.length)})) (ihb hb_vt))
      exact hpi
    | _ => simp [hn] at *

/-- `CheckTelescopeSpec W` derived from `StepOneContract` and `OutsideHelpers`. -/
theorem check_telescope_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) :
    CheckTelescopeSpec W := by
  intro en ty hen hEval hInfer hNoFree hNoFut hClosed r en' hrun
  unfold Kernel.nbe.Engine.check_telescope at hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨nd, hnd, h1⟩ := bind_eq_ok hrun
  obtain ⟨bPi, hbPi, h2⟩ := bind_eq_ok h1
  obtain ⟨sRes, hsRes, h3⟩ := bind_eq_ok h2
  have hNode := view_node_spec hen.1 hnd
  have hRootLt : ROOT_ENV.val < en.s.envs.val.length := en.s.envs.val.length |> fun _ => hen.1.store.envsNonEmpty.1
  -- Helper for the `infer true ROOT ty` → `sort_level` fallback (used on non-Pi, cache miss, and retry)
  have hFallback : ∀ (en0 : Kernel.nbe.Engine), SliceEngineWF W en0 → en0.env = en.env →
      ∀ rF enF, (do
        let (r0, self1) ← Kernel.nbe.Engine.infer en0 true Kernel.nbe.ROOT ty
        match r0 with
        | core.result.Result.Ok val => Kernel.nbe.Engine.sort_level self1 val
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self1)) = Result.ok (rF, enF) →
      PreservesEngine W en0 enF ∧ match rF with | .Ok l => CheckTelescopePost W enF.s ty l | .Err _ => True := by
    intro en0 hen0 henv0 rF enF hf
    have hRLt0 : ROOT_ENV.val < en0.s.envs.val.length := hen0.1.store.envsNonEmpty.1
    obtain ⟨⟨r0, en1⟩, hinf, hf1⟩ := bind_eq_ok hf
    obtain ⟨hPres1, hInfPost⟩ := (hC W).inferSpec en0 true ROOT_ENV ty hen0 hRLt0
      (henv0 ▸ hInfer) hNoFree (henv0 ▸ hNoFut)
      (root_env_entries hen0.1.store.toStoreCore ty) r0 en1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinf)
    cases r0 with
    | Err e =>
      rcases Prod.mk.inj (Result.ok_injective hf1) with ⟨rfl, rfl⟩
      exact ⟨hPres1, trivial⟩
    | Ok vt =>
      obtain ⟨hIO, hIF⟩ := hInfPost
      have hIF' := hIF rfl
      obtain ⟨hPres2, hSLPost⟩ := (hC W).sortLevelSpec en1 vt hPres1.1 hIO.1 rF enF hf1
      refine ⟨PreservesEngine.trans hPres1 hPres2, ?_⟩
      cases rF with
      | Err _ => trivial
      | Ok l =>
        have hSLP := hSLPost
        have hΓnil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := by rw [W.hK]; exact .nil
        obtain ⟨hRootRep, _⟩ := root_env_rep hPres2.1.1.store.toStoreCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)
        have hRootRepL : EnvRepOn W enF.s .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param (fun x => x.elim0) (LooseIn W.nodes ty) := by
          obtain ⟨sub, get, hden, hsub, hget⟩ := hRootRep
          exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩
        obtain ⟨ty', T', hDenTy, hRepT, hTypTy, _⟩ := hIF'.2.2 W enF.s (WorldCompat.refl W) rfl rfl rfl
          hPres2.2.storeExt hPres2.1.1.store.toStoreCore .nil (fun _ => none) (fun x => x.elim0) hΓnil hRootRepL
          (fun i hi => by omega)
        have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
        rw [hSubId, Expr.subst_id] at hTypTy
        obtain ⟨lS, hTS⟩ : ∃ lS : Level W.ps.length, W.E[.nil] ⊢[W.K] T' : .sort lS := by
          rw [W.hK] at hTypTy ⊢; exact hTypTy.regular
        obtain ⟨u, hDenL, hEqSort⟩ := hSLP.2 W enF.s (WorldCompat.refl W) (StoreExtends.refl _)
          hPres2.1.1.store.toStoreCore .nil (fun _ => none) T' (.sort lS) hΓnil hRepT hTS
        have hTypSort : W.E[.nil] ⊢[W.K] ty' : .sort u := by
          rw [W.hK] at hTypTy hEqSort ⊢; exact hEqSort.defeqDF hTypTy
        exact ⟨hSLP.1, ty', u, hDenL,
          ⟨hDenTy, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypSort,
           fun r' hr' => by
             cases ExprDenotes.functional_projFree hEval.projFree hDenTy hr'
             simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypSort⟩⟩
  cases sRes with
  | inl _ =>
    -- Direct fallback on `en`!
    exact hFallback en hen rfl r en' h3
  | inr p =>
    have hpEq := Result.ok_injective h3; subst hpEq
    cases bPi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsRes; cases Result.ok_injective hsRes
    | true =>
      simp only [↓reduceIte] at hsRes
      obtain ⟨bFree, hbFree, hs1⟩ := bind_eq_ok hsRes
      cases bFree with
      | true => simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨scope, hscope, hs2⟩ := bind_eq_ok hs1
        obtain ⟨key, hkey, hs3⟩ := bind_eq_ok hs2
        obtain ⟨oGet, hoGet, hs4⟩ := bind_eq_ok hs3
        obtain ⟨s1Res, hs1Res, hs5⟩ := bind_eq_ok hs4
        have hScopeProp :
            (scope = en.scope) ∨
            (scope = ANY_SCOPE ∧ W.unsafe_ = false ∧ NoLevelParam W.nodes W.srcLevels ty) := by
          by_cases hu : en.unsafe_ = true
          · simp only [hu, ↓reduceIte] at hscope
            exact Or.inl (Result.ok_injective hscope).symm
          · simp only [hu, ↓reduceIte] at hscope
            obtain ⟨m, hm, hsc1⟩ := bind_eq_ok hscope
            obtain ⟨sb, hsb, hsc2⟩ := bind_eq_ok hsc1
            have hMeta := view_meta_spec hen.1 hm
            by_cases hsb0 : sb = 0#u16
            · simp only [hsb0, ↓reduceIte] at hsc2
              obtain ⟨bPoly, hbPoly, hsc3⟩ := bind_eq_ok hsc2
              by_cases hp : bPoly = true
              · simp only [hp, ↓reduceIte] at hsc3
                exact Or.inl (Result.ok_injective hsc3).symm
              · simp only [hp, ↓reduceIte] at hsc3
                have hbpF : bPoly = false := Bool.eq_false_iff.mpr hp
                have hscEq : scope = ANY_SCOPE := by
                  have := Result.ok_injective hsc3; subst this
                  unfold ANY_SCOPE Kernel.nbe.ANY_SCOPE; rfl
                unfold Kernel.nbe.View.polymorphic at hbPoly
                obtain ⟨m', hm', hbPoly'⟩ := bind_eq_ok hbPoly
                have hm'Eq := Option.some.inj (hMeta.symm.trans (view_meta_spec hen.1 hm'))
                subst hm'Eq
                have hmp : m.polymorphic = false := (Result.ok_injective hbPoly').trans hbpF
                have huF : W.unsafe_ = false := by rw [← hen.1.unsafeEq]; exact Bool.eq_false_iff.mpr hu
                exact Or.inr ⟨hscEq, huF, hen.1.metaWF.noParamSound ty m hMeta hmp⟩
            · simp only [hsb0, ↓reduceIte] at hsc2
              exact Or.inl (Result.ok_injective hsc2).symm
        cases s1Res with
        | inr p1 =>
          -- Cache hit in `en.s.infer`!
          have hp1Eq := Sum.inr.inj (Result.ok_injective hs5); subst hp1Eq
          cases oGet with
          | none => cases Result.ok_injective hs1Res
          | some pair =>
            rcases pair with ⟨tHit, scHit⟩
            change (if scHit = scope then (do let (rTmp, self1) ← en.sort_level tHit; Result.ok (Sum.inr (rTmp, self1)))
              else Result.ok (Sum.inl ())) = Result.ok (Sum.inr (r, en')) at hs1Res
            by_cases hscEq : scHit = scope
            · simp only [hscEq, ↓reduceIte] at hs1Res
              obtain ⟨⟨rSL, en1⟩, hsl, hok⟩ := bind_eq_ok hs1Res
              rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hok)) with ⟨rfl, rfl⟩
              subst hscEq
              obtain ⟨idx, hidx, hne, hk0, hk1, hval⟩ := hH.tableInferGet en.s.infer ROOT_ENV ty key (tHit, scHit)
                (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hkey) hoGet
              obtain ⟨hIO, _, hIF⟩ := hen.1.store.inferInv idx hidx hne
              rw [hk0, hk1, hval] at hIO hIF
              have hScCond : (scHit = ANY_SCOPE ∧ W.unsafe_ = false) ∨
                  (scHit ≠ 0#u32 ∧ scHit ≠ ANY_SCOPE ∧ ScopeMatches en.s scHit W.ps W.unsafe_ W.partial_) := by
                rcases hScopeProp with rfl | ⟨rfl, huF, _⟩
                · exact Or.inr hen.1.scopeValid
                · exact Or.inl ⟨rfl, huF⟩
              have hIF' := hIF W (WorldCompat.refl W) hScCond
              obtain ⟨hPres1, hSLPost⟩ := (hC W).sortLevelSpec en tHit hen hIO.1 rSL en1 hsl
              refine ⟨hPres1, ?_⟩
              cases rSL with
              | Err _ => trivial
              | Ok l =>
                have hSLP := hSLPost
                have hΓnil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := by rw [W.hK]; exact .nil
                obtain ⟨hRootRep, _⟩ := root_env_rep hPres1.1.1.store.toStoreCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)
                have hRootRepL : EnvRepOn W en1.s .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param (fun x => x.elim0) (LooseIn W.nodes ty) := by
                  obtain ⟨sub, get, hden, hsub, hget⟩ := hRootRep
                  exact ⟨sub, get, hden, hsub, fun i hi _ => hget i hi trivial⟩
                obtain ⟨ty', T', hDenTy, hRepT, hTypTy, _⟩ := hIF'.2.2 W en1.s (WorldCompat.refl W) rfl rfl rfl
                  hPres1.2.storeExt hPres1.1.1.store.toStoreCore .nil (fun _ => none) (fun x => x.elim0) hΓnil hRootRepL
                  (fun i hi => by omega)
                have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
                rw [hSubId, Expr.subst_id] at hTypTy
                obtain ⟨lS, hTS⟩ : ∃ lS : Level W.ps.length, W.E[.nil] ⊢[W.K] T' : .sort lS := by
                  rw [W.hK] at hTypTy ⊢; exact hTypTy.regular
                obtain ⟨u, hDenL, hEqSort⟩ := hSLP.2 W en1.s (WorldCompat.refl W) (StoreExtends.refl _)
                  hPres1.1.1.store.toStoreCore .nil (fun _ => none) T' (.sort lS) hΓnil hRepT hTS
                have hTypSort : W.E[.nil] ⊢[W.K] ty' : .sort u := by
                  rw [W.hK] at hTypTy hEqSort ⊢; exact hEqSort.defeqDF hTypTy
                exact ⟨hSLP.1, ty', u, hDenL,
                  ⟨hDenTy, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypSort,
                   fun r' hr' => by
                     cases ExprDenotes.functional_projFree hEval.projFree hDenTy hr'
                     simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypSort⟩⟩
            · simp only [hscEq, ↓reduceIte] at hs1Res; cases Result.ok_injective hs1Res
        | inl _ =>
          -- Cache miss: run `check_telescope_inner`!
          obtain ⟨⟨resIn, en1⟩, hinner, hs6⟩ := bind_eq_ok hs5
          unfold Kernel.nbe.Engine.check_telescope_inner at hinner
          obtain ⟨sv0, hsv0, hinner'⟩ := bind_eq_ok hinner
          have hsv0Val : sv0.data.val = [] := by
            have := Result.ok_injective hsv0; subst this; rfl
          have hΓnil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := by rw [W.hK]; exact .nil
          obtain ⟨hRootRep, hRootRig⟩ := root_env_rep hen.1.store.toStoreCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)
          have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
          have hRootRepId : EnvRepOn W en.s .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param Subst.id (fun _ => True) :=
            hSubId ▸ hRootRep
          have hRootRigD : EnvRigidsBelow en.s en.d.val ROOT_ENV := by
            cases hRootRig with | mk hd ha => exact .mk hd fun i u hu => valRigidsBelow_weaken (Nat.zero_le _) (ha i u hu)
          obtain ⟨hPres1Any, hInPost⟩ := check_telescope_inner_loop0_spec hC hH W en ty en.d ROOT_ENV sv0
            .nil (fun _ => none) List.nil hen hΓnil hRootLt hRootRigD (EnvAllVars.root hen.1.store.toStoreCore)
            hRootRepId (by rw [hsv0Val]; exact .nil)
            hEval hInfer hNoFree hNoFut (fun i _ => hClosed i) resIn en1
            (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinner')
          have hPres1Rest : PreservesEngine W en { en1 with d := en.d } :=
            ⟨hPres1Any.1.withD, hPres1Any.2.withD_right⟩
          cases resIn with
          | Ok l =>
            obtain ⟨hlLt, ⟨ty', u, hDenL, hDenTy, hTypTy⟩, hAnyW⟩ := hInPost
            obtain ⟨⟨sortV, en2⟩, hsort, hs7⟩ := bind_eq_ok hs6
            obtain ⟨key2, hkey2, hs8⟩ := bind_eq_ok hs7
            obtain ⟨tbl', htbl', hs9⟩ := bind_eq_ok hs8
            rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs9)) with ⟨rfl, rfl⟩
            obtain ⟨hPres2, hsortLt, hsortSlot⟩ := hH.sort W { en1 with d := en.d } l sortV en2 hPres1Rest.1 hlLt hsort
            have hPres12 := PreservesEngine.trans hPres1Rest hPres2
            -- Build `SameCoreArenas` for `{ en2.s with infer := tbl' }`!
            let s3 : Kernel.nbe.Store := { en2.s with infer := tbl' }
            have hSame : SameCoreArenas en2.s s3 :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hse23 := hSame.toStoreExtends
            have hCore3 := hSame.storeCore hPres2.1.1.store.toStoreCore hPres2.1.1.store.scopesInv
            have hSlice3 := hSame.sliceStore hPres2.1.2.1
            -- Prove `InferOnlyPost W en2.s ROOT_ENV ty sortV`
            have hNewIO : InferOnlyPost W en2.s ROOT_ENV ty sortV := by
              refine ⟨hsortLt, fun s' _ hs' _ => .sort (slotVal_mono hs' hsortSlot), ?_⟩
              intro W' s' hW' hs' hCore' n Γ' ρ' ps₀ hnd₀ k ls σ e' T hΓ' hDen' hEnv' hTyp'
              obtain ⟨sub, get, hdenRoot, hsubRoot, _⟩ := hEnv'
              have hden0 : EnvDenotes s' ROOT_ENV 0 NONE_U32 (fun _ => none) := EnvDenotes.ofRoot hCore'
              obtain ⟨hk0, hsub0, _⟩ := EnvDenotes.functional hden0 hdenRoot
              subst hk0; subst hsub0
              have hEnvAll : EnvRepOn W' s' Γ' ρ' ROOT_ENV ps₀ hnd₀ 0 ls σ (fun _ => True) :=
                ⟨NONE_U32, fun _ => none, hden0, hsubRoot, fun i hi => by omega⟩
              obtain ⟨u', hDenL', hTyp'⟩ := hAnyW W' s' hW' (hPres2.2.storeExt.trans hs') hCore'
                Γ' ρ' ps₀ hnd₀ ls σ e' T List.nil hΓ' hEnvAll (by rw [hsv0Val]; exact .nil) hDen' hTyp'
              exact ⟨.sort u', .sort (slotVal_mono hs' hsortSlot) hDenL', hTyp'⟩
            -- Prove `InferFullPost W' en2.s ROOT_ENV ty sortV` for matching `W'`
            have hNewIF : ∀ W', WorldCompat W W' →
                ((scope = ANY_SCOPE ∧ W'.unsafe_ = false) ∨
                 (scope ≠ 0#u32 ∧ scope ≠ ANY_SCOPE ∧ ScopeMatches en2.s scope W'.ps W'.unsafe_ W'.partial_)) →
                InferFullPost W' en2.s ROOT_ENV ty sortV := by
              intro W' hW' hScM
              refine ⟨hsortLt, fun s' _ hs' _ => .sort (slotVal_mono hs' hsortSlot), ?_⟩
              intro W'' s'' hW'' hps'' _ _ hs'' hCore'' n k Γ'' ρ'' σ hΓ'' hEnv'' _
              have hWW'' : WorldCompat W W'' := hW'.trans hW''
              obtain ⟨sub, get, hdenRoot, hsubRoot, _⟩ := hEnv''
              have hden0 : EnvDenotes s'' ROOT_ENV 0 NONE_U32 (fun _ => none) := EnvDenotes.ofRoot hCore''
              obtain ⟨hk0, _, _⟩ := EnvDenotes.functional hden0 hdenRoot
              subst hk0
              have hSubId'' : σ = (fun x => x.elim0) := funext fun x => x.elim0
              have hpfW'' : ProjFree W''.nodes ty := hEval.projFree.mono_nodes hWW''.nodesExt
              have hEnvAll'' : EnvRepOn W'' s'' Γ'' ρ'' ROOT_ENV W''.ps W''.hnodup 0 Level.param σ (fun _ => True) :=
                ⟨NONE_U32, fun _ => none, hden0, Or.inl ⟨rfl, rfl, fun _ => rfl⟩, fun i hi => by omega⟩
              -- Construct a typed reading `e''` of `ty` in `W''.E[Γ'']`
              have hExistTyped : ∃ (e'' : Expr W''.ζ W''.ps.length 0) (T'' : Expr W''.ζ W''.ps.length n),
                  ExprDenotes W''.E W''.K W''.B W''.nodes W''.srcLevels W''.ps W''.hnodup (varTele 0) (fun _ => none) ty e'' ∧
                  (W''.E[Γ''] ⊢[W''.K] e''.subst σ : T'') := by
                obtain ⟨ext, hEnvC⟩ := hWW''.envExt
                rcases hScopeProp with rfl | ⟨rfl, _, hnp⟩
                · -- `scope = en.scope`: `W''.ps = W'.ps = W.ps` by `ScopesInv` injectivity!
                  rcases hScM with ⟨habs, _⟩ | ⟨_, _, pv, hpv, hmem'⟩
                  · exact absurd habs hen.1.scopeValid.2.1
                  · obtain ⟨pv0, hpv0, hmem0⟩ := hPres12.1.1.scopeValid.2.2
                    have hpsEq : W''.ps = W.ps := by
                      have hmem0' : ((pv0, W.unsafe_, W.partial_), en.scope) ∈ en2.s.scopes.contents.entries := by
                        simpa [hPres12.2.scopeEq] using hmem0
                      have hinj := hPres12.1.1.store.scopesInv.2.1 _ _ en.scope hmem' hmem0'
                      exact hps''.trans (hpv.symm.trans (hinj.1.trans hpv0))
                    have hDenMap := ExprDenotes.mono_world_eval hEnvC hWW''.nodesExt hWW''.srcLevelsExt
                      hen.2.2.1 hEval hDenTy
                    have hTypMap : W''.E[.nil] ⊢[W''.K] ty'.map ext.sigs : .sort u := by
                      rw [W.hK] at hTypTy; rw [W''.hK]
                      exact DefeqR.map ext (fun _ _ _ => trivial) hTypTy
                    have hCast : ∀ {ps₁ ps₂ : List U32} (hEq : ps₁ = ps₂) (hn₁ : ps₁.Nodup) (hn₂ : ps₂.Nodup)
                        (Γc : Ctx W''.ζ ps₁.length 0 n) (σc : Subst W''.ζ ps₁.length 0 n)
                        (hΓc : CtxWFR W''.E W''.K Γc)
                        (eM : Expr W''.ζ ps₂.length 0) (uM : Level ps₂.length),
                        ExprDenotes W''.E W''.K W''.B W''.nodes W''.srcLevels ps₂ hn₂ (varTele 0) (fun _ => none) ty eM →
                        (W''.E[.nil] ⊢[W''.K] eM : .sort uM) →
                        ∃ (e'' : Expr W''.ζ ps₁.length 0) (T'' : Expr W''.ζ ps₁.length n),
                          ExprDenotes W''.E W''.K W''.B W''.nodes W''.srcLevels ps₁ hn₁ (varTele 0) (fun _ => none) ty e'' ∧
                          (W''.E[Γc] ⊢[W''.K] e''.subst σc : T'') := by
                      intro ps₁ ps₂ hEq hn₁ hn₂ Γc σc hΓc eM uM hdM htM
                      subst hEq
                      have hSubC : σc = (fun x => x.elim0) := funext fun x => x.elim0
                      have hwkSub : ∀ {ζ : Sigs} {ℓ m : Nat} (e : Expr ζ ℓ 0),
                          e.wkClosed (n := m) = e.subst (fun x => x.elim0) := by
                        intro ζ ℓ m e
                        have h1 := Expr.wkClosed_of_rename (f := fun n => e.subst (fun x : Var 0 => x.elim0))
                          (fun n => by rw [Expr.subst_rename]; congr; funext x; exact x.elim0) m
                        have h0 : e.subst (fun x : Var 0 => x.elim0) = e := by
                          have hId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst ζ ℓ 0 0) := funext fun x => x.elim0
                          rw [hId, Expr.subst_id]
                        simpa [h0] using h1
                      refine ⟨eM, .sort uM, hdM, ?_⟩
                      rw [W''.hK] at htM hΓc ⊢
                      have hw : W''.E[Γc] ⊢ eM.wkClosed : (Expr.sort uM).wkClosed := htM.wkClosed
                      rw [hwkSub, Expr.wkClosed_sort] at hw
                      simpa [hSubC] using hw
                    exact hCast hpsEq W''.hnodup W.hnodup Γ'' σ hΓ'' (ty'.map ext.sigs) u hDenMap hTypMap
                · -- `scope = ANY_SCOPE`: factor through `ℓ = 0`!
                  obtain ⟨ty₀, hDen0, rfl⟩ := noParam_factor_eval hen.2.2.1 hEval hnp hDenTy
                  have hTyp0 : W.E[.nil] ⊢[W.K] ty₀ : .sort (u{(fun _ => .zero : Param W.ps.length → Level 0)}) := by
                    rw [W.hK] at hTypTy ⊢
                    have hi := hTypTy.instLevel (fun _ => Level.zero : Param W.ps.length → Level 0)
                    have hfn : ((Fin.elim0 : Param 0 → Level W.ps.length) : Param 0 → Level W.ps.length){(fun _ => Level.zero : Param W.ps.length → Level 0)} = (Level.param : Param 0 → Level 0) :=
                      funext fun x => x.elim0
                    simpa [hfn] using hi
                  have hTyp0Map : W''.E[.nil] ⊢[W''.K] ty₀.map ext.sigs : .sort (u{(fun _ => .zero : Param W.ps.length → Level 0)}) := by
                    rw [W.hK] at hTyp0; rw [W''.hK]
                    exact DefeqR.map ext (fun _ _ _ => trivial) hTyp0
                  let fe0 : Param 0 → Level W''.ps.length := Fin.elim0
                  have hTyp0Inst : W''.E[.nil] ⊢[W''.K] (ty₀.map ext.sigs){fe0} : .sort ((u{(fun _ => .zero : Param W.ps.length → Level 0)}){fe0}) := by
                    rw [W''.hK] at hTyp0Map ⊢; exact hTyp0Map.instLevel fe0
                  have hwkSub : ∀ {ζ : Sigs} {ℓ m : Nat} (e : Expr ζ ℓ 0),
                      e.wkClosed (n := m) = e.subst (fun x => x.elim0) := by
                    intro ζ ℓ m e
                    have h1 := Expr.wkClosed_of_rename (f := fun n => e.subst (fun x : Var 0 => x.elim0))
                      (fun n => by rw [Expr.subst_rename]; congr; funext x; exact x.elim0) m
                    have h0 : e.subst (fun x : Var 0 => x.elim0) = e := by
                      have hId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst ζ ℓ 0 0) := funext fun x => x.elim0
                      rw [hId, Expr.subst_id]
                    simpa [h0] using h1
                  have hTypWk : W''.E[Γ''] ⊢[W''.K] ((ty₀.map ext.sigs){fe0}).subst σ : .sort ((u{(fun _ => .zero : Param W.ps.length → Level 0)}){fe0}) := by
                    rw [W''.hK] at hTyp0Inst hΓ'' ⊢
                    have hw : W''.E[Γ''] ⊢ ((ty₀.map ext.sigs){fe0}).wkClosed : (Expr.sort ((u{(fun _ => .zero : Param W.ps.length → Level 0)}){fe0})).wkClosed :=
                      hTyp0Inst.wkClosed
                    rw [hwkSub, Expr.wkClosed_sort] at hw
                    simpa [hSubId''] using hw
                  have hDenW'' := exprDenotes_nil_mono_inst hEnvC hWW''.nodesExt hWW''.srcLevelsExt
                    hen.2.2.1 hEval hDen0
                  exact ⟨(ty₀.map ext.sigs){fe0}, _, hDenW'', hTypWk⟩
              obtain ⟨e'', T'', hDen'', hTyp''⟩ := hExistTyped
              obtain ⟨u'', hDenL'', hTypSort''⟩ := hAnyW W'' s'' hWW'' (hPres2.2.storeExt.trans hs'') hCore''
                Γ'' ρ'' W''.ps W''.hnodup Level.param σ e'' T'' List.nil hΓ'' hEnvAll''
                (by rw [hsv0Val]; exact .nil) hDen'' (by simpa [Expr.instL_param] using hTyp'')
              refine ⟨e'', .sort u'', hDen'', .sort (slotVal_mono hs'' hsortSlot) hDenL'',
                by simpa [Expr.instL_param] using hTypSort'', fun e₂ hDen₂ => ?_⟩
              have heq := ExprDenotes.functional_projFree hpfW'' hDen'' hDen₂
              subst heq; simpa [Expr.instL_param] using hTypSort''
            have hRegNew : scope ≠ 0#u32 → scope ≠ ANY_SCOPE →
                ∃ k, (k, scope) ∈ en2.s.scopes.contents.entries := by
              intro h1 h2
              rcases hScopeProp with rfl | ⟨rfl, _, _⟩
              · obtain ⟨pv, _, hmem⟩ := hPres12.1.1.scopeValid.2.2
                exact ⟨(pv, W.unsafe_, W.partial_), by simpa [hPres12.2.scopeEq] using hmem⟩
              · exact absurd rfl h2
            have hCaches3 : CachesInv W s3 :=
              { evalInv := fun i hi hne => (hPres2.1.1.store.evalInv i hi hne).mono hse23,
                constsInv := fun i hi hne env' he => (hPres2.1.1.store.constsInv i hi hne env' he).mono hse23,
                inferInv := fun i hi hne => by
                  rcases hH.tableInferInsert en2.s.infer tbl' ROOT_ENV ty key2 (sortV, scope)
                    (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hkey2) htbl' i hi hne with
                    ⟨hk0, hk1, hval⟩ | ⟨j, hj, hne0, hk0, hk1, hval⟩
                  · rw [hk0, hk1, hval]
                    exact ⟨hNewIO.mono hse23, hRegNew, fun W' hW' hsc => (hNewIF W' hW' hsc).mono hse23⟩
                  · obtain ⟨hio, hreg, hif⟩ := hPres2.1.1.store.inferInv j hj hne0
                    rw [← hk0, ← hk1, ← hval]
                    exact ⟨hio.mono hse23, hreg, fun W' hW' hsc => (hif W' hW' hsc).mono hse23⟩,
                constInferInv := fun i hi hne =>
                  let ⟨cn, us, hnd, hlm, hct, hreg, hcc⟩ := hPres2.1.1.store.constInferInv i hi hne
                  ⟨cn, us, hnd, ⟨hlm.1, fun W' s' hW' hs' => hlm.2 W' s' hW' (hse23.trans hs')⟩,
                    hct.mono hse23, hreg, hcc⟩,
                constTypesInv := fun k vt hmem => (hPres2.1.1.store.constTypesInv k vt hmem).mono hse23,
                instsInv := fun i hi heq' k₀ k₁ hkey' => (hPres2.1.1.store.instsInv i hi heq' k₀ k₁ hkey').mono hse23,
                whnfOrDomainInv := fun v hv hne => by
                  have h0 := hPres2.1.1.store.whnfOrDomainInv v hv hne
                  cases hval : (en2.s.vals.val[v.val]'hv).val <;> simp only [s3, hval] at h0 ⊢
                  · exact h0.mono hse23
                  · exact h0.mono hse23
                  · exact h0.mono hse23
                  · exact h0.mono hse23,
                redInv := fun v hv h1 h2 => (hPres2.1.1.store.redInv v hv h1 h2).mono hse23,
                typesInv := fun v vt hmem => (hPres2.1.1.store.typesInv v vt hmem).mono hse23,
                propsInv := fun ty' bv hmem hb => (hPres2.1.1.store.propsInv ty' bv hmem hb).mono hse23,
                equalInv := fun idx i hi hne => (hPres2.1.1.store.equalInv idx i hi hne).mono hse23,
                levelEqsInv := hPres2.1.1.store.levelEqsInv }
            have hPres3 : PreservesEngine W en2 { en2 with s := s3 } :=
              ⟨⟨{ hPres2.1.1 with store := ⟨hCore3, hCaches3⟩ }, hSlice3, hPres2.1.2.2⟩,
                { EngineExtends.refl en2 with storeExt := hse23 }⟩
            have hPresAll := PreservesEngine.trans hPres12 hPres3
            refine ⟨hPresAll, lt_of_lt_of_le hlLt (arenaExtends_len_le hPres1Rest.1.1.store.uLevelsWF.mem
              hPresAll.1.1.store.uLevelsWF.mem (hPres2.2.storeExt.uLevelsExt.trans hse23.uLevelsExt)),
              ty', u, hDenL.mono (hPres2.2.storeExt.uLevelsExt.trans hse23.uLevelsExt),
              ⟨hDenTy, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypTy,
               fun r' hr' => by
                 cases ExprDenotes.functional_projFree hEval.projFree hDenTy hr'
                 simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypTy⟩⟩
          | Err f =>
            obtain ⟨s2Res, hs2Res, hs7⟩ := bind_eq_ok hs6
            cases s2Res with
            | inr p2 =>
              have hP2 : p2 = (core.result.Result.Err f, { en1 with d := en.d }) := by
                cases f with
                | Diagnostic _ => cases Result.ok_injective hs2Res
                | Error e =>
                  cases e with
                  | Invalid _ => cases Result.ok_injective hs2Res
                  | Unsupported _ => exact (Sum.inr.inj (Result.ok_injective hs2Res)).symm
              have hp2Eq := Sum.inr.inj (Result.ok_injective hs7)
              rw [hP2] at hp2Eq
              rcases Prod.mk.inj hp2Eq with ⟨rfl, rfl⟩
              exact ⟨hPres1Rest, trivial⟩
            | inl err =>
              -- Retry arm (`nbe.rs:5514`): `infer { en1 with d := en.d } true ROOT ty` → `sort_level` → `Result.or`!
              obtain ⟨⟨rRetry, en2⟩, hinfR, hs8⟩ := bind_eq_ok hs7
              cases rRetry with
              | Err e =>
                rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs8)) with ⟨rfl, rfl⟩
                have hRLt1 : ROOT_ENV.val < en1.s.envs.val.length := hPres1Rest.1.1.store.envsNonEmpty.1
                obtain ⟨hPres2, _⟩ := (hC W).inferSpec { en1 with d := en.d } true ROOT_ENV ty hPres1Rest.1 hRLt1
                  (hPres1Rest.2.envEq.symm ▸ hInfer) hNoFree (hPres1Rest.2.envEq.symm ▸ hNoFut)
                  (root_env_entries hPres1Rest.1.1.store.toStoreCore ty) (.Err e) en2
                  (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinfR)
                exact ⟨PreservesEngine.trans hPres1Rest hPres2, trivial⟩
              | Ok vtR =>
                obtain ⟨⟨rSL, en3⟩, hslR, hs9⟩ := bind_eq_ok hs8
                obtain ⟨rOr, hrOr, hs10⟩ := bind_eq_ok hs9
                rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs10)) with ⟨rfl, rfl⟩
                have hfb : (do
                    let (r0, self1) ← Kernel.nbe.Engine.infer { en1 with d := en.d } true Kernel.nbe.ROOT ty
                    match r0 with
                    | core.result.Result.Ok val => Kernel.nbe.Engine.sort_level self1 val
                    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self1)) = Result.ok (rSL, en3) := by
                  simp [hinfR, hslR]
                obtain ⟨hPres2, hPost2⟩ := hFallback { en1 with d := en.d } hPres1Rest.1 hPres1Rest.2.envEq rSL en3 hfb
                refine ⟨PreservesEngine.trans hPres1Rest hPres2, ?_⟩
                rw [result_or_spec] at hrOr
                have hrEq := Result.ok_injective hrOr; subst hrEq
                cases rSL with
                | Ok l => exact hPost2
                | Err _ => trivial

/-! ### 10. `check_value_spec` (`call_mut_loop0_loop0`, `call_mut_loop0`, and `check_value`) -/

/-- Prefix-chained domain obligation list matching the `doms : SmallVec (V × EnvId × U32)` queue
checked in order by `check_value...call_mut_loop0_loop0`. Each entry is conditioned on all earlier
domain equalities (`acc`) and produces the next equality (`P`). -/
private inductive CheckDomChain (W : EvalWorld) (env : Kernel.env.Environment)
    (s : Kernel.nbe.Store) : Prop → List (Kernel.nbe.V × Kernel.nbe.EnvId × U32) → Prop → Prop where
  | nil {acc : Prop} : CheckDomChain W env s acc List.nil acc
  | cons {acc P final : Prop} {dv denv b1 : U32} {rest : List (Kernel.nbe.V × Kernel.nbe.EnvId × U32)} :
      dv.val < s.vals.val.length →
      denv.val < s.envs.val.length →
      StepOneEvalExpr W env b1 →
      ¬ HasFree W.nodes b1 →
      NoFutureRefs W env b1 →
      (acc → ∃ (n : Nat) (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
        (A B : Expr W.ζ W.ps.length n) (uA uB : Level W.ps.length),
        CtxWFR W.E W.K Γ ∧
        RepR W s Γ ρ dv A ∧ (W.E[Γ] ⊢[W.K] A : .sort uA) ∧
        EnvRepOn W s Γ ρ denv W.ps W.hnodup n Level.param Subst.id (fun _ => True) ∧
        ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele n) (fun _ => none) b1 B ∧
        (W.E[Γ] ⊢[W.K] B : .sort uB) ∧
        ((W.E[Γ] ⊢[W.K] A ≡ B : .sort uA) → P)) →
      CheckDomChain W env s (acc ∧ P) rest final →
      CheckDomChain W env s acc ((dv, denv, b1) :: rest) final

private theorem CheckDomChain.mono {W : EvalWorld} {env : Kernel.env.Environment}
    {s s' : Kernel.nbe.Store} (hse : StoreExtends s s')
    {acc final : Prop} {xs : List (Kernel.nbe.V × Kernel.nbe.EnvId × U32)}
    (h : CheckDomChain W env s acc xs final) : CheckDomChain W env s' acc xs final := by
  induction h with
  | nil => exact .nil
  | cons hdv hdenv hev hnf hfut hstep _ ih =>
    exact .cons (lt_of_lt_of_le hdv hse.valsLen) (lt_of_lt_of_le hdenv hse.envsLen)
      hev hnf hfut (fun ha => by
        obtain ⟨n, Γ, ρ, A, B, uA, uB, hΓ, hRepA, hTypA, hEnv, hDenB, hTypB, hImp⟩ := hstep ha
        exact ⟨n, Γ, ρ, A, B, uA, uB, hΓ, hRepA.mono hse, hTypA, envRepOn_mono hse hEnv, hDenB, hTypB, hImp⟩)
      ih

private theorem CheckDomChain.snoc {W : EvalWorld} {env : Kernel.env.Environment}
    {s : Kernel.nbe.Store} {acc final P : Prop}
    {xs : List (Kernel.nbe.V × Kernel.nbe.EnvId × U32)} {dv denv b1 : U32}
    (h : CheckDomChain W env s acc xs final)
    (hdv : dv.val < s.vals.val.length) (hdenv : denv.val < s.envs.val.length)
    (hev : StepOneEvalExpr W env b1) (hnf : ¬ HasFree W.nodes b1) (hfut : NoFutureRefs W env b1)
    (hstep : final → ∃ (n : Nat) (Γ : Ctx W.ζ W.ps.length 0 n) (ρ : Nat → Option (Var n))
      (A B : Expr W.ζ W.ps.length n) (uA uB : Level W.ps.length),
      CtxWFR W.E W.K Γ ∧
      RepR W s Γ ρ dv A ∧ (W.E[Γ] ⊢[W.K] A : .sort uA) ∧
      EnvRepOn W s Γ ρ denv W.ps W.hnodup n Level.param Subst.id (fun _ => True) ∧
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele n) (fun _ => none) b1 B ∧
      (W.E[Γ] ⊢[W.K] B : .sort uB) ∧
      ((W.E[Γ] ⊢[W.K] A ≡ B : .sort uA) → P)) :
    CheckDomChain W env s acc (xs ++ [(dv, denv, b1)]) (final ∧ P) := by
  induction h with
  | nil => exact .cons hdv hdenv hev hnf hfut hstep .nil
  | cons hd1 he1 hv1 hf1 hfu1 hs1 _ ih => exact .cons hd1 he1 hv1 hf1 hfu1 hs1 (ih hstep)

private theorem check_value_loop0_loop0_spec (hC : ∀ W, MutualContract W) :
    ∀ (W : EvalWorld) (iter : core.slice.iter.Iter (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (en : Kernel.nbe.Engine) (i i1 i2 : U32) (b : Bool) (ei : Kernel.nbe.EnvId)
      (sv : smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (vt : Kernel.nbe.V) (e1 : Kernel.env.Environment) (c : Kernel.synthetic.Context)
      (s : Slice Kernel.expr_ast.Node) (s1 : Slice Kernel.scope_backend.Meta)
      (e2 : Kernel.env.Environment) (c1 : Kernel.synthetic.Context)
      {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k))
      (T_v TB : Expr W.ζ W.ps.length k) (uB : Level W.ps.length) (acc final : Prop),
      SliceEngineWF W en →
      CtxWFR W.E W.K Γ →
      vt.val < en.s.vals.val.length →
      ei.val < en.s.envs.val.length →
      StepOneEvalExpr W en.env i1 →
      ¬ HasFree W.nodes i1 →
      NoFutureRefs W en.env i1 →
      RepR W en.s Γ ρ vt T_v →
      (∃ S, W.E[Γ] ⊢[W.K] T_v : S) →
      EnvRepOn W en.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (fun _ => True) →
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i1 TB →
      (final → W.E[Γ] ⊢[W.K] TB : .sort uB) →
      acc →
      CheckDomChain W en.env en.s acc (iter.slice.val.drop iter.i) final →
      ∀ res, Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0_loop0
        iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 = Result.ok res →
        let (rOut, enOut) := match res with | Sum.inl p => p | Sum.inr p => p
        PreservesEngine W en enOut ∧
        (rOut = .Ok true → final ∧ (W.E[Γ] ⊢[W.K] T_v ≡ TB : .sort uB)) := by
  let M : (core.slice.iter.Iter (Kernel.nbe.V × Kernel.nbe.EnvId × U32) → Kernel.nbe.Engine →
      U32 → U32 → U32 → Bool → Kernel.nbe.EnvId →
      smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32) →
      Kernel.nbe.V → Kernel.env.Environment → Kernel.synthetic.Context → Slice Kernel.expr_ast.Node → Slice Kernel.scope_backend.Meta →
      Kernel.env.Environment → Kernel.synthetic.Context →
      Result (_root_.Sum ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine)
        ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine))) → Prop :=
    fun f => ∀ W iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 {k} Γ ρ T_v TB uB acc final,
      SliceEngineWF W en → CtxWFR W.E W.K Γ → vt.val < en.s.vals.val.length → ei.val < en.s.envs.val.length →
      StepOneEvalExpr W en.env i1 → ¬ HasFree W.nodes i1 → NoFutureRefs W en.env i1 →
      RepR W en.s Γ ρ vt T_v → (∃ S, W.E[Γ] ⊢[W.K] T_v : S) →
      EnvRepOn W en.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (fun _ => True) →
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i1 TB →
      (final → W.E[Γ] ⊢[W.K] TB : .sort uB) → acc →
      CheckDomChain W en.env en.s acc (iter.slice.val.drop iter.i) final →
      ∀ res, f iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 = Result.ok res →
        let (rOut, enOut) := match res with | Sum.inl p => p | Sum.inr p => p
        PreservesEngine W en enOut ∧
        (rOut = .Ok true → final ∧ (W.E[Γ] ⊢[W.K] T_v ≡ TB : .sort uB))
  refine Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0_loop0.fixpoint_induct M
    (by admissible_spec)
    ?_
  intro rec ih W iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 k Γ ρ T_v TB uB acc final
    hen hΓ hvtLt heiLt hEv1 hnf1 hfut1 hRepTv hTypTv hEnvEi hDenTB hTypTB hAcc hChain res hrun
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok hrun
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · next hlt =>
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    have hdrop : iter.slice.val.drop iter.i =
        (iter.slice.val[iter.i]'hlt) :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hChain
    rcases hElem : iter.slice.val[iter.i]'hlt with ⟨dv, denv, b1⟩
    rw [hElem] at hChain
    have hSliceElem : iter.slice[iter.i]'hlt = (dv, denv, b1) := hElem
    rw [hSliceElem] at h1
    cases hChain with
    | @cons _ P _ _ _ _ _ hdvLt hdenvLt hEvB1 hnfB1 hfutB1 hstep hRest =>
      obtain ⟨⟨rEv, en3⟩, hev, h2⟩ := bind_eq_ok h1
      obtain ⟨hPres3, hEvPost⟩ := (hC W).evalSpec en denv b1 hen hdenvLt hEvB1 hnfB1 hfutB1 rEv en3 hev
      obtain ⟨s2Res, hs2Res, h3⟩ := bind_eq_ok h2
      cases rEv with
      | Err e4 =>
        have hs2Eq : s2Res = Sum.inl (.Err e4, en3) := (Result.ok_injective hs2Res).symm
        subst hs2Eq
        have hresEq : res = Sum.inr (.Err e4, en3) := (Result.ok_injective h3).symm
        subst hresEq
        exact ⟨hPres3, fun h => by cases h⟩
      | Ok valB1 =>
        have hEvP := hEvPost
        obtain ⟨⟨rCv, en4⟩, hcv, hs2'⟩ := bind_eq_ok hs2Res
        have hdvLt3 : dv.val < en3.s.vals.val.length := lt_of_lt_of_le hdvLt hPres3.2.storeExt.valsLen
        obtain ⟨hPres4, hCvPost⟩ := (hC W).convTypesSpec en3 dv valB1 hPres3.1 hdvLt3 hEvP.1 rCv en4 hcv
        have hPres34 := PreservesEngine.trans hPres3 hPres4
        obtain ⟨s3Res, hs3Res, hs2''⟩ := bind_eq_ok hs2'
        have hs23 : s2Res = s3Res := by
          cases s3Res <;> exact (Result.ok_injective hs2'').symm
        subst hs23
        cases rCv with
        | Err e4 =>
          have hs3Eq : s2Res = Sum.inl (.Err e4, en4) := (Result.ok_injective hs3Res).symm
          subst hs3Eq
          have hresEq : res = Sum.inr (.Err e4, en4) := (Result.ok_injective h3).symm
          subst hresEq
          exact ⟨hPres34, fun h => by cases h⟩
        | Ok okB =>
          cases okB with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs3Res
            have hs3Eq : s2Res = Sum.inl (.Ok false, en4) := (Result.ok_injective hs3Res).symm
            subst hs3Eq
            have hresEq : res = Sum.inr (.Ok false, en4) := (Result.ok_injective h3).symm
            subst hresEq
            exact ⟨hPres34, fun h => by cases h⟩
          | true =>
            simp only [↓reduceIte] at hs3Res
            have hs3Eq := (Result.ok_injective hs3Res).symm
            subst hs3Eq
            -- Derive `P` from `hstep hAcc` + `hEvP` + `hCvPost rfl`!
            have hP : P := by
              obtain ⟨n0, Γ0, ρ0, A0, B0, uA0, uB0, hΓ0, hRepA0, hTypA0, hEnv0, hDenB0, hTypB0, hImp0⟩ := hstep hAcc
              have hEnv0L : EnvRepOn W en4.s Γ0 ρ0 denv W.ps W.hnodup n0 Level.param Subst.id (LooseIn W.nodes b1) := by
                obtain ⟨sub, get, hden, hsub, hget⟩ := envRepOn_mono hPres34.2.storeExt hEnv0
                exact ⟨sub, get, hden, hsub, fun j hj _ => hget j hj trivial⟩
              obtain ⟨B0', hRepB0', hEqB0⟩ := hEvP.2.2 W en4.s (WorldCompat.refl W) hPres4.2.storeExt
                hPres4.1.1.store.toStoreCore Γ0 ρ0 W.ps W.hnodup n0 Level.param Subst.id B0 hΓ0 hDenB0 hEnv0L
              have hB0Eq : W.E[Γ0] ⊢[W.K] B0 ≡ B0' : .sort uB0 := by
                simpa [Expr.instL_param, Expr.subst_id] using
                  hEqB0 (.sort uB0) (by simpa [Expr.instL_param, Expr.subst_id] using hTypB0)
              have hTypB0' : W.E[Γ0] ⊢[W.K] B0' : .sort uB0 := by
                rw [W.hK] at hB0Eq ⊢; exact hB0Eq.right
              have hA0EqB0' : W.E[Γ0] ⊢[W.K] A0 ≡ B0' : .sort uA0 :=
                hCvPost rfl W en4.s (WorldCompat.refl W) (StoreExtends.refl _) hPres4.1.1.store.toStoreCore
                  Γ0 ρ0 A0 B0' (.sort uA0) (.sort uB0) hΓ0 (hRepA0.mono hPres34.2.storeExt) hRepB0' hTypA0 hTypB0'
              have hA0EqB0 : W.E[Γ0] ⊢[W.K] A0 ≡ B0 : .sort uA0 := by
                rw [W.hK] at hΓ0 hA0EqB0' hB0Eq hTypA0 hTypB0 hTypB0' ⊢
                obtain rfl := TypeEq.sort_inj W.hE hΓ0 (Defeq.uniqTy W.hE hΓ0 hA0EqB0'.right hTypB0')
                exact hA0EqB0'.trans hB0Eq.symm
              exact hImp0 hA0EqB0
            obtain ⟨hPresRec, hRecPost⟩ := ih W { iter with i := iter.i + 1 } en4 i i1 i2 b ei sv vt e1 c s s1 e2 c1
              Γ ρ T_v TB uB (acc ∧ P) final hPres4.1 hΓ
              (lt_of_lt_of_le hvtLt hPres34.2.storeExt.valsLen)
              (lt_of_lt_of_le heiLt hPres34.2.storeExt.envsLen)
              (hPres34.2.envEq.symm ▸ hEv1) hnf1 (hPres34.2.envEq.symm ▸ hfut1)
              (hRepTv.mono hPres34.2.storeExt) hTypTv (envRepOn_mono hPres34.2.storeExt hEnvEi)
              hDenTB hTypTB ⟨hAcc, hP⟩ (hPres34.2.envEq.symm ▸ hRest.mono hPres34.2.storeExt) res h3
            exact ⟨PreservesEngine.trans hPres34 hPresRec, hRecPost⟩
  · next hge =>
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    have hdrop : iter.slice.val.drop iter.i = [] := by
      have hlen : iter.slice.val.length ≤ iter.i := by
        simpa [Slice.length] using Nat.not_lt.mp hge
      exact List.drop_eq_nil_iff.mpr hlen
    rw [hdrop] at hChain
    cases hChain
    -- `final = acc`, so `final` holds! Evaluate `i1` and call `conv_types vt val`!
    obtain ⟨⟨rEv, en3⟩, hev, h2⟩ := bind_eq_ok h1
    obtain ⟨hPres3, hEvPost⟩ := (hC W).evalSpec en ei i1 hen heiLt hEv1 hnf1 hfut1 rEv en3 hev
    cases rEv with
    | Err e4 =>
      have hresEq : res = Sum.inr (.Err e4, en3) := (Result.ok_injective h2).symm
      subst hresEq
      exact ⟨hPres3, fun h => by cases h⟩
    | Ok valTB =>
      have hEvP := hEvPost
      obtain ⟨⟨rCv, en4⟩, hcv, h3⟩ := bind_eq_ok h2
      have hvtLt3 : vt.val < en3.s.vals.val.length := lt_of_lt_of_le hvtLt hPres3.2.storeExt.valsLen
      obtain ⟨hPres4, hCvPost⟩ := (hC W).convTypesSpec en3 vt valTB hPres3.1 hvtLt3 hEvP.1 rCv en4 hcv
      have hresEq : res = Sum.inl (rCv, en4) := (Result.ok_injective h3).symm
      subst hresEq
      have hPres34 := PreservesEngine.trans hPres3 hPres4
      refine ⟨hPres34, fun htrue => ⟨hAcc, ?_⟩⟩
      have hTypTB' := hTypTB hAcc
      have hEnvL : EnvRepOn W en4.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (LooseIn W.nodes i1) := by
        obtain ⟨sub, get, hden, hsub, hget⟩ := envRepOn_mono hPres34.2.storeExt hEnvEi
        exact ⟨sub, get, hden, hsub, fun j hj _ => hget j hj trivial⟩
      obtain ⟨TB', hRepTB', hEqTB⟩ := hEvP.2.2 W en4.s (WorldCompat.refl W) hPres4.2.storeExt
        hPres4.1.1.store.toStoreCore Γ ρ W.ps W.hnodup k Level.param Subst.id TB hΓ hDenTB hEnvL
      have hTBEq : W.E[Γ] ⊢[W.K] TB ≡ TB' : .sort uB := by
        simpa [Expr.instL_param, Expr.subst_id] using
          hEqTB (.sort uB) (by simpa [Expr.instL_param, Expr.subst_id] using hTypTB')
      obtain ⟨S_v, hTvS⟩ := hTypTv
      have hTypTB'S : W.E[Γ] ⊢[W.K] TB' : .sort uB := by rw [W.hK] at hTBEq ⊢; exact hTBEq.right
      have hTvEqTB' : W.E[Γ] ⊢[W.K] T_v ≡ TB' : S_v :=
        hCvPost htrue W en4.s (WorldCompat.refl W) (StoreExtends.refl _) hPres4.1.1.store.toStoreCore
          Γ ρ T_v TB' S_v (.sort uB) hΓ (hRepTv.mono hPres34.2.storeExt) hRepTB' hTvS hTypTB'S
      rw [W.hK] at hΓ hTvEqTB' hTBEq hTypTB'S ⊢
      obtain ⟨_, hSvEq⟩ := (Defeq.uniqTy W.hE hΓ hTvEqTB'.right hTypTB'S).sort_uniq W.hE hΓ
      exact (hSvEq.defeqDF hTvEqTB').trans hTBEq.symm

private theorem check_value_loop0_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (i i1 i2 : U32) (b : Bool) (ei : Kernel.nbe.EnvId)
      (sv : smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (e1 : Kernel.env.Environment) (c : Kernel.synthetic.Context)
      {k : Nat} (Γ : Ctx W.ζ W.ps.length 0 k) (ρ : Nat → Option (Var k))
      (TB : Expr W.ζ W.ps.length k) (uB : Level W.ps.length) (final : Prop),
      SliceEngineWF W en →
      CtxWFR W.E W.K Γ →
      ei.val < en.s.envs.val.length →
      EnvRigidsBelow en.s en.d.val ei →
      EnvAllVars en.s ei →
      EnvRepOn W en.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (fun _ => True) →
      StepOneInferExpr W en.env i →
      StepOneEvalExpr W en.env i1 →
      ¬ HasFree W.nodes i →
      ¬ HasFree W.nodes i1 →
      NoFutureRefs W en.env i →
      NoFutureRefs W en.env i1 →
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i1 TB →
      (final → W.E[Γ] ⊢[W.K] TB : .sort uB) →
      (b = true → final) →
      CheckDomChain W en.env en.s True sv.data.val final →
      ∀ r en' i' i1' b' ei' sv',
        Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0
          en i i1 i2 b ei sv e1 c = Result.ok (r, en', i', i1', b', ei', sv') →
        PreservesEngineAnyD W en en' ∧
        (r = .Ok true → final ∧ ∃ v' : Expr W.ζ W.ps.length k,
          ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i v' ∧
          (W.E[Γ] ⊢[W.K] v' : TB)) := by
  let M : (Kernel.nbe.Engine → U32 → U32 → U32 → Bool → Kernel.nbe.EnvId →
      smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32) →
      Kernel.env.Environment → Kernel.synthetic.Context →
      Result ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine × U32 × U32 × Bool × Kernel.nbe.EnvId ×
        smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))) → Prop :=
    fun f => ∀ W en i i1 i2 b ei sv e1 c {k} Γ ρ TB uB final,
      SliceEngineWF W en → CtxWFR W.E W.K Γ → ei.val < en.s.envs.val.length →
      EnvRigidsBelow en.s en.d.val ei →
      EnvAllVars en.s ei →
      EnvRepOn W en.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (fun _ => True) →
      StepOneInferExpr W en.env i → StepOneEvalExpr W en.env i1 →
      ¬ HasFree W.nodes i → ¬ HasFree W.nodes i1 →
      NoFutureRefs W en.env i → NoFutureRefs W en.env i1 →
      ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i1 TB →
      (final → W.E[Γ] ⊢[W.K] TB : .sort uB) → (b = true → final) →
      CheckDomChain W en.env en.s True sv.data.val final →
      ∀ r en' i' i1' b' ei' sv', f en i i1 i2 b ei sv e1 c = Result.ok (r, en', i', i1', b', ei', sv') →
        PreservesEngineAnyD W en en' ∧
        (r = .Ok true → final ∧ ∃ v' : Expr W.ζ W.ps.length k,
          ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) i v' ∧
          (W.E[Γ] ⊢[W.K] v' : TB))
  refine Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0.fixpoint_induct M
    (by admissible_spec)
    ?_
  intro rec ih W en i i1 i2 b ei sv e1 c k Γ ρ TB uB final
    hen hΓ heiLt hRigEi hAllVars hEnvEi hInfI hEvI1 hnfI hnfI1 hfutI hfutI1 hDenTB hTypTB hbFinal hChain
    r en' i' i1' b' ei' sv' hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨nV, hnV, h1⟩ := bind_eq_ok hrun
  obtain ⟨nT, hnT, h2⟩ := bind_eq_ok h1
  obtain ⟨sRes, hsRes, h3⟩ := bind_eq_ok h2
  have hNodeV := view_node_spec hen.1 hnV
  have hNodeT := view_node_spec hen.1 hnT
  cases sRes with
  | inl _ =>
    -- Base case: `infer en true ei i` → `call_mut_loop0_loop0`
    obtain ⟨⟨rInf, en2⟩, hinf, hb1⟩ := bind_eq_ok h3
    obtain ⟨hPres2, hInfPost⟩ := (hC W).inferSpec en true ei i hen heiLt hInfI hnfI hfutI
      hAllVars.toStepOneEnvEntries rInf en2 hinf
    cases rInf with
    | Err e3 =>
      rcases Prod.mk.inj (Result.ok_injective hb1) with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, _⟩
      exact ⟨hPres2.toAnyD, fun h => by cases h⟩
    | Ok vt =>
      obtain ⟨hIO, hIF⟩ := hInfPost
      have hIF' := hIF rfl
      obtain ⟨iter, hiter, hb2⟩ := bind_eq_ok hb1
      obtain ⟨s1Res, hs1Res, hb3⟩ := bind_eq_ok hb2
      have hiterEq : iter = { slice := sv.data.slice, i := 0 } := by
        unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter at hiter
        simpa [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, core.slice.Slice.iter] using
          (Result.ok_injective hiter).symm
      subst hiterEq
      have hEnv2L : EnvRepOn W en2.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (LooseIn W.nodes i) := by
        obtain ⟨sub, get, hden, hsub, hget⟩ := envRepOn_mono hPres2.2.storeExt hEnvEi
        exact ⟨sub, get, hden, hsub, fun j hj _ => hget j hj trivial⟩
      have hEnvTyp : EnvTypedOn W Γ Subst.id (LooseIn W.nodes i) := fun j hj _ =>
        ⟨Γ.get ⟨k - 1 - j, by omega⟩, by rw [W.hK] at hΓ ⊢; exact hΓ.var ⟨k - 1 - j, by omega⟩⟩
      obtain ⟨v', T_v, hDenV, hRepTv, hTypV, _⟩ := hIF'.2.2 W en2.s (WorldCompat.refl W) rfl rfl rfl
        (StoreExtends.refl _) hPres2.1.1.store.toStoreCore Γ ρ Subst.id hΓ hEnv2L hEnvTyp
      rw [Expr.subst_id] at hTypV
      have hTypTv : ∃ S, W.E[Γ] ⊢[W.K] T_v : S := by
        rw [W.hK] at hTypV ⊢
        obtain ⟨lS, hTS⟩ := hTypV.regular
        exact ⟨.sort lS, hTS⟩
      have hChain2 : CheckDomChain W en2.env en2.s True (sv.data.slice.val.drop 0) final := by
        rw [List.drop_zero, hPres2.2.envEq]; exact hChain.mono hPres2.2.storeExt
      obtain ⟨hPresL, hLPost⟩ := check_value_loop0_loop0_spec hC W { slice := sv.data.slice, i := 0 }
        en2 i i1 i2 b ei sv vt e1 c en.nodes en.meta en.env en.context Γ ρ T_v TB uB True final
        hPres2.1 hΓ hIO.1 (lt_of_lt_of_le heiLt hPres2.2.storeExt.envsLen)
        (hPres2.2.envEq.symm ▸ hEvI1) hnfI1 (hPres2.2.envEq.symm ▸ hfutI1)
        hRepTv hTypTv (envRepOn_mono hPres2.2.storeExt hEnvEi) hDenTB hTypTB trivial hChain2 s1Res hs1Res
      have hOutEq : (r, en') = match s1Res with | Sum.inl p => p | Sum.inr p => p := by
        cases s1Res with
        | inl p | inr p =>
          rcases p with ⟨r1, e3⟩
          rcases Prod.mk.inj (Result.ok_injective hb3) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, _⟩; rfl
      cases s1Res with
      | inl p | inr p =>
        rcases p with ⟨r1, e3⟩
        rcases Prod.mk.inj hOutEq with ⟨rfl, rfl⟩
        refine ⟨(PreservesEngine.trans hPres2 hPresL).toAnyD, fun htrue => ?_⟩
        obtain ⟨hFin, hEqTv⟩ := hLPost htrue
        refine ⟨hFin, v', hDenV, ?_⟩
        rw [W.hK] at hTypV hEqTv ⊢; exact hEqTv.defeqDF hTypV
  | inr s1Res =>
    cases s1Res with
    | inr tup =>
      -- Error exit from `Lam`/`Pi` arm
      rcases tup with ⟨rE, enE, _, _, _, _, _⟩
      rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, _⟩
      cases nV with
      | Lam a body =>
        cases nT with
        | Pi b1 tb =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hsRes
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs1
          split at hs2
          · obtain ⟨_, _, ha⟩ := bind_eq_ok hs2; obtain ⟨_, _, hb⟩ := bind_eq_ok ha
            rcases Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Result.ok_injective hb))) with ⟨rfl, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, _⟩
            exact ⟨⟨hen, EngineExtendsAnyD.refl en⟩, fun h => by cases h⟩
          · cases hInfI with
            | lam hn' _ hEvA hInfA _ =>
              cases Option.some.inj (hNodeV.symm.trans hn')
              have hnfA : ¬ HasFree W.nodes a := fun hf => hnfI (.lamDom hNodeV hf)
              have hfutA : NoFutureRefs W en.env a := fun c hc hget => hfutI c (.lamDom hNodeV hc) hget
              obtain ⟨s1v, hs1v, hs3⟩ := bind_eq_ok hs2
              obtain ⟨s2v, hs2v, hs4⟩ := bind_eq_ok hs3
              -- Both `s2v = inl e2` (eval Err) and `s2v = inr tup` (infer/ssl Err) preserve `en` and return `Err`!
              have hs2Pres : ∀ e2, s2v = Sum.inl e2 → PreservesEngine W en e2 := by
                intro e2 he2
                subst he2
                cases s1v with
                | inr e2' =>
                  dsimp only at hs2v
                  have heq := Sum.inl.inj (Result.ok_injective hs2v); subst heq
                  have heq' : e2' = en := by
                    by_cases hb : b = true
                    · simp only [hb, ↓reduceIte] at hs1v
                      by_cases hne : a != b1
                      · simp only [hne, ↓reduceIte] at hs1v; cases Result.ok_injective hs1v
                      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs1v
                        exact (Sum.inr.inj (Result.ok_injective hs1v)).symm
                    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs1v; cases Result.ok_injective hs1v
                  subst e2'; exact ⟨hen, EngineExtends.refl en⟩
                | inl _ =>
                  dsimp only at hs2v
                  obtain ⟨⟨r0, e2'⟩, hinf, ht1⟩ := bind_eq_ok hs2v
                  obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ei a hen heiLt hInfA hnfA hfutA
                    hAllVars.toStepOneEnvEntries r0 e2' hinf
                  cases r0 with
                  | Err _ => cases Result.ok_injective ht1
                  | Ok vt0 =>
                    obtain ⟨⟨r1, e3'⟩, hssl, ht2⟩ := bind_eq_ok ht1
                    obtain ⟨hP2, _⟩ := (hC W).sourceSortLevelSpec e2' vt0 ei a hP1.1 hIP1.1.1 r1 e3' hssl
                    cases r1 with
                    | Err _ => cases Result.ok_injective ht2
                    | Ok _ =>
                      have := Sum.inl.inj (Result.ok_injective ht2); subst this
                      exact PreservesEngine.trans hP1 hP2
              cases s2v with
              | inr tup' =>
                have htEq := Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs4)); subst htEq
                cases s1v with
                | inr _ => cases Result.ok_injective hs2v
                | inl _ =>
                  obtain ⟨⟨r0, e2'⟩, hinf, ht1⟩ := bind_eq_ok hs2v
                  obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ei a hen heiLt hInfA hnfA hfutA
                    hAllVars.toStepOneEnvEntries r0 e2' hinf
                  cases r0 with
                  | Err _ =>
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective ht1)) with ⟨rfl, hrest⟩
                    rcases Prod.mk.inj hrest with ⟨rfl, _⟩
                    exact ⟨hP1.toAnyD, fun h => by cases h⟩
                  | Ok vt0 =>
                    obtain ⟨⟨r1, e3'⟩, hssl, ht2⟩ := bind_eq_ok ht1
                    obtain ⟨hP2, _⟩ := (hC W).sourceSortLevelSpec e2' vt0 ei a hP1.1 hIP1.1.1 r1 e3' hssl
                    cases r1 with
                    | Ok _ => cases Result.ok_injective ht2
                    | Err _ =>
                      rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective ht2)) with ⟨rfl, hrest⟩
                      rcases Prod.mk.inj hrest with ⟨rfl, _⟩
                      exact ⟨(PreservesEngine.trans hP1 hP2).toAnyD, fun h => by cases h⟩
              | inl e2 =>
                have hP2 := hs2Pres e2 rfl
                obtain ⟨⟨rEv, e3⟩, hev, hs5⟩ := bind_eq_ok hs4
                obtain ⟨hP3, _⟩ := (hC W).evalSpec e2 ei a hP2.1 (lt_of_lt_of_le heiLt hP2.2.storeExt.envsLen)
                  (hP2.2.envEq.symm ▸ hEvA) hnfA (hP2.2.envEq.symm ▸ hfutA) rEv e3 hev
                cases rEv with
                | Ok _ =>
                  obtain ⟨_, _, ha⟩ := bind_eq_ok hs5; obtain ⟨_, _, hb⟩ := bind_eq_ok ha
                  obtain ⟨_, _, hc⟩ := bind_eq_ok hb; obtain ⟨_, _, hd⟩ := bind_eq_ok hc
                  cases Result.ok_injective hd
                | Err _ =>
                  rcases Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs5))) with ⟨rfl, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨rfl, _⟩
                  exact ⟨(PreservesEngine.trans hP2 hP3).toAnyD, fun h => by cases h⟩
            | bound hn' | sort hn' | constMono hn' | pi hn' _ _ _ _ | app hn' _ _ _ _ => simp [hNodeV] at hn'
        | _ => cases Result.ok_injective hsRes
      | _ => cases Result.ok_injective hsRes
    | inl tup =>
      -- Recursive step (`Lam a body` / `Pi b1 tb`)!
      rcases tup with ⟨e5, body', tb', i2', b2, ei1, sv1, _, e3', c3'⟩
      cases nV with
      | Lam a body =>
        cases nT with
        | Pi b1 tb =>
          cases hInfI with
          | lam hn' _ hEvA hInfA hInfB =>
            cases Option.some.inj (hNodeV.symm.trans hn')
            cases hEvI1 with
            | pi hnT' _ hEvB1 hEvTB =>
              cases Option.some.inj (hNodeT.symm.trans hnT')
              cases hDenTB with
              | @pi _ _ _ _ _ _ _ B1' TB' hnT'' hDenB1 hDenTB' =>
                cases Option.some.inj (hNodeT.symm.trans hnT'')
                have hnfA : ¬ HasFree W.nodes a := fun hf => hnfI (.lamDom hNodeV hf)
                have hnfB : ¬ HasFree W.nodes body := fun hf => hnfI (.lamBody hNodeV hf)
                have hnfB1 : ¬ HasFree W.nodes b1 := fun hf => hnfI1 (.piDom hNodeT hf)
                have hnfTB : ¬ HasFree W.nodes tb := fun hf => hnfI1 (.piBody hNodeT hf)
                have hfutA : NoFutureRefs W en.env a := fun c hc hget => hfutI c (.lamDom hNodeV hc) hget
                have hfutB : NoFutureRefs W en.env body := fun c hc hget => hfutI c (.lamBody hNodeV hc) hget
                have hfutB1 : NoFutureRefs W en.env b1 := fun c hc hget => hfutI1 c (.piDom hNodeT hc) hget
                have hfutTB : NoFutureRefs W en.env tb := fun c hc hget => hfutI1 c (.piBody hNodeT hc) hget
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hsRes
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs1
                split at hs2
                · obtain ⟨_, _, ha⟩ := bind_eq_ok hs2; obtain ⟨_, _, hb⟩ := bind_eq_ok ha
                  cases Result.ok_injective hb
                · obtain ⟨s1v, hs1v, hs3⟩ := bind_eq_ok hs2
                  obtain ⟨s2v, hs2v, hs4⟩ := bind_eq_ok hs3
                  cases s2v with
                  | inr _ => cases Result.ok_injective hs4
                  | inl e2 =>
                    -- Either fast path (`b = true ∧ a = b1`) or `infer + source_sort_level` on `a`!
                    have hDomTyped : PreservesEngine W en e2 ∧
                        ∃ (A' : Expr W.ζ W.ps.length k) (uA : Level W.ps.length),
                          ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup (varTele k) (fun _ => none) a A' ∧
                          (W.E[Γ] ⊢[W.K] A' : .sort uA) := by
                      cases s1v with
                      | inr e2' =>
                        have he2Eq := Sum.inl.inj (Result.ok_injective hs2v); subst he2Eq
                        by_cases hb : b = true
                        · simp only [hb, ↓reduceIte] at hs1v
                          by_cases hne : a != b1
                          · simp only [hne, ↓reduceIte] at hs1v; cases Result.ok_injective hs1v
                          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs1v
                            have he2' : e2' = en := (Sum.inr.inj (Result.ok_injective hs1v)).symm
                            subst e2'
                            have hab : a = b1 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
                            subst hab
                            have hPiTyp := hTypTB (hbFinal hb)
                            rw [W.hK] at hPiTyp
                            obtain ⟨⟨u1, hTypB1⟩, _⟩ := hPiTyp.forallE_inv
                            exact ⟨⟨hen, EngineExtends.refl en⟩, B1', u1, hDenB1, by rw [W.hK]; exact hTypB1⟩
                        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs1v; cases Result.ok_injective hs1v
                      | inl _ =>
                        obtain ⟨⟨r0, e2'⟩, hinf, ht1⟩ := bind_eq_ok hs2v
                        obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ei a hen heiLt hInfA hnfA hfutA
                          hAllVars.toStepOneEnvEntries r0 e2' hinf
                        cases r0 with
                        | Err _ => cases Result.ok_injective ht1
                        | Ok vt0 =>
                          obtain ⟨hIO0, hIF0⟩ := hIP1
                          obtain ⟨⟨r1, e3'⟩, hssl, ht2⟩ := bind_eq_ok ht1
                          obtain ⟨hP2, hSL2⟩ := (hC W).sourceSortLevelSpec e2' vt0 ei a hP1.1 hIO0.1 r1 e3' hssl
                          cases r1 with
                          | Err _ => cases Result.ok_injective ht2
                          | Ok lA =>
                            have he3Eq := Sum.inl.inj (Result.ok_injective ht2); subst he3Eq
                            have hP12 := PreservesEngine.trans hP1 hP2
                            have hEnvL : EnvRepOn W e3'.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (LooseIn W.nodes a) := by
                              obtain ⟨sub, get, hden, hsub, hget⟩ := envRepOn_mono hP12.2.storeExt hEnvEi
                              exact ⟨sub, get, hden, hsub, fun j hj _ => hget j hj trivial⟩
                            have hEnvTyp : EnvTypedOn W Γ Subst.id (LooseIn W.nodes a) := fun j hj _ =>
                              ⟨Γ.get ⟨k - 1 - j, by omega⟩, by rw [W.hK] at hΓ ⊢; exact hΓ.var ⟨k - 1 - j, by omega⟩⟩
                            obtain ⟨A', T_A, hDenA, hRepTA, hTypA, _⟩ := (hIF0 rfl).2.2 W e3'.s (WorldCompat.refl W) rfl rfl rfl
                              hP2.2.storeExt hP2.1.1.store.toStoreCore Γ ρ Subst.id hΓ hEnvL hEnvTyp
                            rw [Expr.subst_id] at hTypA
                            obtain ⟨lSA, hTSA⟩ : ∃ lSA : Level W.ps.length, W.E[Γ] ⊢[W.K] T_A : .sort lSA := by
                              rw [W.hK] at hTypA ⊢; exact hTypA.regular
                            obtain ⟨uA, _, hEqSA⟩ := hSL2.2 W e3'.s (WorldCompat.refl W) (StoreExtends.refl _)
                              hP2.1.1.store.toStoreCore Γ ρ T_A (.sort lSA) hΓ hRepTA hTSA
                            exact ⟨hP12, A', uA, hDenA, by rw [W.hK] at hTypA hEqSA ⊢; exact hEqSA.defeqDF hTypA⟩
                    obtain ⟨hP2, A', uA, hDenA, hTypA⟩ := hDomTyped
                    obtain ⟨⟨rEv, e3⟩, hev, hs5⟩ := bind_eq_ok hs4
                    obtain ⟨hP3, hEvP3⟩ := (hC W).evalSpec e2 ei a hP2.1 (lt_of_lt_of_le heiLt hP2.2.storeExt.envsLen)
                      (hP2.2.envEq.symm ▸ hEvA) hnfA (hP2.2.envEq.symm ▸ hfutA) rEv e3 hev
                    have hP23 := PreservesEngine.trans hP2 hP3
                    cases rEv with
                    | Err _ => cases Result.ok_injective hs5
                    | Ok vA =>
                      have hEvPA := hEvP3
                      obtain ⟨⟨b2', sv1'⟩, hbsv, hs6⟩ := bind_eq_ok hs5
                      obtain ⟨⟨x, e4⟩, hfr, hs7⟩ := bind_eq_ok hs6
                      obtain ⟨i5, hi5, hs8⟩ := bind_eq_ok hs7
                      obtain ⟨⟨ei1', e5'⟩, hextEnv, hs9⟩ := bind_eq_ok hs8
                      have htEq := Sum.inl.inj (Sum.inr.inj (Result.ok_injective hs9))
                      simp only [Prod.mk.injEq] at htEq
                      rcases htEq with ⟨hE5, hBd, hTb, hI2, hB2, hEi1, hSv1, _⟩
                      subst e5' body' tb' i2' b2' ei1' sv1'
                      obtain ⟨hP4, hxLt, hxSlot, _⟩ := hH.fresh W e3 e3.d vA x e4 hP3.1 hEvPA.1 hfr
                      have hP24 := PreservesEngine.trans hP23 hP4
                      have hi5Val : i5.val = e4.d.val + 1 := by
                        have hs := UScalar.add_equiv e4.d 1#u32
                        rw [hi5] at hs; simp only [Result.match.ok] at hs; exact hs.2.1
                      obtain ⟨hP5, hei1Lt, hei1Den⟩ := hH.extend W { e4 with d := i5 } ei x ei1 e5
                        hP4.1.withD (lt_of_lt_of_le heiLt hP24.2.storeExt.envsLen) hxLt hextEnv
                      have hP25Any : PreservesEngineAnyD W en e5 :=
                        PreservesEngineAnyD.trans hP24.toAnyD ⟨hP5.1, hP5.2.toAnyD.withD_left⟩
                      have hse25 := hP25Any.2.storeExt
                      -- Evaluate `A'` to `A''` in `e5.s` with `A' ≡ A'' : .sort uA`
                      have hEnv5 : EnvRepOn W e5.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (fun _ => True) :=
                        envRepOn_mono hse25 hEnvEi
                      have hEnv5L : EnvRepOn W e5.s Γ ρ ei W.ps W.hnodup k Level.param Subst.id (LooseIn W.nodes a) := by
                        obtain ⟨sub, get, hden, hsub, hget⟩ := hEnv5
                        exact ⟨sub, get, hden, hsub, fun j hj _ => hget j hj trivial⟩
                      obtain ⟨A'', hRepA'', hEqA⟩ := hEvPA.2.2 W e5.s (WorldCompat.refl W)
                        (hP4.2.storeExt.trans hP5.2.storeExt) hP5.1.1.store.toStoreCore
                        Γ ρ W.ps W.hnodup k Level.param Subst.id A' hΓ hDenA hEnv5L
                      have hA'EqA'' : W.E[Γ] ⊢[W.K] A' ≡ A'' : .sort uA := by
                        simpa [Expr.instL_param, Expr.subst_id] using
                          hEqA (.sort uA) (by simpa [Expr.instL_param, Expr.subst_id] using hTypA)
                      have hTypA'' : W.E[Γ] ⊢[W.K] A'' : .sort uA := by rw [W.hK] at hA'EqA'' ⊢; exact hA'EqA''.right
                      have hΓ' : CtxWFR W.E W.K (Γ.snoc A'') := by rw [W.hK] at hΓ hTypA'' ⊢; exact .snoc hΓ ⟨uA, hTypA''⟩
                      have hRig5 : EnvRigidsBelow e5.s en.d.val ei := envRigidsBelow_mono hse25 hRigEi
                      have hRigA5 : ValRigidsBelow e5.s en.d.val vA :=
                        hEvPA.2.1 e5.s en.d.val (hP4.2.storeExt.trans hP5.2.storeExt) hRig5
                      have hxSlot5 : slotVal e5.s x = some (.Neutral (.Var en.d vA) 0#u32) := by
                        rw [← hP23.2.dEq]; exact slotVal_mono hP5.2.storeExt hxSlot
                      obtain ⟨hEnv1Rep, hRigEi1⟩ := envRepOn_snoc_fresh hP5.1.1.store.spinesNonEmpty
                        hEnv5 hRig5 hRigA5 hRepA'' hxSlot5 hei1Den
                      have hRigEi1' : EnvRigidsBelow e5.s e5.d.val ei1 := by
                        rw [hP5.2.dEq, hi5Val, hP24.2.dEq]; exact hRigEi1
                      have hEnv1RepId : EnvRepOn W e5.s (Γ.snoc A'') (extendRigid ρ en.d.val) ei1
                          W.ps W.hnodup (k + 1) Level.param Subst.id (fun _ => True) := by
                        simpa [Subst.lift_id] using hEnv1Rep
                      -- Build the new `final'` and `CheckDomChain` for `sv1`!
                      have hStepDom : ∃ (final' : Prop),
                          (final' → final ∧ (W.E[Γ] ⊢[W.K] A'' ≡ B1' : .sort uA)) ∧
                          (b2 = true → final') ∧
                          CheckDomChain W e5.env e5.s True sv1.data.val final' := by
                        by_cases hne : a != b1
                        · simp only [hne, ↓reduceIte] at hbsv
                          obtain ⟨sv2, hsv2, hok⟩ := bind_eq_ok hbsv
                          rcases Prod.mk.inj (Result.ok_injective hok) with ⟨rfl, rfl⟩
                          have hsv2Val : sv2.data.val = sv.data.val ++ [(vA, ei, b1)] := by
                            unfold smallvec.SmallVec.push at hsv2
                            obtain ⟨v', hv', hok'⟩ := bind_eq_ok hsv2
                            have := Result.ok_injective hok'; subst this; exact vec_push_val hv'
                          refine ⟨final ∧ (W.E[Γ] ⊢[W.K] A'' ≡ B1' : .sort uA), fun h => h, fun h => Bool.noConfusion h, ?_⟩
                          rw [hsv2Val]
                          refine (hP25Any.2.envEq.symm ▸ hChain.mono hse25).snoc
                            (lt_of_lt_of_le hEvPA.1 (hP4.2.storeExt.trans hP5.2.storeExt).valsLen)
                            (lt_of_lt_of_le heiLt hse25.envsLen)
                            (hP25Any.2.envEq.symm ▸ hEvB1) hnfB1 (hP25Any.2.envEq.symm ▸ hfutB1) fun hFin => ?_
                          have hPiTyp := hTypTB hFin
                          rw [W.hK] at hPiTyp
                          obtain ⟨⟨u1, hTypB1⟩, _⟩ := hPiTyp.forallE_inv
                          exact ⟨k, Γ, ρ, A'', B1', uA, u1, hΓ, hRepA'', hTypA'', hEnv5, hDenB1, by rw [W.hK]; exact hTypB1, fun h => h⟩
                        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbsv
                          rcases Prod.mk.inj (Result.ok_injective hbsv) with ⟨rfl, rfl⟩
                          have hab : a = b1 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
                          subst hab
                          have hAB1 : A' = B1' := ExprDenotes.functional_projFree hEvB1.projFree hDenA hDenB1
                          subst hAB1
                          refine ⟨final, fun hFin => ⟨hFin, by rw [W.hK] at hA'EqA'' ⊢; exact hA'EqA''.symm⟩, hbFinal,
                            hP25Any.2.envEq.symm ▸ hChain.mono hse25⟩
                      obtain ⟨final', hFinImp, hb2Fin, hChain1⟩ := hStepDom
                      -- Derive `TB' : .sort u2` in `Γ.snoc A''` conditioned on `final'`
                      have hDenTB_vt := ExprDenotes.retele_projFree hEvTB.projFree (Ξ₂ := varTele (k + 1)) hDenTB'
                      have hExU2 : ∃ u2 : Level W.ps.length, final' → W.E[Γ.snoc A''] ⊢[W.K] TB' : .sort u2 := by
                        by_cases hf : final'
                        · obtain ⟨hFin, hA''B1⟩ := hFinImp hf
                          have hPiTyp := hTypTB hFin
                          rw [W.hK] at hPiTyp
                          obtain ⟨_, ⟨u2, hTypTB'⟩⟩ := hPiTyp.forallE_inv
                          refine ⟨u2, fun _ => ?_⟩
                          have hCtx : CtxConv W.E (Γ.snoc A'') (Γ.snoc B1') := by
                            rw [W.hK] at hΓ hA''B1; exact .snoc (CtxConv.refl hΓ) (.ofDefEq hA''B1)
                          rw [W.hK]; exact hCtx.toLeft hTypTB'
                        · exact ⟨.zero, fun h => absurd h hf⟩
                      obtain ⟨u2, hTypTB2⟩ := hExU2
                      have hAllVars1 : EnvAllVars e5.s ei1 :=
                        EnvAllVars.snoc_var hP5.1.1.store.toStoreCore
                          (lt_of_lt_of_le heiLt hse25.envsLen)
                          (hAllVars.mono hen.1.store.toStoreCore hse25 heiLt)
                          hxSlot5 hei1Den
                      obtain ⟨hPresRec, hRecPost⟩ := ih W e5 body tb i2 b2 ei1 sv1 e3' c3' (Γ.snoc A'') (extendRigid ρ en.d.val)
                        TB' u2 final' hP5.1 hΓ' hei1Lt hRigEi1' hAllVars1 hEnv1RepId
                        (hP25Any.2.envEq.symm ▸ hInfB) (hP25Any.2.envEq.symm ▸ hEvTB)
                        hnfB hnfTB (hP25Any.2.envEq.symm ▸ hfutB) (hP25Any.2.envEq.symm ▸ hfutTB)
                        hDenTB_vt hTypTB2 hb2Fin hChain1 r en' i' i1' b' ei' sv' h3
                      refine ⟨PreservesEngineAnyD.trans hP25Any hPresRec, fun htrue => ?_⟩
                      obtain ⟨hFin', vb', hDenVb, hTypVb⟩ := hRecPost htrue
                      obtain ⟨hFin, hA''B1⟩ := hFinImp hFin'
                      -- Convert `vb' : TB'` from `Γ.snoc A''` to `Γ.snoc A'` and `Γ.snoc B1'`, then form `.lam A' vb' : .forallE B1' TB'`!
                      have hCtxA : CtxConv W.E (Γ.snoc A') (Γ.snoc A'') := by
                        rw [W.hK] at hΓ hA'EqA''; exact .snoc (CtxConv.refl hΓ) (.ofDefEq hA'EqA'')
                      have hTypVbA : W.E[Γ.snoc A'] ⊢[W.K] vb' : TB' := by rw [W.hK] at hTypVb ⊢; exact hCtxA.toLeft hTypVb
                      have hLamTypA : W.E[Γ] ⊢[W.K] .lam A' vb' : .forallE A' TB' := by
                        rw [W.hK] at hTypA hTypVbA ⊢
                        obtain ⟨_, hTB'S⟩ := hTypVbA.regular
                        exact .lamDF hTypA hTB'S hTB'S hTypVbA hTypVbA
                      have hA'EqB1 : W.E[Γ] ⊢[W.K] A' ≡ B1' : .sort uA := by
                        rw [W.hK] at hA'EqA'' hA''B1 ⊢; exact hA'EqA''.trans hA''B1
                      have hPiTyp := hTypTB hFin
                      have hForallEq : W.E[Γ] ⊢[W.K] .forallE A' TB' ≡ .forallE B1' TB' : .sort uB := by
                        rw [W.hK] at hΓ hA'EqB1 hPiTyp hTypA hTypVbA ⊢
                        obtain ⟨⟨u1, hTypB1⟩, ⟨u2', hTypTB'⟩⟩ := hPiTyp.forallE_inv
                        have hCtxAB : CtxConv W.E (Γ.snoc A') (Γ.snoc B1') := .snoc (CtxConv.refl hΓ) (.ofDefEq hA'EqB1)
                        have hTypTBA : W.E[Γ.snoc A'] ⊢ TB' : .sort u2' := hCtxAB.toLeft hTypTB'
                        have hIm := Defeq.uniqTy W.hE hΓ (.forallEDF hTypB1 hTypTB' hTypTB') hPiTyp
                        obtain rfl := TypeEq.sort_inj W.hE hΓ (Defeq.uniqTy W.hE hΓ hA'EqB1.right hTypB1)
                        obtain rfl := TypeEq.sort_inj W.hE hΓ hIm
                        exact .forallEDF hA'EqB1 hTypTBA hTypTB'
                      have hLamTypB : W.E[Γ] ⊢[W.K] .lam A' vb' : .forallE B1' TB' := by
                        rw [W.hK] at hLamTypA hForallEq ⊢; exact hForallEq.defeqDF hLamTypA
                      have hDenLam : ExprDenotes W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup
                          (varTele k) (fun _ => none) i (.lam A' vb') :=
                        .lam hNodeV hDenA (ExprDenotes.retele_projFree hInfB.projFree (Ξ₂ := (varTele k).snocVar A') hDenVb)
                      exact ⟨hFin, .lam A' vb', hDenLam, hLamTypB⟩
              | _ => simp [hNodeT] at *
            | bound hnT' | sort hnT' | constOpaque hnT' _ => simp [hNodeT] at hnT'
          | bound hn' | sort hn' | constMono hn' | pi hn' _ _ _ _ | app hn' _ _ _ _ => simp [hNodeV] at hn'
        | _ => cases Result.ok_injective hsRes
      | _ => cases Result.ok_injective hsRes

private theorem check_value_loop0_loop0_pres (hC : ∀ W, MutualContract W) :
    ∀ (W : EvalWorld) (iter : core.slice.iter.Iter (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (en : Kernel.nbe.Engine) (i i1 i2 : U32) (b : Bool) (ei : Kernel.nbe.EnvId)
      (sv : smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (vt : Kernel.nbe.V) (e1 : Kernel.env.Environment) (c : Kernel.synthetic.Context)
      (s : Slice Kernel.expr_ast.Node) (s1 : Slice Kernel.scope_backend.Meta)
      (e2 : Kernel.env.Environment) (c1 : Kernel.synthetic.Context),
      SliceEngineWF W en → vt.val < en.s.vals.val.length → ei.val < en.s.envs.val.length →
      StepOneEvalExpr W en.env i1 → ¬ HasFree W.nodes i1 → NoFutureRefs W en.env i1 →
      (∀ t ∈ iter.slice.val.drop iter.i,
        t.1.val < en.s.vals.val.length ∧ t.2.1.val < en.s.envs.val.length ∧
        StepOneEvalExpr W en.env t.2.2 ∧ ¬ HasFree W.nodes t.2.2 ∧ NoFutureRefs W en.env t.2.2) →
      ∀ res, Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0_loop0
        iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 = Result.ok res →
        PreservesEngine W en (match res with | Sum.inl p => p.2 | Sum.inr p => p.2) := by
  let M : (core.slice.iter.Iter (Kernel.nbe.V × Kernel.nbe.EnvId × U32) → Kernel.nbe.Engine →
      U32 → U32 → U32 → Bool → Kernel.nbe.EnvId →
      smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32) →
      Kernel.nbe.V → Kernel.env.Environment → Kernel.synthetic.Context → Slice Kernel.expr_ast.Node → Slice Kernel.scope_backend.Meta →
      Kernel.env.Environment → Kernel.synthetic.Context →
      Result (_root_.Sum ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine)
        ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine))) → Prop :=
    fun f => ∀ W iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1,
      SliceEngineWF W en → vt.val < en.s.vals.val.length → ei.val < en.s.envs.val.length →
      StepOneEvalExpr W en.env i1 → ¬ HasFree W.nodes i1 → NoFutureRefs W en.env i1 →
      (∀ t ∈ iter.slice.val.drop iter.i,
        t.1.val < en.s.vals.val.length ∧ t.2.1.val < en.s.envs.val.length ∧
        StepOneEvalExpr W en.env t.2.2 ∧ ¬ HasFree W.nodes t.2.2 ∧ NoFutureRefs W en.env t.2.2) →
      ∀ res, f iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 = Result.ok res →
        PreservesEngine W en (match res with | Sum.inl p => p.2 | Sum.inr p => p.2)
  refine Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0_loop0.fixpoint_induct M
    (by admissible_spec)
    ?_
  intro rec ih W iter en i i1 i2 b ei sv vt e1 c s s1 e2 c1 hen hvt hei hev1 hnf1 hfut1 hall res hrun
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok hrun
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · next hlt =>
    rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    have hdrop := List.drop_eq_getElem_cons hlt
    rcases hEl : iter.slice.val[iter.i]'hlt with ⟨dv, denv, b1⟩
    have hSl : iter.slice[iter.i]'hlt = (dv, denv, b1) := hEl
    rw [hSl] at h1
    obtain ⟨hdv, hdenv, hevB, hnfB, hfutB⟩ := hall (dv, denv, b1) (by rw [hdrop, hEl]; exact List.mem_cons_self ..)
    obtain ⟨⟨rEv, en3⟩, hev, h2⟩ := bind_eq_ok h1
    obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec en denv b1 hen hdenv hevB hnfB hfutB rEv en3 hev
    obtain ⟨s2Res, hs2Res, h3⟩ := bind_eq_ok h2
    cases rEv with
    | Err _ =>
      have := (Result.ok_injective hs2Res).symm; subst this
      have := (Result.ok_injective h3).symm; subst this; exact hP3
    | Ok valB =>
      obtain ⟨⟨rCv, en4⟩, hcv, hs2'⟩ := bind_eq_ok hs2Res
      obtain ⟨hP4, _⟩ := (hC W).convTypesSpec en3 dv valB hP3.1 (lt_of_lt_of_le hdv hP3.2.storeExt.valsLen) hEvP.1 rCv en4 hcv
      have hP34 := PreservesEngine.trans hP3 hP4
      obtain ⟨s3Res, hs3Res, hs2''⟩ := bind_eq_ok hs2'
      have hs23 : s2Res = s3Res := by cases s3Res <;> exact (Result.ok_injective hs2'').symm
      subst hs23
      cases rCv with
      | Err _ =>
        have := (Result.ok_injective hs3Res).symm; subst this
        have := (Result.ok_injective h3).symm; subst this; exact hP34
      | Ok okB =>
        cases okB with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3Res
          have := (Result.ok_injective hs3Res).symm; subst this
          have := (Result.ok_injective h3).symm; subst this; exact hP34
        | true =>
          simp only [↓reduceIte] at hs3Res
          have := (Result.ok_injective hs3Res).symm; subst this
          have hP5 := ih W { iter with i := iter.i + 1 } en4 i i1 i2 b ei sv vt e1 c s s1 e2 c1
            hP4.1 (lt_of_lt_of_le hvt hP34.2.storeExt.valsLen) (lt_of_lt_of_le hei hP34.2.storeExt.envsLen)
            (hP34.2.envEq.symm ▸ hev1) hnf1 (hP34.2.envEq.symm ▸ hfut1)
            (fun t ht => by
              obtain ⟨a, b, c, d, e⟩ := hall t (by rw [hdrop]; exact List.mem_cons_of_mem _ ht)
              exact ⟨lt_of_lt_of_le a hP34.2.storeExt.valsLen, lt_of_lt_of_le b hP34.2.storeExt.envsLen,
                hP34.2.envEq.symm ▸ c, d, hP34.2.envEq.symm ▸ e⟩) res h3
          exact PreservesEngine.trans hP34 hP5
  · rcases Prod.mk.inj (Result.ok_injective hnext) with ⟨rfl, rfl⟩
    obtain ⟨⟨rEv, en3⟩, hev, h2⟩ := bind_eq_ok h1
    obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec en ei i1 hen hei hev1 hnf1 hfut1 rEv en3 hev
    cases rEv with
    | Err _ => have := (Result.ok_injective h2).symm; subst this; exact hP3
    | Ok valT =>
      obtain ⟨⟨rCv, en4⟩, hcv, h3⟩ := bind_eq_ok h2
      obtain ⟨hP4, _⟩ := (hC W).convTypesSpec en3 vt valT hP3.1 (lt_of_lt_of_le hvt hP3.2.storeExt.valsLen) hEvP.1 rCv en4 hcv
      have := (Result.ok_injective h3).symm; subst this
      exact PreservesEngine.trans hP3 hP4

private theorem check_value_loop0_pres (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) :
    ∀ (W : EvalWorld) (en : Kernel.nbe.Engine) (i i1 i2 : U32) (b : Bool) (ei : Kernel.nbe.EnvId)
      (sv : smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))
      (e1 : Kernel.env.Environment) (c : Kernel.synthetic.Context),
      SliceEngineWF W en → ei.val < en.s.envs.val.length →
      EnvAllVars en.s ei →
      StepOneInferExpr W en.env i → StepOneEvalExpr W en.env i1 →
      ¬ HasFree W.nodes i → ¬ HasFree W.nodes i1 →
      NoFutureRefs W en.env i → NoFutureRefs W en.env i1 →
      (∀ t ∈ sv.data.val,
        t.1.val < en.s.vals.val.length ∧ t.2.1.val < en.s.envs.val.length ∧
        StepOneEvalExpr W en.env t.2.2 ∧ ¬ HasFree W.nodes t.2.2 ∧ NoFutureRefs W en.env t.2.2) →
      ∀ r en' i' i1' b' ei' sv',
        Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0
          en i i1 i2 b ei sv e1 c = Result.ok (r, en', i', i1', b', ei', sv') →
        PreservesEngineAnyD W en en' := by
  let M : (Kernel.nbe.Engine → U32 → U32 → U32 → Bool → Kernel.nbe.EnvId →
      smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32) →
      Kernel.env.Environment → Kernel.synthetic.Context →
      Result ((core.result.Result Bool Kernel.nbe.Failure) × Kernel.nbe.Engine × U32 × U32 × Bool × Kernel.nbe.EnvId ×
        smallvec.SmallVec (Array (Kernel.nbe.V × Kernel.nbe.EnvId × U32) 8#usize) (Kernel.nbe.V × Kernel.nbe.EnvId × U32))) → Prop :=
    fun f => ∀ W en i i1 i2 b ei sv e1 c,
      SliceEngineWF W en → ei.val < en.s.envs.val.length →
      EnvAllVars en.s ei →
      StepOneInferExpr W en.env i → StepOneEvalExpr W en.env i1 →
      ¬ HasFree W.nodes i → ¬ HasFree W.nodes i1 →
      NoFutureRefs W en.env i → NoFutureRefs W en.env i1 →
      (∀ t ∈ sv.data.val,
        t.1.val < en.s.vals.val.length ∧ t.2.1.val < en.s.envs.val.length ∧
        StepOneEvalExpr W en.env t.2.2 ∧ ¬ HasFree W.nodes t.2.2 ∧ NoFutureRefs W en.env t.2.2) →
      ∀ r en' i' i1' b' ei' sv', f en i i1 i2 b ei sv e1 c = Result.ok (r, en', i', i1', b', ei', sv') →
        PreservesEngineAnyD W en en'
  refine Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0.fixpoint_induct M
    (by admissible_spec)
    ?_
  intro rec ih W en i i1 i2 b ei sv e1 c hen hei hAllVars hInfI hEvI1 hnfI hnfI1 hfutI hfutI1 hall r en' i' i1' b' ei' sv' hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨nV, hnV, h1⟩ := bind_eq_ok hrun
  obtain ⟨nT, hnT, h2⟩ := bind_eq_ok h1
  obtain ⟨sRes, hsRes, h3⟩ := bind_eq_ok h2
  have hNodeV := view_node_spec hen.1 hnV
  have hNodeT := view_node_spec hen.1 hnT
  cases sRes with
  | inl _ =>
    obtain ⟨⟨rInf, en2⟩, hinf, hb1⟩ := bind_eq_ok h3
    obtain ⟨hP2, hIP2⟩ := (hC W).inferSpec en true ei i hen hei hInfI hnfI hfutI
      hAllVars.toStepOneEnvEntries rInf en2 hinf
    cases rInf with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective hb1) with ⟨_, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, _⟩; exact hP2.toAnyD
    | Ok vt =>
      obtain ⟨iter, hiter, hb2⟩ := bind_eq_ok hb1
      obtain ⟨s1Res, hs1Res, hb3⟩ := bind_eq_ok hb2
      have hiterEq : iter = { slice := sv.data.slice, i := 0 } := by
        unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter at hiter
        simpa [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, core.slice.Slice.iter] using
          (Result.ok_injective hiter).symm
      subst hiterEq
      have hPL := check_value_loop0_loop0_pres hC W { slice := sv.data.slice, i := 0 }
        en2 i i1 i2 b ei sv vt e1 c en.nodes en.meta en.env en.context hP2.1 hIP2.1.1
        (lt_of_lt_of_le hei hP2.2.storeExt.envsLen) (hP2.2.envEq.symm ▸ hEvI1) hnfI1 (hP2.2.envEq.symm ▸ hfutI1)
        (fun t ht => by
          rw [List.drop_zero] at ht
          obtain ⟨a, b, c, d, e⟩ := hall t ht
          exact ⟨lt_of_lt_of_le a hP2.2.storeExt.valsLen, lt_of_lt_of_le b hP2.2.storeExt.envsLen,
            hP2.2.envEq.symm ▸ c, d, hP2.2.envEq.symm ▸ e⟩) s1Res hs1Res
      cases s1Res with
      | inl p | inr p =>
        rcases p with ⟨r1, e3⟩
        rcases Prod.mk.inj (Result.ok_injective hb3) with ⟨_, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, _⟩
        exact (PreservesEngine.trans hP2 hPL).toAnyD
  | inr s1Res =>
    cases nV with
    | Lam a body =>
      cases nT with
      | Pi b1 tb =>
        cases hInfI with
        | lam hn' _ hEvA hInfA hInfB =>
          cases Option.some.inj (hNodeV.symm.trans hn')
          cases hEvI1 with
          | pi hnT' _ hEvB1 hEvTB =>
            cases Option.some.inj (hNodeT.symm.trans hnT')
            have hnfA : ¬ HasFree W.nodes a := fun hf => hnfI (.lamDom hNodeV hf)
            have hnfB : ¬ HasFree W.nodes body := fun hf => hnfI (.lamBody hNodeV hf)
            have hnfB1 : ¬ HasFree W.nodes b1 := fun hf => hnfI1 (.piDom hNodeT hf)
            have hnfTB : ¬ HasFree W.nodes tb := fun hf => hnfI1 (.piBody hNodeT hf)
            have hfutA : NoFutureRefs W en.env a := fun c hc hget => hfutI c (.lamDom hNodeV hc) hget
            have hfutB : NoFutureRefs W en.env body := fun c hc hget => hfutI c (.lamBody hNodeV hc) hget
            have hfutB1 : NoFutureRefs W en.env b1 := fun c hc hget => hfutI1 c (.piDom hNodeT hc) hget
            have hfutTB : NoFutureRefs W en.env tb := fun c hc hget => hfutI1 c (.piBody hNodeT hc) hget
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hsRes
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs1
            split at hs2
            · obtain ⟨_, _, ha⟩ := bind_eq_ok hs2; obtain ⟨_, _, hb⟩ := bind_eq_ok ha
              have := Sum.inr.inj (Result.ok_injective hb); subst this
              rcases Prod.mk.inj (Result.ok_injective h3) with ⟨_, hrest⟩
              rcases Prod.mk.inj hrest with ⟨rfl, _⟩
              exact ⟨hen, EngineExtendsAnyD.refl en⟩
            · obtain ⟨s1v, hs1v, hs3⟩ := bind_eq_ok hs2
              obtain ⟨s2v, hs2v, hs4⟩ := bind_eq_ok hs3
              have hs2Pres : ∀ e2, s2v = Sum.inl e2 → PreservesEngine W en e2 := by
                intro e2 he2
                subst he2
                cases s1v with
                | inr e2' =>
                  dsimp only at hs2v
                  have := Sum.inl.inj (Result.ok_injective hs2v); subst this
                  have heq' : e2' = en := by
                    by_cases hb : b = true
                    · simp only [hb, ↓reduceIte] at hs1v
                      by_cases hne : a != b1
                      · simp only [hne, ↓reduceIte] at hs1v; cases Result.ok_injective hs1v
                      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs1v
                        exact (Sum.inr.inj (Result.ok_injective hs1v)).symm
                    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs1v; cases Result.ok_injective hs1v
                  subst e2'; exact ⟨hen, EngineExtends.refl en⟩
                | inl _ =>
                  dsimp only at hs2v
                  obtain ⟨⟨r0, e2'⟩, hinf, ht1⟩ := bind_eq_ok hs2v
                  obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ei a hen hei hInfA hnfA hfutA
                    hAllVars.toStepOneEnvEntries r0 e2' hinf
                  cases r0 with
                  | Err _ => cases Result.ok_injective ht1
                  | Ok vt0 =>
                    obtain ⟨⟨r1, e3'⟩, hssl, ht2⟩ := bind_eq_ok ht1
                    obtain ⟨hP2, _⟩ := (hC W).sourceSortLevelSpec e2' vt0 ei a hP1.1 hIP1.1.1 r1 e3' hssl
                    cases r1 with
                    | Err _ => cases Result.ok_injective ht2
                    | Ok _ => have := Sum.inl.inj (Result.ok_injective ht2); subst this; exact PreservesEngine.trans hP1 hP2
              cases s2v with
              | inr tup =>
                have := Sum.inr.inj (Result.ok_injective hs4); subst this
                have := Result.ok_injective h3; subst this
                cases s1v with
                | inr _ => cases Result.ok_injective hs2v
                | inl _ =>
                  obtain ⟨⟨r0, e2'⟩, hinf, ht1⟩ := bind_eq_ok hs2v
                  obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ei a hen hei hInfA hnfA hfutA
                    hAllVars.toStepOneEnvEntries r0 e2' hinf
                  cases r0 with
                  | Err _ =>
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective ht1)) with ⟨_, hrest⟩
                    rcases Prod.mk.inj hrest with ⟨rfl, _⟩; exact hP1.toAnyD
                  | Ok vt0 =>
                    obtain ⟨⟨r1, e3'⟩, hssl, ht2⟩ := bind_eq_ok ht1
                    obtain ⟨hP2, _⟩ := (hC W).sourceSortLevelSpec e2' vt0 ei a hP1.1 hIP1.1.1 r1 e3' hssl
                    cases r1 with
                    | Ok _ => cases Result.ok_injective ht2
                    | Err _ =>
                      rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective ht2)) with ⟨_, hrest⟩
                      rcases Prod.mk.inj hrest with ⟨rfl, _⟩; exact (PreservesEngine.trans hP1 hP2).toAnyD
              | inl e2 =>
                have hP2 := hs2Pres e2 rfl
                obtain ⟨⟨rEv, e3⟩, hev, hs5⟩ := bind_eq_ok hs4
                obtain ⟨hP3, hEvP⟩ := (hC W).evalSpec e2 ei a hP2.1 (lt_of_lt_of_le hei hP2.2.storeExt.envsLen)
                  (hP2.2.envEq.symm ▸ hEvA) hnfA (hP2.2.envEq.symm ▸ hfutA) rEv e3 hev
                have hP23 := PreservesEngine.trans hP2 hP3
                cases rEv with
                | Err _ =>
                  have := Sum.inr.inj (Result.ok_injective hs5); subst this
                  rcases Prod.mk.inj (Result.ok_injective h3) with ⟨_, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨rfl, _⟩; exact hP23.toAnyD
                | Ok vA =>
                  obtain ⟨⟨b2, sv1⟩, hbsv, hs6⟩ := bind_eq_ok hs5
                  obtain ⟨⟨x, e4⟩, hfr, hs7⟩ := bind_eq_ok hs6
                  obtain ⟨i5, _, hs8⟩ := bind_eq_ok hs7
                  obtain ⟨⟨ei1, e5⟩, hextEnv, hs9⟩ := bind_eq_ok hs8
                  have := Sum.inr.inj (Result.ok_injective hs9); subst this
                  obtain ⟨hP4, hxLt, hxSlot, _⟩ := hH.fresh W e3 e3.d vA x e4 hP3.1 hEvP.1 hfr
                  have hP24 := PreservesEngine.trans hP23 hP4
                  obtain ⟨hP5, hei1Lt, hei1Den⟩ := hH.extend W { e4 with d := i5 } ei x ei1 e5 hP4.1.withD
                    (lt_of_lt_of_le hei hP24.2.storeExt.envsLen) hxLt hextEnv
                  have hP25Any : PreservesEngineAnyD W en e5 :=
                    PreservesEngineAnyD.trans hP24.toAnyD ⟨hP5.1, hP5.2.toAnyD.withD_left⟩
                  have hAllVars1 : EnvAllVars e5.s ei1 :=
                    EnvAllVars.snoc_var hP5.1.1.store.toStoreCore
                      (lt_of_lt_of_le hei hP25Any.2.storeExt.envsLen)
                      (hAllVars.mono hen.1.store.toStoreCore hP25Any.2.storeExt hei)
                      (slotVal_mono hP5.2.storeExt hxSlot) hei1Den
                  have hall1 : ∀ t ∈ sv1.data.val,
                      t.1.val < e5.s.vals.val.length ∧ t.2.1.val < e5.s.envs.val.length ∧
                      StepOneEvalExpr W e5.env t.2.2 ∧ ¬ HasFree W.nodes t.2.2 ∧ NoFutureRefs W e5.env t.2.2 := by
                    by_cases hne : a != b1
                    · simp only [hne, ↓reduceIte] at hbsv
                      obtain ⟨sv2, hsv2, hok⟩ := bind_eq_ok hbsv
                      rcases Prod.mk.inj (Result.ok_injective hok) with ⟨_, rfl⟩
                      have hsv2Val : sv2.data.val = sv.data.val ++ [(vA, ei, b1)] := by
                        unfold smallvec.SmallVec.push at hsv2
                        obtain ⟨v', hv', hok'⟩ := bind_eq_ok hsv2
                        have := Result.ok_injective hok'; subst this; exact vec_push_val hv'
                      rw [hsv2Val]; intro t ht
                      rcases List.mem_append.mp ht with ht1 | ht2
                      · obtain ⟨a1, b1', c1, d1, e1'⟩ := hall t ht1
                        exact ⟨lt_of_lt_of_le a1 hP25Any.2.storeExt.valsLen, lt_of_lt_of_le b1' hP25Any.2.storeExt.envsLen,
                          hP25Any.2.envEq.symm ▸ c1, d1, hP25Any.2.envEq.symm ▸ e1'⟩
                      · rw [List.mem_singleton.mp ht2]
                        exact ⟨lt_of_lt_of_le hEvP.1 (hP4.2.storeExt.trans hP5.2.storeExt).valsLen,
                          lt_of_lt_of_le hei hP25Any.2.storeExt.envsLen,
                          hP25Any.2.envEq.symm ▸ hEvB1, hnfB1, hP25Any.2.envEq.symm ▸ hfutB1⟩
                    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbsv
                      rcases Prod.mk.inj (Result.ok_injective hbsv) with ⟨_, rfl⟩
                      intro t ht
                      obtain ⟨a1, b1', c1, d1, e1'⟩ := hall t ht
                      exact ⟨lt_of_lt_of_le a1 hP25Any.2.storeExt.valsLen, lt_of_lt_of_le b1' hP25Any.2.storeExt.envsLen,
                        hP25Any.2.envEq.symm ▸ c1, d1, hP25Any.2.envEq.symm ▸ e1'⟩
                  exact PreservesEngineAnyD.trans hP25Any
                    (ih W e5 body tb i2 b2 ei1 sv1 e1 c hP5.1 hei1Lt hAllVars1
                      (hP25Any.2.envEq.symm ▸ hInfB) (hP25Any.2.envEq.symm ▸ hEvTB)
                      hnfB hnfTB (hP25Any.2.envEq.symm ▸ hfutB) (hP25Any.2.envEq.symm ▸ hfutTB)
                      hall1 r en' i' i1' b' ei' sv' h3)
          | bound hnT' | sort hnT' | constOpaque hnT' _ => simp [hNodeT] at hnT'
        | bound hn' | sort hn' | constMono hn' | pi hn' _ _ _ _ | app hn' _ _ _ _ => simp [hNodeV] at hn'
      | _ => cases Result.ok_injective hsRes
    | _ => cases Result.ok_injective hsRes

/-- `CheckValueSpec W` derived from `StepOneContract` and `OutsideHelpers`. -/
theorem check_value_spec (hC : ∀ W, MutualContract W) (hH : OutsideHelpers) (W : EvalWorld) :
    CheckValueSpec W := by
  intro en value ty hen hInfVal hEvTy hnfVal hnfTy hfutVal hfutTy hclVal hclTy r en' hrun
  unfold Kernel.nbe.Engine.check_value at hrun
  simp only [Kernel.nbe.Engine.view, bind_ok] at hrun
  obtain ⟨nV, _, h1⟩ := bind_eq_ok hrun
  obtain ⟨nT, _, h2⟩ := bind_eq_ok h1
  obtain ⟨bLP, _, h3⟩ := bind_eq_ok h2
  have hRootLt : ROOT_ENV.val < en.s.envs.val.length := hen.1.store.envsNonEmpty.1
  cases bLP with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h3
    obtain ⟨⟨r0, en1⟩, hinf, h4⟩ := bind_eq_ok h3
    obtain ⟨hP1, hIP1⟩ := (hC W).inferSpec en true ROOT_ENV value hen hRootLt hInfVal hnfVal hfutVal
      (root_env_entries hen.1.store.toStoreCore value) r0 en1 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hinf)
    cases r0 with
    | Err e =>
      rcases Prod.mk.inj (Result.ok_injective h4) with ⟨rfl, rfl⟩
      exact ⟨hP1, fun h => by cases h⟩
    | Ok vt =>
      obtain ⟨hIO, hIF⟩ := hIP1
      obtain ⟨⟨r1, en2⟩, hev, h5⟩ := bind_eq_ok h4
      obtain ⟨hP2, hEvP⟩ := (hC W).evalSpec en1 ROOT_ENV ty hP1.1 hP1.1.1.store.envsNonEmpty.1
        (hP1.2.envEq.symm ▸ hEvTy) hnfTy (hP1.2.envEq.symm ▸ hfutTy) r1 en2 (by simpa [ROOT_ENV, Kernel.nbe.ROOT] using hev)
      have hP12 := PreservesEngine.trans hP1 hP2
      cases r1 with
      | Err e =>
        rcases Prod.mk.inj (Result.ok_injective h5) with ⟨rfl, rfl⟩
        exact ⟨hP12, fun h => by cases h⟩
      | Ok vTy =>
        have hEvP' := hEvP
        have hvtLt2 : vt.val < en2.s.vals.val.length := lt_of_lt_of_le hIO.1 hP2.2.storeExt.valsLen
        obtain ⟨hP3, hCvP⟩ := (hC W).convTypesSpec en2 vt vTy hP2.1 hvtLt2 hEvP'.1 r en' h5
        have hP13 := PreservesEngine.trans hP12 hP3
        refine ⟨hP13, fun htrue => ?_⟩
        exact checkValuePost_of_infer_eval_conv hP13.1.1.store.toStoreCore
          ((hIF rfl).mono (hP2.2.storeExt.trans hP3.2.storeExt))
          (hEvP'.mono hP3.2.storeExt) (hCvP htrue)
  | true =>
    simp only [↓reduceIte] at h3
    obtain ⟨doms, hdoms, h4⟩ := bind_eq_ok h3
    obtain ⟨⟨resC, c1, backC, _, _, _, _, _⟩, hcall, h5⟩ := bind_eq_ok h4
    unfold Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut at hcall
    obtain ⟨⟨r0, e1', i3, i4, b1, ei1, sv1⟩, hlp0, hcall'⟩ := bind_eq_ok hcall
    have hcall'' := Result.ok_injective hcall'
    simp only [Prod.mk.injEq] at hcall''
    rcases hcall'' with ⟨rfl, rfl, rfl, _⟩
    rcases Prod.mk.inj (Result.ok_injective h5) with ⟨rfl, rfl⟩
    have hdomsVal : doms.data.val = [] := by have := Result.ok_injective hdoms; subst this; rfl
    have hΓnil : CtxWFR W.E W.K (.nil : Ctx W.ζ W.ps.length 0 0) := by rw [W.hK]; exact .nil
    obtain ⟨hRootRep, hRootRig⟩ := root_env_rep hen.1.store.toStoreCore (.nil : Ctx W.ζ W.ps.length 0 0) (fun _ => none)
    have hSubId : (fun x : Var 0 => x.elim0) = (Subst.id : Subst W.ζ W.ps.length 0 0) := funext fun x => x.elim0
    have hRootRepId : EnvRepOn W en.s .nil (fun _ => none) ROOT_ENV W.ps W.hnodup 0 Level.param Subst.id (fun _ => True) :=
      hSubId ▸ hRootRep
    have hRootRigD : EnvRigidsBelow en.s en.d.val ROOT_ENV := by
      cases hRootRig with | mk hd ha => exact .mk hd fun j u hu => valRigidsBelow_weaken (Nat.zero_le _) (ha j u hu)
    -- Preservation holds unconditionally (pick any dummy `TB`/`uB` when `ty` doesn't denote, or branch on `∃ ty' u, TypedRead`)
    have hlp0' : Kernel.nbe.Engine.check_value.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop0
        en value ty en.d true ROOT_ENV doms en.env en.context =
        Result.ok (r0, e1', i3, i4, b1, ei1, sv1) := by
      simpa [ROOT_ENV, Kernel.nbe.ROOT] using hlp0
    by_cases hEx : ∃ (ty' : Expr W.ζ W.ps.length 0) (u : Level W.ps.length),
        TypedRead W.E W.K W.B W.nodes W.srcLevels W.ps W.hnodup .nil (fun _ => none) ty ty' (.sort u)
    · obtain ⟨ty0, u0, hTR0⟩ := hEx
      have hTyp0 : W.E[.nil] ⊢[W.K] ty0 : .sort u0 := by
        have h := hTR0.2.1; simp only [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] at h; exact h
      obtain ⟨hPAny, hPost⟩ := check_value_loop0_spec hC hH W en value ty en.d true ROOT_ENV doms en.env en.context
        .nil (fun _ => none) ty0 u0 True hen hΓnil hRootLt hRootRigD (EnvAllVars.root hen.1.store.toStoreCore)
        hRootRepId hInfVal hEvTy hnfVal hnfTy
        hfutVal hfutTy hTR0.1 (fun _ => hTyp0) (fun _ => trivial) (by rw [hdomsVal]; exact .nil)
        r0 e1' i3 i4 b1 ei1 sv1 hlp0'
      refine ⟨⟨hPAny.1.withD, hPAny.2.withD_right⟩, ?_⟩
      intro htrue ty' u hTR
      obtain ⟨_, v', hDenV, hTypV⟩ := hPost htrue
      have htyEq : ty' = ty0 := ExprDenotes.functional_projFree hEvTy.projFree hTR.1 hTR0.1
      subst htyEq
      exact ⟨v', hDenV, by simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypV,
        fun r' hr' => by
          cases ExprDenotes.functional_projFree hInfVal.projFree hDenV hr'
          simpa [LocalTele.toCtx, LocalTele.letSubst, hSubId, Expr.subst_id] using hTypV⟩
    · have hPAny := check_value_loop0_pres hC hH W en value ty en.d true ROOT_ENV doms en.env en.context
        hen hRootLt (EnvAllVars.root hen.1.store.toStoreCore) hInfVal hEvTy hnfVal hnfTy hfutVal hfutTy
        (fun t ht => by rw [hdomsVal] at ht; cases ht) r0 e1' i3 i4 b1 ei1 sv1 hlp0'
      refine ⟨⟨hPAny.1.withD, hPAny.2.withD_right⟩, ?_⟩
      intro _ ty' u hTR
      exact (hEx ⟨ty', u, hTR⟩).elim

/-! ### 11. Complete Middle Link: `StepOneSteps` + `OutsideHelpers` → `StepOneOutsideSpecs` → Assembly -/

/-- Derives the full 18-specification bundle `StepOneOutsideSpecs W` from the 53 mutual step
obligations (`∀ W, StepOneSteps W`) and the minimal `OutsideHelpers`. -/
theorem stepOneOutsideSpecs_of_steps
    (hSteps : ∀ W, StepOneSteps W) (hH : OutsideHelpers) (W : EvalWorld) :
    StepOneOutsideSpecs W := by
  have hC : ∀ W', MutualContract W' := fun W' => eval_mutual_sound W' (hSteps W')
  have hLevEq : LevelEqSpec W := level_eq_spec W
  have hIsZero : IsLevelZeroSpec W := is_level_zero_spec hLevEq
  have hEvalT : EvalTermSpec W := eval_term_spec (hC W) (hH.diagEx W)
  have hInfT : InferTermSpec W := infer_term_spec (hC W) (hH.diagEx W)
  have hTyAg : TypesAgreeSpec W := types_agree_spec (hC W) (hH.diagEx W)
  have hQuote : QuoteSpec W := quote_spec hC hH W
  have hQuoteB : QuoteBodySpec W := quote_body_spec hC hH W
  have hRB : ReadBackSpec W := read_back_spec hQuote hH.diagEx
  have hTele : CheckTelescopeSpec W := check_telescope_spec hC hH W
  have hDeclTy : CheckDeclTypeSpec W := check_decl_type_spec hTele (hH.diagEx W)
  have hVal : CheckValueSpec W := check_value_spec hC hH W
  have hDeclVal : CheckDeclValueSpec W := check_decl_value_spec hVal (hH.diagEx W)
  have hTyped : CheckTypedSpec W := check_typed_spec hDeclTy hIsZero hDeclVal
    (fun W' => infer_term_spec (hC W') (hH.diagEx W'))
    (fun W' => eval_term_spec (hC W') (hH.diagEx W'))
    (fun W' => types_agree_spec (hC W') (hH.diagEx W'))
    (fun W' => read_back_spec (quote_spec hC hH W') hH.diagEx)
  have hEngNew : EngineNewSpec W := engine_new_spec W
  have hLimRec : LimitRecursionSpec W := limit_recursion_spec W
  have hDecl : CheckDeclSpec W := check_decl_spec hEngNew hLimRec hTyped
  exact {
    engineNew := hEngNew
    limitRecursion := hLimRec
    checkConstant := check_constant_spec W
    substRoot := subst_root_spec W
    levelEq := hLevEq
    isLevelZero := hIsZero
    evalTerm := hEvalT
    inferTerm := hInfT
    typesAgree := hTyAg
    quote := hQuote
    quoteBody := hQuoteB
    readBack := hRB
    checkTelescope := hTele
    checkDeclType := hDeclTy
    checkValue := hVal
    checkDeclValue := hDeclVal
    checkTyped := hTyped
    checkDecl := hDecl
  }

end Probe
