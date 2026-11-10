import Proof.Nbe.Bodies
import Proof.Nbe.NeedsBT
import Proof.Nbe.Support
import Proof.Nbe.UnderTypeLevel
import Proof.Nbe.UnderProp

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Term scoping follows the unchanged declaration prefix of a call. -/
theorem TermScoped.frameBT {W e} {Δ Δ' : Ctx} (hf : FrameGrows Δ Δ')
    (h : TermScoped W Δ.termLocals.length e) : TermScoped W Δ'.termLocals.length e := by
  rw [hf.termLocals]; exact h

theorem TermScoped.lam_domBT {W count e dom body}
    (hn : W.node e = some (.Lam dom body)) (h : TermScoped W count e) :
    TermScoped W count dom := h.sub hn (by simp [nodeChildren])

theorem TermScoped.lam_bodyBT {W count e dom body}
    (hn : W.node e = some (.Lam dom body)) (h : TermScoped W count e) :
    TermScoped W count body := h.sub hn (by simp [nodeChildren])

theorem TermScoped.pi_domBT {W count e dom body}
    (hn : W.node e = some (.Pi dom body)) (h : TermScoped W count e) :
    TermScoped W count dom := h.sub hn (by simp [nodeChildren])

theorem TermScoped.pi_bodyBT {W count e dom body}
    (hn : W.node e = some (.Pi dom body)) (h : TermScoped W count e) :
    TermScoped W count body := h.sub hn (by simp [nodeChildren])

theorem TermScoped.let_tyBT {W count e ty value body}
    (hn : W.node e = some (.Let ty value body)) (h : TermScoped W count e) :
    TermScoped W count ty := h.sub hn (by simp [nodeChildren])

theorem TermScoped.let_valueBT {W count e ty value body}
    (hn : W.node e = some (.Let ty value body)) (h : TermScoped W count e) :
    TermScoped W count value := h.sub hn (by simp [nodeChildren])

theorem TermScoped.let_bodyBT {W count e ty value body}
    (hn : W.node e = some (.Let ty value body)) (h : TermScoped W count e) :
    TermScoped W count body := h.sub hn (by simp [nodeChildren])

theorem TermScoped.proj_subjectBT {W count e n i subject}
    (hn : W.node e = some (.Proj n i subject)) (h : TermScoped W count e) :
    TermScoped W count subject := h.sub hn (by simp [nodeChildren])

macro "term_scopeBT" : tactic =>
  `(tactic| solve_by_elim (maxDepth := 5) [TermScoped.frameBT,
    TermScoped.lam_domBT, TermScoped.lam_bodyBT, TermScoped.pi_domBT, TermScoped.pi_bodyBT,
    TermScoped.let_tyBT, TermScoped.let_valueBT, TermScoped.let_bodyBT, TermScoped.proj_subjectBT,
    TermScoped.of_no_free])

/-- Changing the recursion budget counter preserves the evaluator invariant. -/
theorem Inv.setDepthBT {W G Δ names} {en : nbe.Engine} (h : Inv W G Δ names en)
    (depth : Std.U32) : Inv W G Δ names { en with depth } := by
  refine ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
    h.frame.locals, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩, h.current, h.scope, ?_, h.store, h.cache, h.handles, h.termScopes, h.prefixes, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩
  refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer,
    h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
  intro view e n hv hn
  cases Result.ok_injective hv
  exact h.world.terms _ e n rfl hn

/-- The recursion guard preserves any engine postcondition supplied by its
callback and preserves the invariant when the recursion budget is exhausted. -/
theorem guarded_postBT {α C : Type} {W G Δ names} {self : nbe.Engine} {c : C}
    {inst : core.ops.function.FnOnce C nbe.Engine
      (core.result.Result α nbe.Failure × nbe.Engine)}
    {out : core.result.Result α nbe.Failure × nbe.Engine}
    {Q : Ctx → Ghost → Rd → α → Prop} (hinv : Inv W G Δ names self)
    (h : nbe.Engine.guarded inst self c = ok out)
    (hcall : ∀ depth out, inst.call_once c { self with depth } = ok out →
      EnginePost W names G Δ self out Q) :
    EnginePost W names G Δ self out Q := by
  unfold nbe.Engine.guarded at h
  obtain ⟨depth, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨depth', _, h⟩ := bind_eq_ok h
    obtain ⟨message, _, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ,
      hinv.setDepthBT depth', EngineExtends.refl _, fun _ h => by cases h⟩
  · obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G', Δ', hg, hfg, hinv', hs, hq⟩ := hcall depth (r, en) hc
    obtain ⟨depth', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G', Δ', hg, hfg, hinv'.setDepthBT depth', hs, hq⟩

/-- The anchor of origin evidence follows a call's unchanged parameters and scope. -/
theorem AtOrigin.frameBT {G o Δ Δ' P} (h : AtOrigin G o Δ P)
    (hf : FrameGrows Δ Δ') : AtOrigin G o Δ' P :=
  fun Δ'' hc ho hp hs => h Δ'' hc ho (hp.trans hf.extends_.params) (hs.trans hf.scope)

/-- Existing usable handles retain their origins across a call. -/
theorem GhostExtends.valBT {G G' R v a} (hg : GhostExtends G G' R)
    (h : ReadsVal R v a) : G'.handles.val v = G.handles.val v :=
  hg.vals v _ (Option.isSome_iff_exists.mp h.isSome).choose_spec

/-- Usability depends only on the frame's local context identity. -/
theorem LocalOrigin.allows_frameBT {o : LocalOrigin} {Δ Δ' : Ctx}
    (h : o.Allows Δ) (hf : FrameGrows Δ Δ') : o.Allows Δ' := by
  cases o <;> simpa [LocalOrigin.Allows, hf.context] using h

private theorem whnf_trans_auxBT {W Δ f} (h : Derives W Δ f) :
    ∀ a b c, f = .whnf a b → WhnfD W Δ b c → WhnfD W Δ a c := by
  induction h <;> intro a b c hf hbc <;> cases hf
  · exact hbc
  · rename_i Δ v v' r hs hw ihs ihw
    exact Derives.whnfStep hs (ihw _ _ _ rfl hbc)

/-- Weak-head reduction composes. -/
theorem Derives.whnf_transBT {W Δ a b c} (hab : WhnfD W Δ a b) (hbc : WhnfD W Δ b c) :
    WhnfD W Δ a c := whnf_trans_auxBT hab a b c rfl hbc

/-- Computing a level after weak-head reduction computes the original type's level. -/
theorem Derives.level_whnfBT {W Δ a b u} (hw : WhnfD W Δ a b)
    (hl : Derives W Δ (.level b u)) : Derives W Δ (.level a u) := by
  cases hl with
  | levelSort h => exact .levelSort (hw.whnf_transBT h)
  | levelPi h hp hd hl hf hdf hi hb => exact .levelPi (hw.whnf_transBT h) hp hd hl hf hdf hi hb
  | levelNeutral h ht hs => exact .levelNeutral (hw.whnf_transBT h) ht hs

/-- The common Π and delayed-lambda branch of the level closure. -/
noncomputable def typeLevelBinderBT (fs : Proof.Core.Functions) (self : nbe.Engine) (p : nbe.V) :
    Result (core.result.Result Std.U32 nbe.Failure × nbe.Engine) := do
  let (r1, en1) ← Proof.Core.lam_domain fs self p
  match r1 with
  | core.result.Result.Ok val1 =>
    let (r2, en2) ← Proof.Core.type_level fs en1 val1
    match r2 with
    | core.result.Result.Ok val2 =>
      let (r3, en3) ←
        nbe.Engine.under
          ({
            call_once :=
              Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs
            } :
            core.ops.function.FnOnce
            nbe.Engine.type_level.closure.closure
            (nbe.Engine
            ×
            nbe.V)
            ((core.result.Result
            Std.U32
            nbe.Failure)
            ×
            nbe.Engine)) en2 val1 p
      match r3 with
      | core.result.Result.Ok val3 =>
        let (i, u) ← term.Universes.imax en3.s.u val2 val3
        ok (core.result.Result.Ok i, { en3 with s := { en3.s with u } })
      | core.result.Result.Err _ => ok (r3, en3)
    | core.result.Result.Err _ => ok (r2, en2)
  | core.result.Result.Err e => ok (core.result.Result.Err e, en1)

/-- Binder level computation combines the domain level and fresh body level. -/
theorem typeLevelBinder_specBT {W names fs} (ih : CoreSpec W names fs)
    {self p out G Δ P} (h : typeLevelBinderBT fs self p = ok out)
    (hinv : Inv W G Δ names self) (hp : ReadsVal (Rd.ofEngine names self) p P)
    (hb : P.Below Δ.depth) (hu : G.UsableVal Δ p) (hpi : IsPi P) :
    EnginePost W names G Δ self out (fun Δ' G' R l =>
      ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.handles.val p) Δ' fun Δ'' => Derives W Δ'' (.level P u)) := by
  unfold typeLevelBinderBT at h
  obtain ⟨⟨r1, en1⟩, hd, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.lam_domain self p _ hd G Δ P hinv hp hb hu
  cases r1 with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok d =>
    obtain ⟨D, hD, hscD, huD, hatD⟩ := hq1 d rfl
    have hup1 : G1.UsableVal Δ1 p := by
      unfold Ghost.UsableVal
      rw [hg1.valBT hp]
      exact LocalOrigin.allows_frameBT hu hf1
    have hud1 : G1.UsableVal Δ1 d := huD _ (LocalOrigin.allows_frameBT hu hf1)
    obtain ⟨⟨r2, en2⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.type_level en1 d _ hl G1 Δ1 D hi1 hD (hscD _ (hf1.depth ▸ hb)) hud1
    cases r2 with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ h => by cases h⟩
    | Ok l =>
      obtain ⟨u, hlu, hatu⟩ := hq2 l rfl
      have hp2 := hp.mono (hs1.trans hs2).toStoreExtends
      have hD2 := hD.mono hs2.toStoreExtends
      have hup2 : G2.UsableVal Δ2 p := by
        unfold Ghost.UsableVal
        rw [hg2.valBT (hp.mono hs1)]
        exact LocalOrigin.allows_frameBT hup1 hf2
      have hud2 : G2.UsableVal Δ2 d := by
        unfold Ghost.UsableVal
        rw [hg2.valBT hD]
        exact LocalOrigin.allows_frameBT hud1 hf2
      obtain ⟨⟨r3, en3⟩, hunderCall, h⟩ := bind_eq_ok h
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ :=
        under_type_level_spec W names fs ih.type_level_closure_closure_call_once en2 d p _ hunderCall G2 Δ2 D P hi2
          hD2 hp2 (hscD _ ((hf1.trans hf2).depth ▸ hb)) ((hf1.trans hf2).depth ▸ hb) hud2 hup2
      cases r3 with
      | Err e =>
        cases Result.ok_injective h
        exact ⟨G3, Δ3, (hg1.trans hg2 hs1).trans hg3 (hs1.trans hs2),
          (hf1.trans hf2).trans hf3, hi3, (hs1.trans hs2).trans hs3, fun _ h => by cases h⟩
      | Ok r =>
        obtain ⟨v, hrv, hatv⟩ := hq3 r rfl
        obtain ⟨⟨i, u'⟩, himax, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hi4, hs4, hiu⟩ := (universeConstructors_of_invBT W names).2 en3 l r i u' G3 Δ3 u v himax hi3 (hs3.lvl hlu) hrv
        refine ⟨G3, Δ3, (hg1.trans hg2 hs1).trans hg3 (hs1.trans hs2),
          (hf1.trans hf2).trans hf3, hi4, ((hs1.trans hs2).trans hs3).trans hs4, fun _ he => ?_⟩
        cases he
        have ho : (G2.pairOrigin p d).Refines (G.handles.val p) := by
          unfold Ghost.pairOrigin
          rw [hg2.valBT (hp.mono hs1), hg1.valBT hp, hg2.valBT hD]
          exact LocalOrigin.Refines.join (LocalOrigin.Refines.refl _) huD
        have hdom := ((hatD.grow hg2.locals).grow hg3.locals).frameBT (hf2.trans hf3)
        have hdomLevel := ((hatu.restrict huD).grow hg3.locals).frameBT hf3
        have hbody := hatv.restrict ho
        refine ⟨u.imax v, hiu, fun Δ'' hc ho hps hscope => ?_⟩
        obtain ⟨k, B, hpk, hdk, hinst, hlevel⟩ := hbody Δ'' hc ho hps hscope
        exact .levelPi .whnfRefl hpi (hdom Δ'' hc ho hps hscope)
          (hdomLevel Δ'' hc ho hps hscope) hpk hdk hinst hlevel

/-- Inference and sort reading under an environment extended by an argument. -/
noncomputable def inferLevelBinderBT (fs : Proof.Core.Functions) (check : Bool)
    (self : nbe.Engine) (env : nbe.EnvId) (body : Std.U32) (a : nbe.V) :
    Result (core.result.Result Std.U32 nbe.Failure × nbe.Engine) := do
  let (inner, en) ← nbe.Engine.extend self env a
  let (r, en1) ← Proof.Core.infer fs en check inner body
  match r with
  | .Ok t => Proof.Core.sort_level fs en1 t
  | .Err e => ok (.Err e, en1)

/-- The level binder closure retains inference and sort evidence at the
origin of its environment, argument and captured body. -/
theorem inferLevelBinder_specBT {W names fs} (ih : CoreSpec W names fs) (check : Bool) :
    InferLevelContractBT W names check (inferLevelBinderBT fs check) := by
  intro self env body a out h G Δ σ ca hinv henv ha hb hba hu hua hterms
  unfold inferLevelBinderBT at h
  obtain ⟨⟨inner, en⟩, hx, h⟩ := bind_eq_ok h
  obtain ⟨hs0, hok0, hr0, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
    extend_spec names self env a inner en σ ca hinv.store.extended hx henv ha
  obtain ⟨G0, hi0, hg0, scopes0, locals0, vals0, huse0, href0⟩ :=
    hinv.extend hs0 hok0 ((extend_clearable hinv.clearable hx).extended) hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha) hu hua
  have hs0 := hs0.issued (EvaluatorIssuance.of_eq rfl rfl scopes0 locals0 rfl vals0 rfl)
  obtain ⟨⟨r, en1⟩, hinfer, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.infer _ check inner body _ hinfer G0 Δ (σ.push ca) hi0 hr0 (hb.push hba) huse0 hterms
  have ho : (G0.termOrigin W Δ inner body).Refines
      (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body)) :=
    LocalOrigin.Refines.join (href0.trans (LocalOrigin.Refines.join_left _ _))
      (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hu hua) (termOrigin_allows W Δ body))
  cases r with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg0.trans hg1 hs0, hf1, hi1, hs0.trans hs1, fun _ h => by cases h⟩
  | Ok t =>
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 t rfl
    have hut : G1.UsableVal Δ1 t := huT _
      (LocalOrigin.allows_frameBT (LocalOrigin.join_allows huse0 (termOrigin_allows W Δ body)) hf1)
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.sort_level en1 t out h G1 Δ1 T hi1 hT
        (hscT _ (hf1.depth ▸ (hb.push hba))) hut
    refine ⟨G2, Δ2, (hg0.trans hg1 hs0).trans hg2 (hs0.trans hs1), hf1.trans hf2,
      hi2, (hs0.trans hs1).trans hs2, fun l hl => ?_⟩
    obtain ⟨u, hlu, hatu⟩ := hq2 l hl
    have ht2 := ((hatT.restrict ho).grow hg2.locals).frameBT hf2
    have hu2 := hatu.restrict (huT.trans ho)
    exact ⟨u, hlu, fun Δ'' hc ho hps hscope =>
      ⟨T, ht2 Δ'' hc ho hps hscope, hu2 Δ'' hc ho hps hscope⟩⟩

/-- The common binder branch of the proposition-test closure. -/
noncomputable def propBinderBT (fs : Proof.Core.Functions) (self : nbe.Engine) (p : nbe.V) :
    Result (core.result.Result Bool nbe.Failure × nbe.Engine) := do
  let (r, en) ← Proof.Core.lam_domain fs self p
  match r with
  | .Ok d =>
    nbe.Engine.under
      { call_once := Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs }
      en d p
  | .Err e => ok (.Err e, en)

/-- A binder is a proposition exactly when the tested fresh body is. -/
theorem propBinder_specBT {W names fs} (ih : CoreSpec W names fs) {self p out G Δ P}
    (h : propBinderBT fs self p = ok out) (hinv : Inv W G Δ names self)
    (hp : ReadsVal (Rd.ofEngine names self) p P) (hb : P.Below Δ.depth)
    (hu : G.UsableVal Δ p) (hpi : IsPi P) :
    EnginePost W names G Δ self out (fun Δ' G' _ b =>
      AtOrigin G' (G.handles.val p) Δ' fun Δ'' => Derives W Δ'' (.isProp P b)) := by
  unfold propBinderBT at h
  obtain ⟨⟨r, en⟩, hd, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.lam_domain self p _ hd G Δ P hinv hp hb hu
  cases r with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok d =>
    obtain ⟨D, hD, hscD, huD, hatD⟩ := hq1 d rfl
    have hup1 : G1.UsableVal Δ1 p := by
      unfold Ghost.UsableVal
      rw [hg1.valBT hp]
      exact LocalOrigin.allows_frameBT hu hf1
    have hud1 : G1.UsableVal Δ1 d := huD _ (LocalOrigin.allows_frameBT hu hf1)
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      under_prop_spec W names fs ih.is_prop_type_closure_closure_call_once en d p out h G1 Δ1 D P hi1
        hD (hp.mono hs1) (hscD _ (hf1.depth ▸ hb)) (hf1.depth ▸ hb) hud1 hup1
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun b he => ?_⟩
    have ho : (G1.pairOrigin p d).Refines (G.handles.val p) := by
      unfold Ghost.pairOrigin
      rw [hg1.valBT hp]
      exact LocalOrigin.Refines.join (LocalOrigin.Refines.refl _) huD
    have hbody := (hq2 b he).restrict ho
    have hdom := (hatD.grow hg2.locals).frameBT hf2
    intro Δ'' hc ho hps hscope
    obtain ⟨k, B, hpk, hdk, hi, hprop⟩ := hbody Δ'' hc ho hps hscope
    exact .propPi .whnfRefl hpi (hdom Δ'' hc ho hps hscope) hpk hdk hi hprop

/-- A readable slot has the coherent origins recorded by the invariant. -/
theorem Inv.slotOriginsBT {W G Δ names en v x} (h : Inv W G Δ names en)
    (hv : (Rd.ofEngine names en).slotVal v = some x) :
    SlotOrigins W G.handles (Rd.ofEngine names en) v x := by
  obtain ⟨slot, hs, hval⟩ := Option.map_eq_some_iff.mp hv
  have ho := h.handles.slots v slot hs
  rwa [hval] at ho

/-- A dependent result cannot refine an independent input origin. -/
theorem LocalOrigin.Refines.nonindependentBT {a b : LocalOrigin} (h : a.Refines b)
    (ha : a ≠ .independent) : b ≠ .independent := by
  intro hb
  subst b
  cases a with
  | independent => exact ha rfl
  | dependent c =>
    have he := h { depth := 0, params := [], scope := 0, context := c + 1, locals := fun _ => none, termLocals := [] } trivial
    change c + 1 = c at he
    omega

/-- Captured-term dependency persists when an output origin refines its input. -/
theorem PiCapturesBT.refines {W a b P} (h : PiCapturesBT W a P) (hab : a.Refines b) :
    PiCapturesBT W b P := by
  cases P <;> first | trivial | exact fun hf => hab.nonindependentBT (h hf)

/-- Materializing a Π view after weak-head reduction. -/
noncomputable def tyPiWhnfBT (fs : Proof.Core.Functions) (self : nbe.Engine) (v : nbe.V) :
    Result (core.result.Result nbe.Pi nbe.Failure × nbe.Engine) := do
  let (r, en) ← Proof.Core.whnf fs self v
  match r with
  | .Ok p =>
    let view ← nbe.Engine.view en
    let slot ← nbe.View.val view p
    match slot with
    | .Pi _ env b => ok (.Ok (.Closure p env b), en)
    | .LamType .. => ok (.Ok (.Value p), en)
    | _ =>
      let e ← core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str
        (toStr "function type expected")
      ok (.Err e, en)
  | .Err e => ok (.Err e, en)

/-- Weak-head viewing returns a scoped Π whose origin refines the input's. -/
theorem tyPiWhnf_specBT {W names fs} (ih : CoreSpec W names fs) :
    TyPiValueContractBT W names (tyPiWhnfBT fs) := by
  intro self v out h G Δ a hinv ha hb hu
  unfold tyPiWhnfBT at h
  obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.whnf self v _ hw G Δ a hinv ha hb hu
  cases r with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok p =>
    obtain ⟨P, hp, hscP, huP, hatw⟩ := hq1 p rfl
    obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
    obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
    have hp0 := hp
    cases hp with
    | pi hv henv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1,
        fun _ he => by cases he; exact ⟨_, .closure hv henv, hscP, huP, hatw,
          (fun hf => huP.nonindependentBT ((hi1.slotOriginsBT hv).2.2 hf)), trivial⟩⟩
    | lamType hv hd henv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1,
        fun _ he => by cases he; exact ⟨_, .value hp0 trivial, hscP, huP, hatw,
          (fun hf => huP.nonindependentBT ((hi1.slotOriginsBT hv).2.2.2.2 hf)), trivial⟩⟩
    | neutral hv | lam hv | sort hv | nat hv | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      obtain ⟨e, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩

/-- Evaluating a suspended type before weak-head viewing. -/
noncomputable def tyPiTermBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (env : nbe.EnvId) (e : Std.U32) :
    Result (core.result.Result nbe.Pi nbe.Failure × nbe.Engine) := do
  let (r, en) ← Proof.Core.ty_value fs self (.Term env e)
  match r with
  | .Ok v => tyPiWhnfBT fs en v
  | .Err err => ok (.Err err, en)

/-- Existing usable environments retain their origins across a call. -/
theorem GhostExtends.envBT {G G' R e σ} (hg : GhostExtends G G' R)
    (h : EnvRep R e σ) : G'.handles.env e = G.handles.env e :=
  hg.envs e _ (Option.isSome_iff_exists.mp h.isSome).choose_spec


end Kernel.Proof.Nbe
