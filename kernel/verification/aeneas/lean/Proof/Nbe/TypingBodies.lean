import Proof.Nbe.TypingPrefixDefs
import Proof.Nbe.TypingCacheBT
import Proof.Nbe.LevelPrimitives
import Proof.Nbe.StructuralNames
import Proof.Nbe.CheckConstantBT
import Proof.Nbe.UnderTypeLevel
import Proof.Nbe.UnderProp

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Instantiating a Π evaluates its body under its captured environment extended
with the actual argument; a delayed lambda type infers its body there. -/
theorem instantiate_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.instantiate W names (Proof.Core.body fs) := by
  intro self p a out h G Δ cp ca hinv hp ha hbp hba hup hua
  have hp0 := hp
  cases hp with
  | @pi _ d envId b σ hv henv =>
    obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hv
    have hso := hinv.handles.slots p slot hs
    rw [hsl] at hso
    obtain ⟨-, hco, hfree⟩ := hso
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at h
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at h
    obtain ⟨⟨env2, self1⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨hs1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
      extend_spec names self envId a env2 self1 σ ca hinv.store.extended hx henv ha
    obtain ⟨G1, hinv1, hg1, scopes1, locals1, hval1, huse1, href1⟩ :=
      hinv.extend hs1 hok1 ((extend_clearable hinv.clearable hx).extended) hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha)
        (hco Δ hup) hua
    have hs1 := hs1.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl hval1 rfl)
    obtain ⟨G', Δ', hg, hfg, hinv', hs2, hq⟩ :=
      ih.eval _ env2 b out h G1 Δ (σ.push ca) hinv1 hr1 (hbp.push hba) huse1 ((hinv.termScopes.closures p _ hv hup).2)
    refine ⟨G', Δ', hg1.trans hg hs1, hfg, hinv', hs1.trans hs2, fun t ht => ?_⟩
    obtain ⟨τ, hτ, hsc, hu, hat⟩ := hq t ht
    have hpair : ((G.handles.env envId).join (G.handles.val a)).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (hco.trans (LocalOrigin.Refines.join_left _ _))
        (LocalOrigin.Refines.join_right hup hua)
    have ho : (G1.termOrigin W Δ env2 b).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (href1.trans hpair)
        ((termOrigin_refines hup (fun hf => hfree (Or.inr hf))).trans
          (LocalOrigin.Refines.join_left _ _))
    exact ⟨τ, hτ, fun k hk => hsc k (hk.1.push hk.2), hu.trans ho,
      (hat.restrict ho).mono fun _ hi => .instPi hi⟩
  | lamType hv hd henv =>
    obtain ⟨G', Δ', hg, hfg, hinv', hs, hq⟩ :=
      instantiate_lamType_exact ih hinv hp0 ha hbp.2 hba hup hua h
    refine ⟨G', Δ', hg, hfg, hinv', hs, fun t ht => ?_⟩
    obtain ⟨τ, hτ, hsc, hu, hat⟩ := hq t ht
    exact ⟨τ, hτ, fun k hk => hsc k ⟨hk.1.2, hk.2⟩, hu, hat⟩
  | neutral hv | lam hv | sort hv | nat hv | str hv | unused hv =>
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at h
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp [hv1, hv2] at h

/-- Reading a sort level returns the level of a sort reached by weak-head
reduction, and preserves the engine invariant on errors as well as success. -/
theorem sort_level_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.sort_level_semantics W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.sort_level, Proof.Core.body] at h
  obtain ⟨⟨r, self1⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg, hfg, hinv1, hs, hq⟩ := ih.whnf self v _ hw G Δ a hinv ha hb hu
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg, hfg, hinv1, hs, fun _ h => by cases h⟩
  | Ok val =>
    obtain ⟨b, hb, hsc, huse, hev⟩ := hq val rfl
    obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    cases hb with
    | sort hv hl =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he : view0 = view := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hx.symm.trans hv2)
      subst x
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hfg, hinv1, hs, fun _ h => by cases h; exact ⟨_, hl, hev⟩⟩
    | neutral hv | lam hv | pi hv | lamType hv | nat hv | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he : view0 = view := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hx.symm.trans hv2)
      subst x
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hfg, hinv1, hs, fun _ h => by cases h⟩

/-- The guarded inference closure dispatches to compound inference with its
captured checking grade, environment and term. -/
theorem infer_closure_call_once_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.infer_closure_call_once W names (Proof.Core.body fs) := by
  intro self check env e out h G Δ σ hinv henv hb hu hterms
  exact ih.infer_compound self check env e out h G Δ σ hinv henv hb hu hterms

/-- A materialized type returns its value; a suspended type evaluates its
captured term. Both branches preserve the engine invariant. -/
theorem ty_value_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.ty_value_semantics W names (Proof.Core.body fs) := by
  constructor
  · intro self v out h G Δ a hinv ha hb hu
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hv => by cases hv; exact ⟨a, ha, fun _ h => h, fun _ h => h, fun _ _ _ _ _ => rfl⟩⟩
  · exact ih.eval_contract

/-- A syntactic Π evaluates its domain term; a materialized binder returns
its derived domain, using the domain memo when present. -/
theorem pi_domain_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.pi_domain_semantics W names (Proof.Core.body fs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    exact ih.eval_contract
  · intro env b self p out h G Δ a hinv ha hb hu
    exact ih.lam_domain self p out h G Δ a hinv ha hb hu
  · intro self p out h G Δ a hinv ha hb hu
    exact ih.lam_domain self p out h G Δ a hinv ha hb hu

/-- The full-inference binder closure infers its captured body under its
captured environment extended with the supplied argument. -/
theorem infer_compound_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.infer_compound_closure_call_once W names (Proof.Core.body fs) := by
  intro self env body a out h G Δ σ ca hinv henv ha hb hba hu hua hterms
  dsimp only [Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once,
    Proof.Core.body] at h
  obtain ⟨⟨inner, self1⟩, hx, h⟩ := bind_eq_ok h
  obtain ⟨hs1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
    extend_spec names self env a inner self1 σ ca hinv.store.extended hx henv ha
  obtain ⟨G1, hinv1, hg1, scopes1, locals1, vals1, huse1, href1⟩ :=
    hinv.extend hs1 hok1 ((extend_clearable hinv.clearable hx).extended) hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha) hu hua
  have hs1 := hs1.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl vals1 rfl)
  obtain ⟨G', Δ', hg, hfg, hinv', hs2, hq⟩ :=
    ih.infer _ true inner body out h G1 Δ (σ.push ca) hinv1 hr1 (hb.push hba) huse1 hterms
  refine ⟨G', Δ', hg1.trans hg hs1, hfg, hinv', hs1.trans hs2, fun t ht => ?_⟩
  obtain ⟨τ, hτ, hsc, huse, hat⟩ := hq t ht
  have ho : (G1.termOrigin W Δ inner body).Refines
      (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body)) :=
    LocalOrigin.Refines.join (href1.trans (LocalOrigin.Refines.join_left _ _))
      (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hu hua) (termOrigin_allows W Δ body))
  exact ⟨τ, hτ, fun k hk => hsc k (hk.1.push hk.2), huse.trans ho, hat.restrict ho⟩

/-- The checked lambda's binder closure performs the full inference of the
body under its captured environment extended with the supplied argument. -/
theorem checked_type_closure_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.checked_type_closure_closure_call_once W names (Proof.Core.body fs) := by
  exact infer_compound_closure_call_once_body W names fs ih

/-- The type-level entry point guards its level-computation closure. -/
theorem type_level_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.type_level W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.type_level, Proof.Core.body] at h
  apply guarded_postBT hinv h
  intro depth out hc
  exact ih.type_level_closure_call_once _ v out hc G Δ a (hinv.setDepthBT depth) ha hb hu

/-- The level binder closure instantiates its captured type and computes the
universe level of that instantiation. -/
theorem type_level_closure_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.type_level_closure_closure_call_once W names (Proof.Core.body fs) := by
  intro self p a out h G Δ cp ca hinv hp ha hbp hba hup hua
  dsimp only [Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.instantiate self p a _ hi G Δ cp ca hinv hp ha hbp hba hup hua
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
  | Ok b =>
    obtain ⟨B, hB, hsc, hu, hat⟩ := hq1 b rfl
    have hup1 : G1.UsableVal Δ1 b :=
      hu _ (LocalOrigin.allows_frameBT (LocalOrigin.join_allows hup hua) hf1)
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
      ih.type_level en b out h G1 Δ1 B hinv1 hB (hsc _ ⟨hf1.depth ▸ hbp, hf1.depth ▸ hba⟩) hup1
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, fun l hl => ?_⟩
    obtain ⟨u, hlu, hlevel⟩ := hq2 l hl
    have hat2 := (hat.grow hg2.locals).frameBT hf2
    have hlevel2 := hlevel.restrict hu
    exact ⟨u, hlu, fun Δ'' hc ho hps hscope =>
      ⟨B, hat2 Δ'' hc ho hps hscope, hlevel2 Δ'' hc ho hps hscope⟩⟩

/-- The level closure derives the level of neutral, sort and binder types. -/
theorem type_level_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.type_level_closure_call_once W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.whnf self v _ hw G Δ a hinv ha hb hu
  cases r with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok p =>
    obtain ⟨P, hp, hsc, hup, hatw⟩ := hq1 p rfl
    have hbp : P.Below Δ1.depth := hsc _ (hf1.depth ▸ hb)
    have hup1 : G1.UsableVal Δ1 p := hup _ (LocalOrigin.allows_frameBT hu hf1)
    have finish :
        EnginePost W names G1 Δ1 en out (fun Δ' G' R l =>
          ∃ u, R.LvlReads l u ∧ AtOrigin G' (G1.handles.val p) Δ' fun Δ'' => Derives W Δ'' (.level P u)) →
        EnginePost W names G Δ self out (fun Δ' G' R l =>
          ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.handles.val v) Δ' fun Δ'' => Derives W Δ'' (.level a u)) := by
      rintro ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun l hl => ?_⟩
      obtain ⟨u, hlu, hatl⟩ := hq2 l hl
      have hw2 := (hatw.grow hg2.locals).frameBT hf2
      have hl2 := hatl.restrict hup
      exact ⟨u, hlu, fun Δ'' hc ho hps hscope =>
        (hw2 Δ'' hc ho hps hscope).level_whnfBT (hl2 Δ'' hc ho hps hscope)⟩
    apply finish
    obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
    obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
    have hp0 := hp
    cases hp with
    | neutral hv hh hsp =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      obtain ⟨⟨r1, en1⟩, ht, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
        (ih.value_type.exact) en p _ ht G1 Δ1 _ hi1 hp0 hbp hup1
      cases r1 with
      | Err e =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg2, hf2, hi2, hs2, fun _ h => by cases h⟩
      | Ok t =>
        obtain ⟨T, hT, hscT, huT, hatT⟩ := hq2 t rfl
        have hut : G2.UsableVal Δ2 t := huT _ (LocalOrigin.allows_frameBT hup1 hf2)
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ :=
          ih.sort_level en1 t out h G2 Δ2 T hi2 hT (hscT _ (hf2.depth ▸ hbp)) hut
        refine ⟨G3, Δ3, hg2.trans hg3 hs2, hf2.trans hf3, hi3, hs2.trans hs3, fun l hl => ?_⟩
        obtain ⟨u, hlu, hatSort⟩ := hq3 l hl
        have ht3 := (hatT.grow hg3.locals).frameBT hf3
        have hs3 := hatSort.restrict huT
        exact ⟨u, hlu, fun Δ'' hc ho hps hscope =>
          .levelNeutral .whnfRefl (ht3 Δ'' hc ho hps hscope) (hs3 Δ'' hc ho hps hscope)⟩
    | pi hv henv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      exact typeLevelBinder_specBT ih (by unfold typeLevelBinderBT; convert h using 1) hi1 hp0 hbp hup1 trivial
    | lamType hv hd henv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      exact typeLevelBinder_specBT ih (by unfold typeLevelBinderBT; convert h using 1) hi1 hp0 hbp hup1 trivial
    | sort hv hl =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      obtain ⟨⟨i, u'⟩, hsucc, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hi2, hs2, hlu⟩ := (universeConstructors_of_invBT W names).1 en _ i u' G1 Δ1 _ hsucc hi1 hl
      exact ⟨G1, Δ1, GhostExtends.refl _ _, FrameGrows.refl _, hi2, hs2,
        fun _ he => by cases he; exact ⟨_, hlu, fun _ _ _ _ _ => .levelSort .whnfRefl⟩⟩
    | lam hv | nat hv | str hv | unused hv =>
      obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
      have he := Result.ok_injective (hview0.symm.trans hv1)
      subst view0
      have he := Result.ok_injective (hslot.symm.trans hv2)
      subst slot
      obtain ⟨e, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, GhostExtends.refl _ _, FrameGrows.refl _, hi1, EngineExtends.refl _,
        fun _ h => by cases h⟩

/-- Rigid and local heads return their stored type; constant heads use
constant typing, retaining the containing neutral's origin. -/
theorem head_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.head_type_semantics W names (Proof.Core.body fs) := by
  intro self h out hcall G Δ ch v hinv hh hb ho hu
  dsimp only [Proof.Core.head_type, Proof.Core.body] at hcall
  cases hh with
  | rigid hty =>
    cases Result.ok_injective hcall
    refine ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun t ht => ?_⟩
    cases ht
    exact ⟨_, hty, fun _ h => h.1.2, ho.2, fun _ _ _ _ _ => .headRigid⟩
  | @loc i info τ hi hty =>
    obtain ⟨j, hj, hcall⟩ := bind_eq_ok hcall
    simp only [lift] at hj
    cases Result.ok_injective hj
    obtain ⟨info', hinfo, hcall⟩ := bind_eq_ok hcall
    have hinfo' := vec_index hinfo
    rw [U32.cast_Usize_val_eq] at hinfo'
    rw [hi] at hinfo'
    cases Option.some.inj hinfo'
    cases Result.ok_injective hcall
    obtain ⟨info'', hi'', hex, href, _⟩ := ho
    rw [hi] at hi''
    cases Option.some.inj hi''
    refine ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun t ht => ?_⟩
    cases ht
    exact ⟨τ, hty, fun _ h => h.1, href, fun _ _ _ _ _ => .headLoc⟩
  | const hnm hlevels =>
    obtain ⟨G', Δ', hg, hf, hi, hs, hq⟩ := ih.const_type self _ _ out hcall G Δ _ hinv hlevels
    refine ⟨G', Δ', hg, hf, hi, hs, fun t ht => ?_⟩
    obtain ⟨T, hT, hsc, huse, hat⟩ := hq t ht
    refine ⟨T, hT, fun k _ => hsc k trivial,
      huse.trans (LocalOrigin.Refines.independent _), ?_⟩
    intro Δ'' hc ho hps hscope
    have hct := hat Δ'' hc trivial hps hscope
    cases hct with
    | constType hd hlen he => exact .headConst hd hlen (by intro h; cases h) (.constType hd hlen he)

/-- The checked Π binder closure infers its body fully and returns its sort level. -/
theorem checked_type_closure_closure_1_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.checked_type_closure_closure_1_call_once W names (Proof.Core.body fs) := by
  intro self env body a out h G Δ σ ca hinv henv ha hb hba hu hua hterms
  dsimp only [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once,
    Proof.Core.body] at h
  apply inferLevelBinder_specBT ih true self env body a out ?_ G Δ σ ca hinv henv ha hb hba hu hua hterms
  unfold inferLevelBinderBT Proof.Core.infer Proof.Core.sort_level
  convert h using 1
  apply congrArg (fun k => nbe.Engine.extend self env a >>= k)
  funext z
  rcases z with ⟨inner, en⟩
  apply congrArg (fun k => Proof.Core.infer fs en true inner body >>= k)
  funext z
  rcases z with ⟨r, en1⟩
  cases r <;> rfl

/-- The inference Π binder closure retains the caller's checking grade. -/
theorem infer_compound_closure_1_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.infer_compound_closure_1_call_once W names (Proof.Core.body fs) := by
  intro check self env body a out h G Δ σ ca hinv henv ha hb hba hu hua hterms
  dsimp only [Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once,
    Proof.Core.body] at h
  apply inferLevelBinder_specBT ih check self env body a out ?_ G Δ σ ca hinv henv ha hb hba hu hua hterms
  unfold inferLevelBinderBT Proof.Core.infer Proof.Core.sort_level
  convert h using 1
  apply congrArg (fun k => nbe.Engine.extend self env a >>= k)
  funext z
  rcases z with ⟨inner, en⟩
  apply congrArg (fun k => Proof.Core.infer fs en check inner body >>= k)
  funext z
  rcases z with ⟨r, en1⟩
  cases r <;> rfl

/-- The proposition binder closure instantiates its captured type and tests
whether the instantiation is a proposition. -/
theorem is_prop_type_closure_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.is_prop_type_closure_closure_call_once W names (Proof.Core.body fs) := by
  intro self p a out h G Δ cp ca hinv hp ha hbp hba hup hua
  dsimp only [Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once,
    Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.instantiate self p a _ hi G Δ cp ca hinv hp ha hbp hba hup hua
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
  | Ok b =>
    obtain ⟨B, hB, hsc, hu, hat⟩ := hq1 b rfl
    have hup1 : G1.UsableVal Δ1 b :=
      hu _ (LocalOrigin.allows_frameBT (LocalOrigin.join_allows hup hua) hf1)
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
      ih.is_prop_type en b out h G1 Δ1 B hinv1 hB (hsc _ ⟨hf1.depth ▸ hbp, hf1.depth ▸ hba⟩) hup1
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, fun l hl => ?_⟩
    have hprop := hq2 l hl
    have hat2 := (hat.grow hg2.locals).frameBT hf2
    have hprop2 := hprop.restrict hu
    exact fun Δ'' hc ho hps hscope =>
      ⟨B, hat2 Δ'' hc ho hps hscope, hprop2 Δ'' hc ho hps hscope⟩

/-- The value-type closure checks the neutral spine in infer-only mode. -/
theorem value_type_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.value_type_closure_call_once W names (Proof.Core.body fs) := by
  intro self h sp out hcall G Δ v ch es hinv hv hh hsp hb hu
  exact ih.spine_type false self h sp out hcall G Δ v ch es hinv hv hh hsp hb hu

/-- The delayed-lambda binder closure instantiates, checks the resulting
body type fully, and reads its sort level. -/
theorem checked_type_closure_closure_2_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.checked_type_closure_closure_2_call_once W names (Proof.Core.body fs) := by
  intro self p a out h G Δ cp ca hinv hp ha hbp hba hup hua
  dsimp only [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.instantiate self p a _ hi G Δ cp ca hinv hp ha hbp hba hup hua
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok b =>
    obtain ⟨B, hB, hsc, hu, hat⟩ := hq1 b rfl
    have hub : G1.UsableVal Δ1 b :=
      hu _ (LocalOrigin.allows_frameBT (LocalOrigin.join_allows hup hua) hf1)
    obtain ⟨⟨r2, en2⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      (ih.checked_type.exact) en b _ ht G1 Δ1 B hi1 hB (hsc _ ⟨hf1.depth ▸ hbp, hf1.depth ▸ hba⟩) hub
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ h => by cases h⟩
    | Ok t =>
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq2 t rfl
      have hut : G2.UsableVal Δ2 t := huT _ (LocalOrigin.allows_frameBT hub hf2)
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ :=
        ih.sort_level en2 t out h G2 Δ2 T hi2 hT
          (hscT _ (hsc _ ⟨(hf1.trans hf2).depth ▸ hbp, (hf1.trans hf2).depth ▸ hba⟩)) hut
      refine ⟨G3, Δ3, (hg1.trans hg2 hs1).trans hg3 (hs1.trans hs2),
        (hf1.trans hf2).trans hf3, hi3, (hs1.trans hs2).trans hs3, fun l hl => ?_⟩
      obtain ⟨u, hlu, hatSort⟩ := hq3 l hl
      have hi3 := ((hat.grow hg2.locals).grow hg3.locals).frameBT (hf2.trans hf3)
      have ht3 := ((hatT.restrict hu).grow hg3.locals).frameBT hf3
      have hs3 := hatSort.restrict (huT.trans hu)
      exact ⟨u, hlu, fun Δ'' hc ho hps hscope =>
        ⟨B, hi3 Δ'' hc ho hps hscope, T, ht3 Δ'' hc ho hps hscope, hs3 Δ'' hc ho hps hscope⟩⟩

/-- Level equality with zero changes only its cache and decides universal zero. -/
theorem levelEqZero_of_worldBT (W : World) (names : verified_arena.Arena env.NameKey) :
    LevelEqZeroBT W names := by
  intro self l answer en G Δ u hc hi hu
  obtain ⟨cu, hcu, rfl⟩ := hu
  obtain ⟨he, hw, hz⟩ := Levels.engine_level_eq_zero_spec hi.store.universes hi.cache.levelEqs hcu hc
  have hstate := level_eq_state hc
  have hw' : Levels.LevelEqCacheWF names self.s.u.levels en.s.level_eqs := by
    simpa only [he] using hw
  refine ⟨?_, ?_, ?_⟩
  · rw [hstate]
    exact hi.levelStore self.s.u self.s.lists self.s.list_ids en.s.level_eqs (.refl _)
      hi.store.universes (fun _ _ h => h) hi.cache.listIds hw' hi.store.bounds.lists
  · rw [hstate]
    exact (StoreExtends.levelStore (Rd.ofEngine names self) self.s.u self.s.lists
      self.s.list_ids en.s.level_eqs (.refl _) (fun _ _ h => h)).issued
  · rw [hz]
    exact ⟨fun h => funext h, fun h φ => congrFun h φ⟩

/-- The proposition-test closure derives either verdict for every accepted
type shape, including equality and inequality with the zero universe. -/
theorem is_prop_type_closure_call_once_body (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) :
    Contract.is_prop_type_closure_call_once W names (Proof.Core.body fs) := by
  have heq := levelEqZero_of_worldBT W names
  intro self p out h G Δ P hinv hp hb hu
  dsimp only [Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once,
    Proof.Core.body] at h
  obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  have hp0 := hp
  cases hp with
  | neutral hv hh hsp =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨⟨r1, en1⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (ih.value_type.exact) self p _ ht G Δ _ hinv hp0 hb hu
    cases r1 with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok t =>
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 t rfl
      have hut : G1.UsableVal Δ1 t := huT _ (LocalOrigin.allows_frameBT hu hf1)
      obtain ⟨⟨r2, en2⟩, hs, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
        ih.sort_level en1 t _ hs G1 Δ1 T hi1 hT (hscT _ (hf1.depth ▸ hb)) hut
      cases r2 with
      | Err e =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ h => by cases h⟩
      | Ok l =>
        obtain ⟨u, hlu, hatSort⟩ := hq2 l rfl
        obtain ⟨⟨answer, en3⟩, heqCall, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hi3, hs3, heqVerdict⟩ := heq en2 l answer en3 G2 Δ2 u heqCall hi2 hlu
        refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi3, (hs1.trans hs2).trans hs3, fun b he => ?_⟩
        cases he
        have ht2 := (hatT.grow hg2.locals).frameBT hf2
        have hs2 := hatSort.restrict huT
        intro Δ'' hc ho hps hscope
        cases answer with
        | true =>
          exact .propYes .whnfRefl (ht2 Δ'' hc ho hps hscope)
            (hs2 Δ'' hc ho hps hscope) (heqVerdict.mp rfl)
        | false =>
          exact .propNo .whnfRefl (ht2 Δ'' hc ho hps hscope)
            (hs2 Δ'' hc ho hps hscope) (by intro hz; cases heqVerdict.mpr hz)
  | pi hv henv | lamType hv hd henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    exact propBinder_specBT ih (by unfold propBinderBT; convert h using 1) hinv hp0 hb hu trivial
  | sort hv hl =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ => .propSort .whnfRefl⟩
  | lam hv | nat hv | str hv | unused hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨e, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩

/-- The proposition-test wrapper replays justified cache hits and records
fresh verdicts with evidence at the queried value's origin. -/
theorem is_prop_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.is_prop_type W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.is_prop_type, Proof.Core.body] at h
  obtain ⟨⟨r, en1⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.whnf self v _ hw G Δ a hinv ha hb hu
  cases r with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok p =>
    obtain ⟨P, hp, hscP, huP, hatw⟩ := hq1 p rfl
    have hbp : P.Below Δ1.depth := hscP _ (hf1.depth ▸ hb)
    have hup : G1.UsableVal Δ1 p := huP _ (LocalOrigin.allows_frameBT hu hf1)
    have finish :
        EnginePost W names G1 Δ1 en1 out (fun Δ' G' _ b =>
          AtOrigin G' (G1.handles.val p) Δ' fun Δ'' => Derives W Δ'' (.isProp P b)) →
        EnginePost W names G Δ self out (fun Δ' G' _ b =>
          AtOrigin G' (G.handles.val v) Δ' fun Δ'' => Derives W Δ'' (.isProp a b)) := by
      rintro ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun b he => ?_⟩
      have hw2 := (hatw.grow hg2.locals).frameBT hf2
      have hp2 := (hq2 b he).restrict huP
      exact fun Δ'' hc ho hps hscope =>
        (hw2 Δ'' hc ho hps hscope).prop_whnfBT (hp2 Δ'' hc ho hps hscope)
    apply finish
    obtain ⟨found, hget, h⟩ := bind_eq_ok h
    have hlookup := get_valueBT hget
    cases found with
    | some b =>
      cases Result.ok_injective h
      obtain ⟨P', hp', hev⟩ := hi1.cache.props p b hlookup
      have he := Reads.functional hp hp'
      subst P'
      exact ⟨G1, Δ1, GhostExtends.refl _ _, FrameGrows.refl _, hi1, EngineExtends.refl _,
        fun _ he => by cases he; exact fun Δ'' hc ho _ _ => hev Δ'' hc ho⟩
    | none =>
      obtain ⟨⟨r2, en2⟩, hguard, h⟩ := bind_eq_ok h
      have hpost : EnginePost W names G1 Δ1 en1 (r2, en2) (fun Δ' G' _ b =>
          AtOrigin G' (G1.handles.val p) Δ' fun Δ'' => Derives W Δ'' (.isProp P b)) := by
        apply guarded_postBT hi1 hguard
        intro depth out hc
        exact ih.is_prop_type_closure_call_once _ p out hc G1 Δ1 P (hi1.setDepthBT depth) hp hbp hup
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hpost
      cases r2 with
      | Err e =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg2, hf2, hi2, hs2, fun _ h => by cases h⟩
      | Ok b =>
        have hprop := hq2 b rfl
        obtain ⟨⟨old, props⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hp2 := hp.mono hs2.toStoreExtends
        have hev : Evidence W G2.locals (G2.handles.val p) (.isProp P b) := by
          rw [hg2.valBT hp]
          exact hprop.evidence trivial
        have hi3 := hi2.insertPropBT hp2 hev hins
        exact ⟨G2, Δ2, hg2, hf2, hi3, hs2.trans (props_store_extendsBT _ props).issued,
          fun _ he => by cases he; exact hprop⟩

/-- Checked head typing additionally checks constant safety and its universe
arguments; rigid and local heads keep their stored types. -/
theorem checked_head_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.checked_head_type_semantics W names (Proof.Core.body fs) := by
  intro self h out hcall G Δ ch v hinv hh hb ho hu
  dsimp only [Proof.Core.checked_head_type, Proof.Core.body] at hcall
  have hh0 := hh
  cases hh with
  | rigid hty | loc hi hty =>
    obtain ⟨G', Δ', hg, hf, hi, hs, hq⟩ := ih.head_type self _ out hcall G Δ _ v hinv hh0 hb ho hu
    refine ⟨G', Δ', hg, hf, hi, hs, fun t ht => ?_⟩
    obtain ⟨T, hT, hsc, huse, hat⟩ := hq t ht
    refine ⟨T, hT, hsc, huse, fun Δ'' hc ho hps hscope => ?_⟩
    have hty := hat Δ'' hc ho hps hscope
    cases hty
    first | exact .headRigid | exact .headLoc
  | @const n l c us hnm hl =>
    obtain ⟨⟨r, en1⟩, hcc, hcall⟩ := bind_eq_ok hcall
    obtain ⟨he, hsafe⟩ := checkConstant_of_invBT W names self n l _ hcc G Δ us hinv hl
    change en1 = self at he
    subst en1
    cases r with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
    | Ok unit =>
      cases unit
      obtain ⟨d, hd, hsafe, hallowed⟩ := hsafe rfl
      obtain ⟨G', Δ', hg, hf, hi, hs, hq⟩ := ih.head_type self _ out hcall G Δ _ v hinv hh0 hb ho hu
      refine ⟨G', Δ', hg, hf, hi, hs, fun t ht => ?_⟩
      obtain ⟨T, hT, hsc, huse, hat⟩ := hq t ht
      refine ⟨T, hT, hsc, huse, fun Δ'' hc ho hps hscope => ?_⟩
      have hhead := hat Δ'' hc ho hps hscope
      cases hhead with
      | headConst hd' hlen _ hct =>
        rw [hd] at hd'
        cases Option.some.inj hd'
        apply Derives.headConst hd hlen ?_ hct
        intro _
        refine ⟨hsafe, fun u hu => ?_⟩
        simpa only [Ctx.Allows, hps, hf.extends_.params] using hallowed u hu

/-- Applying a Π keeps a suspended body suspended, or wraps the materialized
instantiation of a delayed lambda type as a materialized type. -/
theorem pi_apply_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.pi_apply W names (Proof.Core.body fs) := by
  have hterm : ∀ d, ApplyTermContractBT W names
      (fun self env b a => Proof.Core.pi_apply (Proof.Core.body fs) self (.Term env d b) a) := by
    intro d self env b a out h G Δ σ ca hinv henv ha hb hba hu hua
    dsimp only [Proof.Core.pi_apply, Proof.Core.body] at h
    obtain ⟨⟨inner, en⟩, hx, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hs, hok, hr, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
      extend_spec names self env a inner en σ ca hinv.store.extended hx henv ha
    obtain ⟨G1, hi1, hg1, scopes1, locals1, vals1, _, href1⟩ :=
      hinv.extend hs hok ((extend_clearable hinv.clearable hx).extended) hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha) hu hua
    exact ⟨G1, Δ, hg1, FrameGrows.refl _, hi1, hs.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl vals1 rfl), fun _ he => by cases he; exact ⟨inner, rfl, hr, href1⟩⟩
  refine ⟨hterm, ?_, ?_⟩
  · intro p self env b a out h G Δ σ ca hinv henv ha hb hba hu hua
    exact hterm 0#u32 self env b a out h G Δ σ ca hinv henv ha hb hba hu hua
  · intro self p a out h G Δ cp ca hinv hp ha hbp hba hup hua
    dsimp only [Proof.Core.pi_apply, Proof.Core.body] at h
    obtain ⟨⟨r, en⟩, hi, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
      ih.instantiate self p a _ hi G Δ cp ca hinv hp ha hbp hba hup hua
    obtain ⟨mapped, hmap, h⟩ := bind_eq_ok h
    cases r with
    | Err e =>
      change ok (core.result.Result.Err e) = ok mapped at hmap
      cases Result.ok_injective hmap
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok v =>
      simp only [core.result.Result.map, nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy,
        nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy.call_once, nbe.Ty.Value.constructor, bind_ok] at hmap
      cases Result.ok_injective hmap
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ he => by cases he; exact ⟨v, rfl, hq1 v rfl⟩⟩

/-- Viewing a suspended type as a Π keeps syntactic Π bodies suspended;
other types are evaluated and viewed after weak-head reduction. -/
theorem ty_pi_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.ty_pi W names (Proof.Core.body fs) := by
  constructor
  · intro self v out h G Δ a hinv ha hb hu
    dsimp only [Proof.Core.ty_pi, Proof.Core.body] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective hs
    obtain ⟨⟨r, en⟩, hty, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.ty_value.1 self v _ hty G Δ a hinv ha hb hu
    cases r with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok v1 =>
      obtain ⟨A, hA, hscA, huA, hatA⟩ := hq1 v1 rfl
      have he := hatA.here hi1.current (LocalOrigin.allows_frameBT hu hf1)
      subst A
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := tyPiWhnf_specBT ih en v1 out
        (by
          unfold tyPiWhnfBT Proof.Core.whnf
          convert h using 1
          apply congrArg (fun k => Proof.Core.whnf fs en v1 >>= k)
          funext z
          rcases z with ⟨r, en2⟩
          cases r <;> rfl) G1 Δ1 a hi1 hA (hscA _ (hf1.depth ▸ hb))
        (huA _ (LocalOrigin.allows_frameBT hu hf1))
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun p he => ?_⟩
      obtain ⟨P, hp, hsc, hup, hat, hcap, hscTerms⟩ := hq2 p he
      exact ⟨P, hp, fun k hk => hsc k (hscA k hk), hup.trans huA, hat.restrict huA, hcap.refines huA, hscTerms⟩
  · intro self env e out h G Δ σ hinv henv hb hu hterms
    dsimp only [Proof.Core.ty_pi, Proof.Core.body] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨view, hv, hs⟩ := bind_eq_ok hs
    obtain ⟨node, hn, hs⟩ := bind_eq_ok hs
    have hnode := hinv.world.terms view e node hv hn
    have fallback (h : tyPiTermBT fs self env e = ok out) :
        EnginePost W names G Δ self out (fun Δ' G' =>
          PiOutBT W σ.Below (G.termOrigin W Δ env e)
            (fun Δ'' P => ∃ A, EvalD W Δ'' σ e A ∧ WhnfD W Δ'' A P) Δ' G') := by
      unfold tyPiTermBT at h
      obtain ⟨⟨r, en⟩, hty, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.ty_value.2.1 self env e _ hty G Δ σ hinv henv hb hu hterms
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
      | Ok v =>
        obtain ⟨A, hA, hscA, huA, hatA⟩ := hq1 v rfl
        have huv := huA _ (LocalOrigin.allows_frameBT
          (LocalOrigin.join_allows hu (termOrigin_allows W Δ e)) hf1)
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := tyPiWhnf_specBT ih en v out
          h G1 Δ1 A hi1 hA (hscA _ (hf1.depth ▸ hb)) huv
        refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun p he => ?_⟩
        obtain ⟨P, hp, hsc, hup, hat, hcap, hscTerms⟩ := hq2 p he
        have ha2 := (hatA.grow hg2.locals).frameBT hf2
        have hw2 := hat.restrict huA
        exact ⟨P, hp, fun k hk => hsc k (hscA k hk), hup.trans huA,
          (fun Δ'' hc ho hps hscope => ⟨A, ha2 Δ'' hc ho hps hscope, hw2 Δ'' hc ho hps hscope⟩),
          hcap.refines huA, hscTerms⟩
    cases node with
    | Pi d b =>
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      cases Result.ok_injective h
      have hcap : PiCapturesBT W (G.termOrigin W Δ env e) (.pi d σ b) := by
        intro hfree
        have hefree : HasFree W e := by
          rcases hfree with hd | hb
          · exact .sub hnode (by simp [nodeChildren]) hd
          · exact .sub hnode (by simp [nodeChildren]) hb
        unfold Ghost.termOrigin termOrigin
        rw [if_pos hefree]
        cases G.handles.env env <;> simp [LocalOrigin.join]
      exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _,
        fun _ he => by
          cases he
          exact ⟨_, .term henv, fun _ h => h,
            LocalOrigin.Refines.join_left _ _, (fun _ _ _ _ _ =>
              ⟨_, .pi hnode (Agree.refl _ _ _), .whnfRefl⟩), hcap,
              hterms.sub hnode (by simp [nodeChildren]), hterms.sub hnode (by simp [nodeChildren])⟩⟩
    | Bound _ | Free _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      apply fallback
      unfold tyPiTermBT tyPiWhnfBT
      convert h using 1

/-- Value typing replays and inserts neutral type memos, materializes lambda
types and sorts, and derives literal and Π types from their checked operations. -/
theorem value_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnamed : NamedEmptyBT W names)
    (spinePrefix : SpineTypeFootprintContractBT W names false (fun self h sp =>
      Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (h, sp) self)) :
    Contract.value_type W names (Proof.Core.body fs) := by
  apply ValContract.variant
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.value_type, Proof.Core.body] at h
  obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  have ha0 := ha
  cases ha with
  | @neutral _ hhead sp ch es hv hh hsp =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    dsimp only at h
    split at h
    ·
      have he := Reads.functional hsp Reads.nil
      subst es
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
        ih.head_type self hhead out h G Δ ch v hinv hh hb (hinv.slotOriginsBT hv).2.2 hu
      refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t he => ?_⟩
      obtain ⟨T, hT, hsc, huse, hat⟩ := hq1 t he
      exact ⟨T, hT, hsc, huse, hat.mono fun _ ht => .vNeutral ht .spineNil⟩
    · obtain ⟨found, hget, h⟩ := bind_eq_ok h
      have hlookup := get_valueBT hget
      cases found with
      | some t =>
        cases Result.ok_injective h
        obtain ⟨A, T, hA, hT, hsc, huse, hev⟩ := hinv.cache.types v t hlookup
        have he := Reads.functional ha0 hA
        subst A
        exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _,
          fun _ he => by cases he; exact ⟨T, hT, hsc, huse, fun Δ'' hc ho _ _ => (hev Δ'' hc ho).exact⟩⟩
      | none =>
        obtain ⟨⟨r, en⟩, hguard, h⟩ := bind_eq_ok h
        have hpost : EnginePost W names G Δ self (r, en) (fun Δ' G' =>
            ValOut (CVal.neutral ch es).Below (G.handles.val v)
              (fun Δ'' T => VTypeD W Δ'' .io (.neutral ch es) T) Δ' G') := by
          apply guarded_postBT hinv hguard
          intro depth out hc
          exact (ih.value_type_closure_call_once.exact) _ hhead sp out hc G Δ v ch es
            (hinv.setDepthBT depth) hv hh hsp hb hu
        obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
        cases r with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
        | Ok t =>
          obtain ⟨T, hT, hsc, huse, hat⟩ := hq1 t rfl
          obtain ⟨⟨old, types⟩, hins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have huse' : UsableBy (G1.handles.val v) (G1.handles.val t) := by rwa [hg1.valBT ha0]
          have hev : TypeEvidence W G1.locals (G1.handles.val v) (.neutral ch es) T := by
            rw [hg1.valBT ha0]
            exact (hat.evidence rfl).variant (ha0.tagsFit hinv.store.classes)
          have bounded := guarded_read_property
            { call_once := Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
            (fun n => (CVal.neutral ch es).LocalPrefix W n)
            (fun n R t => PrefixValReads W n R t) hguard (by
              intro depth result callback n within r hr
              exact (spinePrefix {self with depth} hhead sp result callback G Δ v ch es
                (hinv.recursionDepth depth) hv hh hsp hb hu n hinv.prefixes within).2.2 r hr)
          have bound : ∀ n, (CVal.neutral ch es).LocalPrefix W n → T.LocalPrefix W n := by
            intro n within
            obtain ⟨T', read, pref⟩ := bounded n within t rfl
            exact Reads.functional read hT ▸ pref
          have hi2 := hi1.insertTypeBT (ha0.mono hs1) hT hsc huse' hev ⟨_, _, ha0.mono hs1, hT, bound⟩ hins
          have hs2 := types_store_extendsBT (Rd.ofEngine names en) types
          exact ⟨G1, Δ1, hg1, hf1, hi2, hs1.trans hs2.issued,
            fun _ he => by cases he; exact ⟨T, hT.mono hs2, hsc, huse, hat⟩⟩
  | @lam _ dom env body σ hv henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨henvSome, hrefenv, hfree⟩ := hinv.slotOriginsBT hv
    obtain ⟨⟨r, en1⟩, hdom, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.lam_domain self v _ hdom G Δ _ hinv ha0 hb hu
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok d =>
      obtain ⟨D, hD, hscD, huD, hatD⟩ := hq1 d rfl
      have henv1 := henv.mono hs1.toStoreExtends
      have hrefenv1 : (G1.handles.env env).Refines (G.handles.val v) := by
        rw [hg1.envBT henv]
        exact hrefenv
      have hud : G1.UsableVal Δ1 d := huD _ (LocalOrigin.allows_frameBT hu hf1)
      have hue : G1.UsableEnv Δ1 env := hrefenv1 _ (LocalOrigin.allows_frameBT hu hf1)
      obtain ⟨⟨t, en2⟩, hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := pushLamType_of_invBT W names en1 d env body t en2 G1 Δ1 D σ hp hi1
        hD henv1 (hscD _ (hf1.depth ▸ hb)) (hf1.depth ▸ hb) hud hue (by rw [hf1.termLocals]; exact (hinv.termScopes.closures v _ hv hu).2) (hinv.termRoots.slots v _ hv).2
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq2 t rfl
      have ho : (((G1.handles.val d).join (G1.handles.env env)).join (termOrigin W Δ1 body)).Refines
          (G.handles.val v) := LocalOrigin.Refines.join
        (LocalOrigin.Refines.join huD hrefenv1)
        (termOrigin_refines (LocalOrigin.allows_frameBT hu hf1) (fun hf => hfree (Or.inr hf)))
      have he := (hatT.restrict ho).here hi2.current (LocalOrigin.allows_frameBT hu (hf1.trans hf2))
      subst T
      have hd2 := (hatD.grow hg2.locals).frameBT hf2
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2,
        fun _ he => by
          cases he
          exact ⟨_, hT, fun k hk => hscT k ⟨hscD k hk, hk⟩, huT.trans ho,
            hd2.mono fun _ hd => .vLamIO hd⟩⟩
  | sort hv hl =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨⟨l, u'⟩, hsucc, h⟩ := bind_eq_ok h
    obtain ⟨hi1, hs1, hlu⟩ := (universeConstructors_of_invBT W names).1 self _ l u' G Δ _ hsucc hinv hl
    obtain ⟨⟨t, en⟩, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hf1, hi2, hs2, hq2⟩ := sortValue_of_invBT W names _ l t en G Δ _ hs hi1 hlu
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq2 t rfl
    have he := hatT.here hi2.current trivial
    subst T
    exact ⟨G1, Δ1, (GhostExtends.refl G _).trans hg1 hs1, hf1, hi2, hs1.trans hs2,
      fun _ he => by
        cases he
        exact ⟨_, hT, fun k _ => hscT k trivial, huT.trans (LocalOrigin.Refines.independent _),
          fun _ _ _ _ _ => .vSortIO⟩⟩
  | nat hv hn =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨r, hk, h⟩ := bind_eq_ok h
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
    | Ok n =>
      have hkn := (knownConstant_of_worldBT W names) self view self.known.nat _ n G Δ hv1 hk hinv
      have hkn' : W.Known W.known.nat n := by simpa only [hinv.world.known] using hkn
      obtain ⟨levels, he, h⟩ := bind_eq_ok h
      have hempty : levels.val = [] := by
        simp only [lift, Array.to_slice, Std.Array.empty] at he
        cases Result.ok_injective he
        rfl
      obtain ⟨⟨t, en⟩, hnamedCall, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hnamed self n levels t en G Δ hnamedCall hempty hinv (hinv.world.declaredName hkn'.2)
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t rfl
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ he => by
        cases he
        exact ⟨T, hT, fun k _ => hsc k trivial, hut.trans (LocalOrigin.Refines.independent _),
          fun Δ'' hc ho hps hscope => .vNat hkn' (hat Δ'' hc trivial hps hscope)⟩⟩
  | str hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.string_type self v false out h G Δ _ hinv ha0 hb hu
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t he => ?_⟩
    obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t he
    exact ⟨T, hT, hsc, hut, hat.mono fun _ ht => .vStr ht⟩
  | unused hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨err, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _, fun _ h => by cases h⟩
  | pi hv henv | lamType hv hd henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨⟨r, en1⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.type_level self v _ hl G Δ _ hinv ha0 hb hu
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok l =>
      obtain ⟨u, hlu, hatu⟩ := hq1 l rfl
      obtain ⟨⟨t, en2⟩, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := sortValue_of_invBT W names en1 l t en2 G1 Δ1 u hs hi1 hlu
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq2 t rfl
      have he := hat.here hi2.current trivial
      subst T
      have hlevel := (hatu.grow hg2.locals).frameBT hf2
      exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ he => by
        cases he
        exact ⟨_, hT, fun k _ => hsc k trivial, hut.trans (LocalOrigin.Refines.independent _),
          hlevel.mono fun _ hl => .vPiIO trivial hl⟩⟩

/-- Full value typing replays checks only in their issued scope and records
fresh checks with the same scope and origin. -/
theorem checked_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (closurePrefix : ValFootprintContract W names (fun self v =>
      Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs v self)) :
    Contract.checked_type W names (Proof.Core.body fs) := by
  apply ValContract.variant
  intro self v out h G Δ a hinv ha hb hu
  dsimp only [Proof.Core.checked_type, Proof.Core.body] at h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  obtain ⟨found, hget, h⟩ := bind_eq_ok h
  cases found with
  | some t =>
    cases Result.ok_injective h
    have hlookup := table_getBT hget (hinv.pack_nonemptyBT hkey)
    obtain ⟨v', sc, A, T, hk, hA, hT, hsc, hut, ps, hps, hev⟩ := hinv.cache.checked key t hlookup
    have he := pack_inj ((pack_val hkey).symm.trans hk)
    obtain ⟨rfl, rfl⟩ := he
    have he := Reads.functional ha hA
    subst A
    have hps' : ps = Δ.params := by
      rw [← hinv.frame.scope, hinv.scope.1] at hps
      exact Option.some.inj hps.symm
    subst ps
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hinv, EngineExtends.refl _,
      fun _ he => by
        cases he
        exact ⟨T, hT, hsc, hut, fun Δ'' hc ho hp hs => (hev Δ'' hc hp
          (hs.trans hinv.frame.scope) ho).exact⟩⟩
  | none =>
    obtain ⟨⟨r, en⟩, hguard, h⟩ := bind_eq_ok h
    have hpost : EnginePost W names G Δ self (r, en) (fun Δ' G' =>
        ValOut a.Below (G.handles.val v) (fun Δ'' T => VTypeD W Δ'' .full a T) Δ' G') := by
      apply guarded_postBT hinv hguard
      intro depth out hc
      exact (ih.checked_type_closure_call_once.exact) _ v out hc G Δ a (hinv.setDepthBT depth) ha hb hu
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ he => by cases he⟩
    | Ok t =>
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t rfl
      obtain ⟨key1, hkey1, h⟩ := bind_eq_ok h
      obtain ⟨checked, hc, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hut' : UsableBy (G1.handles.val v) (G1.handles.val t) := by rwa [hg1.valBT ha]
      have hat' : AtOrigin G1 (G1.handles.val v) Δ1 fun Δ'' => VTypeD W Δ'' .full a T := by
        rwa [hg1.valBT ha]
      have bounded := guarded_read_property
        { call_once := Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs }
        (fun n => a.LocalPrefix W n) (fun n R t => PrefixValReads W n R t) hguard (by
          intro depth result callback n within r hr
          exact (closurePrefix {self with depth} v result callback G Δ a (hinv.recursionDepth depth)
            ha hb hu n hinv.prefixes within).2.2 r hr)
      have bound : ∀ n, a.LocalPrefix W n → T.LocalPrefix W n := by
        intro n within
        obtain ⟨T', read, pref⟩ := bounded n within t rfl
        exact Reads.functional read hT ▸ pref
      have hi2 := hi1.insertCheckedBT (ha.mono hs1) hT hsc hut' hat' bound hkey1 hc
      have hs2 := checked_store_extendsBT (Rd.ofEngine names en) checked
      exact ⟨G1, Δ1, hg1, hf1, hi2, hs1.trans hs2.issued,
        fun _ he => by cases he; exact ⟨T, hT.mono hs2, hsc, hut, hat⟩⟩

end Kernel.Proof.Nbe
