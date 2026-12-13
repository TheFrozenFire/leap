import Layered.Stateful.CheckerTermFrameLeaves
import Layered.Stateful.EvalPollSimChecker

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.EndStatement
open Layered.Check Layered.Stateful.EvalPollSim.Rec
open Layered.Stateful.EvalPollSim.WF Layered.Stateful.EvalPollSim.RecL014

/-- The state carried between generated readback and diagnostic calls. The
backing relation supplies unpacked hint bases at the next call. -/
structure TermFrameRunPost (keeps : term.Terms → term.Terms → Prop)
    (before after : nbe.Engine) : Prop where
  wf : EvalTransferWF after
  mode : HasRecMode false after
  backing : TermsBackingKept before.t after.t
  kept : keeps before.t after.t

private theorem transferWF_of_stores {en en' : nbe.Engine} (wf : EvalTransferWF en)
    (ht : en'.t = en.t) (he : en'.env = en.env) (hs : en'.s.u = en.s.u) : EvalTransferWF en' :=
  { storeWF := ht.symm ▸ wf.storeWF
    termLevelsWF := ht.symm ▸ wf.termLevelsWF
    termLevelMapFlat := ht.symm ▸ wf.termLevelMapFlat
    hintHeadsFlat := ht.symm ▸ wf.hintHeadsFlat
    hintPrevFlat := ht.symm ▸ wf.hintPrevFlat
    namesWF := he.symm ▸ wf.namesWF
    declsFlat := he.symm ▸ wf.declsFlat
    nameMapFlat := he.symm ▸ wf.nameMapFlat
    storeLevelsWF := hs.symm ▸ wf.storeLevelsWF
    storeLevelMapFlat := hs.symm ▸ wf.storeLevelMapFlat }

private theorem TermFrameRunPost.of_terms
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {before after : nbe.Engine} (wf : EvalTransferWF after) (mode : HasRecMode false after)
    (same : after.t = before.t) : TermFrameRunPost keeps before after := by
  refine ⟨wf, mode, ?_, ?_⟩
  · rw [same]
    exact checkerBackingFrame.sameStores rfl rfl
  · rw [same]
    exact laws.sameStores rfl rfl

private theorem TermFrameRunPost.trans
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {a b c : nbe.Engine} (ab : TermFrameRunPost keeps a b) (bc : TermFrameRunPost keeps b c) :
    TermFrameRunPost keeps a c :=
  ⟨bc.wf, bc.mode, ab.backing.trans bc.backing, laws.trans ab.kept bc.kept⟩

private theorem TermFrameRunPost.of_teuc
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {before after : nbe.Engine} (wf : EvalTransferWF before)
    (step : TEUCFrame.holds before.t before.env before.context after)
    (mode : HasRecMode false after) : TermFrameRunPost keeps before after := by
  obtain ⟨ht, he, _, hs, hm⟩ := step
  exact .of_terms laws
    { storeWF := ht.symm ▸ wf.storeWF
      termLevelsWF := ht.symm ▸ wf.termLevelsWF
      termLevelMapFlat := ht.symm ▸ wf.termLevelMapFlat
      hintHeadsFlat := ht.symm ▸ wf.hintHeadsFlat
      hintPrevFlat := ht.symm ▸ wf.hintPrevFlat
      namesWF := he.symm ▸ wf.namesWF
      declsFlat := he.symm ▸ wf.declsFlat
      nameMapFlat := he.symm ▸ wf.nameMapFlat
      storeLevelsWF := hs
      storeLevelMapFlat := hm } mode ht

private theorem engine_export_level_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {l out : U32}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok ((out, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  obtain ⟨source, wf', _, mode'⟩ := engine_export_level_flat_sim en.budget.cancel wf legal run
  exact ⟨wf', mode' false mode, checkerExportLevelFrame checkerBackingFrame _ _ _ source,
    checkerExportLevelFrame laws _ _ _ source⟩

private theorem l014_apply_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {f a : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.apply.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    (8 : Fin 147) (en, f, a) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial⟩ false ⟨mode, trivial, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem l014_instantiate_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {p a : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.instantiate en p a).eval
      (Twin.Body.Kernel.nbe.Engine.instantiate en p a).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.instantiate.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    (19 : Fin 147) (en, p, a) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial⟩ false ⟨mode, trivial, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

private theorem l014_lam_domain_term_frame_run
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.lam_domain.eq_body] at run
  have post := (l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    (35 : Fin 147) (en, v) q (res, en') rest run).2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial⟩ false ⟨mode, trivial⟩
  exact .of_teuc laws wf post.1.2 post.2.2

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteEngineIn : (i : Fin 4) → In i → nbe.Engine
  | ⟨0, _⟩, x => x.1
  | ⟨1, _⟩, x => x.2
  | ⟨2, _⟩, x => x.1
  | ⟨3, _⟩, x => x.2.1
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

open Twin.Body.Kernel.nbe.Engine.quote in
private def quoteEngineOut : (i : Fin 4) → Out i → nbe.Engine
  | ⟨0, _⟩, out => out.2
  | ⟨1, _⟩, out => out.2
  | ⟨2, _⟩, out => out.2
  | ⟨3, _⟩, out =>
    match (show (nbe.Engine × U32) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) from out) with
    | .inl next => next.1
    | .inr next => next.2
  | ⟨n + 4, h⟩, _ => (show False by omega).elim

/-- The readback mutual induction relates each member's entry engine to its
returned engine on a legal consumed prefix, including error verdicts. -/
private def quoteTermRunSpec (own : Option InputId) (keeps : term.Terms → term.Terms → Prop)
    (i : Fin 4) (x : Twin.Body.Kernel.nbe.Engine.quote.In i) (q : Cursor pureSignature)
    (out : Twin.Body.Kernel.nbe.Engine.quote.Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      EvalTransferWF (quoteEngineIn i x) →
      HasRecMode false (quoteEngineIn i x) →
      HintBasesUnpacked (quoteEngineIn i x).t.scope.hints →
      TermFrameRunPost keeps (quoteEngineIn i x) (quoteEngineOut i out))

private theorem term_node_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {node : expr_ast.Node} {out : U32 × term.Terms}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t node).eval
      (Twin.Body.Kernel.term.Terms.node en.t node).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps en { en with t := out.2 } := by
  obtain ⟨source, terms, levels, _⟩ :=
    term_node_flat_src (TermsFlatWF.of_evalTransferWF wf) legal run
  exact ⟨EvalTransferWF.withTerms wf terms levels, mode,
    checkerBackingFrame.node source, laws.node source⟩

private noncomputable abbrev quoteLoop0Body :=
  Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0

private abbrev QuoteLoop0In :=
  core.ops.range.Range Usize × nbe.V × nbe.Engine × nbe.Head × U32 × U32 × nbe.List × nbe.Class ×
    U32 × U32 × nbe.List × alloc.vec.Vec U32 × env.Environment × synthetic.Context

private theorem quote_levels_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine}
    {h : nbe.Head} {sp n : U32} {l : nbe.List} {c : nbe.Class}
    {sp₁ n₁ : U32} {l₁ : nbe.List} {levels : alloc.vec.Vec U32}
    {ev : env.Environment} {ctx : synthetic.Context} {en' : nbe.Engine} {levels' : alloc.vec.Vec U32}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).eval
      (quoteLoop0Body it v en h sp n l c sp₁ n₁ l₁ levels ev ctx).entry q =
        .ok ((en', levels'), rest)) : TermFrameRunPost keeps en en' := by
  unfold quoteLoop0Body at run
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  let spec (_ : Unit) (p : QuoteLoop0In) (start : Cursor pureSignature)
      (out : nbe.Engine × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (EvalTransferWF p.2.2.1 → HasRecMode false p.2.2.1 →
        AllReplies (LegalReply pureClosures own) start → TermFrameRunPost keeps p.2.2.1 out.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx) q (en', levels') rest run).2 wf mode legal
  intro _ ⟨it, v, en, h, sp, n, l, c, sp₁, n₁, l₁, levels, ev, ctx⟩ calls ih start out finish run
  refine ⟨member_prefix (fun j x q w mid r => (ih j x q w mid r).1) _ _ run, ?_⟩
  intro wf mode legal
  dsimp only at run ⊢
  obtain ⟨⟨next, it'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .of_terms laws wf mode rfl
  | some idx =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨level, en₁⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    have post := engine_export_level_term_frame_run laws wf mode legal step
    obtain ⟨⟨_, back⟩, _, run⟩ := bind_lift_ok run
    have nextPost := (ih () (it', v, en₁, h, sp, n, l, c, sp₁, n₁, l₁, back level, ev, ctx)
      mid out finish (MBody.evalWith_call_ok run)).2 post.wf post.mode
        (allReplies_suffix (pre ▸ legal))
    exact post.trans laws nextPost

private theorem term_constant_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {nm : U32} {us : Slice U32} {out : U32 × term.Terms}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.constant en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant en.t nm us).entry q = .ok (out, rest)) :
    TermFrameRunPost keeps en { en with t := out.2 } := by
  obtain ⟨source, terms, levels, _⟩ :=
    term_constant_flat_src (TermsFlatWF.of_evalTransferWF wf) legal run
  unfold term.Terms.constant at source
  obtain ⟨_, _, node⟩ := bind_eq_ok source
  exact ⟨EvalTransferWF.withTerms wf terms levels, mode,
    checkerBackingFrame.node node, laws.node node⟩

private theorem fail_str_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {msg : Str} {out : nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.Engine.fail_str en msg = .ok out) : TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.Engine.fail_str.teuc_wf en.t en.env en.context en msg out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.Engine.fail_str.rec_mode en.native en.wanted en.aborted en.probe
    en msg out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private theorem fresh_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {d : U32} {ty : nbe.V} {out : nbe.V × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.Engine.fresh en d ty = .ok out) : TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.Engine.fresh.teuc_wf en.t en.env en.context en d ty out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.Engine.fresh.rec_mode en.native en.wanted en.aborted en.probe
    en d ty out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private theorem binder_failure_run_post
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    {en : nbe.Engine} {dom : nbe.V} {out : nbe.Fail × nbe.Engine}
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (run : nbe.diagnostic.Engine.binder_failure en dom = .ok out) :
    TermFrameRunPost keeps en out.2 := by
  have step := (WF.nbe.diagnostic.Engine.binder_failure.teuc_wf en.t en.env en.context en dom out
    ⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩ run).2
  have fields := Rec.nbe.diagnostic.Engine.binder_failure.rec_mode en.native en.wanted en.aborted en.probe
    en dom out ⟨rfl, rfl, rfl, rfl⟩ run
  exact .of_teuc laws wf step
    (mode.of_eq fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2)

private theorem quote_step (own : Option InputId) {keeps : term.Terms → term.Terms → Prop}
    (laws : CheckerTermFrame keeps) :
    ∀ i x, MBodySpec (quoteTermRunSpec own keeps) (quoteTermRunSpec own keeps i x)
      (Twin.Body.Kernel.nbe.Engine.quote.members i x) := by
  intro i x calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal wf mode hints
  match i with
  | ⟨0, _⟩ =>
    rcases x with ⟨en, v⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.member (en, v)).evalWith calls _ q =
      .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.member at run
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    by_cases tooDeep : depth > en.depth_limit
    · replace run := (evalWith_dite_pos tooDeep).symm.trans run
      have finish := (MBody.evalWith_lift_ok run).1
      obtain ⟨d, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨fail, en₁⟩, failRun, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      unfold nbe.Engine.fail_depth_limit at failRun
      obtain ⟨_, _, failRun⟩ := bind_eq_ok failRun
      obtain ⟨_, _, failRun⟩ := bind_eq_ok failRun
      cases Result.ok_injective failRun
      exact .of_terms laws (transferWF_of_stores wf rfl rfl rfl) mode rfl
    · replace run := (evalWith_dite_neg tooDeep).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
      have post := (ih (1 : Fin 4) (v, { en with depth := depth }) q (r, en₁) mid step).2
        legal ⟨wf.1, wf.2, wf.3, wf.4, wf.5, wf.6, wf.7, wf.8, wf.9, wf.10⟩ mode hints
      have finish := (MBody.evalWith_lift_ok run).1
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨transferWF_of_stores post.wf rfl rfl rfl, post.mode, post.backing, post.kept⟩
  | ⟨1, _⟩ =>
    rcases x with ⟨v, en⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
      (v, en)).evalWith calls _ q = .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
    obtain ⟨view, viewEq, run⟩ := bind_lift_ok run
    obtain ⟨val, _, run⟩ := bind_lift_ok run
    cases val with
    | Neutral head spine =>
      obtain ⟨result, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
      have legal₁ := allReplies_suffix (pre ▸ legal)
      have readHead : TermFrameRunPost keeps en (match result with
          | .inl out => out.1
          | .inr out => out.2) := by
        cases head with
        | Var level _ =>
          by_cases outOfScope : level >= en.d
          · replace step := (evalWith_dite_pos outOfScope).symm.trans step
            obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
            cases Result.ok_injective finish
            exact fail_str_run_post laws wf mode fail
          · replace step := (evalWith_dite_neg outOfScope).symm.trans step
            obtain ⟨_, _, step⟩ := bind_lift_ok step
            obtain ⟨_, _, step⟩ := bind_lift_ok step
            obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            exact term_node_run_post laws wf mode legal node
        | Local id =>
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          exact term_node_run_post laws wf mode legal node
        | Proj _ _ target =>
          obtain ⟨⟨r, en₁⟩, mid, call, step⟩ := bind_call_ok step
          obtain ⟨⟨_, pre⟩, post⟩ := ih (0 : Fin 4) (en, target) q (r, en₁) mid call
          have readTarget := post legal wf mode hints
          cases r with
          | Err _ =>
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            exact readTarget
          | Ok _ =>
            obtain ⟨⟨_, _⟩, _, node, step⟩ := bind_body_ok step
            cases Result.ok_injective (MBody.evalWith_lift_ok step).1
            exact readTarget.trans laws
              (term_node_run_post laws readTarget.wf readTarget.mode (allReplies_suffix (pre ▸ legal)) node)
        | Const _ _ _ =>
          obtain ⟨view₁, viewEq₁, step⟩ := bind_lift_ok step
          cases Result.ok_injective (viewEq.symm.trans viewEq₁)
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨_, _, step⟩ := bind_lift_ok step
          obtain ⟨⟨_, _⟩, mid, levels, step⟩ := bind_body_ok step
          obtain ⟨_, pre⟩ := body_prefix _ _ levels
          have readLevels := quote_levels_run_post laws wf mode legal levels
          obtain ⟨⟨_, _⟩, _, constant, step⟩ := bind_body_ok step
          cases Result.ok_injective (MBody.evalWith_lift_ok step).1
          exact readLevels.trans laws
            (term_constant_run_post laws readLevels.wf readLevels.mode (allReplies_suffix (pre ▸ legal)) constant)
      cases result with
      | inr out =>
        rcases out with ⟨_, _⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        exact readHead
      | inl out =>
        rcases out with ⟨en₁, head₁, spine₁, expr⟩
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨spineNodes, _, run⟩ := bind_lift_ok run
        obtain ⟨len, _, run⟩ := bind_lift_ok run
        obtain ⟨finish, mid₂, readSpine, run⟩ := bind_call_ok run
        have post := (ih (3 : Fin 4) ({ start := 0#usize, «end» := len }, en₁, expr, spineNodes.start)
          mid finish mid₂ readSpine).2 legal₁ readHead.wf readHead.mode
            (readHead.backing.hintBasesUnpacked hints)
        cases finish with
        | inl finish =>
          rcases finish with ⟨_, _⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          exact readHead.trans laws post
        | inr finish =>
          rcases finish with ⟨_, _⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          exact readHead.trans laws post
    | «Sort» _ =>
      obtain ⟨⟨_, _⟩, mid, level, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ level
      have readLevel := engine_export_level_term_frame_run laws wf mode legal level
      obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact readLevel.trans laws
        (term_node_run_post laws readLevel.wf readLevel.mode (allReplies_suffix (pre ▸ legal)) node)
    | Nat _ =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact term_node_run_post laws wf mode legal node
    | Str _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact .of_terms laws wf mode rfl
    | Unused =>
      obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact fail_str_run_post laws wf mode fail
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ =>
      obtain ⟨⟨r, en₀⟩, mid, domain, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ domain
      have legal₀ := allReplies_suffix (pre ▸ legal)
      have evalDomain := l014_lam_domain_term_frame_run laws wf mode legal domain
      cases r with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        exact evalDomain
      | Ok dom =>
        obtain ⟨⟨r₁, en₁⟩, mid₁, call, run⟩ := bind_call_ok run
        obtain ⟨⟨_, pre₁⟩, readDomain⟩ := ih (0 : Fin 4) (en₀, dom) mid (r₁, en₁) mid₁ call
        have domainPost := evalDomain.trans laws
          (readDomain legal₀ evalDomain.wf evalDomain.mode (evalDomain.backing.hintBasesUnpacked hints))
        have legal₁ := allReplies_suffix (pre₁ ▸ legal₀)
        cases r₁ with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          exact domainPost
        | Ok domExpr =>
          obtain ⟨⟨arg, en₂⟩, fresh, run⟩ := bind_lift_ok run
          have freshPost := domainPost.trans laws (fresh_run_post laws domainPost.wf domainPost.mode fresh)
          obtain ⟨d, _, run⟩ := bind_lift_ok run
          obtain ⟨⟨r₂, en₃⟩, mid₂, call, run⟩ := bind_call_ok run
          obtain ⟨⟨_, pre₂⟩, readBody⟩ := ih (2 : Fin 4) ({ en₂ with d := d }, v, arg)
            mid₁ (r₂, en₃) mid₂ call
          have bodyPost := readBody legal₁
            ⟨freshPost.wf.1, freshPost.wf.2, freshPost.wf.3, freshPost.wf.4, freshPost.wf.5,
             freshPost.wf.6, freshPost.wf.7, freshPost.wf.8, freshPost.wf.9, freshPost.wf.10⟩
            freshPost.mode (freshPost.backing.hintBasesUnpacked hints)
          have wholePost : TermFrameRunPost keeps en en₃ :=
            ⟨bodyPost.wf, bodyPost.mode,
              freshPost.backing.trans bodyPost.backing, laws.trans freshPost.kept bodyPost.kept⟩
          have legal₂ := allReplies_suffix (pre₂ ▸ legal₁)
          obtain ⟨d', _, run⟩ := bind_lift_ok run
          cases r₂ with
          | Err _ =>
            obtain ⟨⟨_, _⟩, fail, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            have failPost := binder_failure_run_post laws (en := { en₃ with d := d' })
              (transferWF_of_stores wholePost.wf rfl rfl rfl) wholePost.mode fail
            exact ⟨failPost.wf, failPost.mode,
              wholePost.backing.trans failPost.backing, laws.trans wholePost.kept failPost.kept⟩
          | Ok body =>
            obtain ⟨_, _, run⟩ := bind_lift_ok run
            obtain ⟨_, _, run⟩ := bind_lift_ok run
            obtain ⟨isLam, _, run⟩ := bind_lift_ok run
            by_cases isLamTrue : isLam = true
            · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
              obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
              have step := term_node_run_post laws (en := { en₃ with d := d' })
                (transferWF_of_stores wholePost.wf rfl rfl rfl) wholePost.mode legal₂ node
              exact ⟨step.wf, step.mode,
                wholePost.backing.trans step.backing, laws.trans wholePost.kept step.kept⟩
            · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
              obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
              have step := term_node_run_post laws (en := { en₃ with d := d' })
                (transferWF_of_stores wholePost.wf rfl rfl rfl) wholePost.mode legal₂ node
              exact ⟨step.wf, step.mode,
                wholePost.backing.trans step.backing, laws.trans wholePost.kept step.kept⟩
  | ⟨2, _⟩ =>
    rcases x with ⟨en, v, arg⟩
    rcases out with ⟨res, en'⟩
    dsimp only [quoteEngineIn, quoteEngineOut] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote_body.member (en, v, arg)).evalWith calls _ q =
      .ok ((res, en'), rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote_body.member at run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨isLam, _, run⟩ := bind_lift_ok run
    have finishBranch : ∀ {r : core.result.Result nbe.V nbe.Fail} {en₁ mid} {b : MBody pureSignature (Fin 4)
        Twin.Body.Kernel.nbe.Engine.quote.In Twin.Body.Kernel.nbe.Engine.quote.Out
        (core.result.Result U32 nbe.Fail × nbe.Engine)},
        (match r with
        | .Err err => b = .lift (.ok (.Err err, en₁))
        | .Ok val => b = .call (0 : Fin 4) (en₁, val)) →
        AllReplies (LegalReply pureClosures own) mid →
        TermFrameRunPost keeps en en₁ →
        b.evalWith calls b.entry mid = .ok ((res, en'), rest) →
        TermFrameRunPost keeps en en' := by
      intro r en₁ mid b shape legal₁ step ran
      cases r with
      | Err err =>
        subst b
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ran).1)
        exact step
      | Ok val =>
        subst b
        have post := (ih (0 : Fin 4) (en₁, val) mid (res, en') rest
          (MBody.evalWith_call_ok ran)).2 legal₁ step.wf step.mode
            (step.backing.hintBasesUnpacked hints)
        exact step.trans laws post
    by_cases isLamTrue : isLam = true
    · replace run := (evalWith_dite_pos isLamTrue).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ step
      exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
        (l014_apply_term_frame_run laws wf mode legal step) run
    · replace run := (evalWith_dite_neg isLamTrue).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_body_ok run
      obtain ⟨_, pre⟩ := body_prefix _ _ step
      exact finishBranch (r := r) (by cases r <;> rfl) (allReplies_suffix (pre ▸ legal))
        (l014_instantiate_term_frame_run laws wf mode legal step) run
  | ⟨3, _⟩ =>
    rcases x with ⟨iter, en, expr, start⟩
    dsimp only [quoteEngineIn] at wf mode hints ⊢
    change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
      (iter, en, expr, start)).evalWith calls _ q = .ok (out, rest) at run
    unfold Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
    obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
    cases next with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact .of_terms laws wf mode rfl
    | some idx =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨arg, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, en₁⟩, mid, call, run⟩ := bind_call_ok run
      obtain ⟨⟨_, pre⟩, ih₁⟩ := ih (0 : Fin 4) (en, arg) q (r, en₁) mid call
      have step := ih₁ legal wf mode hints
      have legal₁ := allReplies_suffix (pre ▸ legal)
      cases r with
      | Err err =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact step
      | Ok val =>
        obtain ⟨⟨expr', terms⟩, mid₂, app, run⟩ := bind_body_ok run
        obtain ⟨_, pre₂⟩ := body_prefix _ _ app
        rw [Twin.Body.Kernel.term.Terms.app.eq_body] at app
        have appStep := term_node_run_post laws step.wf step.mode legal₁ app
        have loop := (ih (3 : Fin 4) (iter', { en₁ with t := terms }, expr', start) mid₂ out rest
          (MBody.evalWith_call_ok run)).2 (allReplies_suffix (pre₂ ▸ legal₁)) appStep.wf
            appStep.mode ((step.backing.trans appStep.backing).hintBasesUnpacked hints)
        exact (step.trans laws appStep).trans laws loop
  | ⟨n + 4, h⟩ => exact absurd h (by omega)

/-- Readback in recorded mode preserves each relation closed under checker
term writes across both returning verdicts. -/
theorem engine_quote_term_frame_run
    {keeps : term.Terms → term.Terms → Prop}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail}
    (laws : CheckerTermFrame keeps)
    (wf : EvalTransferWF en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((res, en'), rest)) :
    TermFrameRunPost keeps en en' := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.eq_body] at run
  exact (Body.mutual_spec (spec := quoteTermRunSpec own keeps)
    Twin.Body.Kernel.nbe.Engine.quote.members (quote_step own laws)
    (0 : Fin 4) (en, v) q (res, en') rest run).2 legal wf mode hints

/-- Inference and diagnostic readback in recorded mode preserve each relation
closed under checker term writes, including on cancellation. -/
theorem checker_infer_sort_term_frame_run
    {keeps : term.Terms → term.Terms → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (laws : CheckerTermFrame keeps)
    (wf : EvalTransferWF ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) used)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), [])) :
    TermFrameRunPost keeps ck.en ck'.en := by
  sorry

end Layered.Stateful.EvalPollSim
