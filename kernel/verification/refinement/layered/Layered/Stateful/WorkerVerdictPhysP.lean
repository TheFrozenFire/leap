import Layered.Stateful.EvalPollSimWorkerSpecs
import Layered.Stateful.ErrorImportP
import Layered.Stateful.WorkerSubstituteP
import Layered.Stateful.DeclareNodeP
import Layered.Session.MapKeep
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.NbeEngine
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Host.Twin.Bodies.L021_1

/-!
# Worker Diagnostic Verdict Physical Run Frame (`WorkerVerdictPhysP`)

Physical, transfer, interner-free worker names, `NamesKey`, string-arena, and
error-attachment run frame for `nbe.diagnostic.verdict` (`diagnostic_verdict_phys_frameP`),
carrying `WorkerEnginePhysRunPost`, `en'.t.scope.strs = en.t.scope.strs`, `TermStringsUtf8`,
and `ErrorPhysOK` + entry-conditioned error-storage UTF-8 across `take_failure`, the
native-stop branch, every iteration of `nbe.diagnostic.exception` (including `ty_value`,
`quote`, `export_level`, `instantiate_levels`, `subst_many`, `exact_vars`, `lookup`,
`binder_failure`, and `source_binder`), and both `error.ErrorDiagnostic.attach` sites,
parameterized over HostRef's signed `EngineQuoteWorkerPhysRunSpec` and
`EngineTyValueWorkerPhysRunSpec` (frame §4.1, plan §4 row 4).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Check.ModuleCodec
open Layered.Nbe.Physical Layered.Session
open Layered.Stateful Layered.Stateful.EvalPollSim

namespace Layered.Stateful

/-! ### 1. Shared postcondition algebra (`WorkerVerdictPost`) -/

/-- Shared worker physical run postcondition across diagnostic verdict steps:
combines `WorkerEnginePhysRunPost` (`EnginePhysRunPost`, interner-free `WorkerEngineNamesOK`
implication, `EvalTransferWF en'`, `NamesKey.of en' = NamesKey.of en`) with exact preservation
of the string arena (`en'.t.scope.strs = en.t.scope.strs`). -/
abbrev WorkerVerdictPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  WorkerEnginePhysRunPost rows en en' ∧ en'.t.scope.strs = en.t.scope.strs

private theorem workerNames_to_engineNames {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hE : EngineNamesOK rows en) (hW : WorkerEngineNamesOK rows en') (henv : en'.env = en.env) :
    EngineNamesOK rows en' where
  tNames       := hW.tNames
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := henv ▸ hE.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem WorkerVerdictPost.refl {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) :
    WorkerVerdictPost rows en en :=
  ⟨⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩

private theorem WorkerVerdictPost.trans {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : WorkerVerdictPost rows a b) (h2 : WorkerVerdictPost rows b c) :
    WorkerVerdictPost rows a c :=
  ⟨⟨⟨h2.1.1.1, h1.1.1.2.1.trans h2.1.1.2.1,
     h2.1.1.2.2.1.trans h1.1.1.2.2.1, h2.1.1.2.2.2.1.trans h1.1.1.2.2.2.1,
     fun hE => h2.1.1.2.2.2.2 (h1.1.1.2.2.2.2 hE)⟩,
    fun hW => h2.1.2.1 (h1.1.2.1 hW),
    h2.1.2.2.1,
    h2.1.2.2.2.trans h1.1.2.2.2⟩,
   h2.2.trans h1.2⟩

/-- Name-blind half of `WorkerVerdictPost` (for `diagnostic_term`/`build_diagnostic`/`exception`,
where names preservation is additionally conditioned on `DiagExprProjIn`/`DiagKindNamesOK`/`FailureNamesOK`
carried by the diagnostic argument). -/
private abbrev WorkerVerdictCorePost (en en' : nbe.Engine) : Prop :=
  EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    en'.env = en.env ∧ en'.context = en.context ∧
    EvalTransferWF en' ∧ NamesKey.of en' = NamesKey.of en ∧
    en'.t.scope.strs = en.t.scope.strs

private theorem WorkerVerdictCorePost.refl {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) :
    WorkerVerdictCorePost en en :=
  ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, rfl, hwf, rfl, rfl⟩

private theorem WorkerVerdictCorePost.trans {a b c : nbe.Engine}
    (h1 : WorkerVerdictCorePost a b) (h2 : WorkerVerdictCorePost b c) :
    WorkerVerdictCorePost a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem WorkerVerdictPost.core {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : WorkerVerdictCorePost en en' :=
  ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

private theorem WorkerVerdictCorePost.toVerdictPost {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} (hc : WorkerVerdictCorePost en en')
    (hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') :
    WorkerVerdictPost rows en en' :=
  ⟨⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
     fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) hc.2.2.1⟩,
    hW, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩, hc.2.2.2.2.2.2⟩

private theorem WorkerVerdictCorePost.termLenLe {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictCorePost en en') :
    termLen en.t.scope ≤ termLen en'.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store h.1.terms.store.terms.store h.2.1

private theorem WorkerVerdictPost.wf {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : EvalTransferWF en' := h.1.2.2.1

private theorem WorkerVerdictPost.phys {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : EngineTermsPhysOK en' := h.1.1.1

private theorem WorkerVerdictPost.prefix {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : TermsPrefix en.t en'.t := h.1.1.2.1

private theorem WorkerVerdictPost.envEq {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : en'.env = en.env := h.1.1.2.2.1

private theorem WorkerVerdictPost.termStrings {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (h : WorkerVerdictPost rows en en') : TermStringsUtf8 en.t → TermStringsUtf8 en'.t :=
  fun valid => by simpa only [TermStringsUtf8, h.2] using valid

private theorem WorkerVerdictPost.termLenLe {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictPost rows en en') :
    termLen en.t.scope ≤ termLen en'.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store h.phys.terms.store.terms.store h.prefix

private theorem WorkerVerdictPost.levelLenLe {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictPost rows en en') :
    arenaLen en.t.u.levels ≤ arenaLen en'.t.u.levels := by
  have hl := h.prefix.levels.length_le
  rwa [arenaVals_length hp.terms.levels.mem, arenaVals_length h.phys.terms.levels.mem] at hl

private theorem workerNames_withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms} (hW : WorkerEngineNamesOK rows en) (htn : TermNamesIn t' en.env.names) :
    WorkerEngineNamesOK rows { en with t := t' } where
  tNames       := htn
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem workerNames_withFailure {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {of : Option nbe.Failure} (hW : WorkerEngineNamesOK rows en)
    (hf : ∀ f, of = some f → FailureNamesOK f en.env.names) :
    WorkerEngineNamesOK rows { en with failure := of } where
  tNames       := hW.tNames
  storeNames   := hW.storeNames
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hf

private theorem WorkerVerdictPost.withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {t' : term.Terms}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (ht' : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hmap : MapKeep en.t t') (hstrs : t'.scope.strs = en.t.scope.strs)
    (htNames : WorkerEngineNamesOK rows en → TermNamesIn t' en.env.names) :
    WorkerVerdictPost rows en { en with t := t' } := by
  have hwf' : EvalTransferWF { en with t := t' } := {
    storeWF := ht'.store.terms.store
    termLevelsWF := ht'.levels.mem
    termLevelMapFlat := fun fm hfm => hwf.termLevelMapFlat fm (hmap.symm.trans hfm)
    hintHeadsFlat := fun fm hfm => by
      change t'.scope.hints.heads.base.flat = some fm at hfm
      rw [ht'.store.hints.headsFlat] at hfm; cases hfm
    hintPrevFlat := fun fm hfm => by
      change t'.scope.hints.previous.base.flat = some fm at hfm
      rw [ht'.store.hints.prevFlat] at hfm; cases hfm
    namesWF := hwf.namesWF
    declsFlat := hwf.declsFlat
    nameMapFlat := hwf.nameMapFlat
    storeLevelsWF := hwf.storeLevelsWF
    storeLevelMapFlat := hwf.storeLevelMapFlat
  }
  have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with t := t' } :=
    fun h => workerNames_withTerms h (htNames h)
  exact ⟨⟨⟨hp.withTerms ht' hpre, hpre, rfl, rfl,
           fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
          hW, hwf', rfl⟩, hstrs⟩

private theorem applyQuoteSpec {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail}
    {q rest : Cursor pureSignature}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Twin.Body.Kernel.nbe.Engine.quote en v).entry q = .ok ((res, en'), rest)) :
    WorkerVerdictPost rows en en' ∧
      (∀ e, res = .Ok e → e.val < termLen en'.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ hrun
  have hlegUsed : AllReplies (LegalReply pureClosures own) used :=
    fun r hr => hleg r (List.mem_append_left _ hr)
  have hlegRest : AllReplies (LegalReply pureClosures own) rest :=
    fun r hr => hleg r (List.mem_append_right _ hr)
  obtain ⟨hpost, hstrs, hbound⟩ := hQuote hwf hp hlegUsed (body_truncate _ hrun)
  exact ⟨⟨hpost, hstrs⟩, hbound, hlegRest⟩

private theorem applyTyValueSpec {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {ty : nbe.Ty} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hTyValue : EngineTyValueWorkerPhysRunSpec)
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry q = .ok ((res, en'), rest)) :
    WorkerVerdictPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, rfl⟩ := body_prefix _ _ hrun
  have hlegUsed : AllReplies (LegalReply pureClosures own) used :=
    fun r hr => hleg r (List.mem_append_left _ hr)
  have hlegRest : AllReplies (LegalReply pureClosures own) rest :=
    fun r hr => hleg r (List.mem_append_right _ hr)
  obtain ⟨hpost, htEq, _⟩ := hTyValue hwf hp hlegUsed (body_truncate _ hrun)
  exact ⟨⟨hpost, by rw [htEq]⟩, hlegRest⟩

/-! ### 2. Exact `scope.strs` preservation for non-`Str` node writes, `instantiate_levels`, and `subst_many` -/

private theorem recordFree_strs {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.strs = s.strs :=
  (record_free_bound_arenas call).2.2.2.2.2.1

private theorem freeVariable_strs {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

set_option maxHeartbeats 4000000 in
-- `try_push_inline` branches on every `expr_ast.Node` constructor; only `.Str` can write `strs`.
private theorem tryPushInline_strs_of_ne {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {r : Option (Option U32) × scope_backend.Storage}
    (hne : ∀ str, node ≠ .Str str)
    (call : s.try_push_inline node leaf = .ok r) : r.2.strs = s.strs := by
  cases node with
  | Str str => exact (hne str rfl).elim
  | _ =>
    unfold scope_backend.Storage.try_push_inline at call
    simp only [alloc.sync.Arc.clone, lift, bind_ok] at call
    wind_using call [recordFree_strs, storage_push_binary_inline_strs]
    all_goals
      cases Result.ok_injective call
      first | rfl | assumption

private theorem storage_node_strs_eq {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf useHints : Bool} {r : Option U32 × scope_backend.Storage}
    (hne : ∀ str, node ≠ .Str str)
    (call : s.node node leaf useHints = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.node at call
  split at call
  · exact freeVariable_strs call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        cases Result.ok_injective call
        split at foundAt
        · obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
          obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
          cases hit with
          | none => cases Result.ok_injective foundAt
          | some _ => cases Sum.inr.inj (Result.ok_injective foundAt); rfl
        · cases Result.ok_injective foundAt
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        have hInl : inline.strs = s.strs := tryPushInline_strs_of_ne hne inlineAt
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        have hSel : match selected with
            | .inl (st, _) => st.strs = s.strs
            | .inr (_, st) => st.strs = s.strs := by
          cases inlineResult with
          | none =>
            obtain ⟨⟨slowRes, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
            have hSlow : slow.strs = s.strs :=
              (storage_push_node_slow_strs hne slowAt).trans hInl
            cases slowRes <;> (cases Result.ok_injective selectedAt; exact hSlow)
          | some res =>
            cases res <;> (cases Result.ok_injective selectedAt; exact hInl)
        cases selected with
        | inr p =>
          cases Result.ok_injective call
          exact hSel
        | inl p =>
          obtain ⟨st, idx⟩ := p
          dsimp only at hSel call
          split at call
          · simp only [lift, bind_ok] at call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            exact hSel
          · cases Result.ok_injective call
            exact hSel
    · simp only [okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call
      rfl

private theorem terms_node_strs_eq {t t' : term.Terms} {node : expr_ast.Node} {e : U32}
    (hne : ∀ str, node ≠ .Str str)
    (call : t.node node = .ok (e, t')) : t'.scope.strs = t.scope.strs := by
  unfold term.Terms.node scope_backend.Storage.construct at call
  obtain ⟨⟨key, scope⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  obtain ⟨ready, _, made⟩ := bind_eq_ok made
  cases ready with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    cases Result.ok_injective made
    rfl
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨_, _, made⟩ := bind_eq_ok made
    exact storage_node_strs_eq hne made

private theorem terms_subst_level_scope_eq {t t' : term.Terms} {l r : U32} {ps us : Slice U32}
    (call : t.subst_level l ps us = .ok (r, t')) : t'.scope = t.scope := by
  unfold term.Terms.subst_level at call
  unwind call
  all_goals (cases Result.ok_injective call; rfl)

private theorem terms_subst_levels_loop_scope_eq (ps us : Slice U32) :
    ∀ it t keys out, term.Terms.instantiate_levels.subst_levels_loop ps us it t keys = .ok out →
      out.1.scope = t.scope := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih it t keys out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; rfl
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (ih next t' v' out call).trans (terms_subst_level_scope_eq sub)

private theorem terms_subst_levels_scope_eq {t t' : term.Terms} {ls ps us : Slice U32}
    {ua : expr_ast.universe_args.UniverseArgs}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = .ok (ua, t')) :
    t'.scope = t.scope := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨tMid, keys⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  have hgoal : tMid.scope = t.scope :=
    terms_subst_levels_loop_scope_eq ps us iter t _ (tMid, keys) loop
  cases Result.ok_injective call
  exact hgoal

private theorem instantiateGo_strs_eq (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × std.collections.hash.map.HashMap U32 U32
        rustc_hash.FxBuildHasher alloc.alloc.Global),
      term.Terms.instantiate_levels.go t e ps us cache = .ok out →
        out.2.1.scope.strs = t.scope.strs := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨b, _, call⟩ := bind_eq_ok call
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call; rfl
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨o, _, call⟩ := bind_eq_ok call
    cases o with
    | some r => cases Result.ok_injective call; rfl
    | none =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨nv, _, call⟩ := bind_eq_ok call
      obtain ⟨s2, hs2, call⟩ := bind_eq_ok call
      have hS2 : match s2 with
          | .inl (t2, _, nd) => t2.scope.strs = t.scope.strs ∧ ∀ str, nd ≠ .Str str
          | .inr (_, t2, _) => t2.scope.strs = t.scope.strs := by
        cases nv with
        | «Sort» l =>
          obtain ⟨⟨_, t1⟩, hsub, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨congrArg scope_backend.Storage.strs (terms_subst_level_scope_eq hsub),
            fun _ h => by cases h⟩
        | Const n empty =>
          obtain ⟨⟨t1, ls⟩, hls, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          have ht1 : t1.scope.strs = t.scope.strs := by
            cases empty with
            | true =>
              simp only [↓reduceIte] at hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              cases Result.ok_injective hls; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              obtain ⟨_, _, hls⟩ := bind_eq_ok hls
              obtain ⟨⟨_, t2⟩, hsub, hls⟩ := bind_eq_ok hls
              cases Result.ok_injective hls
              exact congrArg scope_backend.Storage.strs (terms_subst_levels_scope_eq hsub)
          exact ⟨ht1, fun _ h => by cases h⟩
        | App a b1 =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t1 b1 c1 _ h2).trans (ih t a cache _ h1), fun _ h => by cases h⟩
        | Lam a b1 =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t1 b1 c1 _ h2).trans (ih t a cache _ h1), fun _ h => by cases h⟩
        | Pi a b1 =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t1 b1 c1 _ h2).trans (ih t a cache _ h1), fun _ h => by cases h⟩
        | Let a b1 c =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t2, c2⟩, h2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, t3, c3⟩, h3, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨(ih t2 c c2 _ h3).trans ((ih t1 b1 c1 _ h2).trans (ih t a cache _ h1)),
            fun _ h => by cases h⟩
        | Proj n i a =>
          obtain ⟨⟨_, t1, c1⟩, h1, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact ⟨ih t a cache _ h1, fun _ h => by cases h⟩
        | _ =>
          cases Result.ok_injective hs2
          rfl
      cases s2 with
      | inr p =>
        cases Result.ok_injective call
        exact hS2
      | inl p =>
        obtain ⟨t2, cache1, nd⟩ := p
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨b1, _, call⟩ := bind_eq_ok call
        cases b1 with
        | true =>
          simp only [↓reduceIte] at call
          obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact hS2.1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨⟨_, t3⟩, hnode, call⟩ := bind_eq_ok call
          obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact (terms_node_strs_eq hS2.2 hnode).trans hS2.1

private theorem terms_instantiate_levels_strs_eq {t t' : term.Terms} {e r : U32}
    {ps us : Slice U32} (call : t.instantiate_levels e ps us = .ok (r, t')) :
    t'.scope.strs = t.scope.strs := by
  unfold term.Terms.instantiate_levels at call
  have go' {t₀ : term.Terms} {e' : U32} {cache} {out}
      (h : term.Terms.instantiate_levels.go t₀ e' ps us cache = .ok out) :
      out.2.1.scope.strs = t₀.scope.strs := instantiateGo_strs_eq ps us t₀ e' cache out h
  wind_using call [go']
  all_goals
    subst_pairs
    try cases Result.ok_injective call
    first | rfl | assumption | (obtain ⟨⟨_, _, _⟩, hgo, call⟩ := bind_eq_ok call; cases Result.ok_injective call; exact go' hgo)

private theorem boundCandidates_strs (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (idx : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph idx hi = .ok out →
      match out with | .inl _ => True | .inr (_, st) => st.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out call
  unwind call
  all_goals first | exact ih _ _ call | (cases Result.ok_injective call; first | trivial | rfl)

private theorem boundLoop_strs (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32) :
    ∀ next out, scope_backend.Storage.intern_bound_loop0 next s i hash tag = .ok out →
      out.2.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next out call
  have cand {iter o ph idx hi}
      (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph idx hi = .ok o) :=
    boundCandidates_strs s i hash tag ph idx hi iter o h
  have slow {o : Option U32 × scope_backend.Storage}
      (h : s.push_node_slow (.Bound i) false = .ok o) : o.2.strs = s.strs :=
    storage_push_node_slow_strs (fun _ h => by cases h) h
  cases next <;> dsimp only at call <;> unwind call using [cand, slow]
  all_goals first
    | exact ih _ _ call
    | (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

private theorem internBound_strs {s : scope_backend.Storage} {i : U32}
    {out : Option U32 × scope_backend.Storage} (call : s.intern_bound i = .ok out) :
    out.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_bound at call
  unwind call
  exact boundLoop_strs s i _ _ _ _ call

private theorem binaryCandidates_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32)
    (ib : Bool) (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = .ok out →
      match out with | .inl _ => True | .inr (_, st) => st.strs = s.strs := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out call
  unwind call
  all_goals first | exact ih _ _ call | (cases Result.ok_injective call; first | trivial | rfl)

private def BinaryLoopStrsEq (s : scope_backend.Storage) :
    (Option U32 × scope_backend.Storage) ⊕ (U32 × scope_backend.Storage) → Prop
  | .inl (_, st) => st.strs = s.strs
  | .inr (_, st) => st.strs = s.strs

private theorem binaryLoop_strs (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (base : Bool)
    (isBin : kind = .App ∨ kind = .Lam ∨ kind = .Pi) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag base next =
      .ok out → BinaryLoopStrsEq s out := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out call
  obtain ⟨step, stepAt, call⟩ := bind_eq_ok call
  cases next with
  | none =>
    obtain ⟨picked, pickedAt, stepAt⟩ := bind_eq_ok stepAt
    cases picked with
    | inr found =>
      cases Result.ok_injective stepAt
      cases Result.ok_injective call
      split at pickedAt
      · obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
        split at pickedAt
        · cases Result.ok_injective pickedAt
        · simp only [lift, bind_ok] at pickedAt
          obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
          obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
          obtain ⟨hit, scanned, pickedAt⟩ := bind_eq_ok pickedAt
          cases hit with
          | inl _ => cases Result.ok_injective pickedAt
          | inr returned =>
            obtain ⟨_, _⟩ := returned
            cases Result.ok_injective pickedAt
            exact binaryCandidates_strs s kind binder tw a b len hash tag base _ _ _ _ _ scanned
      · cases Result.ok_injective pickedAt
    | inl kind' =>
      have sameKind : kind' = kind := by
        unwind pickedAt
        all_goals first | (cases Result.ok_injective pickedAt; rfl) | cases Result.ok_injective pickedAt
      subst kind'
      obtain ⟨⟨inline, store⟩, inlineAt, stepAt⟩ := bind_eq_ok stepAt
      have hInl : store.strs = s.strs := storage_push_binary_inline_strs inlineAt
      obtain ⟨selected, selectedAt, stepAt⟩ := bind_eq_ok stepAt
      have hSel : match selected with | .inl (st, _) => st.strs = s.strs | .inr (_, st) => st.strs = s.strs := by
        cases inline with
        | none =>
          obtain ⟨built, builtAt, selectedAt⟩ := bind_eq_ok selectedAt
          obtain ⟨⟨key, next⟩, appended, selectedAt⟩ := bind_eq_ok selectedAt
          have noStr : ∀ str, built ≠ .Str str := by
            rcases isBin with rfl | rfl | rfl <;> cases Result.ok_injective builtAt <;> intro _ h <;> cases h
          have hSlow : next.strs = s.strs := (storage_push_node_slow_strs noStr appended).trans hInl
          cases key <;> (cases Result.ok_injective selectedAt; exact hSlow)
        | some res =>
          cases res <;> (cases Result.ok_injective selectedAt; exact hInl)
      obtain ⟨written, writtenAt, stepAt⟩ := bind_eq_ok stepAt
      cases selected with
      | inr p =>
        cases Result.ok_injective writtenAt
        cases Result.ok_injective stepAt
        cases Result.ok_injective call
        exact hSel
      | inl p =>
        obtain ⟨st, _⟩ := p
        obtain ⟨_, _, writtenAt⟩ := bind_eq_ok writtenAt
        cases Result.ok_injective writtenAt
        cases Result.ok_injective stepAt
        cases Result.ok_injective call
        exact hSel
  | some idx =>
    unwind stepAt
    all_goals
      cases Result.ok_injective stepAt
      first | exact ih _ _ call | (cases Result.ok_injective call; rfl)

private theorem internBinary_strs {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {out : Option U32 × scope_backend.Storage}
    (isBin : kind = .App ∨ kind = .Lam ∨ kind = .Pi)
    (call : s.intern_binary kind binder tw a b = .ok out) : out.2.strs = s.strs := by
  unfold scope_backend.Storage.intern_binary at call
  simp only [lift, bind_ok] at call
  obtain ⟨len, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; rfl
  · split at call
    · cases Result.ok_injective call; rfl
    · iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨res, hloop, call⟩ := bind_eq_ok call
      have h := binaryLoop_strs s kind binder tw a b len _ _ _ isBin _ res hloop
      cases res <;> (subst_pairs; cases Result.ok_injective call; exact h)

private theorem storageIntern_strs {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = .ok out) :
    out.2.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
  cases shape with
  | Bound i => exact internBound_strs call
  | Rigid _ =>
    unwind call
    all_goals (cases Result.ok_injective call; rfl)
  | App a b => exact internBinary_strs (.inl rfl) call
  | Bind lambda a b =>
    cases lambda with
    | false => exact internBinary_strs (.inr (.inr rfl)) call
    | true => exact internBinary_strs (.inr (.inl rfl)) call
  | Let a v b =>
    simp only [scope_backend.make_node, bind_ok] at call
    exact storage_node_strs_eq (fun _ h => by cases h) call
  | Proj n i a =>
    simp only [scope_backend.make_node, bind_ok] at call
    exact storage_node_strs_eq (fun _ h => by cases h) call

private theorem saveBlock_strs {s s' : scope_backend.Storage} {e d r : U32}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at call
  unwind call
  all_goals (cases Result.ok_injective call; rfl)

private theorem saveSubst_strs {s s' : scope_backend.Storage} {e v d r : U32}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = .ok s') :
    s'.strs = s.strs := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at call
  unwind call
  all_goals (cases Result.ok_injective call; rfl)

private theorem setArgs_strs {s s' : scope_backend.Storage} {vs : alloc.vec.Vec U32}
    (call : s.set_arguments vs = .ok s') : s'.strs = s.strs := by
  unfold scope_backend.Storage.set_arguments at call
  unwind call
  all_goals (cases Result.ok_injective call; rfl)

private theorem shift_strs (amount : U32) :
    ∀ (s : scope_backend.Storage) (e cutoff : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount =
        .ok out → out.2.strs = s.strs := by
  partial_induct verified_scope_engine.shift
  intro shift ih s e cutoff out call
  unwind call using [storageIntern_strs]
  all_goals steps_with (ih _ _ _ _)
  all_goals
    try have := storageIntern_strs call
    subst_pairs
    try cases Result.ok_injective call
    first | rfl | (simp_all)

private theorem shift_strs' {s : scope_backend.Storage} {e cutoff amount : U32}
    {out : Option U32 × scope_backend.Storage}
    (call : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e cutoff amount = .ok out) : out.2.strs = s.strs :=
  shift_strs amount s e cutoff out call

private theorem block_strs :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d =
        .ok out → out.2.strs = s.strs := by
  partial_induct verified_scope_engine.block
  intro block ih s e d out call
  unwind call using [storageIntern_strs, shift_strs', saveBlock_strs]
  all_goals steps_with (ih _ _ _ _)
  all_goals
    try have := storageIntern_strs call
    subst_pairs
    try cases Result.ok_injective call
    first | rfl | (simp_all)

private theorem subst_strs (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d =
        .ok out → out.2.strs = s.strs := by
  partial_induct verified_scope_engine.subst
  intro substOne ih s e d out call
  unwind call using [storageIntern_strs, shift_strs', saveSubst_strs]
  all_goals steps_with (ih _ _ _ _)
  all_goals
    try have := storageIntern_strs call
    subst_pairs
    try cases Result.ok_injective call
    first | rfl | (simp_all)

private theorem terms_subst_many_strs_u_eq {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (call : t.subst_many e vs = .ok (r, t')) :
    t'.scope.strs = t.scope.strs ∧ t'.u = t.u := by
  unfold term.Terms.subst_many term.scope_adapter.many at call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    unfold term.scope_adapter.single at call
    obtain ⟨⟨_, sc⟩, hstep, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨subst_strs _ _ _ _ _ hstep, rfl⟩
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, sc⟩, hmany, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨?_, rfl⟩
    unfold scope_backend.Storage.many at hmany
    wind_using hmany [setArgs_strs]
    all_goals
      try have := subst_strs _ _ _ _ _ hmany
      try have := block_strs _ _ _ _ hmany
      subst_pairs
      try cases Result.ok_injective hmany
      first | rfl | (simp_all)

/-! ### 3. Pure-lift engine frames for diagnostic operations -/

private theorem toFixed {en : nbe.Engine} (hp : EngineTermsPhysOK en) :
    KeepsPhys.keeps en.t en :=
  ⟨rfl, hp.storeTerms, hp.locals, hp.frozen.1, hp.frozen.2, hp.failureExpr⟩

private theorem fromFixed {en en' : nbe.Engine} (hp : EngineTermsPhysOK en)
    (hk : KeepsPhys.keeps en.t en') : EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t :=
  ⟨EngineTermsPhysOK.of_keeps hp.terms hk, by rw [hk.1]; exact Layered.Check.TermsPrefix.refl _⟩

private theorem evalTransferWF_of_same_arenas {en en' : nbe.Engine}
    (hwf : EvalTransferWF en)
    (ht : en'.t = en.t) (henv : en'.env = en.env) (hu : en'.s.u = en.s.u) :
    EvalTransferWF en' where
  storeWF := ht ▸ hwf.storeWF
  termLevelsWF := ht ▸ hwf.termLevelsWF
  termLevelMapFlat := ht ▸ hwf.termLevelMapFlat
  hintHeadsFlat := ht ▸ hwf.hintHeadsFlat
  hintPrevFlat := ht ▸ hwf.hintPrevFlat
  namesWF := henv ▸ hwf.namesWF
  declsFlat := henv ▸ hwf.declsFlat
  nameMapFlat := henv ▸ hwf.nameMapFlat
  storeLevelsWF := hu ▸ hwf.storeLevelsWF
  storeLevelMapFlat := hu ▸ hwf.storeLevelMapFlat

private theorem restoreDiagnostic_workerPost {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') :
    WorkerVerdictPost rows en en' ∧ en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  refine ⟨⟨⟨⟨⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩,
            Layered.Check.TermsPrefix.refl _, rfl, rfl,
            fun hE => workerNames_to_engineNames hE
              ⟨hE.tNames, hE.storeNames, hE.envRows, hE.envNames,
               Layered.Stateful.NameKeysOK.flush hE.keys, hE.known, hE.ctxNames, hE.params, hE.failureNames⟩ rfl⟩,
           fun hW => ⟨hW.tNames, hW.storeNames, hW.envRows, hW.envNames, hW.keys, hW.known,
             hW.ctxNames, hW.params, hW.failureNames⟩,
           evalTransferWF_of_same_arenas hwf rfl rfl rfl, rfl⟩, rfl⟩, rfl⟩

private theorem takeFailure_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {f : nbe.Failure}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.take_failure en = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t ∧
      FailureExprPhysOK f out.t.scope ∧
      (WorkerEngineNamesOK rows en → FailureNamesOK f out.env.names) := by
  unfold nbe.Engine.take_failure at h
  cases hf : en.failure with
  | none => simp [core.option.Option.take, core.option.Option.expect, hf] at h
  | some pending =>
    simp [core.option.Option.take, core.option.Option.expect, hf] at h
    obtain ⟨rfl, rfl⟩ := h
    have hp' : EngineTermsPhysOK { en with failure := none } :=
      ⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, fun _ impossible => by cases impossible⟩
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := none }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := none } :=
      fun h => workerNames_withFailure h (fun _ impossible => by cases impossible)
    exact ⟨⟨⟨⟨hp', Layered.Check.TermsPrefix.refl _, rfl, rfl,
              fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩,
      rfl, hp.failureExpr _ hf, fun h => h.failureNames _ hf⟩

private theorem failureNames_of_str {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {msg : Str} {f : nbe.Failure}
    (h : nbe.Failure.Insts.CoreConvertFromShared0Str.from msg = .ok f) :
    FailureNamesOK f names := by
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact trivial

private theorem fail_str_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.fail
      (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str) en msg = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have hk := nbe.Engine.fail.phys_kept en.t _ _ _ _ h hp.terms (toFixed hp)
    (fun _ hf => failure_str_fact en.t hf)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  unfold nbe.Engine.fail at h
  obtain ⟨pending, hpending, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change nbe.Failure.Insts.CoreConvertFromShared0Str.from msg = .ok pending at hpending
  have hfn : FailureNamesOK pending en.env.names := failureNames_of_str hpending
  have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some pending }) hwf rfl rfl rfl
  have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some pending } :=
    fun h => workerNames_withFailure h (fun _ hf => by cases Option.some.inj hf; exact hfn)
  exact ⟨⟨⟨⟨hp', hpre, rfl, rfl,
            fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
           hW, hwf', rfl⟩, rfl⟩, rfl⟩

private theorem lookup_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {ei : nbe.EnvId} {i : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.lookup en ei i = .ok (r, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  obtain ⟨hp', hpre⟩ := fromFixed hp
    (nbe.Engine.lookup.phys_kept en.t _ _ _ _ h hp.terms (toFixed hp)).2
  unfold nbe.Engine.lookup at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨val, _, h⟩ := bind_eq_ok h
  cases val with
  | Ok _ =>
    cases Result.ok_injective h
    exact ⟨WorkerVerdictPost.refl hwf hp, rfl⟩
  | Err err =>
    obtain ⟨⟨_, next⟩, fail, h⟩ := bind_eq_ok h
    unfold nbe.Engine.fail_lookup at fail
    obtain ⟨f, convert, fail⟩ := bind_eq_ok fail
    cases Result.ok_injective fail
    cases Result.ok_injective h
    have hfn : FailureNamesOK f en.env.names := by
      unfold nbe.LookupErr.into_failure at convert
      cases err <;>
        (change nbe.Failure.Insts.CoreConvertFromShared0Str.from _ = .ok f at convert
         unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at convert
         obtain ⟨_, _, convert⟩ := bind_eq_ok convert
         cases Result.ok_injective convert
         trivial)
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some f }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some f } :=
      fun h => workerNames_withFailure h (fun _ hf => by cases Option.some.inj hf; exact hfn)
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl,
              fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩

private theorem exactVarsLoop_arenas (self : nbe.Engine) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i4 : U32)
    (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o2 : Option U32) (b4 : Bool)
    (o3 : Option nbe.Failure) (e : U32) :
    ∀ todo store out, nbe.Engine.exact_vars_loop0 self todo t ev c store v v1 v2 t1 t2 v3 i b k o b1
      n o1 i1 i2 i3 b2 a b3 i4 v4 o2 b4 o3 e = .ok out →
      out.vals = store.vals ∧ out.u = store.u := by
  partial_induct nbe.Engine.exact_vars_loop0
  intro loop ih todo store out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)
    | (have tail := ih _ _ _ h; exact tail)

private theorem exactVars_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {e : U32}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.exact_vars en e = .ok out) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have hk := nbe.Engine.exact_vars.phys_kept en.t _ _ _ h hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk
  unfold nbe.Engine.exact_vars at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ⟨WorkerVerdictPost.refl hwf hp, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨next, call, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hvals, hu⟩ := exactVarsLoop_arenas _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ call
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with s := next }) hwf rfl rfl hu
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with s := next } := fun h =>
      { tNames := h.tNames
        storeNames := ⟨hu ▸ h.storeNames.lvlNames, hvals ▸ h.storeNames.valNames⟩
        envRows := h.envRows, envNames := h.envNames, keys := h.keys,
        known := h.known, ctxNames := h.ctxNames, params := h.params,
        failureNames := h.failureNames }
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl,
              fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩

private theorem binderFailure_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {dom : nbe.V} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have hk := nbe.diagnostic.Engine.binder_failure.phys_kept en.t _ _ _ h hp.terms (toFixed hp)
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  unfold nbe.diagnostic.Engine.binder_failure at h
  simp only [nbe.diagnostic.Engine.diagnostic_state, bind_ok, core.option.Option.as_mut] at h
  rcases hf : en.failure with _ | pending
  · rw [hf] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := none }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := none } :=
      fun h => workerNames_withFailure h (fun _ impossible => by cases impossible)
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩
  · rw [hf] at h
    simp only [bind_ok] at h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    try dsimp only at h
    cases pending with
    | Error err =>
      try dsimp only at h
      cases Result.ok_injective h
      have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some (.Error err) }) hwf rfl rfl rfl
      have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some (.Error err) } :=
        fun h => workerNames_withFailure h (fun _ hf' => by cases Option.some.inj hf'; exact h.failureNames _ hf)
      exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
               hW, hwf', rfl⟩, rfl⟩, rfl⟩
    | Diagnostic d =>
      obtain ⟨v, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hwf' := evalTransferWF_of_same_arenas
        (en' := { en with failure := some (.Diagnostic { d with binders := v }) }) hwf rfl rfl rfl
      have hW : WorkerEngineNamesOK rows en →
          WorkerEngineNamesOK rows { en with failure := some (.Diagnostic { d with binders := v }) } :=
        fun h => workerNames_withFailure h (fun _ hf' => by
          cases Option.some.inj hf'
          change DiagKindNamesOK d.kind en.env.names
          exact h.failureNames _ hf)
      exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
               hW, hwf', rfl⟩, rfl⟩, rfl⟩

private theorem sourceBinder_workerPost {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {e : U32} {f : nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.Engine.source_binder en e = .ok (f, out)) :
    WorkerVerdictPost rows en out ∧ out.t = en.t := by
  have hk := nbe.diagnostic.Engine.source_binder.phys_kept en.t _ _ _ h hp.terms (toFixed hp) he
  obtain ⟨hp', hpre⟩ := fromFixed hp hk.2
  unfold nbe.diagnostic.Engine.source_binder at h
  simp only [core.option.Option.as_mut] at h
  rcases hf : en.failure with _ | pending
  · rw [hf] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := none }) hwf rfl rfl rfl
    have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := none } :=
      fun h => workerNames_withFailure h (fun _ impossible => by cases impossible)
    exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
             hW, hwf', rfl⟩, rfl⟩, rfl⟩
  · rw [hf] at h
    simp only [bind_ok] at h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    try dsimp only at h
    cases pending with
    | Error err =>
      try dsimp only at h
      cases Result.ok_injective h
      have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some (.Error err) }) hwf rfl rfl rfl
      have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some (.Error err) } :=
        fun h => workerNames_withFailure h (fun _ hf' => by cases Option.some.inj hf'; exact h.failureNames _ hf)
      exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
               hW, hwf', rfl⟩, rfl⟩, rfl⟩
    | Diagnostic d =>
      try dsimp only at h
      split at h
      · simp only [lift, bind_ok] at h
        obtain ⟨⟨⟨ds, vv, oo⟩, back⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hwf' := evalTransferWF_of_same_arenas
          (en' := { en with failure := some (.Diagnostic { d with binders := back (ds, vv, some e) }) })
          hwf rfl rfl rfl
        have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows
            { en with failure := some (.Diagnostic { d with binders := back (ds, vv, some e) }) } :=
          fun h => workerNames_withFailure h (fun _ hf' => by
            cases Option.some.inj hf'
            change DiagKindNamesOK d.kind en.env.names
            exact h.failureNames _ hf)
        exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
                 hW, hwf', rfl⟩, rfl⟩, rfl⟩
      · cases Result.ok_injective h
        have hwf' := evalTransferWF_of_same_arenas (en' := { en with failure := some (.Diagnostic d) }) hwf rfl rfl rfl
        have hW : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows { en with failure := some (.Diagnostic d) } :=
          fun h => workerNames_withFailure h (fun _ hf' => by cases Option.some.inj hf'; exact h.failureNames _ hf)
        exact ⟨⟨⟨⟨hp', hpre, rfl, rfl, fun hE => workerNames_to_engineNames hE (hW (EvalPollSim.EngineNamesOK.toWorker hE)) rfl⟩,
                 hW, hwf', rfl⟩, rfl⟩, rfl⟩

/-! ### 4. `export_level` and `diagnostic_expr_loop0_loop0` physical run frames -/

private theorem exportLevel_workerPost_src (rows : U32 → Option env.Decl) :
    ∀ (en : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level en l = .ok out →
      EvalTransferWF en → EngineTermsPhysOK en →
      WorkerVerdictPost rows en out.2 ∧ out.1.val < arenaLen out.2.t.u.levels ∧
        out.2.t.scope = en.t.scope := by
  partial_induct nbe.Engine.export_level
  intro loop ih en l out h hwf hp
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  have hcell : arenaCell en.s.u.levels l.val = some u := by
    simp only [lift] at hi
    cases Result.ok_injective hi
    have := arenaCell_of_index (a := en.s.u.levels) (α := level_ast.Univ) hu
    rwa [cast_usize_val] at this
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨WorkerVerdictPost.withTerms hwf hp ht' hpre (terms_level_mapKeep arcGetMutLaw hl)
      (by rw [hsc]) (fun hW => htn _ hW.tNames trivial), hb, hsc⟩
  | Param p =>
    obtain ⟨⟨i1, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨WorkerVerdictPost.withTerms hwf hp ht' hpre (terms_level_mapKeep arcGetMutLaw hl)
      (by rw [hsc]) (fun hW => htn _ hW.tNames (hW.storeNames.lvlNames _ _ hcell)), hb, hsc⟩
  | Succ a =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, _, hsc1⟩ := ih en a (i1, en1) h1 hwf hp
    obtain ⟨⟨i2, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp1.phys.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨hp1.trans (WorkerVerdictPost.withTerms hp1.wf hp1.phys ht' hpre
      (terms_level_mapKeep arcGetMutLaw hl) (by rw [hsc])
      (fun hW => htn _ hW.tNames trivial)), hb, hsc.trans hsc1⟩
  | Max a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, _, hsc1⟩ := ih en a (i1, en1) h1 hwf hp
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hp2, _, hsc2⟩ := ih en1 b (i2, en2) h2 hp1.wf hp1.phys
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp2.phys.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨(hp1.trans hp2).trans (WorkerVerdictPost.withTerms hp2.wf hp2.phys ht' hpre
      (terms_level_mapKeep arcGetMutLaw hl) (by rw [hsc])
      (fun hW => htn _ hW.tNames trivial)), hb, hsc.trans (hsc2.trans hsc1)⟩
  | IMax a b =>
    obtain ⟨⟨i1, en1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, _, hsc1⟩ := ih en a (i1, en1) h1 hwf hp
    obtain ⟨⟨i2, en2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hp2, _, hsc2⟩ := ih en1 b (i2, en2) h2 hp1.wf hp1.phys
    obtain ⟨⟨i3, t⟩, hl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ht', hpre, hb, htn⟩ := terms_level_terms_frame hp2.phys.terms hl
    have hsc := (terms_level_backing hl).1
    exact ⟨(hp1.trans hp2).trans (WorkerVerdictPost.withTerms hp2.wf hp2.phys ht' hpre
      (terms_level_mapKeep arcGetMutLaw hl) (by rw [hsc])
      (fun hW => htn _ hW.tNames trivial)), hb, hsc.trans (hsc2.trans hsc1)⟩

/-- `term.Terms.level` only interns one level, so the level arena stays well formed. -/
private theorem termsLevelArenaWF {t t' : term.Terms} {n : level_ast.Univ} {i : U32}
    (hw : ArenaWF t.u.levels) (hf : Layered.Nbe.LevelMapFlatOK t.u)
    (hl : term.Terms.level t n = .ok (i, t')) : ArenaWF t'.u.levels := by
  unfold term.Terms.level at hl
  obtain ⟨⟨index, u⟩, hu, hl⟩ := bind_eq_ok hl
  cases Result.ok_injective hl
  exact (Leap.Host.Transfer.term.Universes.level_wf hw hf hu).1

private theorem workerExportLevel_src {own : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {l : U32} {out : U32 × nbe.Engine}
    (source : ArenaWF en.s.u.levels) (target : ArenaWF en.t.u.levels)
    (flat : Layered.Nbe.LevelMapFlatOK en.t.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok (out, rest)) :
    nbe.Engine.export_level en l = .ok out := by
  rw [Twin.Body.Kernel.nbe.Engine.export_level.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32) qc (out : U32 × nbe.Engine) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (ArenaWF p.1.s.u.levels → ArenaWF p.1.t.u.levels → Layered.Nbe.LevelMapFlatOK p.1.t.u →
        AllReplies (LegalReply pureClosures own) qc →
        nbe.Engine.export_level p.1 p.2 = .ok out))
    _ ?_ () (en, l) q out rest run).2 source target flat legal
  intro _ ⟨engine, level⟩ calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro source target flat legal
  dsimp only at run ⊢
  rw [nbe.Engine.export_level.eq_def]
  obtain ⟨index, hi, run⟩ := bind_lift_ok run
  rw [hi, bind_ok]
  obtain ⟨u, afterIdx, hu, run⟩ := bind_body_ok run
  have hidx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord engine.s.u.levels index = .ok u :=
    Leap.Host.Accessors.arena_index_transfer .Univ source.base legal hu
  rw [hidx, bind_ok]
  obtain ⟨_, cutIdx⟩ := body_prefix _ _ hu
  have legalIdx := allReplies_suffix (cutIdx ▸ legal)
  cases u with
  | Zero | Param _ =>
    obtain ⟨⟨i, t⟩, _, write, run⟩ := bind_body_ok run
    have writeEq := Leap.Host.Transfer.term.Terms.level_src target flat legalIdx write
    rw [writeEq, bind_ok]
    exact (MBody.evalWith_lift_ok run).1
  | Succ a =>
    dsimp only
    obtain ⟨⟨i, mid⟩, after, step, run⟩ := MBody.evalWith_bind_ok run
    have hrec := ih () (engine, a) afterIdx (i, mid) after (MBody.evalWith_call_ok step)
    have stepEq := hrec.2 source target flat legalIdx
    dsimp only at stepEq
    rw [stepEq, bind_ok]
    try dsimp only
    obtain ⟨_, cut⟩ := hrec.1
    have nextLegal := allReplies_suffix (cut ▸ legalIdx)
    have ⟨wf, base⟩ : ArenaWF mid.t.u.levels ∧ Layered.Nbe.LevelMapFlatOK mid.t.u := by
      have go : ∀ (e0 : nbe.Engine) (x : U32) (res : U32 × nbe.Engine),
          nbe.Engine.export_level e0 x = .ok res →
          ArenaWF e0.t.u.levels → Layered.Nbe.LevelMapFlatOK e0.t.u →
          ArenaWF res.2.t.u.levels ∧ Layered.Nbe.LevelMapFlatOK res.2.t.u := by
        partial_induct nbe.Engine.export_level
        intro _ ih' e0 x res h wf0 f0
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨u0, _, h⟩ := bind_eq_ok h
        cases u0 with
        | Zero | Param _ =>
          obtain ⟨⟨_, t⟩, hl, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have mk := terms_level_mapKeep arcGetMutLaw hl
          exact ⟨(termsLevelArenaWF wf0 f0 hl), fun fm hfm => f0 fm (mk.symm.trans hfm)⟩
        | Succ a0 =>
          obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨wf1, f1⟩ := ih' e0 a0 _ h1 wf0 f0
          obtain ⟨⟨_, t⟩, hl, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have mk := terms_level_mapKeep arcGetMutLaw hl
          exact ⟨termsLevelArenaWF wf1 f1 hl, fun fm hfm => f1 fm (mk.symm.trans hfm)⟩
        | Max a0 b0 | IMax a0 b0 =>
          obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨wf1, f1⟩ := ih' e0 a0 _ h1 wf0 f0
          obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_eq_ok h
          obtain ⟨wf2, f2⟩ := ih' e1 b0 _ h2 wf1 f1
          obtain ⟨⟨_, t⟩, hl, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have mk := terms_level_mapKeep arcGetMutLaw hl
          exact ⟨termsLevelArenaWF wf2 f2 hl, fun fm hfm => f2 fm (mk.symm.trans hfm)⟩
      exact go engine a (i, mid) stepEq target flat
    obtain ⟨⟨j, t⟩, _, write, run⟩ := bind_body_ok run
    have writeEq := Leap.Host.Transfer.term.Terms.level_src wf base nextLegal write
    -- the goal still holds the pure `let (i1, self1) := (i, mid)` from the recursive call
    try rw [writeEq, bind_ok]
    try simp only [writeEq, bind_ok]
    exact (MBody.evalWith_lift_ok run).1
  | Max a b | IMax a b =>
    dsimp only
    obtain ⟨⟨i, mid⟩, after, step, run⟩ := MBody.evalWith_bind_ok run
    have hrec := ih () (engine, a) afterIdx (i, mid) after (MBody.evalWith_call_ok step)
    have stepEq := hrec.2 source target flat legalIdx
    dsimp only at stepEq
    rw [stepEq, bind_ok]
    try dsimp only
    obtain ⟨_, cut⟩ := hrec.1
    have nextLegal := allReplies_suffix (cut ▸ legalIdx)
    have go : ∀ (e0 : nbe.Engine) (x : U32) (res : U32 × nbe.Engine),
        nbe.Engine.export_level e0 x = .ok res →
        ArenaWF e0.s.u.levels → ArenaWF e0.t.u.levels → Layered.Nbe.LevelMapFlatOK e0.t.u →
        ArenaWF res.2.s.u.levels ∧ ArenaWF res.2.t.u.levels ∧ Layered.Nbe.LevelMapFlatOK res.2.t.u := by
      partial_induct nbe.Engine.export_level
      intro _ ih' e0 x res h s0 wf0 f0
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨u0, _, h⟩ := bind_eq_ok h
      cases u0 with
      | Zero | Param _ =>
        obtain ⟨⟨_, t⟩, hl, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have mk := terms_level_mapKeep arcGetMutLaw hl
        exact ⟨s0, termsLevelArenaWF wf0 f0 hl, fun fm hfm => f0 fm (mk.symm.trans hfm)⟩
      | Succ a0 =>
        obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨s1, wf1, f1⟩ := ih' e0 a0 _ h1 s0 wf0 f0
        obtain ⟨⟨_, t⟩, hl, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have mk := terms_level_mapKeep arcGetMutLaw hl
        exact ⟨s1, termsLevelArenaWF wf1 f1 hl, fun fm hfm => f1 fm (mk.symm.trans hfm)⟩
      | Max a0 b0 | IMax a0 b0 =>
        obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨s1, wf1, f1⟩ := ih' e0 a0 _ h1 s0 wf0 f0
        obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨s2, wf2, f2⟩ := ih' e1 b0 _ h2 s1 wf1 f1
        obtain ⟨⟨_, t⟩, hl, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have mk := terms_level_mapKeep arcGetMutLaw hl
        exact ⟨s2, termsLevelArenaWF wf2 f2 hl, fun fm hfm => f2 fm (mk.symm.trans hfm)⟩
    obtain ⟨s1, wf1, f1⟩ := go engine a (i, mid) stepEq source target flat
    obtain ⟨⟨j, mid2⟩, after2, step2, run⟩ := MBody.evalWith_bind_ok run
    have hrec2 := ih () (mid, b) after (j, mid2) after2 (MBody.evalWith_call_ok step2)
    have step2Eq := hrec2.2 s1 wf1 f1 nextLegal
    dsimp only at step2Eq
    rw [step2Eq, bind_ok]
    try dsimp only
    obtain ⟨_, cut2⟩ := hrec2.1
    have afterLegal := allReplies_suffix (cut2 ▸ nextLegal)
    obtain ⟨_, wf2, f2⟩ := go mid b (j, mid2) step2Eq s1 wf1 f1
    obtain ⟨⟨k, t⟩, _, write, run⟩ := bind_body_ok run
    have writeEq := Leap.Host.Transfer.term.Terms.level_src wf2 f2 afterLegal write
    dsimp only at writeEq
    try simp only [writeEq, bind_ok]
    exact (MBody.evalWith_lift_ok run).1

private abbrev LevelIter := core.slice.iter.IterMut U32

private def LevelIterTailIn (N start : Nat) (iter : LevelIter) : Prop :=
  ∀ j (hj : j < iter.slice.val.length), start ≤ j → (iter.slice.val[j]'hj).val < N

private theorem workerDiagnosticLevels_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature}
    {iter : LevelIter} {back : LevelIter → LevelIter} {en : nbe.Engine}
    {i e len : U32} {mentionedVars : alloc.vec.Vec U32} {mentioned : Usize}
    {values : alloc.vec.Vec U32} {subst : U32} {params : alloc.sync.Arc (Slice U32)} {i1 : U32}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {ev : env.Environment} {ctx : synthetic.Context}
    {sn' : Slice scope_backend.PackedNode} {sx' : Slice (Array U32 2#usize)} {sm' : Slice env.DeclMeta}
    {ev' : env.Environment} {ctx' : synthetic.Context}
    {out : nbe.Engine × LevelIter × (LevelIter → LevelIter)}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hback : ∀ N, arenaLen en.t.u.levels ≤ N → ∀ it, LevelIterTailIn N iter.i it →
      LevelIterTailIn N 0 (back it))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back en i e len
        mentionedVars mentioned values subst params i1 sn sx sm ev ctx sn' sx' sm' ev' ctx').eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back en i e len
        mentionedVars mentioned values subst params i1 sn sx sm ev ctx sn' sx' sm' ev' ctx').entry q =
      .ok (out, rest)) :
    WorkerVerdictPost rows en out.1 ∧
      LevelIterTailIn (arenaLen out.1.t.u.levels) 0 (out.2.2 out.2.1) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × LevelIter × (LevelIter → LevelIter)) rc =>
      let (iter, back, engine, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) := p
      EvalTransferWF engine → EngineTermsPhysOK engine →
      (∀ N, arenaLen engine.t.u.levels ≤ N → ∀ it, LevelIterTailIn N iter.i it →
        LevelIterTailIn N 0 (back it)) →
      AllReplies (LegalReply pureClosures own) qc →
      WorkerVerdictPost rows engine out.1 ∧
        LevelIterTailIn (arenaLen out.1.t.u.levels) 0 (out.2.2 out.2.1) ∧
        AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () _ q out rest run hwf hp hback legal
  intro _ ⟨iter, back, engine, i, e, len, vars, mentioned, values, substIndex, params, i₁,
      sn, sx, sm, ev, ctx, sn', sx', sm', ev', ctx'⟩ calls ih q out rest run hwf hp hback legal
  obtain ⟨⟨next, iter', restore⟩, step, run⟩ := bind_lift_ok run
  unfold core.slice.iter.IteratorIterMut.next at step
  split at step
  · rename_i hvalid
    cases Result.ok_injective step
    obtain ⟨⟨u, en'⟩, after, exportRun, run⟩ := bind_body_ok run
    have hexp := workerExportLevel_src hwf.storeLevelsWF hwf.termLevelsWF hwf.termLevelMapFlat legal exportRun
    obtain ⟨hp1, hu, _⟩ := exportLevel_workerPost_src rows engine _ (u, en') hexp hwf hp
    obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
    have legalAfter := allReplies_suffix (cut ▸ legal)
    have stepBack : ∀ N, arenaLen en'.t.u.levels ≤ N → ∀ it,
        LevelIterTailIn N (iter.i + 1) it →
        LevelIterTailIn N 0 (back { it with slice := it.slice.setAtNat iter.i u }) := by
      intro N hN it hit
      apply hback N ((hp1.levelLenLe hp).trans hN)
      intro j hj hstart
      change j < (it.slice.setAtNat iter.i u).val.length at hj
      change ((it.slice.setAtNat iter.i u).val[j]'hj).val < N
      have hj' : j < it.slice.val.length := by simpa [Slice.setAtNat, Slice.from_val] using hj
      by_cases heq : j = iter.i
      · subst j
        have hget : (it.slice.setAtNat iter.i u).val[iter.i] = u := by
          simp [Slice.setAtNat, Slice.from_val]
        rw [hget]
        exact Nat.lt_of_lt_of_le hu hN
      · have hget : (it.slice.setAtNat iter.i u).val[j] = it.slice.val[j] := by
          simp [Slice.setAtNat, Slice.from_val, Ne.symm heq]
        rw [hget]
        exact hit j hj' (by omega)
    obtain ⟨hp2, hlevels, hrest⟩ := ih () _ after out rest (MBody.evalWith_call_ok run)
      hp1.wf hp1.phys stepBack legalAfter
    exact ⟨hp1.trans hp2, hlevels, hrest⟩
  · rename_i hdone
    cases Result.ok_injective step
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    refine ⟨WorkerVerdictPost.refl hwf hp, hback _ (Nat.le_refl _) iter ?_, legal⟩
    intro j hj hstart
    have hlen : iter.slice.len = iter.slice.val.length := rfl
    have hge : iter.slice.len ≤ iter.i := by
      simpa only [not_lt] using hdone
    omega

/-! ### 5. `diagnostic_expr`, `diagnostic_term`, `build_diagnostic`, and `exception` physical run frames -/

private theorem diagnosticTermsPrefix {t t' : term.Terms}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (hx : TermArenasExtend t.scope t'.scope) (hu : ArenaExtends t.u.levels t'.u.levels) :
    TermsPrefix t t' := by
  let src := ht.store.terms.store
  let dst := ht'.store.terms.store
  exact ⟨arenaVals_prefix_of_extends src.packed dst.packed hx.packed,
    arenaVals_prefix_of_extends src.extra dst.extra hx.extra,
    arenaVals_prefix_of_extends src.level_args dst.level_args hx.level_args,
    arenaVals_prefix_of_extends src.wide_masks dst.wide_masks hx.wide_masks,
    arenaVals_prefix_of_extends src.nats dst.nats hx.nats,
    arenaVals_prefix_of_extends src.strs dst.strs hx.strs,
    arenaVals_prefix_of_extends ht.levels.mem ht'.levels.mem hu⟩

private theorem listWitnesses {α β : Type} {R : α → β → Prop}
    (xs : List α) (h : ∀ x ∈ xs, ∃ y, R x y) : ∃ ys, List.Forall₂ R xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, .cons hy hys⟩

private theorem terms_instantiate_levels_terms_frame {t t' : term.Terms} {e r : U32}
    {ps us : Slice U32} (ht : TermsPhysOK t)
    (he : e.val < termLen t.scope) (hus : ∀ l ∈ us.val, l.val < arenaLen t.u.levels)
    (h : t.instantiate_levels e ps us = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ r.val < termLen t'.scope := by
  obtain ⟨lvls, hlvls⟩ := listWitnesses (R := Layered.Nbe.LvlEval (arenaCell t.u.levels)) us.val
    (fun l hl => lvlEval_exists ht.levels l.val l rfl (hus l hl))
  obtain ⟨hx, hu, hstore, hlevels, hinst, hraw⟩ :=
    instantiate_levels_ok ht.store ht.levels hlvls ht.inst h
  obtain ⟨raw, heRaw⟩ := ht.store.terms.decodes e he
  obtain ⟨_, hr, _⟩ := hraw raw heRaw
  obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
  have ht' : TermsPhysOK t' := ⟨hstore, hlevels, hinst⟩
  exact ⟨ht', diagnosticTermsPrefix ht ht' hx hu, termCell_some_lt hstore.terms.store.packed hc⟩

private theorem terms_subst_many_terms_frame {t t' : term.Terms} {e r : U32}
    {values : Slice U32} (ht : TermsPhysOK t)
    (he : e.val < termLen t.scope) (hv : ∀ v ∈ values.val, v.val < termLen t.scope)
    (h : t.subst_many e values = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ r.val < termLen t'.scope := by
  obtain ⟨raw, heRaw⟩ := ht.store.terms.decodes e he
  obtain ⟨args, hargs⟩ := listWitnesses (R := RawTermDenotes (termCell t.scope)) values.val
    (fun v hm => ht.store.terms.decodes v (hv v hm))
  obtain ⟨hsc, hstore, hx, hr⟩ := terms_subst_many_ok ht.store heRaw hargs h
  have hu : t'.u = t.u := by rw [hsc]
  have ht' : TermsPhysOK t' := ⟨hstore, hu.symm ▸ ht.levels, ht.inst.scope_grow hsc hx⟩
  obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
  exact ⟨ht', diagnosticTermsPrefix ht ht' hx (hu.symm ▸ ArenaExtends.refl _),
    termCell_some_lt hstore.terms.store.packed hc⟩

private theorem workerTerms_node_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {nd : expr_ast.Node} {e : U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hne : ∀ str, nd ≠ .Str str)
    (hnd : WorkerEngineNamesOK rows en → NodeNamesIn (arenaLen en.env.names) nd)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t nd).eval
      (Twin.Body.Kernel.term.Terms.node en.t nd).entry q = .ok ((e, t'), rest)) :
    WorkerVerdictPost rows en { en with t := t' } ∧
      e.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := Leap.Host.Transfer.term.Terms.node_src hwf.storeWF hwf.termLevelsWF
    hp.terms.store.hints.hintBasesUnpacked legal run
  obtain ⟨ht', hpre, hb, htn⟩ := terms_node_terms_frame hp.terms hsrc
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨WorkerVerdictPost.withTerms hwf hp ht' hpre (terms_node_mapKeep hsrc)
    (terms_node_strs_eq hne hsrc) (fun hW => htn _ hW.tNames (hnd hW)),
    hb, allReplies_suffix (cut ▸ legal)⟩

private theorem workerTerms_app_post {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {f a e : U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app en.t f a).entry q = .ok ((e, t'), rest)) :
    WorkerVerdictPost rows en { en with t := t' } ∧
      e.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact workerTerms_node_post hwf hp (fun _ h => by cases h) (fun _ => by simp [NodeNamesIn]) legal run

private abbrev DiagnosticExprLoopOut :=
  (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine ×
    core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
    (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
      core.iter.adapters.rev.Rev (core.ops.range.Range U32)))

private def DiagnosticExprLoopPhysPost (rows : U32 → Option env.Decl) (en : nbe.Engine)
    (out : DiagnosticExprLoopOut) : Prop :=
  match out with
  | .inl (e, en') => WorkerVerdictPost rows en en' ∧ e.val < termLen en'.t.scope
  | .inr (r, en', _, _) => WorkerVerdictPost rows en en' ∧ ∀ e, r = .Ok e → e.val < termLen en'.t.scope

private theorem DiagnosticExprLoopPhysPost.prepend {rows : U32 → Option env.Decl}
    {en en1 : nbe.Engine} {out : DiagnosticExprLoopOut}
    (h1 : WorkerVerdictPost rows en en1) (h2 : DiagnosticExprLoopPhysPost rows en1 out) :
    DiagnosticExprLoopPhysPost rows en out := by
  cases out with
  | inl p => exact ⟨h1.trans h2.1, h2.2⟩
  | inr p => exact ⟨h1.trans h2.1, h2.2⟩

private theorem workerDiagnosticExprLoop_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)}
    {en : nbe.Engine} {envId e len : U32} {vars : alloc.vec.Vec U32} {mentioned : Usize}
    {values : alloc.vec.Vec U32} {sn : Slice scope_backend.PackedNode}
    {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {ev : env.Environment} {ctx : synthetic.Context}
    {q rest : Cursor pureSignature} {out : DiagnosticExprLoopOut}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (he : e.val < termLen en.t.scope)
    (hvals : ∀ v ∈ values.val, v.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        sn sx sm ev ctx).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        sn sx sm ev ctx).entry q = .ok (out, rest)) :
    DiagnosticExprLoopPhysPost rows en out ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : DiagnosticExprLoopOut) rc =>
      let (_, en, _, e, _, _, _, values, _, _, _, _, _) := p
      EvalTransferWF en → EngineTermsPhysOK en → e.val < termLen en.t.scope →
      (∀ v ∈ values.val, v.val < termLen en.t.scope) →
      AllReplies (LegalReply pureClosures own) qc →
      DiagnosticExprLoopPhysPost rows en out ∧ AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () _ q out rest run hwf hp he hvals legal
  intro _ ⟨iter, en, envId, e, len, vars, mentioned, values, sn, sx, sm, ev, ctx⟩ calls ih q out rest run
    hwf hp he hvals legal
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨envIndex, _, run⟩ := bind_lift_ok run
    obtain ⟨envNode, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨mid, e1⟩, afterInst, instRun, run⟩ := MBody.evalWith_bind_ok run
    have hInst : WorkerVerdictPost rows en mid ∧ e1.val < termLen mid.t.scope ∧
        AllReplies (LegalReply pureClosures own) afterInst := by
      by_cases noSubst : envNode.subst = nbe.NONE
      · replace instRun := (evalWith_dite_pos noSubst).symm.trans instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        exact ⟨WorkerVerdictPost.refl hwf hp, he, legal⟩
      · replace instRun := (evalWith_dite_neg noSubst).symm.trans instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨_, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨levelIter, restore⟩, iterEq, instRun⟩ := bind_lift_ok instRun
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at iterEq
        simp only [bind_ok] at iterEq
        cases Result.ok_injective iterEq
        obtain ⟨⟨en2, it', set⟩, afterLevels, loopRun, instRun⟩ := bind_body_ok instRun
        obtain ⟨hp2, hlevels, legalAfterLevels⟩ := workerDiagnosticLevels_physP
          hwf hp (fun _ _ _ h => h) legal loopRun
        have hlevels' : ∀ l ∈ (alloc.vec.Vec.deref (alloc.vec.Vec.mk (set it').slice)).val,
            l.val < arenaLen en2.t.u.levels := by
          intro l hl
          simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hl
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hl
          exact heq ▸ hlevels j hj (Nat.zero_le _)
        obtain ⟨paramsSlice, _, instRun⟩ := bind_lift_ok instRun
        obtain ⟨⟨e2, t2⟩, afterI, instantiateRun, instRun⟩ := bind_body_ok instRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok instRun
        cases Result.ok_injective finish
        have hInstSrc := Leap.Host.Transfer.term.Terms.instantiate_levels_src
          hp2.wf.storeWF hp2.phys.terms.store.hints.hintBasesUnpacked
          hp2.wf.termLevelsWF hp2.wf.termLevelMapFlat legalAfterLevels instantiateRun
        have he2 : e.val < termLen en2.t.scope := Nat.lt_of_lt_of_le he (hp2.termLenLe hp)
        obtain ⟨ht2, hpre2, hb2⟩ := terms_instantiate_levels_terms_frame hp2.phys.terms he2 hlevels' hInstSrc
        have hp3 := WorkerVerdictPost.withTerms (rows := rows) hp2.wf hp2.phys ht2 hpre2
          (instantiate_levels_mapKeep arcGetMutLaw hInstSrc) (terms_instantiate_levels_strs_eq hInstSrc)
          (fun hW => (terms_instantiate_levels_phys_frame hp2.phys.terms hW.tNames he2 hlevels' hInstSrc).2.1)
        obtain ⟨_, cutI⟩ := body_prefix _ _ instantiateRun
        exact ⟨hp2.trans hp3, hb2, allReplies_suffix (cutI ▸ legalAfterLevels)⟩
    obtain ⟨hp1, he1, legalAfterInst⟩ := hInst
    obtain ⟨⟨e2, t2⟩, afterSub, substRun, run⟩ := bind_body_ok run
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    have hSubSrc := Leap.Host.Transfer.term.Terms.subst_many_src
      hp1.wf.storeWF hp1.phys.terms.store.hints.hintBasesUnpacked legalAfterInst substRun
    have hvals1 : ∀ v ∈ (alloc.vec.Vec.deref values).val, v.val < termLen mid.t.scope := by
      intro v hv
      apply Nat.lt_of_lt_of_le (hvals v ?_) (hp1.termLenLe hp)
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using hv
    obtain ⟨ht2, hpre2, hb2⟩ := terms_subst_many_terms_frame hp1.phys.terms he1 hvals1 hSubSrc
    obtain ⟨hstrs2, hu2⟩ := terms_subst_many_strs_u_eq hSubSrc
    have hp2 := WorkerVerdictPost.withTerms (rows := rows) hp1.wf hp1.phys ht2 hpre2
      (MapKeep.of_u hu2) hstrs2
      (fun hW => (terms_subst_many_phys_frame hp1.phys.terms hW.tNames he1 hvals1 hSubSrc).2.1)
    obtain ⟨_, cutSub⟩ := body_prefix _ _ substRun
    exact ⟨⟨hp1.trans hp2, hb2⟩, allReplies_suffix (cutSub ▸ legalAfterInst)⟩
  | some index =>
    obtain ⟨selected, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    have hInsp : AllReplies (LegalReply pureClosures own) mid ∧
        (match selected with
        | .inl _ => True
        | .inr (.inl (out, _, _, value)) =>
          WorkerVerdictPost rows en out ∧ value.val < termLen out.t.scope
        | .inr (.inr (r, out, _, _)) =>
          WorkerVerdictPost rows en out ∧ ∀ v, r = .Ok v → v.val < termLen out.t.scope) := by
      by_cases any : mentioned > 0#usize
      · replace inspect := (evalWith_dite_pos any).symm.trans inspect
        obtain ⟨_, _, inspect⟩ := bind_lift_ok inspect
        obtain ⟨found, _, inspect⟩ := bind_lift_ok inspect
        by_cases hit : found = index
        · replace inspect := (evalWith_dite_pos hit).symm.trans inspect
          obtain ⟨_, _, inspect⟩ := bind_lift_ok inspect
          obtain ⟨⟨r, lookedUp⟩, hlookup, inspect⟩ := bind_lift_ok inspect
          obtain ⟨hpL, _⟩ := lookup_workerPost (rows := rows) hwf hp hlookup
          cases r with
          | Err _ =>
            obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
            cases Result.ok_injective finish
            exact ⟨legal, hpL, fun _ h => by cases h⟩
          | Ok val =>
            obtain ⟨⟨quoted, en'⟩, afterQ, quoteRun, inspect⟩ := bind_body_ok inspect
            obtain ⟨hpQ, hbQ, legalQ⟩ := applyQuoteSpec (rows := rows) hQuote hpL.wf hpL.phys legal quoteRun
            obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
            cases quoted with
            | Ok v =>
              cases Result.ok_injective finish
              exact ⟨legalQ, hpL.trans hpQ, hbQ v rfl⟩
            | Err _ =>
              cases Result.ok_injective finish
              exact ⟨legalQ, hpL.trans hpQ, fun _ h => by cases h⟩
        · replace inspect := (evalWith_dite_neg hit).symm.trans inspect
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
          cases Result.ok_injective finish
          exact ⟨legal, trivial⟩
      · replace inspect := (evalWith_dite_neg any).symm.trans inspect
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inspect
        cases Result.ok_injective finish
        exact ⟨legal, trivial⟩
    obtain ⟨legalMid, hInspPost⟩ := hInsp
    obtain ⟨next, after, process, run⟩ := MBody.evalWith_bind_ok run
    have hProc : AllReplies (LegalReply pureClosures own) after ∧
        (match next with
        | .inl (out, _, _, value) =>
          WorkerVerdictPost rows en out ∧ value.val < termLen out.t.scope
        | .inr (r, out, _, _) =>
          WorkerVerdictPost rows en out ∧ ∀ v, r = .Ok v → v.val < termLen out.t.scope) := by
      cases selected with
      | inr sel =>
        cases sel <;>
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process <;>
          cases Result.ok_injective finish <;>
          exact ⟨legalMid, hInspPost⟩
      | inl _ =>
        obtain ⟨⟨value, outT⟩, afterNode, nodeRun, process⟩ := bind_body_ok process
        obtain ⟨hpN, hbN, legalN⟩ := workerTerms_node_post (rows := rows) hwf hp
          (fun _ h => by cases h) (fun _ => by simp [NodeNamesIn]) legalMid nodeRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok process
        cases Result.ok_injective finish
        exact ⟨legalN, hpN, hbN⟩
    obtain ⟨legalAfter, hProcPost⟩ := hProc
    cases next with
    | inr refusal =>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact ⟨hProcPost, legalAfter⟩
    | inl state =>
      obtain ⟨en1, _, _, value⟩ := state
      obtain ⟨hp1, hb1⟩ := hProcPost
      obtain ⟨values', push, run⟩ := bind_lift_ok run
      have hvals' : ∀ v ∈ values'.val, v.val < termLen en1.t.scope := by
        intro v hv
        rw [Layered.Check.vec_push_val push, List.mem_append] at hv
        rcases hv with old | new
        · exact Nat.lt_of_lt_of_le (hvals v old) (hp1.termLenLe hp)
        · obtain rfl := List.mem_singleton.mp new
          exact hb1
      obtain ⟨hNext, hRest⟩ := ih () _ after out rest (MBody.evalWith_call_ok run)
        hp1.wf hp1.phys (Nat.lt_of_lt_of_le he (hp1.termLenLe hp)) hvals' legalAfter
      exact ⟨hNext.prepend hp1, hRest⟩

private theorem workerDiagnosticExpr_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en envId e).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr en envId e).entry q = .ok ((r, en'), rest)) :
    WorkerVerdictPost rows en en' ∧
      (∀ out, r = .Ok out → out.val < termLen en'.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨mid, afterScan, scanRun, run⟩ := body_bind_ok run
  have hScanSrc := Leap.Host.Transfer.nbe.Engine.exact_vars_src
    hwf.storeWF.packed hwf.storeWF.extra hwf.storeWF.wide_masks legal scanRun
  obtain ⟨hp1, ht1⟩ := exactVars_workerPost (rows := rows) hwf hp hScanSrc
  obtain ⟨_, cutScan⟩ := body_prefix _ _ scanRun
  have legal1 := allReplies_suffix (cutScan ▸ legal)
  iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨loose, _, run⟩ := body_bind_lift_ok run
  by_cases hloose : loose = true
  · replace run := (body_dite_pos hloose).symm.trans run
    obtain ⟨done, rfl⟩ := body_lift_ok run
    obtain ⟨⟨_, out⟩, hfail, done⟩ := bind_eq_ok done
    cases Result.ok_injective done
    obtain ⟨hp2, _⟩ := fail_str_workerPost (rows := rows) hp1.wf hp1.phys hfail
    exact ⟨hp1.trans hp2, (fun _ h => by cases h), legal1⟩
  · replace run := (body_dite_neg hloose).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨loopOut, afterLoop, loopRun, run⟩ := body_bind_ok run
    obtain ⟨hLoop, legalLoop⟩ := workerDiagnosticExprLoop_physP (rows := rows) hQuote
      hp1.wf hp1.phys (ht1.symm ▸ he) (by simp [alloc.vec.Vec.with_capacity]) legal1 loopRun
    obtain ⟨done, rfl⟩ := body_lift_ok run
    cases loopOut with
    | inl pair =>
      cases Result.ok_injective done
      exact ⟨hp1.trans hLoop.1, (fun _ h => by cases h; exact hLoop.2), legalLoop⟩
    | inr pair =>
      cases Result.ok_injective done
      exact ⟨hp1.trans hLoop.1, hLoop.2, legalLoop⟩

private theorem workerDiagnosticTerm_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    {en en' : nbe.Engine} {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hde : DiagExprSourceIn de en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en de).eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_term en de).entry q = .ok ((r, en'), rest)) :
    WorkerVerdictCorePost en en' ∧
      (DiagExprProjIn de en.env.names → WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
      (∀ out, r = .Ok out → out.val < termLen en'.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_term.eq_body] at run
  cases de with
  | Value v =>
    obtain ⟨hp1, hb1, legal1⟩ := applyQuoteSpec (rows := rows) hQuote hwf hp legal run
    exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, hb1, legal1⟩
  | Source envId e =>
    obtain ⟨hp1, hb1, legal1⟩ := workerDiagnosticExpr_physP (rows := rows) hQuote hwf hp hde legal run
    exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, hb1, legal1⟩
  | Application fn arg =>
    obtain ⟨⟨r1, en1⟩, q1, qRun1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := applyQuoteSpec (rows := rows) hQuote hwf hp legal qRun1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok f =>
      obtain ⟨⟨r2, en2⟩, q2, qRun2, run⟩ := body_bind_ok run
      obtain ⟨hp2, _, legal2⟩ := applyQuoteSpec (rows := rows) hQuote hp1.wf hp1.phys legal1 qRun2
      cases r2 with
      | Err _ =>
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨(hp1.trans hp2).core, fun _ hW => (hp1.trans hp2).1.2.1 hW, (fun _ h => by cases h), legal2⟩
      | Ok a =>
        obtain ⟨⟨e, t'⟩, q3, appRun, run⟩ := body_bind_ok run
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        obtain ⟨hp3, hb3, legal3⟩ := workerTerms_app_post (rows := rows) hp2.wf hp2.phys legal2 appRun
        have hpAll := (hp1.trans hp2).trans hp3
        exact ⟨hpAll.core, fun _ hW => hpAll.1.2.1 hW, (fun _ h => by cases h; exact hb3), legal3⟩
  | Projection v ctorName idx =>
    obtain ⟨⟨r1, en1⟩, q1, qRun1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := applyQuoteSpec (rows := rows) hQuote hwf hp legal qRun1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok e =>
      obtain ⟨⟨outE, t'⟩, q2, nodeRun, run⟩ := body_bind_ok run
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      have hsrc := Leap.Host.Transfer.term.Terms.node_src hp1.wf.storeWF hp1.wf.termLevelsWF
        hp1.phys.terms.store.hints.hintBasesUnpacked legal1 nodeRun
      obtain ⟨ht', hpre, hb2, htn⟩ := terms_node_terms_frame hp1.phys.terms hsrc
      obtain ⟨_, cut2⟩ := body_prefix _ _ nodeRun
      have hwf2 : EvalTransferWF { en1 with t := t' } := {
        storeWF := ht'.store.terms.store
        termLevelsWF := ht'.levels.mem
        termLevelMapFlat := fun fm hfm => hp1.wf.termLevelMapFlat fm ((terms_node_mapKeep hsrc).symm.trans hfm)
        hintHeadsFlat := fun fm hfm => by
          change t'.scope.hints.heads.base.flat = some fm at hfm
          rw [ht'.store.hints.headsFlat] at hfm; cases hfm
        hintPrevFlat := fun fm hfm => by
          change t'.scope.hints.previous.base.flat = some fm at hfm
          rw [ht'.store.hints.prevFlat] at hfm; cases hfm
        namesWF := hp1.wf.namesWF
        declsFlat := hp1.wf.declsFlat
        nameMapFlat := hp1.wf.nameMapFlat
        storeLevelsWF := hp1.wf.storeLevelsWF
        storeLevelMapFlat := hp1.wf.storeLevelMapFlat
      }
      have hcore2 : WorkerVerdictCorePost en1 { en1 with t := t' } :=
        ⟨hp1.phys.withTerms ht' hpre, hpre, rfl, rfl, hwf2, rfl,
          terms_node_strs_eq (fun _ h => by cases h) hsrc⟩
      refine ⟨hp1.core.trans hcore2, fun hproj hW => ?_, (fun _ h => by cases h; exact hb2),
        allReplies_suffix (cut2 ▸ legal1)⟩
      have hW1 := hp1.1.2.1 hW
      exact workerNames_withTerms hW1 (htn _ hW1.tNames (by rw [hp1.envEq]; exact hproj))

private theorem viewAppFunctionIn {en : nbe.Engine} {view : nbe.View} {e f a : U32}
    (hp : EngineTermsPhysOK en) (hview : en.view = .ok view)
    (h : view.view_node e = .ok (.App f a)) : f.val < termLen en.t.scope := by
  unfold nbe.View.view_node at h
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  have hv := nbe.Engine.view.phys_kept en.t _ _ hview hp.terms (toFixed hp)
  have hc := packedChildrenIn_of_cell hp.terms.store.terms (view_packed_cell hpn hv hp.terms)
  unfold scope_backend.PackedNode.decode_view at h
  cases hk : pn.kind <;> simp only [hk] at h <;>
    (unwind h; cases Result.ok_injective h)
  exact (hc.1 hk).1

private theorem diagnosticAppPrefix (en : nbe.Engine) :
    ∀ iter e out, nbe.diagnostic.build_diagnostic_loop iter en e = .ok out →
      EngineTermsPhysOK en → e.val < termLen en.t.scope → out.val < termLen en.t.scope := by
  partial_induct nbe.diagnostic.build_diagnostic_loop
  intro loop ih iter e out h hp he
  obtain ⟨⟨o, iter'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact he
  | some _ =>
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    obtain ⟨node, hnode, h⟩ := bind_eq_ok h
    cases node <;> first
      | exact ih _ _ _ h hp he
      | exact ih _ _ _ h hp (viewAppFunctionIn hp hview hnode)

private theorem replaceExceptionNoStorage {err out : error_ast.Error error.Diagnostic}
    {k : error.KernelException} (h : error.ErrorDiagnostic.replace_exception err k = .ok out) :
    ErrorNoStorage out := by
  unfold error.ErrorDiagnostic.replace_exception error.ErrorDiagnostic.diagnostic_mut at h
  cases err <;> (unwind h; cases Result.ok_injective h; rfl)

private theorem contextBackNoStorage {err : error_ast.Error error.Diagnostic}
    {ctx : Option error.LocalContext}
    {back : Option error.LocalContext → error_ast.Error error.Diagnostic}
    (hn : ErrorNoStorage err)
    (h : error.ErrorDiagnostic.local_context_mut err = .ok (ctx, back)) :
    ∀ ctx', ErrorNoStorage (back ctx') := by
  unfold error.ErrorDiagnostic.local_context_mut error.ErrorDiagnostic.diagnostic_mut at h
  cases err <;>
    (simp only [bind_ok] at h
     obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
     cases Result.ok_injective h
     exact fun _ => hn)

private abbrev DiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

private def DiagnosticNoStorage (r : DiagnosticResult) : Prop :=
  ∀ err, r = .Ok err → ErrorNoStorage err

private def BinderTermsIn (it : alloc.vec.into_iter.IntoIter
    (nbe.diagnostic.DiagnosticState × nbe.V × Option U32)) (t : term.Terms) : Prop :=
  ∀ b ∈ it.val, ∀ e, b.2.2 = some e → e.val < termLen t.scope

private theorem workerBuildDiagnostic_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    (hTyValue : EngineTyValueWorkerPhysRunSpec)
    {en en' : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind} {r : DiagnosticResult}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hkindExpr : DiagKindExprPhysOK kind en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).eval
      (Twin.Body.Kernel.nbe.diagnostic.build_diagnostic en kind).entry q = .ok ((r, en'), rest)) :
    WorkerVerdictCorePost en en' ∧
      (DiagKindNamesOK kind en.env.names → WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
      DiagnosticNoStorage r ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.build_diagnostic.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  cases kind with
  | Mismatch m =>
    obtain ⟨⟨r1, en1⟩, q1, run1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := applyQuoteSpec (rows := rows) hQuote hwf hp legal run1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨⟨r2, en2⟩, q2, run2, run⟩ := body_bind_ok run
      obtain ⟨hp2, _, legal2⟩ := applyQuoteSpec (rows := rows) hQuote hp1.wf hp1.phys legal1 run2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err _ =>
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨hp12.core, fun _ hW => hp12.1.2.1 hW, (fun _ h => by cases h), legal2⟩
      | Ok _ =>
        obtain ⟨⟨r3, en3⟩, q3, run3, run⟩ := body_bind_ok run
        obtain ⟨hp3, legal3⟩ := applyTyValueSpec (rows := rows) hTyValue hp2.wf hp2.phys legal2 run3
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err _ =>
          obtain ⟨done, rfl⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨hp13.core, fun _ hW => hp13.1.2.1 hW, (fun _ h => by cases h), legal3⟩
        | Ok _ =>
          obtain ⟨⟨r4, en4⟩, q4, run4, run⟩ := body_bind_ok run
          obtain ⟨hp4, _, legal4⟩ := applyQuoteSpec (rows := rows) hQuote hp3.wf hp3.phys legal3 run4
          have hp14 := hp13.trans hp4
          cases r4 with
          | Err _ =>
            obtain ⟨done, rfl⟩ := body_lift_ok run
            cases Result.ok_injective done
            exact ⟨hp14.core, fun _ hW => hp14.1.2.1 hW, (fun _ h => by cases h), legal4⟩
          | Ok _ =>
            obtain ⟨appRoot, q5, prefixRun, run⟩ := body_bind_ok run
            have hpref := Leap.Host.Transfer.nbe.diagnostic.build_diagnostic_loop_src
              hp4.wf.storeWF.packed.base hp4.wf.storeWF.extra.base legal4 prefixRun
            have hbound := diagnosticAppPrefix en4 _ _ _ hpref hp4.phys
              (Nat.lt_of_lt_of_le hkindExpr.1 (hp14.termLenLe hp))
            obtain ⟨_, cut5⟩ := body_prefix _ _ prefixRun
            have legal5 := allReplies_suffix (cut5 ▸ legal4)
            obtain ⟨⟨r5, en5⟩, q6, exprRun, run⟩ := body_bind_ok run
            obtain ⟨hp5, _, legal6⟩ := workerDiagnosticExpr_physP (rows := rows) hQuote
              hp4.wf hp4.phys hbound legal5 exprRun
            have hp15 := hp14.trans hp5
            obtain ⟨done, rfl⟩ := body_lift_ok run
            cases r5 with
            | Err _ =>
              cases Result.ok_injective done
              exact ⟨hp15.core, fun _ hW => hp15.1.2.1 hW, (fun _ h => by cases h), legal6⟩
            | Ok _ =>
              obtain ⟨err, herr, done⟩ := bind_eq_ok done
              have hno := error.ErrorDiagnostic.with_presentation.phys_kept en5.t _ _ _ herr hp5.phys.terms
              cases Result.ok_injective done
              exact ⟨hp15.core, fun _ hW => hp15.1.2.1 hW,
                fun _ h => core.result.Result.Ok.inj h ▸ hno, legal6⟩
  | FunExpected de err | InvalidProj de err =>
    obtain ⟨⟨r1, en1⟩, q1, termRun, run⟩ := body_bind_ok run
    obtain ⟨hc1, hW1, _, legal1⟩ := workerDiagnosticTerm_physP (rows := rows) hQuote hwf hp
      hkindExpr.1 legal termRun
    obtain ⟨done, rfl⟩ := body_lift_ok run
    cases r1 with
    | Err _ =>
      cases Result.ok_injective done
      exact ⟨hc1, hW1, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨err', herr, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      exact ⟨hc1, hW1, fun _ h => core.result.Result.Ok.inj h ▸ replaceExceptionNoStorage herr, legal1⟩
  | TypeExpected de =>
    obtain ⟨⟨r1, en1⟩, q1, termRun, run⟩ := body_bind_ok run
    obtain ⟨hc1, hW1, _, legal1⟩ := workerDiagnosticTerm_physP (rows := rows) hQuote hwf hp
      hkindExpr legal termRun
    obtain ⟨done, rfl⟩ := body_lift_ok run
    cases r1 with
    | Err _ =>
      cases Result.ok_injective done
      exact ⟨hc1, hW1, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨err, herr, done⟩ := bind_eq_ok done
      have hno := error.ErrorDiagnostic.structured.phys_kept en1.t _ _ _ _ herr hc1.1.terms
      cases Result.ok_injective done
      exact ⟨hc1, hW1, fun _ h => core.result.Result.Ok.inj h ▸ hno, legal1⟩
  | ExprTypeMismatch _ _ | LetTypeMismatch _ _ _ =>
    obtain ⟨⟨r1, en1⟩, q1, run1, run⟩ := body_bind_ok run
    obtain ⟨hp1, _, legal1⟩ := applyQuoteSpec (rows := rows) hQuote hwf hp legal run1
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hp1.core, fun _ hW => hp1.1.2.1 hW, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨⟨r2, en2⟩, q2, run2, run⟩ := body_bind_ok run
      obtain ⟨hp2, _, legal2⟩ := applyQuoteSpec (rows := rows) hQuote hp1.wf hp1.phys legal1 run2
      have hp12 := hp1.trans hp2
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases r2 with
      | Err _ =>
        cases Result.ok_injective done
        exact ⟨hp12.core, fun _ hW => hp12.1.2.1 hW, (fun _ h => by cases h), legal2⟩
      | Ok _ =>
        obtain ⟨err, herr, done⟩ := bind_eq_ok done
        have hno := error.ErrorDiagnostic.structured.phys_kept en2.t _ _ _ _ herr hp2.phys.terms
        cases Result.ok_injective done
        exact ⟨hp12.core, fun _ hW => hp12.1.2.1 hW,
          fun _ h => core.result.Result.Ok.inj h ▸ hno, legal2⟩
  | AppTypeMismatch de g1 g2 =>
    obtain ⟨⟨r1, en1⟩, q1, termRun, run⟩ := body_bind_ok run
    obtain ⟨hc1, hW1, _, legal1⟩ := workerDiagnosticTerm_physP (rows := rows) hQuote hwf hp
      hkindExpr legal termRun
    cases r1 with
    | Err _ =>
      obtain ⟨done, rfl⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact ⟨hc1, hW1, (fun _ h => by cases h), legal1⟩
    | Ok _ =>
      obtain ⟨⟨r2, en2⟩, q2, run2, run⟩ := body_bind_ok run
      obtain ⟨hp2, legal2⟩ := applyTyValueSpec (rows := rows) hTyValue hc1.2.2.2.2.1 hc1.1 legal1 run2
      have hc12 := hc1.trans hp2.core
      have hW12 : DiagKindNamesOK (.AppTypeMismatch de g1 g2) en.env.names →
          WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en2 :=
        fun hk hW => hp2.1.2.1 (hW1 hk hW)
      cases r2 with
      | Err _ =>
        obtain ⟨done, rfl⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact ⟨hc12, hW12, (fun _ h => by cases h), legal2⟩
      | Ok _ =>
        obtain ⟨⟨r3, en3⟩, q3, run3, run⟩ := body_bind_ok run
        obtain ⟨hp3, _, legal3⟩ := applyQuoteSpec (rows := rows) hQuote hp2.wf hp2.phys legal2 run3
        have hc13 := hc12.trans hp3.core
        have hW13 : DiagKindNamesOK (.AppTypeMismatch de g1 g2) en.env.names →
            WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en3 :=
          fun hk hW => hp3.1.2.1 (hW12 hk hW)
        cases r3 with
        | Err _ =>
          obtain ⟨done, rfl⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact ⟨hc13, hW13, (fun _ h => by cases h), legal3⟩
        | Ok _ =>
          obtain ⟨⟨r4, en4⟩, q4, run4, run⟩ := body_bind_ok run
          obtain ⟨hp4, _, legal4⟩ := applyQuoteSpec (rows := rows) hQuote hp3.wf hp3.phys legal3 run4
          have hc14 := hc13.trans hp4.core
          have hW14 : DiagKindNamesOK (.AppTypeMismatch de g1 g2) en.env.names →
              WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en4 :=
            fun hk hW => hp4.1.2.1 (hW13 hk hW)
          obtain ⟨done, rfl⟩ := body_lift_ok run
          cases r4 with
          | Err _ =>
            cases Result.ok_injective done
            exact ⟨hc14, hW14, (fun _ h => by cases h), legal4⟩
          | Ok _ =>
            obtain ⟨err, herr, done⟩ := bind_eq_ok done
            have hno := error.ErrorDiagnostic.structured.phys_kept en4.t _ _ _ _ herr hp4.phys.terms
            cases Result.ok_injective done
            exact ⟨hc14, hW14, fun _ h => core.result.Result.Ok.inj h ▸ hno, legal4⟩

private theorem workerExceptionBinders_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    {ds saved : nbe.diagnostic.DiagnosticState}
    {e : env.Environment} {c : synthetic.Context}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {e1 : env.Environment} {c1 : synthetic.Context}
    {sn2 : Slice scope_backend.PackedNode} {sx2 : Slice (Array U32 2#usize)} {sm2 : Slice env.DeclMeta}
    {e2 : env.Environment} {c2 : synthetic.Context}
    {iter : alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32)}
    {en : nbe.Engine} {r : DiagnosticResult} {out : nbe.Engine × DiagnosticResult}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hBinders : BinderTermsIn iter en.t) (hErr : DiagnosticNoStorage r)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter en ds saved r e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0 iter en ds saved r e c
        sn sx sm e1 c1 sn2 sx2 sm2 e2 c2).entry q = .ok (out, rest)) :
    WorkerVerdictPost rows en out.1 ∧ DiagnosticNoStorage out.2 ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × DiagnosticResult) rc =>
      let (iter, current, _, _, result, _, _, _, _, _, _, _, _, _, _, _, _) := p
      EvalTransferWF current → EngineTermsPhysOK current →
      BinderTermsIn iter current.t → DiagnosticNoStorage result →
      AllReplies (LegalReply pureClosures own) qc →
      WorkerVerdictPost rows current out.1 ∧ DiagnosticNoStorage out.2 ∧
        AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () _ q out rest run hwf hp hBinders hErr legal
  intro _ ⟨iter, current, ds, saved, result, e, c, sn, sx, sm, e1, c1, sn2, sx2, sm2, e2, c2⟩
    calls ih q out rest run hwf hp hBinders hErr legal
  obtain ⟨⟨next, iter'⟩, hnext, run⟩ := bind_lift_ok run
  rcases intoIter_next hnext with ⟨rfl, _⟩ | ⟨⟨st, dom, source⟩, rfl, hrem⟩
  · obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact ⟨WorkerVerdictPost.refl hwf hp, hErr, legal⟩
  · obtain ⟨en1, hrestore, run⟩ := bind_lift_ok run
    obtain ⟨hp1, ht1⟩ := restoreDiagnostic_workerPost (rows := rows) hwf hp hrestore
    obtain ⟨⟨en2, result'⟩, mid, step, run⟩ := MBody.evalWith_bind_ok run
    have hStep : WorkerVerdictPost rows current en2 ∧ DiagnosticNoStorage result' ∧
        AllReplies (LegalReply pureClosures own) mid := by
      cases result with
      | Ok err =>
        obtain ⟨⟨localCtx, back⟩, hctx, step⟩ := bind_lift_ok step
        have hback := contextBackNoStorage (hErr err rfl) hctx
        by_cases present : core.option.Option.is_some0Mut1T0 localCtx = true
        · replace step := (evalWith_dite_pos present).symm.trans step
          obtain ⟨⟨quoted, enQ⟩, afterQ, quoteRun, step⟩ := bind_body_ok step
          obtain ⟨hpQ, _, legalQ⟩ := applyQuoteSpec (rows := rows) hQuote hp1.wf hp1.phys legal quoteRun
          obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
          cases quoted with
          | Err _ =>
            cases Result.ok_injective done
            exact ⟨hp1.trans hpQ, (fun _ h => by cases h), legalQ⟩
          | Ok _ =>
            obtain ⟨⟨localCtx', back'⟩, hctx', done⟩ := bind_eq_ok done
            obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok done
            obtain ⟨_, _, done⟩ := bind_eq_ok done
            cases Result.ok_injective done
            exact ⟨hp1.trans hpQ, fun _ h =>
              core.result.Result.Ok.inj h ▸ contextBackNoStorage (hback _) hctx' _, legalQ⟩
        · replace step := (evalWith_dite_neg present).symm.trans step
          obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
          cases Result.ok_injective done
          exact ⟨hp1, fun _ h => core.result.Result.Ok.inj h ▸ hback _, legal⟩
      | Err _ =>
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
        obtain ⟨⟨_, enF⟩, hfail, done⟩ := bind_eq_ok done
        obtain ⟨hpF, htF⟩ := binderFailure_workerPost (rows := rows) hp1.wf hp1.phys hfail
        cases source with
        | none =>
          cases Result.ok_injective done
          exact ⟨hp1.trans hpF, (fun _ h => by cases h), legal⟩
        | some eSrc =>
          obtain ⟨⟨_, enS⟩, hsrc, done⟩ := bind_eq_ok done
          cases Result.ok_injective done
          have heSrc : eSrc.val < termLen enF.t.scope := by
            rw [htF, ht1]
            exact hBinders (st, dom, some eSrc) (hrem ▸ List.mem_cons_self ..) eSrc rfl
          obtain ⟨hpS, _⟩ := sourceBinder_workerPost (rows := rows) hpF.wf hpF.phys heSrc hsrc
          exact ⟨(hp1.trans hpF).trans hpS, (fun _ h => by cases h), legal⟩
    obtain ⟨hp2, hNo2, legalMid⟩ := hStep
    have hBinders' : BinderTermsIn iter' en2.t := fun b hb eSrc heSrc =>
      Nat.lt_of_lt_of_le (hBinders b (hrem ▸ List.mem_cons_of_mem _ hb) eSrc heSrc)
        (hp2.termLenLe hp)
    obtain ⟨hp3, hNo3, legalRest⟩ := ih () _ mid out rest (MBody.evalWith_call_ok run)
      hp2.wf hp2.phys hBinders' hNo2 legalMid
    exact ⟨hp2.trans hp3, hNo3, legalRest⟩

private theorem workerException_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    (hTyValue : EngineTyValueWorkerPhysRunSpec)
    {en en' : nbe.Engine} {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hfExpr : FailureExprPhysOK f en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.exception en f).eval
      (Twin.Body.Kernel.nbe.diagnostic.exception en f).entry q = .ok ((err, en'), rest)) :
    WorkerVerdictCorePost en en' ∧
      (FailureNamesOK f en.env.names → WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
      ErrorNoStorage err ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.diagnostic.exception.eq_body,
      Twin.Body.Kernel.nbe.diagnostic.exception_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × nbe.Failure × env.Environment × synthetic.Context)
      qc (out : error_ast.Error error.Diagnostic × nbe.Engine) rc =>
      EvalTransferWF p.1 → EngineTermsPhysOK p.1 →
      FailureExprPhysOK p.2.1 p.1.t.scope →
      AllReplies (LegalReply pureClosures own) qc →
      WorkerVerdictCorePost p.1 out.2 ∧
        (FailureNamesOK p.2.1 p.1.env.names → WorkerEngineNamesOK rows p.1 → WorkerEngineNamesOK rows out.2) ∧
        ErrorNoStorage out.1 ∧
        AllReplies (LegalReply pureClosures own) rc)
    _ ?_ () (en, f, en.env, en.context) q (err, en') rest run hwf hp hfExpr legal
  intro _ ⟨engine, failure, ev, ctx⟩ calls ih start out tail run hwf hp hfExpr legal
  dsimp only at run hwf hp hfExpr ⊢
  obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have hStep : AllReplies (LegalReply pureClosures own) mid ∧
      (match next with
      | .inl res =>
        WorkerVerdictCorePost engine res.2 ∧
          (FailureNamesOK failure engine.env.names → WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows res.2) ∧
          ErrorNoStorage res.1
      | .inr (enNext, fNext, _, _) =>
        WorkerVerdictCorePost engine enNext ∧
          FailureExprPhysOK fNext enNext.t.scope ∧
          (FailureNamesOK failure engine.env.names → WorkerEngineNamesOK rows engine →
            WorkerEngineNamesOK rows enNext ∧ FailureNamesOK fNext enNext.env.names)) := by
    cases failure with
    | Error eErr =>
      dsimp only at step
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective done
      exact ⟨legal, WorkerVerdictCorePost.refl hwf hp, fun _ hW => hW, hfExpr⟩
    | Diagnostic pending =>
      dsimp only at step
      obtain ⟨saved, _, step⟩ := bind_lift_ok step
      obtain ⟨en1, hrestore1, step⟩ := bind_lift_ok step
      obtain ⟨hp1, ht1⟩ := restoreDiagnostic_workerPost (rows := rows) hwf hp hrestore1
      obtain ⟨⟨r1, en2⟩, afterBuild, buildRun, step⟩ := bind_body_ok step
      obtain ⟨hc2, hW2, hNo2, legalBuild⟩ := workerBuildDiagnostic_physP (rows := rows) hQuote hTyValue
        hp1.wf hp1.phys (ht1.symm ▸ hfExpr.1) legal buildRun
      have hc12 := hp1.core.trans hc2
      have hW12 : FailureNamesOK (.Diagnostic pending) engine.env.names →
          WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows en2 :=
        fun hfN hW => hW2 (by rw [hp1.envEq]; exact hfN) (hp1.1.2.1 hW)
      obtain ⟨iter, hiter, step⟩ := bind_lift_ok step
      have hiterEq : iter.val = pending.binders.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at hiter
        cases Result.ok_injective hiter; rfl
      have hBinders : BinderTermsIn iter en2.t := fun b hb eSrc heSrc =>
        Nat.lt_of_lt_of_le (hfExpr.2 b (hiterEq ▸ hb) eSrc heSrc) (hc12.termLenLe hp)
      obtain ⟨⟨en3, r3⟩, afterBind, bindRun, step⟩ := bind_body_ok step
      obtain ⟨hp3, hNo3, legalBind⟩ := workerExceptionBinders_physP (rows := rows) hQuote
        hc2.2.2.2.2.1 hc2.1 hBinders hNo2 legalBuild bindRun
      have hc13 := hc12.trans hp3.core
      have hW13 : FailureNamesOK (.Diagnostic pending) engine.env.names →
          WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows en3 :=
        fun hfN hW => hp3.1.2.1 (hW12 hfN hW)
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
      obtain ⟨en4, hrestore4, done⟩ := bind_eq_ok done
      obtain ⟨hp4, _⟩ := restoreDiagnostic_workerPost (rows := rows) hp3.wf hp3.phys hrestore4
      have hc14 := hc13.trans hp4.core
      have hW14 : FailureNamesOK (.Diagnostic pending) engine.env.names →
          WorkerEngineNamesOK rows engine → WorkerEngineNamesOK rows en4 :=
        fun hfN hW => hp4.1.2.1 (hW13 hfN hW)
      cases r3 with
      | Ok eOk =>
        cases Result.ok_injective done
        exact ⟨legalBind, hc14, hW14, hNo3 eOk rfl⟩
      | Err _ =>
        obtain ⟨⟨fNext, en5⟩, htake, done⟩ := bind_eq_ok done
        cases Result.ok_injective done
        obtain ⟨hp5, _, hf5Expr, hf5Names⟩ := takeFailure_workerPost (rows := rows) hp4.wf hp4.phys htake
        refine ⟨legalBind, hc14.trans hp5.core, hf5Expr, fun hfN hW => ?_⟩
        have hW4 := hW14 hfN hW
        exact ⟨hp5.1.2.1 hW4, hf5Names hW4⟩
  obtain ⟨legalMid, hStepPost⟩ := hStep
  cases next with
  | inl res =>
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact ⟨hStepPost.1, hStepPost.2.1, hStepPost.2.2, legalMid⟩
  | inr nextState =>
    obtain ⟨enNext, fNext, _, _⟩ := nextState
    obtain ⟨hc1, hfNextExpr, hW1⟩ := hStepPost
    obtain ⟨hc2, hW2, hNo2, legalRest⟩ := ih () _ mid out tail (MBody.evalWith_call_ok run)
      hc1.2.2.2.2.1 hc1.1 hfNextExpr legalMid
    exact ⟨hc1.trans hc2, fun hfN hW => let ⟨hWn, hfNn⟩ := hW1 hfN hW; hW2 hfNn hWn, hNo2, legalRest⟩

/-! ### 6. Public `workerVerdictBody` and `diagnostic_verdict_phys_frameP` -/

/-- Generated Twin body shared by `nbe.diagnostic.verdict` (both its monomorphized call in
`nbe.Engine.infer_term` and its inlined tail in `eval_term`, `types_agree`, `read_back`,
`check_decl_type`, and `check_decl_value`). -/
noncomputable def workerVerdictBody {α : Type} (en : nbe.Engine) (r : core.result.Result α nbe.Fail) :
    Body pureSignature (core.result.Result α (error_ast.Error error.Diagnostic) × nbe.Engine) :=
  core.result.Result.casesOn r
    (fun a => Body.lift (.ok (.Ok a, en))) fun _ =>
    (Body.lift en.take_failure).bind fun taken =>
      (Body.lift (nbe.Engine.impl.wanted taken.2)).bind fun wanted =>
        if core.option.Option.is_some wanted = true then
          Body.lift do
            let d ← core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str
                (toStr "stopped for a native verdict")
            .ok (.Err (.Unsupported d), taken.2)
        else
          (Twin.Body.Kernel.nbe.diagnostic.exception taken.2 taken.1).bind fun failure =>
            (Body.lift (error.ErrorDiagnostic.local_context_mut failure.1)).bind fun localCtx =>
              Option.casesOn localCtx.1
                ((Twin.Body.Kernel.error.ErrorDiagnostic.attach (localCtx.2 none) failure.2.t failure.2.env).bind
                  fun err => Body.lift (.ok (.Err err, failure.2)))
                fun value =>
                  (Body.lift (nbe.diagnostic.Engine.diagnostic_context failure.2)).bind fun ctx =>
                    (Twin.Body.Kernel.error.ErrorDiagnostic.attach
                      (localCtx.2 (some { locals := ctx.locals, bound := value.bound })) failure.2.t failure.2.env).bind
                        fun err => Body.lift (.ok (.Err err, failure.2))

/-- frame §4.1, plan §4 row 4: Physical, transfer, interner-free worker names, `NamesKey`,
string-arena, and error-attachment run frame for `nbe.diagnostic.verdict` on both `.Ok` and
`.Err` verdicts (including `take_failure`, native-stop, every iteration of `exception`, and
both `error.ErrorDiagnostic.attach` sites), parameterized over HostRef's signed `quote` and
`ty_value` worker specs. -/
theorem diagnostic_verdict_phys_frameP {α : Type}
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r : core.result.Result α nbe.Fail}
    {r' : core.result.Result α (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    (hTyValue : EngineTyValueWorkerPhysRunSpec)
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (workerVerdictBody en r).eval (workerVerdictBody en r).entry q = .ok ((r', en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧
      en'.t.scope.strs = en.t.scope.strs ∧
      (TermStringsUtf8 en.t → TermStringsUtf8 en'.t) ∧
      (∀ a, r' = .Ok a → r = .Ok a ∧ en' = en) ∧
      (WorkerEngineNamesOK rows en → ∀ err, r' = .Err err →
        ErrorPhysOK err en'.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms)) := by
  unfold workerVerdictBody at run
  cases r with
  | Ok a =>
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    have hrefl := WorkerVerdictPost.refl (rows := rows) hwf hp
    exact ⟨hrefl.1, hrefl.2, hrefl.termStrings, fun _ h => ⟨by cases h; rfl, rfl⟩,
      fun _ _ h => by cases h⟩
  | Err failR =>
    obtain ⟨⟨f, en1⟩, htake, run⟩ := body_bind_lift_ok run
    obtain ⟨hp1, _, hfExpr, hfNames⟩ := takeFailure_workerPost (rows := rows) hwf hp htake
    obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
    by_cases hw : core.option.Option.is_some wanted = true
    · replace run := (body_dite_pos hw).symm.trans run
      obtain ⟨done, _⟩ := body_lift_ok run
      obtain ⟨d, hdiag, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      have hno : ErrorNoStorage (.Unsupported d) := by
        change error.Diagnostic.Insts.CoreConvertFromShared0Str.from _ = .ok d at hdiag
        unfold error.Diagnostic.Insts.CoreConvertFromShared0Str.from at hdiag
        obtain ⟨s, _, hdiag⟩ := bind_eq_ok hdiag
        change error.Diagnostic.Insts.CoreConvertFromString.from s = .ok d at hdiag
        unfold error.Diagnostic.Insts.CoreConvertFromString.from at hdiag
        obtain ⟨_, _, hdiag⟩ := bind_eq_ok hdiag
        unfold error.Diagnostic.new at hdiag
        cases Result.ok_injective hdiag
        rfl
      refine ⟨hp1.1, hp1.2, hp1.termStrings, (fun _ h => by cases h), fun _ err he => ?_⟩
      cases he
      exact ⟨(fun _ hs => by rw [hno] at hs; cases hs),
        (fun _ _ hs => by rw [hno] at hs; cases hs)⟩
    · replace run := (body_dite_neg hw).symm.trans run
      obtain ⟨⟨err, en2⟩, afterExc, excRun, run⟩ := body_bind_ok run
      obtain ⟨hc2, hW2, hNo2, legalExc⟩ := workerException_physP (rows := rows) hQuote hTyValue
        hp1.wf hp1.phys hfExpr legal excRun
      have hp12 : WorkerVerdictPost rows en en2 :=
        (hp1.core.trans hc2).toVerdictPost (fun hW => hW2 (hfNames hW) (hp1.1.2.1 hW))
      obtain ⟨⟨localCtx, back⟩, hctx, run⟩ := body_bind_lift_ok run
      have hback := contextBackNoStorage hNo2 hctx
      have finish {next : Option error.LocalContext} {attached : error_ast.Error error.Diagnostic}
          {qA w : Cursor pureSignature}
          (legalA : AllReplies (LegalReply pureClosures own) qA)
          (ha : (Twin.Body.Kernel.error.ErrorDiagnostic.attach (back next) en2.t en2.env).eval
            (Twin.Body.Kernel.error.ErrorDiagnostic.attach (back next) en2.t en2.env).entry qA =
            .ok (attached, w))
          (hout : Result.ok (.Err attached, en2) = Result.ok (r', en')) :
          WorkerEnginePhysRunPost rows en en' ∧
            en'.t.scope.strs = en.t.scope.strs ∧
            (TermStringsUtf8 en.t → TermStringsUtf8 en'.t) ∧
            (∀ a, r' = .Ok a → core.result.Result.Err failR = .Ok a ∧ en' = en) ∧
            (WorkerEngineNamesOK rows en → ∀ e, r' = .Err e →
              ErrorPhysOK e en'.env.names ∧
              (TermStringsUtf8 en.t → ∀ storage, errorStorage e = some storage →
                TermStringsUtf8 storage.terms)) := by
        cases Result.ok_injective hout
        refine ⟨hp12.1, hp12.2, hp12.termStrings, (fun _ h => by cases h), fun hW e he => ?_⟩
        have hW2 := hp12.1.2.1 hW
        have hprior : ErrorPhysOK (back next) en'.env.names :=
          fun _ hs => by rw [hback next] at hs; cases hs
        have hstrPrior : TermStringsUtf8 en'.t → ∀ st, errorStorage (back next) = some st →
            TermStringsUtf8 st.terms :=
          fun _ _ hs => by rw [hback next] at hs; cases hs
        obtain ⟨hErrOK, hErrStr⟩ := error_attach_phys_frameP hp12.phys.terms hW2.tNames
          hprior hstrPrior legalA ha
        cases he
        exact ⟨hErrOK, fun hUtf8 => hErrStr (hp12.termStrings hUtf8)⟩
      cases localCtx with
      | none =>
        obtain ⟨attached, _, ha, run⟩ := body_bind_ok run
        obtain ⟨done, _⟩ := body_lift_ok run
        exact finish legalExc ha done
      | some _ =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨attached, _, ha, run⟩ := body_bind_ok run
        obtain ⟨done, _⟩ := body_lift_ok run
        exact finish legalExc ha done

/-- Instantiation of `diagnostic_verdict_phys_frameP` for the monomorphized
`nbe.diagnostic.verdict` Twin body called by `nbe.Engine.infer_term`. -/
theorem diagnostic_verdict_infer_phys_frameP
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r : core.result.Result nbe.V nbe.Fail}
    {r' : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hQuote : EngineQuoteWorkerPhysRunSpec)
    (hTyValue : EngineTyValueWorkerPhysRunSpec)
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1 en r).eval
      (Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1 en r).entry q =
      .ok ((r', en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧
      en'.t.scope.strs = en.t.scope.strs ∧
      (TermStringsUtf8 en.t → TermStringsUtf8 en'.t) ∧
      (∀ a, r' = .Ok a → r = .Ok a ∧ en' = en) ∧
      (WorkerEngineNamesOK rows en → ∀ err, r' = .Err err →
        ErrorPhysOK err en'.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms)) := by
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body] at run
  exact diagnostic_verdict_phys_frameP hQuote hTyValue hwf hp legal run

end Layered.Stateful
