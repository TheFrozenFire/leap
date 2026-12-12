import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.UniverseSubstitute

/-! Source replay for expression and universe substitutions in the worker. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Layered.Session Layered.Stateful

private abbrev LevelHintsOK (t : term.Terms) : Prop :=
  ∀ fm, t.u.map.base.deref.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev UniverseReplayOK (t : term.Terms) : Prop :=
  ArenaWF t.u.levels ∧ LevelHintsOK t

private theorem term.Terms.instantiate_levels.subst_levels_loop_src_with_wf
    {ps us : Slice U32} {iter : core.slice.iter.Iter U32} {t : term.Terms}
    {out : alloc.vec.Vec U32} {r : term.Terms × alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : UniverseReplayOK t) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok r ∧
      r.1.scope = t.scope ∧ UniverseReplayOK r.1 := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter U32 × term.Terms × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (r : term.Terms × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (UniverseReplayOK p.2.2.2.1 → AllReplies (LegalReply pureClosures own) start →
        term.Terms.instantiate_levels.subst_levels_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok r ∧
          r.1.scope = p.2.2.2.1.scope ∧ UniverseReplayOK r.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (ps, us, iter, t, out) q r rest run).2 wf legal
  intro _ ⟨ps, us, iter, t, out⟩ calls ih start value finish run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [term.Terms.instantiate_levels.subst_levels_loop.eq_def]
  obtain ⟨⟨current, iter'⟩, next, run⟩ := bind_lift_ok run
  rw [next, bind_ok]
  cases current with
  | none =>
    have result := (MBody.evalWith_lift_ok run).1
    refine ⟨result, ?_⟩
    cases Result.ok_injective result
    exact ⟨rfl, wf⟩
  | some l =>
    obtain ⟨⟨i, t'⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨source, scope, wf'⟩ := term.Terms.subst_level_src_with_wf wf.1 wf.2 legal step
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    obtain ⟨out', pushed, run⟩ := bind_lift_ok run
    dsimp only at source pushed ⊢
    change (do
      let (i, t') ← t.subst_level l ps us
      let out' ← out.push i
      term.Terms.instantiate_levels.subst_levels_loop ps us iter' t' out') = Result.ok value ∧ _
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [pushed, bind_ok]
    obtain ⟨source, resultScope, resultWF⟩ :=
      (ih () (ps, us, iter', t', out') mid _ finish (MBody.evalWith_call_ok run)).2
        wf' (allReplies_suffix (pre ▸ legal))
    exact ⟨source, resultScope.trans scope, resultWF⟩

private theorem term.Terms.instantiate_levels.subst_levels_src_with_wf
    {t : term.Terms} {ls ps us : Slice U32} {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : UniverseReplayOK t) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r ∧ r.2.scope = t.scope ∧
      UniverseReplayOK r.2 := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels.eq_body] at run
  unfold term.Terms.instantiate_levels.subst_levels
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t', out⟩, _, loop, finish⟩ := body_bind_ok run
  obtain ⟨source, scope, resultWF⟩ :=
    term.Terms.instantiate_levels.subst_levels_loop_src_with_wf wf legal loop
  rw [iter, bind_ok, source, bind_ok]
  have result := (body_lift_ok finish).1
  refine ⟨result, ?_⟩
  obtain ⟨ua, _, result⟩ := bind_eq_ok result
  cases Result.ok_injective result
  exact ⟨scope, resultWF⟩

private abbrev InstantiationWF (t : term.Terms) : Prop :=
  TermStoreWF t.scope ∧ HintBasesUnpacked t.scope.hints ∧ UniverseReplayOK t

private abbrev InstantiateCache :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev InstantiateResult := U32 × term.Terms × InstantiateCache

private abbrev InstantiateSelection := (term.Terms × InstantiateCache × expr_ast.Node) ⊕ InstantiateResult

private def instantiateSelectionWF : InstantiateSelection → Prop
  | .inl (t, _, _) => InstantiationWF t
  | .inr p => InstantiationWF p.2.1

private theorem substitute_bind {A B : Type} {first : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (source : first = Result.ok a ∧ P a)
    (finish : P a → next a = Result.ok b ∧ Q b) :
    Std.bind first next = Result.ok b ∧ Q b := by
  rw [source.1, bind_ok]
  exact finish source.2

private theorem InstantiationWF.of_scope_eq {t t' : term.Terms} (wf : InstantiationWF t)
    (scope : t'.scope = t.scope) (levels : UniverseReplayOK t') : InstantiationWF t' :=
  ⟨scope.symm ▸ wf.1, scope.symm ▸ wf.2.1, levels⟩

private theorem InstantiationWF.node {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (wf : InstantiationWF t) (run : t.node node = Result.ok (out, t')) : InstantiationWF t' := by
  obtain ⟨u, post⟩ := Layered.Terms.terms_node_spec wf.1 run
  exact ⟨post.1, (terms_node_backing run).2.hintBasesUnpacked wf.2.1, by simpa [UniverseReplayOK, LevelHintsOK, u] using wf.2.2⟩

set_option hygiene false in
local macro "instantiate_child " value:ident : tactic => `(tactic| (
  obtain ⟨⟨$value, _, _⟩, mid, child, step⟩ := bind_call_ok step
  obtain ⟨⟨_, pre⟩, replay⟩ := ih () _ _ _ _ child
  obtain ⟨source, childWF⟩ := replay wf stepLegal
  dsimp only at source
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at step ⊢
  replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
  replace wf := childWF
))

set_option maxHeartbeats 6000000 in
-- Agreement follows the node-view dispatch and carries the updated store through each child.
private theorem term.Terms.instantiate_levels.go_src_with_wf
    {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstantiateCache}
    {r : InstantiateResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : InstantiationWF t) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.go t e ps us cache = Result.ok r ∧ InstantiationWF r.2.1 := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.go.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × Slice U32 × Slice U32 × InstantiateCache)
      (start : Cursor pureSignature) (r : InstantiateResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (InstantiationWF p.1 → AllReplies (LegalReply pureClosures own) start →
        term.Terms.instantiate_levels.go p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = Result.ok r ∧
          InstantiationWF r.2.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (t, e, ps, us, cache) q r rest run).2 wf legal
  intro _ ⟨t, e, ps, us, cache⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [term.Terms.instantiate_levels.go.eq_def]
  obtain ⟨s, deref, run⟩ := bind_lift_ok run
  change Result.ok t.scope = Result.ok s at deref
  cases Result.ok_injective deref
  obtain ⟨poly, mid, isPoly, run⟩ := bind_body_ok run
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok,
    scope_backend.Storage.polymorphic_at_src wf.1.packed legal isPoly, bind_ok]
  by_cases polyYes : poly = true
  · rw [ite_eq_left polyYes]
    replace run := (evalWith_dite_pos polyYes).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ isPoly
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    rw [lookup, bind_ok]
    cases cached with
    | some index =>
      have result := (MBody.evalWith_lift_ok run).1
      refine ⟨result, ?_⟩
      cases Result.ok_injective result
      exact wf
    | none =>
      dsimp only at run ⊢
      obtain ⟨s, deref, run⟩ := bind_lift_ok run
      change Result.ok t.scope = Result.ok s at deref
      cases Result.ok_injective deref
      simp only [bind_ok]
      obtain ⟨node, mid, read, run⟩ := bind_body_ok run
      rw [scope_backend.Storage.view_node_src wf.1.packed wf.1.extra legal read, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨selection, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
      have stepLegal := legal
      replace legal := allReplies_suffix (pre ▸ legal)
      refine substitute_bind (a := selection) (P := instantiateSelectionWF)
        (Q := fun p : InstantiateResult => InstantiationWF p.2.1) ?_ ?_
      · cases node
        all_goals dsimp only at step ⊢
        all_goals try
          (have result := (MBody.evalWith_lift_ok step).1
           refine ⟨result, ?_⟩
           cases Result.ok_injective result
           exact wf)
        case «Sort» l =>
          obtain ⟨⟨_, t'⟩, _, call, step⟩ := bind_body_ok step
          obtain ⟨source, scope, levels⟩ :=
            term.Terms.subst_level_src_with_wf wf.2.2.1 wf.2.2.2 stepLegal call
          rw [source, bind_ok]
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf.of_scope_eq scope levels
        case Const n empty =>
          obtain ⟨⟨t', ls⟩, mid, arguments, step⟩ := MBody.evalWith_bind_ok step
          refine substitute_bind (a := (t', ls)) (P := fun p => InstantiationWF p.1) ?_ ?_
          · by_cases isEmpty : empty = true
            · rw [ite_eq_left isEmpty]
              replace arguments := (evalWith_dite_pos isEmpty).symm.trans arguments
              have result := (MBody.evalWith_lift_ok arguments).1
              refine ⟨result, ?_⟩
              obtain ⟨_, _, out⟩ := bind_eq_ok result
              cases Result.ok_injective out
              exact wf
            · rw [ite_eq_right isEmpty]
              replace arguments := (evalWith_dite_neg isEmpty).symm.trans arguments
              obtain ⟨s, deref, arguments⟩ := bind_lift_ok arguments
              change Result.ok t.scope = Result.ok s at deref
              cases Result.ok_injective deref
              obtain ⟨args, mid, read, arguments⟩ := bind_body_ok arguments
              rw [scope_backend.Storage.const_universe_args_src wf.1.packed wf.1.level_args stepLegal read, bind_ok]
              obtain ⟨_, pre⟩ := body_prefix _ _ read
              replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
              obtain ⟨_, slice, arguments⟩ := bind_lift_ok arguments
              rw [slice, bind_ok]
              obtain ⟨⟨_, _⟩, _, substRun, arguments⟩ := bind_body_ok arguments
              obtain ⟨source, scope, levels⟩ :=
                term.Terms.instantiate_levels.subst_levels_src_with_wf wf.2.2 stepLegal substRun
              rw [source, bind_ok]
              have result := (MBody.evalWith_lift_ok arguments).1
              refine ⟨result, ?_⟩
              cases Result.ok_injective result
              exact wf.of_scope_eq scope levels
          · intro wf
            have result := (MBody.evalWith_lift_ok step).1
            refine ⟨result, ?_⟩
            cases Result.ok_injective result
            exact wf
        case App | Lam | Pi =>
          instantiate_child lhs
          instantiate_child rhs
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        case Let =>
          instantiate_child domain
          instantiate_child val
          instantiate_child body
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        case Proj =>
          instantiate_child arg
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
      · intro wf
        cases selection with
        | inr saved =>
          have result := (MBody.evalWith_lift_ok run).1
          refine ⟨result, ?_⟩
          cases Result.ok_injective result
          exact wf
        | inl selected =>
          obtain ⟨termStore, cache, node⟩ := selected
          dsimp only [instantiateSelectionWF] at wf
          dsimp only at run ⊢
          obtain ⟨s, deref, run⟩ := bind_lift_ok run
          change Result.ok termStore.scope = Result.ok s at deref
          cases Result.ok_injective deref
          simp only [Aeneas.Std.uncurry_apply_pair]
          rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref termStore = Result.ok termStore.scope from rfl,
            bind_ok]
          obtain ⟨same, mid, compare, run⟩ := bind_body_ok run
          rw [scope_backend.Storage.same_node_src wf.1.packed.base wf.1.extra.base wf.1.level_args.base
            wf.1.nats.base wf.1.strs.base legal compare, bind_ok]
          by_cases equal : same = true
          · rw [ite_eq_left equal]
            replace run := (evalWith_dite_pos equal).symm.trans run
            have result := (MBody.evalWith_lift_ok run).1
            refine ⟨result, ?_⟩
            obtain ⟨_, _, result⟩ := bind_eq_ok result
            cases Result.ok_injective result
            exact wf
          · rw [ite_eq_right equal]
            replace run := (evalWith_dite_neg equal).symm.trans run
            obtain ⟨_, pre⟩ := body_prefix _ _ compare
            obtain ⟨⟨_, _⟩, _, made, run⟩ := bind_body_ok run
            have source := term.Terms.node_src wf.1 wf.2.2.1 wf.2.1
              (allReplies_suffix (pre ▸ legal)) made
            rw [source, bind_ok]
            try simp only [Aeneas.Std.uncurry_apply_pair]
            have result := (MBody.evalWith_lift_ok run).1
            refine ⟨result, ?_⟩
            obtain ⟨_, _, result⟩ := bind_eq_ok result
            cases Result.ok_injective result
            exact wf.node source
  · rw [ite_eq_right polyYes]
    replace run := (evalWith_dite_neg polyYes).symm.trans run
    have result := (MBody.evalWith_lift_ok run).1
    refine ⟨result, ?_⟩
    cases Result.ok_injective result
    exact wf

set_option hygiene false in
local macro "instantiate_cache_finish" : tactic => `(tactic| (
  repeat' (obtain ⟨_, stepSource, run⟩ := body_bind_lift_ok run
           refine (Leap.Host.Accessors.bind_ok_of stepSource).trans ?_
           try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢)
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  have source := (term.Terms.instantiate_levels.go_src_with_wf (run := go)
    (legal := legal) (wf := by exact wf)).1
  erw [source, bind_ok]
  exact (body_lift_ok run).1
))

/-- A returning universe instantiation over mapped arenas agrees with the source call. -/
theorem term.Terms.instantiate_levels_src
    {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope) (hints : HintBasesUnpacked t.scope.hints)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (r, rest)) :
    t.instantiate_levels e ps us = Result.ok r := by
  have wf : InstantiationWF t := ⟨terms, hints, levels, levelMap⟩
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.eq_body] at run
  unfold term.Terms.instantiate_levels
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noParams : empty = true
  · rw [ite_eq_left noParams]
    exact (body_lift_ok ((body_dite_pos noParams).symm.trans run)).1
  · rw [ite_eq_right noParams]
    replace run := (body_dite_neg noParams).symm.trans run
    obtain ⟨s, deref, run⟩ := body_bind_lift_ok run
    change Result.ok t.scope = Result.ok s at deref
    cases Result.ok_injective deref
    rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
    obtain ⟨poly, mid, read, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.polymorphic_at_src terms.packed legal read, bind_ok]
    by_cases isPoly : poly = true
    · rw [ite_eq_left isPoly]
      replace run := (body_dite_pos isPoly).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨identical, mid, check, run⟩ := body_bind_ok run
      rw [verified_level_subst.identity_src levels.base legal check, bind_ok]
      by_cases identity : identical = true
      · rw [ite_eq_left identity]
        exact (body_lift_ok ((body_dite_pos identity).symm.trans run)).1
      · rw [ite_eq_right identity]
        replace run := (body_dite_neg identity).symm.trans run
        obtain ⟨_, pre⟩ := body_prefix _ _ check
        replace legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨⟨memo, emptyMemo⟩, take, run⟩ := body_bind_lift_ok run
        rw [take, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨newParams, compare, run⟩ := body_bind_lift_ok run
        erw [compare, bind_ok]
        by_cases paramsChanged : newParams = true
        · rw [ite_eq_left paramsChanged]
          replace run := (body_dite_pos paramsChanged).symm.trans run
          instantiate_cache_finish
        · rw [ite_eq_right paramsChanged]
          replace run := (body_dite_neg paramsChanged).symm.trans run
          obtain ⟨newLevels, compare, run⟩ := body_bind_lift_ok run
          erw [compare, bind_ok]
          by_cases levelsChanged : newLevels = true
          · rw [ite_eq_left levelsChanged]
            replace run := (body_dite_pos levelsChanged).symm.trans run
            instantiate_cache_finish
          · rw [ite_eq_right levelsChanged]
            replace run := (body_dite_neg levelsChanged).symm.trans run
            instantiate_cache_finish
    · rw [ite_eq_right isPoly]
      exact (body_lift_ok ((body_dite_neg isPoly).symm.trans run)).1

end Leap.Host.Transfer
