import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.UniverseSubstitute
import LeapRefinement.Host.Twin.Bodies.L014_1
import LeapRefinement.Host.Twin.Bodies.L015_1

/-! Source replay for expression and universe substitutions in the worker. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Layered.Stateful

private abbrev LevelHintsOK (t : term.Terms) : Prop :=
  ∀ fm, t.u.map.base.deref.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev UniverseReplayOK (t : term.Terms) : Prop :=
  ArenaWF t.u.levels ∧ LevelHintsOK t

private theorem term.Terms.instantiate_levels.subst_levels_loop_src_with_wf
    {ps us : Slice U32} {iter : core.slice.iter.Iter U32} {t : term.Terms}
    {out : alloc.vec.Vec U32} {r : term.Terms × alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok r ∧
      r.1.scope = t.scope ∧ UniverseReplayOK r.1 := by
  have wf : UniverseReplayOK t := ⟨levels, levelMap⟩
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
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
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
    term.Terms.instantiate_levels.subst_levels_loop_src_with_wf levels levelMap legal loop
  rw [iter, bind_ok, source, bind_ok]
  have result := (body_lift_ok finish).1
  refine ⟨result, ?_⟩
  obtain ⟨ua, _, result⟩ := bind_eq_ok result
  cases Result.ok_injective result
  exact ⟨scope, resultWF⟩

private abbrev InstantiationWF (t : term.Terms) : Prop :=
  TermStoreWF t.scope ∧ UniverseReplayOK t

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
  ⟨scope.symm ▸ wf.1, levels⟩

private theorem InstantiationWF.node {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (wf : InstantiationWF t) (run : t.node node = Result.ok (out, t')) : InstantiationWF t' := by
  obtain ⟨u, post⟩ := Layered.Terms.terms_node_spec wf.1 run
  exact ⟨post.1, by simpa [UniverseReplayOK, LevelHintsOK, u] using wf.2⟩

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

-- Agreement follows the node-view dispatch and carries the updated store through each child.
private theorem term.Terms.instantiate_levels.go_src_with_wf
    {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstantiateCache}
    {r : InstantiateResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).entry q =
        Result.ok (r, rest)) :
    term.Terms.instantiate_levels.go t e ps us cache = Result.ok r ∧ InstantiationWF r.2.1 := by
  have wf : InstantiationWF t := ⟨terms, levels, levelMap⟩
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
            term.Terms.subst_level_src_with_wf wf.2.1 wf.2.2 stepLegal call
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
                term.Terms.instantiate_levels.subst_levels_src_with_wf wf.2.1 wf.2.2 stepLegal substRun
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
            have source := term.Terms.node_src wf.1 wf.2.1
              (allReplies_suffix (pre ▸ legal)) made
            rw [source, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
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
    (legal := legal) (terms := by exact wf.1) (levels := by exact wf.2.1) (levelMap := by exact wf.2.2)).1
  erw [source, bind_ok]
  exact (body_lift_ok run).1
))

/-- A returning universe instantiation over mapped arenas agrees with the source call. -/
theorem term.Terms.instantiate_levels_src
    {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (levels : ArenaWF t.u.levels)
    (levelMap : ∀ fm, t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (r, rest)) :
    t.instantiate_levels e ps us = Result.ok r := by
  have wf : InstantiationWF t := ⟨terms, levels, levelMap⟩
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

section ScopeSubstitution

open Layered.Terms
local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

private abbrev ScopeReplayOK (s : scope_backend.Storage) : Prop :=
  TermStoreWF s

private abbrev ScopeResult := Option U32 × scope_backend.Storage
private abbrev ScopeSelection := (scope_backend.Storage × scope_store.Shape) ⊕ ScopeResult

private def ScopeSelectionOK : ScopeSelection → Prop
  | .inl p => ScopeReplayOK p.1
  | .inr p => ScopeReplayOK p.2

private theorem scope_intern_wf {s s' : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32} (wf : ScopeReplayOK s)
    (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok (out, s')) :
    ScopeReplayOK s' :=
  scope_intern_storeWF wf source

set_option hygiene false in
local macro "scope_return " step:ident : tactic => `(tactic| (
  have result := (MBody.evalWith_lift_ok $step).1
  refine ⟨result, ?_⟩
  cases Result.ok_injective result
  exact wf
))

set_option hygiene false in
local macro "scope_child " result:ident : tactic => `(tactic| (
  obtain ⟨⟨$result, _⟩, mid, child, step⟩ := bind_call_ok step
  obtain ⟨⟨_, pre⟩, replay⟩ := ih () _ _ _ _ child
  obtain ⟨source, childWF⟩ := replay wf stepLegal
  dsimp only at source
  rw [source]
  simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at step ⊢
  replace stepLegal := allReplies_suffix (pre ▸ stepLegal)
  replace wf := childWF
))

set_option hygiene false in
local macro "scope_more" : tactic => `(tactic| (
  scope_child childResult
  cases childResult
  on_goal 1 => scope_return step
))

set_option hygiene false in
local macro "scope_enter_binder" : tactic => `(tactic| (
  obtain ⟨increased, arity, step⟩ := bind_lift_ok step
  rw [arity, bind_ok]
  cases increased
  on_goal 1 => scope_return step
))

set_option hygiene false in
local macro "scope_structural_cases" : tactic => `(tactic| (
  case Rigid =>
    scope_return step
  case App =>
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Bind =>
    scope_enter_binder
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Let =>
    scope_enter_binder
    scope_more
    scope_more
    scope_child finalResult
    cases finalResult <;> scope_return step
  case Proj =>
    scope_child finalResult
    cases finalResult <;> scope_return step
))

set_option hygiene false in
local macro "scope_read_bound" : tactic => `(tactic| (
  obtain ⟨bound, mid, read, run⟩ := bind_body_ok run
  have source : scope_store.Store.bound SI s e = Result.ok bound :=
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.bound_src wf.packed.base wf.wide_masks.base legal read
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨threshold, cast, run⟩ := bind_lift_ok run
  rw [cast, bind_ok]
))

set_option hygiene false in
local macro "scope_read_shape" : tactic => `(tactic| (
  obtain ⟨shape, mid, read, run⟩ := bind_body_ok run
  have direct := scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape_src
    wf.packed.base wf.extra.base legal read
  have source : scope_store.Store.shape SI s e = Result.ok shape := direct
  first | rw [direct, bind_ok] | rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨selection, mid, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
  have stepLegal := legal
  replace legal := allReplies_suffix (pre ▸ legal)
  refine substitute_bind (a := selection) (P := ScopeSelectionOK)
    (Q := fun p : ScopeResult => ScopeReplayOK p.2) ?_ ?_
))

set_option hygiene false in
local macro "scope_intern" : tactic => `(tactic| (
  obtain ⟨s, shape⟩ := selected
  dsimp only [ScopeSelectionOK] at wf
  simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨⟨result, store'⟩, mid, internRun, run⟩ := bind_body_ok run
  have source := scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern_src wf legal internRun
  rw [source, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  replace wf := scope_intern_wf wf source
))

-- The recursive calls may extend the arenas before the parent interns its shifted node.
private theorem verified_scope_engine.shift_src_with_wf
    {s : scope_backend.Storage} {e cutoff amount : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.shift.Storage s e cutoff amount).eval
      (Twin.Body.Kernel.verified_scope_engine.shift.Storage s e cutoff amount).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.shift SI s e cutoff amount = Result.ok r ∧ ScopeReplayOK r.2 := by
  rw [Twin.Body.Kernel.verified_scope_engine.shift.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.shift SI p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok r ∧ ScopeReplayOK r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, cutoff, amount) q r rest run).2 wf legal
  intro _ ⟨s, e, cutoff, amount⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.shift.eq_def]
  by_cases zero : amount = 0#u32
  · rw [ite_eq_left zero]
    replace run := (evalWith_dite_pos zero).symm.trans run
    scope_return run
  · rw [ite_eq_right zero]
    replace run := (evalWith_dite_neg zero).symm.trans run
    scope_read_bound
    by_cases small : bound ≤ threshold
    · rw [ite_eq_left small]
      replace run := (evalWith_dite_pos small).symm.trans run
      scope_return run
    · rw [ite_eq_right small]
      replace run := (evalWith_dite_neg small).symm.trans run
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          have source := (MBody.evalWith_lift_ok step).1
          refine ⟨source, ?_⟩
          obtain ⟨shifted, _, source⟩ := bind_eq_ok source
          cases shifted <;> (cases Result.ok_injective source; exact wf)
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result <;> scope_return run

private theorem scope_save_subst_wf {s s' : scope_backend.Storage} {e value depth r : U32}
    (wf : ScopeReplayOK s) (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e value depth r = Result.ok s') :
    ScopeReplayOK s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at source
  unwind source
  all_goals
    cases Result.ok_injective source
    cases wf
    constructor <;> assumption

private theorem scope_save_block_wf {s s' : scope_backend.Storage} {e depth r : U32}
    (wf : ScopeReplayOK s) (source : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e depth r = Result.ok s') :
    ScopeReplayOK s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at source
  obtain ⟨_, _, source⟩ := bind_eq_ok source
  cases Result.ok_injective source
  cases wf
  constructor <;> assumption

set_option hygiene false in
local macro "scope_shift_argument" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, shiftRun, step⟩ := bind_body_ok step
  obtain ⟨source, shiftedWF⟩ := verified_scope_engine.shift_src_with_wf wf stepLegal shiftRun
  rw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  replace wf := shiftedWF
  scope_return step
))
-- The traversal carries the returned storage through recursive calls and the cache write.
private theorem verified_scope_engine.subst_src_with_wf
    {s : scope_backend.Storage} {e argument depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.subst.Storage s e argument depth).eval
      (Twin.Body.Kernel.verified_scope_engine.subst.Storage s e argument depth).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.subst SI s e argument depth = Result.ok r ∧ ScopeReplayOK r.2 := by
  rw [Twin.Body.Kernel.verified_scope_engine.subst.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.subst SI p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok r ∧ ScopeReplayOK r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, argument, depth) q r rest run).2 wf legal
  intro _ ⟨s, e, argument, depth⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.subst.eq_def]
  scope_read_bound
  by_cases small : bound ≤ threshold
  · rw [ite_eq_left small]
    replace run := (evalWith_dite_pos small).symm.trans run
    scope_return run
  · rw [ite_eq_right small]
    replace run := (evalWith_dite_neg small).symm.trans run
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    have lookupSource : scope_store.Store.cached_subst SI s e argument depth = Result.ok cached := lookup
    rw [lookupSource, bind_ok]
    cases cached with
    | some index => scope_return run
    | none =>
      dsimp only at run ⊢
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          obtain ⟨⟨replaceIndex, index⟩, find, step⟩ := bind_lift_ok step
          rw [find, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          by_cases replaceIt : replaceIndex = true
          · rw [ite_eq_left replaceIt]
            replace step := (evalWith_dite_pos replaceIt).symm.trans step
            scope_shift_argument
          · rw [ite_eq_right replaceIt]
            replace step := (evalWith_dite_neg replaceIt).symm.trans step
            scope_return step
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result with
          | none => scope_return run
          | some index =>
            dsimp only at run ⊢
            obtain ⟨store3, saved, run⟩ := bind_lift_ok run
            have ret := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective ret
            rw [saved, bind_ok]
            exact ⟨rfl, scope_save_subst_wf (value := argument) wf saved⟩

-- The traversal carries the returned storage through recursive calls and the cache write.
private theorem verified_scope_engine.block_src_with_wf
    {s : scope_backend.Storage} {e depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.verified_scope_engine.block.Storage s e depth).eval
      (Twin.Body.Kernel.verified_scope_engine.block.Storage s e depth).entry q =
        Result.ok (r, rest)) :
    verified_scope_engine.block SI s e depth = Result.ok r ∧ ScopeReplayOK r.2 := by
  rw [Twin.Body.Kernel.verified_scope_engine.block.Storage.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × U32 × U32)
      (start : Cursor pureSignature) (r : ScopeResult) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ScopeReplayOK p.1 → AllReplies (LegalReply pureClosures own) start →
        verified_scope_engine.block SI p.1 p.2.1 p.2.2 = Result.ok r ∧ ScopeReplayOK r.2)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (s, e, depth) q r rest run).2 wf legal
  intro _ ⟨s, e, depth⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro wf legal
  dsimp only at run ⊢
  rw [verified_scope_engine.block.eq_def]
  scope_read_bound
  by_cases small : bound ≤ threshold
  · rw [ite_eq_left small]
    replace run := (evalWith_dite_pos small).symm.trans run
    scope_return run
  · rw [ite_eq_right small]
    replace run := (evalWith_dite_neg small).symm.trans run
    obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
    have lookupSource : scope_store.Store.cached_block SI s e depth = Result.ok cached := lookup
    rw [lookupSource, bind_ok]
    cases cached with
    | some index => scope_return run
    | none =>
      dsimp only at run ⊢
      scope_read_shape
      · cases shape
        all_goals dsimp only at step ⊢
        case Bound index =>
          obtain ⟨countValue, count, step⟩ := bind_lift_ok step
          rw [count, bind_ok]
          obtain ⟨limit, cast, step⟩ := bind_lift_ok step
          rw [cast, bind_ok]
          by_cases oversized : countValue > limit
          · rw [ite_eq_left oversized]
            replace step := (evalWith_dite_pos oversized).symm.trans step
            scope_return step
          · rw [ite_eq_right oversized]
            replace step := (evalWith_dite_neg oversized).symm.trans step
            obtain ⟨_, cast, step⟩ := bind_lift_ok step
            rw [cast, bind_ok]
            obtain ⟨⟨replaceIndex, index⟩, find, step⟩ := bind_lift_ok step
            rw [find, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair]
            by_cases replaceIt : replaceIndex = true
            · rw [ite_eq_left replaceIt]
              replace step := (evalWith_dite_pos replaceIt).symm.trans step
              obtain ⟨_, cast, step⟩ := bind_lift_ok step
              rw [cast, bind_ok]
              obtain ⟨_, argument, step⟩ := bind_lift_ok step
              rw [argument, bind_ok]
              scope_shift_argument
            · rw [ite_eq_right replaceIt]
              replace step := (evalWith_dite_neg replaceIt).symm.trans step
              scope_return step
        scope_structural_cases
      · intro wf
        cases selection with
        | inr out => scope_return run
        | inl selected =>
          scope_intern
          cases result with
          | none => scope_return run
          | some index =>
            dsimp only at run ⊢
            obtain ⟨store3, saved, run⟩ := bind_lift_ok run
            have ret := (MBody.evalWith_lift_ok run).1
            cases Result.ok_injective ret
            rw [saved, bind_ok]
            exact ⟨rfl, scope_save_block_wf wf saved⟩

private theorem scope_set_arguments_wf {s s' : scope_backend.Storage} {values : alloc.vec.Vec U32}
    (wf : ScopeReplayOK s) (source : s.set_arguments values = Result.ok s') :
    ScopeReplayOK s' := by
  unfold scope_backend.Storage.set_arguments at source
  unwind source
  all_goals
    cases Result.ok_injective source
    cases wf
    constructor <;> assumption

private theorem scope_backend.Storage.single_src
    {s : scope_backend.Storage} {e value depth : U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.single s e value depth).eval
      (Twin.Body.Kernel.scope_backend.Storage.single s e value depth).entry q =
        Result.ok (r, rest)) :
    s.single e value depth = Result.ok r := by
  rw [Twin.Body.Kernel.scope_backend.Storage.single.eq_body] at run
  exact (verified_scope_engine.subst_src_with_wf wf legal run).1

private theorem scope_backend.Storage.many_src
    {s : scope_backend.Storage} {e : U32} {values : alloc.vec.Vec U32}
    {r : ScopeResult} {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.many s e values).eval
      (Twin.Body.Kernel.scope_backend.Storage.many s e values).entry q = Result.ok (r, rest)) :
    s.many e values = Result.ok r := by
  rw [Twin.Body.Kernel.scope_backend.Storage.many.eq_body] at run
  unfold scope_backend.Storage.many
  obtain ⟨empty, source, run⟩ := body_bind_lift_ok run
  rw [source, bind_ok]
  by_cases noValues : empty = true
  · rw [ite_eq_left noValues]
    exact (body_lift_ok ((body_dite_pos noValues).symm.trans run)).1
  · rw [ite_eq_right noValues]
    replace run := (body_dite_neg noValues).symm.trans run
    obtain ⟨bound, mid, read, run⟩ := body_bind_ok run
    have boundSource := scope_backend.Storage.short_bound_at_src wf.packed legal read
    rw [boundSource, bind_ok]
    by_cases closed : bound = 0#u16
    · rw [ite_eq_left closed]
      exact (body_lift_ok ((body_dite_pos closed).symm.trans run)).1
    · rw [ite_eq_right closed]
      replace run := (body_dite_neg closed).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨bound', mid, read, run⟩ := body_bind_ok run
      have same := Result.ok_injective
        (boundSource.symm.trans (scope_backend.Storage.short_bound_at_src wf.packed legal read))
      subst bound'
      simp only [bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      by_cases one : bound = 1#u16
      · rw [ite_eq_left one]
        replace run := (body_dite_pos one).symm.trans run
        obtain ⟨_, offset, run⟩ := body_bind_lift_ok run
        rw [offset, bind_ok]
        obtain ⟨_, index, run⟩ := body_bind_lift_ok run
        rw [index, bind_ok]
        exact scope_backend.Storage.single_src wf legal run
      · rw [ite_eq_right one]
        replace run := (body_dite_neg one).symm.trans run
        obtain ⟨_, args, run⟩ := body_bind_lift_ok run
        rw [args, bind_ok]
        exact (verified_scope_engine.block_src_with_wf (scope_set_arguments_wf wf args) legal run).1

private theorem term.scope_adapter.single_src
    {t : term.Terms} {e value depth : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.single t e value depth).eval
      (Twin.Body.Kernel.term.scope_adapter.single t e value depth).entry q = Result.ok (r, rest)) :
    term.scope_adapter.single t e value depth = Result.ok r := by
  rw [Twin.Body.Kernel.term.scope_adapter.single.eq_body] at run
  unfold term.scope_adapter.single
  obtain ⟨⟨_, _⟩, _, single, finish⟩ := body_bind_ok run
  rw [scope_backend.Storage.single_src wf legal single, bind_ok]
  exact (body_lift_ok finish).1

/-- A returning multi-variable substitution through the scope adapter agrees with the source call. -/
theorem term.scope_adapter.many_src
    {t : term.Terms} {e : U32} {values : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.many t e values).eval
      (Twin.Body.Kernel.term.scope_adapter.many t e values).entry q = Result.ok (r, rest)) :
    term.scope_adapter.many t e values = Result.ok r := by
  rw [Twin.Body.Kernel.term.scope_adapter.many.eq_body] at run
  unfold term.scope_adapter.many
  by_cases one : values.len = 1#usize
  · rw [ite_eq_left one]
    replace run := (body_dite_pos one).symm.trans run
    obtain ⟨_, value, run⟩ := body_bind_lift_ok run
    rw [value, bind_ok]
    exact term.scope_adapter.single_src terms legal run
  · rw [ite_eq_right one]
    replace run := (body_dite_neg one).symm.trans run
    obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
    rw [copied, bind_ok]
    obtain ⟨⟨_, _⟩, _, many, finish⟩ := body_bind_ok run
    rw [scope_backend.Storage.many_src terms legal many, bind_ok]
    exact (body_lift_ok finish).1

/-- A returning substitution through a mapped term store returns the source term and store. -/
theorem term.Terms.subst_many_src
    {t : term.Terms} {e : U32} {values : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many t e values).entry q = Result.ok (r, rest)) :
    t.subst_many e values = Result.ok r := by
  rw [Twin.Body.Kernel.term.Terms.subst_many.eq_body] at run
  exact term.scope_adapter.many_src terms legal run

/-- A returning single substitution at depth through a mapped term store agrees with the source call. -/
theorem term.Terms.subst_at_src
    {t : term.Terms} {e val depth : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_at t e val depth).eval
      (Twin.Body.Kernel.term.Terms.subst_at t e val depth).entry q = Result.ok (r, rest)) :
    t.subst_at e val depth = Result.ok r := by
  rw [Twin.Body.Kernel.term.Terms.subst_at.eq_body] at run
  exact term.scope_adapter.single_src terms legal run

/-- A returning single substitution at depth zero through a mapped term store agrees with the source call. -/
theorem term.Terms.subst_src
    {t : term.Terms} {e val : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst t e val).eval
      (Twin.Body.Kernel.term.Terms.subst t e val).entry q = Result.ok (r, rest)) :
    t.subst e val = Result.ok r := by
  rw [Twin.Body.Kernel.term.Terms.subst.eq_body] at run
  exact term.Terms.subst_at_src terms legal run

end ScopeSubstitution

end Leap.Host.Transfer
