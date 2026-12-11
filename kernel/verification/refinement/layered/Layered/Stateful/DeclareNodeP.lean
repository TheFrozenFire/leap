import Layered.Stateful.CallFrames
import Layered.Terms.Push
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Transfer.Twin.VerifiedInterner
import LeapRefinement.Transfer.Twin.VerifiedLeafScope
import LeapRefinement.Transfer.Twin.Env
import LeapRefinement.Transfer.Twin.Synthetic

/-! Source replay for building expressions during declaration validation. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Stateful

set_option hygiene false in
local macro "inlineRead" kind:term:max wf:term : tactic => `(tactic| (
  obtain ⟨_, mid, get, run⟩ := body_bind_ok run
  have source := arena_index_transfer $kind ($wf).base legal get
  erw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ get
  replace legal := allReplies_suffix (pre ▸ legal)
))

set_option hygiene false in
local macro "inlineLift" : tactic => `(tactic| (
  obtain ⟨_, source, run⟩ := body_bind_lift_ok run
  erw [source, bind_ok]
))

private theorem sourceBind {A B : Type} {step : Result A} {next : A → Result B} {a : A} {b : B}
    (hStep : step = Result.ok a) (hNext : next a = Result.ok b) :
    Aeneas.Std.bind step next = Result.ok b := by
  rw [hStep, bind_ok]
  exact hNext

open Lean Elab Tactic Meta in
local elab "inlineBranch " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | throwError "expected a run equation"
  unless lhs.isAppOf ``Body.eval do throwError "expected a body evaluation"
  let body := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData
  if body.isAppOf ``dite then
    let condition ← Term.exprToSyntax (body.getArg! 1)
    evalTactic (← `(tactic| (
      by_cases branch : $condition <;> first
        | (replace $h := (body_dite_pos branch).symm.trans $h
           try simp only [branch, ↓reduceIte])
        | (replace $h := (body_dite_neg branch).symm.trans $h
           try simp only [branch, ↓reduceIte])
    )))
  else
    let discr ←
      if body.isAppOf ``Option.casesOn then pure (body.getArg! 2)
      else if body.isAppOf ``Sum.casesOn || body.isAppOf ``core.result.Result.casesOn then pure (body.getArg! 3)
      else if body.isAppOf ``Option.rec || body.isAppOf ``Sum.rec || body.isAppOf ``core.result.Result.rec then
        pure (body.getArg! (body.getAppNumArgs - 1))
      else throwError "expected a branch"
    let discr ← Term.exprToSyntax discr
    evalTactic (← `(tactic| (
      generalize choiceEq : $discr = choice at $h ⊢
      cases choice <;> dsimp only [Aeneas.Std.uncurry_apply_pair] at $h ⊢
    )))

set_option hygiene false in
local macro "inlineFree" : tactic => `(tactic| (
  obtain ⟨_, mid, get, run⟩ := body_bind_ok run
  have source := scope_backend.Storage.free_slow_src wf.free_bounds legal get
  erw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ get
  replace legal := allReplies_suffix (pre ▸ legal)
))

set_option hygiene false in
local macro "inlineBind" : tactic => `(tactic| (
  obtain ⟨v, mid, step, continuation⟩ := body_bind_ok run
  refine sourceBind (a := v) ?_ ?_
  on_goal 1 =>
    clear run
    have run := step
    clear step
  on_goal 2 =>
    obtain ⟨_, pre⟩ := body_prefix _ _ step
    replace legal := allReplies_suffix (pre ▸ legal)
    clear run
    have run := continuation
    clear continuation
))

set_option pp.maxSteps 900 in
set_option maxHeartbeats 4000000 in
private theorem scope_backend.Storage.push_binary_inline_src
    {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool} {a b : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option (Option U32) × scope_backend.Storage}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.push_binary_inline s kind binder a b).eval
      (Twin.Body.Kernel.scope_backend.Storage.push_binary_inline s kind binder a b).entry q = Result.ok (out, rest)) :
    s.push_binary_inline kind binder a b = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.push_binary_inline.eq_body] at run
  rw [scope_backend.Storage.push_binary_inline.eq_def]
  inlineLift
  inlineRead .PackedNode wf.packed
  inlineLift
  inlineRead .PackedNode wf.packed
  iterate 3 inlineLift
  obtain ⟨phase, midPhase, run, finish⟩ := body_bind_ok run
  refine sourceBind (a := phase) ?_ ?_
  · clear finish
    repeat' first
      | exact (body_lift_ok run).1
      | simpa only [*] using (body_lift_ok run).1
      | exact scope_backend.Storage.free_slow_src wf.free_bounds legal run
      | exact arena_index_transfer .U64 wf.wide_masks.base legal run
      | inlineLift
      | inlineRead .U64 wf.wide_masks
      | inlineFree
      | inlineBranch run
      | inlineBind
      | simp only [bind_assoc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry_apply_pair]
  · obtain ⟨_, prePhase⟩ := body_prefix _ _ run
    replace legal := allReplies_suffix (prePhase ▸ legal)
    clear run
    have run := finish
    clear finish
    cases phase with
    | inr out => exact (body_lift_ok run).1
    | inl p =>
      obtain ⟨_, _, _⟩ := p
      dsimp only at run ⊢
      repeat' first
        | exact (body_lift_ok run).1
        | simpa only [*] using (body_lift_ok run).1
        | exact scope_backend.Storage.free_slow_src wf.free_bounds legal run
        | inlineLift
        | inlineRead .U64 wf.wide_masks
        | inlineFree
        | inlineBranch run
        | inlineBind
        | simp only [bind_assoc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry_apply_pair]

set_option hygiene false in
local macro "inlineBinary" : tactic => `(tactic| (
  obtain ⟨_, mid, call, run⟩ := body_bind_ok run
  have source := scope_backend.Storage.push_binary_inline_src wf legal call
  erw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ call
  replace legal := allReplies_suffix (pre ▸ legal)
))

set_option maxHeartbeats 6000000 in
private theorem scope_backend.Storage.try_push_inline_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option (Option U32) × scope_backend.Storage}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.try_push_inline s node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.try_push_inline s node leaf).entry q = Result.ok (out, rest)) :
    s.try_push_inline node leaf = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.try_push_inline.eq_body] at run
  rw [scope_backend.Storage.try_push_inline.eq_def]
  obtain ⟨phase, _, run, finish⟩ := body_bind_ok run
  refine sourceBind (a := phase) ?_ (body_lift_ok finish).1
  clear finish
  cases node <;> dsimp only at run ⊢
  all_goals
    repeat' first
      | exact (body_lift_ok run).1
      | simpa only [*] using (body_lift_ok run).1
      | exact scope_backend.Storage.free_slow_src wf.free_bounds legal run
      | exact arena_index_transfer .PackedNode wf.packed.base legal run
      | exact arena_index_transfer .U64 wf.wide_masks.base legal run
      | inlineLift
      | inlineRead .PackedNode wf.packed
      | inlineRead .U64 wf.wide_masks
      | inlineFree
      | inlineBinary
      | inlineBranch run
      | inlineBind
      | simp only [bind_assoc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry_apply_pair]

set_option hygiene false in
local macro "packed_read " kind:term:max wf:term : tactic => `(tactic| (
  obtain ⟨index, cast, subRun⟩ := body_bind_lift_ok subRun
  rw [cast, bind_ok]
  obtain ⟨cell, mid, inspect, subRun⟩ := body_bind_ok subRun
  have source := arena_index_transfer $kind ($wf).base legal inspect
  erw [source, bind_ok]
))

set_option hygiene false in
local macro "packed_finish" : tactic => `(tactic| (
  obtain ⟨cmp, rfl⟩ := body_lift_ok subRun
  erw [cmp, bind_ok]
  exact (body_lift_ok returnRun).1
))

private theorem scope_backend.Storage.same_packed_src {s : scope_backend.Storage}
    {p : scope_backend.PackedNode} {n : expr_ast.Node}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.same_packed s p n).eval
      (Twin.Body.Kernel.scope_backend.Storage.same_packed s p n).entry q = Result.ok (out, rest)) :
    s.same_packed p n = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.same_packed.eq_body] at run
  rw [scope_backend.Storage.same_packed.eq_def]
  obtain ⟨action, midAct, subRun, returnRun⟩ := body_bind_ok run
  cases kind : p.kind <;> cases n
  all_goals rw [kind] at subRun
  all_goals try dsimp only at subRun ⊢
  all_goals try packed_finish
  case Const.Const expected levels =>
    by_cases different : (p.a != expected) = true
    · rw [ite_eq_left different]
      replace subRun := (body_dite_pos different).symm.trans subRun
      packed_finish
    rw [ite_eq_right different]
    replace subRun := (body_dite_neg different).symm.trans subRun
    obtain ⟨args, sliceRun, subRun⟩ := body_bind_lift_ok subRun
    rw [sliceRun, bind_ok]
    obtain ⟨tag, tagRun, subRun⟩ := body_bind_lift_ok subRun
    rw [tagRun, bind_ok]
    cases tag <;> try packed_finish
    case Single l =>
      change (Aeneas.Std.bind
        (if args.len = 1#usize then do
          let i ← args.index_usize 0#usize
          Result.ok (Sum.inr (decide (i = l)))
        else Result.ok (Sum.inr false)) _) = Result.ok out
      packed_finish
    case Pooled off =>
      obtain ⟨size, mid, read, subRun⟩ := body_bind_ok subRun
      have source : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U32.Insts.Leap_kernelStoragePageRecord s.level_args off = Result.ok size :=
        arena_index_transfer .U32 wf.level_args.base legal read
      dsimp only
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ read
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨len, castRun, subRun⟩ := body_bind_lift_ok subRun
      rw [castRun, bind_ok]
      by_cases mismatch : (len != args.len) = true
      · rw [ite_eq_left mismatch]
        replace subRun := (body_dite_pos mismatch).symm.trans subRun
        packed_finish
      · rw [ite_eq_right mismatch]
        replace subRun := (body_dite_neg mismatch).symm.trans subRun
        obtain ⟨loopOut, midLoop, loop, subRun⟩ := body_bind_ok subRun
        rw [scope_backend.Storage.same_packed_loop_src wf.level_args legal loop, bind_ok]
        cases loopOut <;> packed_finish
  case Let.Let t v body =>
    by_cases same : p.a = t
    · rw [ite_eq_left same]
      replace subRun := (body_dite_pos same).symm.trans subRun
      packed_read .ArrayU322 wf.extra
      packed_finish
    · rw [ite_eq_right same]
      replace subRun := (body_dite_neg same).symm.trans subRun
      packed_finish
  case Proj.Proj nm index arg =>
    by_cases same : p.a = arg
    · rw [ite_eq_left same]
      replace subRun := (body_dite_pos same).symm.trans subRun
      packed_read .ArrayU322 wf.extra
      packed_finish
    · rw [ite_eq_right same]
      replace subRun := (body_dite_neg same).symm.trans subRun
      packed_finish
  case Nat.Nat _ =>
    packed_read .ArcBigUint wf.nats
    packed_finish
  case Str.Str _ =>
    packed_read .ArcString wf.strs
    packed_finish


private theorem scope_backend.Storage.matches_hint_src {s : scope_backend.Storage}
    {id : U32} {n : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.matches_hint s id n leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.matches_hint s id n leaf).entry q = Result.ok (out, rest)) :
    s.matches_hint id n leaf = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.matches_hint.eq_body] at run
  rw [scope_backend.Storage.matches_hint.eq_def]
  obtain ⟨index, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨cell, midCell, read, run⟩ := body_bind_ok run
  have source : verified_arena.Arena.try_get
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed index = Result.ok cell :=
    arena_try_get_transfer .PackedNode wf.packed.base legal read
  rw [source, bind_ok]
  cases cell with
  | none => exact (body_lift_ok run).1
  | some p =>
    dsimp only
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    obtain ⟨_, midComparison, cmp, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.same_packed_src wf (allReplies_suffix (pre ▸ legal)) cmp, bind_ok]
    exact (body_lift_ok run).1

private theorem scope_backend.Storage.find_hinted_loop0_unpacked_src
    {next : Option U32} {s : scope_backend.Storage} {hash : U64} {includeBase leaf : Bool}
    {node : expr_ast.Node} {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32}
    (wf : TermStoreWF s) (packed : s.hints.packed = none)
    (previous : (alloc.sync.Arc.deref s.hints.previous.base).flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0 next s hash includeBase node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0 next s hash includeBase node leaf).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.find_hinted_loop0 next s hash includeBase node leaf = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.find_hinted_loop0.eq_body] at run
  let spec : (i : Unit) → (Option U32 × scope_backend.Storage × U64 × Bool × expr_ast.Node × Bool) →
      Cursor pureSignature → Option U32 → Cursor pureSignature → Prop :=
    fun _ p q out _ =>
      TermStoreWF p.2.1 → p.2.1.hints.packed = none →
      (alloc.sync.Arc.deref p.2.1.hints.previous.base).flat = none →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      scope_backend.Storage.find_hinted_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
        Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (next, s, hash, includeBase, node, leaf) q out rest run
    wf packed previous legal
  intro _ ⟨next', s', hash', hInclude', node', leaf'⟩ callCore ih q' out' rest' run' wf' packed' previous' legal'
  dsimp only at run' wf' packed' previous' ⊢
  rw [scope_backend.Storage.find_hinted_loop0.eq_def]
  cases next' with
  | none =>
    cases hInclude' with
    | false =>
      dsimp only at run' ⊢
      exact (MBody.evalWith_lift_ok run').1
    | true =>
      dsimp only at run' ⊢
      obtain ⟨entry, read, run'⟩ := bind_lift_ok run'
      have entryNone : entry = none := by
        simpa [packed', core.option.Option.as_ref] using (Result.ok_injective read).symm
      subst entry
      rw [read, bind_ok]
      exact (MBody.evalWith_lift_ok run').1
  | some id =>
    dsimp only at run' ⊢
    obtain ⟨matched, midMatch, check, run'⟩ := bind_body_ok run'
    rw [scope_backend.Storage.matches_hint_src wf' legal' check, bind_ok]
    by_cases found : matched = true
    · rw [ite_eq_left found]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos found).symm.trans run')).1
    · rw [ite_eq_right found]
      replace run' := (evalWith_dite_neg found).symm.trans run'
      obtain ⟨_, preMatch⟩ := body_prefix _ _ check
      have legalMatch := allReplies_suffix (preMatch ▸ legal')
      obtain ⟨nextId, midNext, get, run'⟩ := bind_body_ok run'
      rw [verified_interner.Interner.get_U32_src (fun _ flat => by rw [previous'] at flat; cases flat)
        legalMatch get, bind_ok]
      obtain ⟨_, preNext⟩ := body_prefix _ _ get
      exact ih () (nextId, s', hash', hInclude', node', leaf') _ _ _
        (MBody.evalWith_call_ok run') wf' packed' previous' (allReplies_suffix (preNext ▸ legalMatch))

private theorem scope_backend.Storage.find_hinted_unpacked_src
    {s : scope_backend.Storage} {hash : U64} {includeBase leaf : Bool}
    {node : expr_ast.Node} {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32}
    (wf : TermStoreWF s) (packed : s.hints.packed = none)
    (heads : (alloc.sync.Arc.deref s.hints.heads.base).flat = none)
    (previous : (alloc.sync.Arc.deref s.hints.previous.base).flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.find_hinted s hash includeBase node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.find_hinted s hash includeBase node leaf).entry q =
        Result.ok (out, rest)) :
    s.find_hinted hash includeBase node leaf = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.find_hinted.eq_body] at run
  rw [scope_backend.Storage.find_hinted.eq_def]
  obtain ⟨tag, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨next, mid, get, run⟩ := body_bind_ok run
  have source :
      (if includeBase then
        verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads tag
      else
        verified_interner.Interner.get_local U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 s.hints.heads tag) = Result.ok next := by
    by_cases hInclude : includeBase = true
    · rw [ite_eq_left hInclude]
      exact verified_interner.Interner.get_U32_src (fun _ flat => by rw [heads] at flat; cases flat)
        legal ((body_dite_pos hInclude).symm.trans get)
    · rw [ite_eq_right hInclude]
      exact (body_lift_ok ((body_dite_neg hInclude).symm.trans get)).1
  rw [source, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ get
  exact scope_backend.Storage.find_hinted_loop0_unpacked_src wf packed previous
    (allReplies_suffix (pre ▸ legal)) run

set_option hygiene false in
local macro "nodeInsert " bases:term : tactic => `(tactic| (
  dsimp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨_, _, insert, run⟩ := body_bind_ok run
  have source := scope_backend.TermHints.insert_src
    (fun _ flat => by rw [($bases).1] at flat; cases flat)
    (fun _ flat => by rw [($bases).2] at flat; cases flat) legal insert
  rw [source, bind_ok]
  exact (body_lift_ok run).1
))

set_option hygiene false in
local macro "prepareNodeLookup" : tactic => `(tactic| (
  obtain ⟨_, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  obtain ⟨valid, children, run⟩ := body_bind_lift_ok run
  rw [children, bind_ok]
  by_cases childrenBefore : valid = true
  on_goal 2 =>
    rw [ite_eq_right childrenBefore]
    exact (body_lift_ok ((body_dite_neg childrenBefore).symm.trans run)).1
  rw [ite_eq_left childrenBefore]
  replace run := (body_dite_pos childrenBefore).symm.trans run
  obtain ⟨_, hashRun, run⟩ := body_bind_lift_ok run
  rw [hashRun, bind_ok]
  obtain ⟨lookup, _, search, run⟩ := body_bind_ok run
  refine sourceBind (a := lookup) ?_ ?_
  on_goal 1 =>
    obtain ⟨_, includeRun, search⟩ := body_bind_lift_ok search
    rw [includeRun, bind_ok]
    obtain ⟨_, _, find, search⟩ := body_bind_ok search
    rw [scope_backend.Storage.find_hinted_unpacked_src wf noPacked bases.1 bases.2 legal find, bind_ok]
    exact (body_lift_ok search).1
  obtain ⟨_, preLookup⟩ := body_prefix _ _ search
  replace legal := allReplies_suffix (preLookup ▸ legal)
  cases lookup <;> try exact (body_lift_ok run).1
))

set_option maxHeartbeats 10000000 in
set_option pp.maxSteps 800 in
-- The expression-kind dispatch has one free-variable branch and a shared write path.
theorem scope_backend.Storage.node_unpacked_src
    {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s) (noPacked : s.hints.packed = none) (bases : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = Result.ok (out, rest)) :
    s.node node leaf true = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.node.eq_body] at run
  rw [scope_backend.Storage.node.eq_def]
  cases node
  case Free _ => exact scope_backend.Storage.free_variable_src wf.packed legal run
  all_goals dsimp only [↓reduceIte, ↓reduceDIte] at run ⊢
  all_goals prepareNodeLookup
  all_goals
    dsimp only at run ⊢
    obtain ⟨⟨inlineResult, sc⟩, midInline, pushInline, run⟩ := body_bind_ok run
    have inlineSource := scope_backend.Storage.try_push_inline_src wf legal pushInline
    rw [inlineSource, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, preInline⟩ := body_prefix _ _ pushInline
    replace legal := allReplies_suffix (preInline ▸ legal)
    obtain ⟨phase, midPhase, push, run⟩ := body_bind_ok run
    cases inlineResult with
    | none =>
      have same : sc = s := Layered.Terms.try_push_inline_spec wf inlineSource
      subst sc
      dsimp only at push ⊢
      obtain ⟨⟨result, sc⟩, midSlow, pushSlow, push⟩ := body_bind_ok push
      have slowSource := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal pushSlow
      simp only [Aeneas.Std.bind_assoc, bind_assoc_eq]
      rw [slowSource, bind_ok]
      obtain ⟨_, prePhase⟩ := body_prefix _ _ pushSlow
      replace legal := allReplies_suffix (prePhase ▸ legal)
      cases result
      all_goals
        simp only [Aeneas.Std.uncurry_apply_pair] at push ⊢
        obtain ⟨resultEq, rfl⟩ := body_lift_ok push
        have phaseEq := (Result.ok_injective resultEq).symm
        subst phase
        simp only [bind_ok, ite_true, Aeneas.Std.uncurry_apply_pair]
      · exact (body_lift_ok run).1
      · nodeInsert (storage_push_node_slow_unpacked slowSource bases)
    | some res =>
      dsimp only at push ⊢
      cases res
      all_goals
        obtain ⟨resultEq, rfl⟩ := body_lift_ok push
        have phaseEq := (Result.ok_injective resultEq).symm
        subst phase
        simp only [bind_ok, ite_true, Aeneas.Std.uncurry_apply_pair]
      · exact (body_lift_ok run).1
      · nodeInsert (storage_try_push_inline_unpacked inlineSource bases)

private theorem scope_backend.Storage.construct_unpacked_src {s : scope_backend.Storage} {node : expr_ast.Node}
    {source : verified_arena.Arena level_ast.Univ}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (terms : TermStoreWF s) (levels : ArenaWF source)
    (packed : s.hints.packed = none) (bases : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.construct s node source).eval
      (Twin.Body.Kernel.scope_backend.Storage.construct s node source).entry q = Result.ok (out, rest)) :
    s.construct node source = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.construct.eq_body] at run
  rw [scope_backend.Storage.construct.eq_def]
  obtain ⟨_, length, run⟩ := body_bind_lift_ok run
  obtain ⟨valid, bounds, run⟩ := body_bind_lift_ok run
  rw [length, bind_ok, bounds, bind_ok]
  by_cases inRange : valid = true
  · rw [ite_eq_left inRange]
    replace run := (body_dite_pos inRange).symm.trans run
    obtain ⟨_, _, params, run⟩ := body_bind_ok run
    rw [verified_leaf_scope.parameters_src levels legal params, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ params
    exact scope_backend.Storage.node_unpacked_src terms packed bases (allReplies_suffix (pre ▸ legal)) run
  · rw [ite_eq_right inRange]
    exact (body_lift_ok ((body_dite_neg inRange).symm.trans run)).1

/-- Replay a term write using the occupied arenas and unpacked mutable hints. -/
theorem term.Terms.node_unpacked_src {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (packed : t.scope.hints.packed = none) (bases : HintBasesUnpacked t.scope.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    t.node node = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.node.eq_body] at run
  rw [term.Terms.node.eq_def]
  obtain ⟨⟨_, _⟩, _, construct, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.construct_unpacked_src terms levels packed bases legal construct, bind_ok]
  exact (body_lift_ok run).1

/-- Replay the write of a constant expression with its universe arguments. -/
theorem term.Terms.constant_unpacked_src {t : term.Terms} {nm : U32} {us : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (packed : t.scope.hints.packed = none) (bases : HintBasesUnpacked t.scope.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.constant t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant t nm us).entry q = Result.ok (out, rest)) :
    t.constant nm us = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  rw [term.Terms.constant.eq_def]
  obtain ⟨_, args, run⟩ := body_bind_lift_ok run
  rw [args, bind_ok]
  exact term.Terms.node_unpacked_src terms levels packed bases legal run

/-- Resolve a name, read its row, and replay the resulting constant write. -/
theorem check.Checker.named_const_unpacked_src {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (terms : TermStoreWF ck.en.t.scope) (levels : ArenaWF ck.en.t.u.levels)
    (packed : ck.en.t.scope.hints.packed = none) (bases : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    ck.named_const nm us = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.named_const.eq_body] at run
  rw [check.Checker.named_const.eq_def]
  obtain ⟨resolved, _, resolve, run⟩ := body_bind_ok run
  rw [synthetic.require_src (fun m get fm flat => by
    have eq : m = ck.en.env.name_map := (Result.ok_injective get).symm
    subst m
    rw [unpackedNames] at flat
    cases flat) names legal resolve, bind_ok]
  cases resolved with
  | Err err => exact (body_lift_ok run).1
  | Ok resolved =>
    dsimp only
    obtain ⟨_, pre⟩ := body_prefix _ _ resolve
    have legalResolve := allReplies_suffix (pre ▸ legal)
    obtain ⟨decl, _, lookup, run⟩ := body_bind_ok run
    rw [env.Environment.get_src (fun fm flat => by
      change ck.en.env.decls.flat = some fm at flat
      rw [unpackedDecls] at flat
      cases flat) names legalResolve lookup, bind_ok]
    cases decl with
    | Err err => exact (body_lift_ok run).1
    | Ok decl =>
      dsimp only
      obtain ⟨_, preDecl⟩ := body_prefix _ _ lookup
      obtain ⟨⟨_, _⟩, _, constant, run⟩ := body_bind_ok run
      rw [term.Terms.constant_unpacked_src terms levels packed bases
        (allReplies_suffix (preDecl ▸ legalResolve)) constant, bind_ok]
      exact (body_lift_ok run).1

set_option hygiene false in
local macro "read_bound_lift" : tactic => `(tactic| (
  obtain ⟨_, source, run⟩ := bind_lift_ok run
  refine (bind_ok_of source).trans ?_
))

set_option hygiene false in
local macro "record_bound_hint " bases:term : tactic => `(tactic| (
  obtain ⟨_, _, record, run⟩ := bind_body_ok run
  have source := scope_backend.TermHints.insert_src
    (fun _ flat => by rw [($bases).1] at flat; cases flat)
    (fun _ flat => by rw [($bases).2] at flat; cases flat) legal record
  refine (bind_ok_of source).trans ?_
  exact (MBody.evalWith_lift_ok run).1
))

set_option hygiene false in
local macro "with_bound_slot " body:tacticSeq : tactic => `(tactic| (
  read_bound_lift
  obtain ⟨idx, slot, run⟩ := bind_lift_ok run
  refine (bind_ok_of slot).trans ?_
  cases idx with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some index => $body
))

set_option maxHeartbeats 3200000 in
private theorem intern_bound_loop_unpacked_src {s : scope_backend.Storage} {next : Option U32}
    {i tag : U32} {hash : U64} {out : Option U32 × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (packed : s.hints.packed = none) (bases : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0 next s i hash tag).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0 next s i hash tag).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_bound_loop0.eq_body] at run
  let spec (_ : Unit) (p : Option U32 × scope_backend.Storage × U32 × U64 × U32)
      (q : Cursor pureSignature) (out : Option U32 × scope_backend.Storage) (_ : Cursor pureSignature) :=
    let (next, s, i, hash, tag) := p
    TermStoreWF s → s.hints.packed = none → HintBasesUnpacked s.hints →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (next, s, i, hash, tag) q out rest run wf packed bases legal
  intro _ ⟨next, s, i, hash, tag⟩ cc ih cursor out tail run wf packed bases legal
  rw [scope_backend.Storage.intern_bound_loop0.eq_def]
  cases next with
  | some id =>
    dsimp only at run ⊢
    obtain ⟨j, cast, run⟩ := bind_lift_ok run
    rw [cast, bind_ok]
    obtain ⟨cell, _, read, run⟩ := bind_body_ok run
    have readSource : verified_arena.Arena.try_get
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed j = Result.ok cell :=
      arena_try_get_transfer .PackedNode wf.packed.base legal read
    rw [readSource, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (pre ▸ legal)
    obtain ⟨matchResult, source, run⟩ := bind_lift_ok run
    refine (bind_ok_of source).trans ?_
    cases matchResult with
    | inr _ => exact (MBody.evalWith_lift_ok run).1
    | inl _ =>
      obtain ⟨_, _, previous, run⟩ := bind_body_ok run
      rw [verified_interner.Interner.get_U32_src (fun _ flat => by rw [bases.2] at flat; cases flat)
        legal previous, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ previous
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨next, copied, run⟩ := bind_lift_ok run
      rw [copied, bind_ok]
      exact ih () (next, s, i, hash, tag) _ _ _ (MBody.evalWith_call_ok run) wf packed bases legal
  | none =>
    dsimp only at run ⊢
    obtain ⟨hints, loaded, run⟩ := bind_lift_ok run
    have noHints : hints = none := by
      simpa only [packed, core.option.Option.as_ref] using (Result.ok_injective loaded).symm
    subst hints
    rw [loaded, bind_ok]
    obtain ⟨route, cache, run⟩ := bind_lift_ok run
    rw [cache, bind_ok]
    cases Result.ok_injective cache
    by_cases small : i < 31#u32
    · rw [ite_eq_left small]
      replace run := (evalWith_dite_pos small).symm.trans run
      with_bound_slot
        iterate 4 read_bound_lift
        record_bound_hint bases
    · rw [ite_eq_right small]
      replace run := (evalWith_dite_neg small).symm.trans run
      by_cases wide : i < 64#u32
      · rw [ite_eq_left wide]
        replace run := (evalWith_dite_pos wide).symm.trans run
        with_bound_slot
          iterate 2 read_bound_lift
          obtain ⟨wid, cast, run⟩ := bind_lift_ok run
          rw [cast, bind_ok]
          cases wid with
          | none => exact (MBody.evalWith_lift_ok run).1
          | some w =>
            read_bound_lift
            obtain ⟨limit, compute, run⟩ := bind_lift_ok run
            rw [compute, bind_ok]
            by_cases full : w ≥ limit
            · rw [ite_eq_left full]
              exact (MBody.evalWith_lift_ok ((evalWith_dite_pos full).symm.trans run)).1
            · rw [ite_eq_right full]
              replace run := (evalWith_dite_neg full).symm.trans run
              iterate 7 read_bound_lift
              record_bound_hint bases
      · rw [ite_eq_right wide]
        replace run := (evalWith_dite_neg wide).symm.trans run
        read_bound_lift
        obtain ⟨limit, compute, run⟩ := bind_lift_ok run
        rw [compute, bind_ok]
        by_cases inline : i < limit
        · rw [ite_eq_left inline]
          replace run := (evalWith_dite_pos inline).symm.trans run
          with_bound_slot
            iterate 3 read_bound_lift
            record_bound_hint bases
        · rw [ite_eq_right inline]
          replace run := (evalWith_dite_neg inline).symm.trans run
          obtain ⟨⟨idx, storage⟩, _, slow, run⟩ := bind_body_ok run
          have source := scope_backend.Storage.push_node_slow_src wf.packed wf.free_bounds wf.wide_masks legal slow
          refine (bind_ok_of source).trans ?_
          simp only [Aeneas.Std.uncurry_apply_pair]
          obtain ⟨_, pre⟩ := body_prefix _ _ slow
          replace legal := allReplies_suffix (pre ▸ legal)
          cases idx with
          | none => exact (MBody.evalWith_lift_ok run).1
          | some index => record_bound_hint (storage_push_node_slow_unpacked source bases)

/-- Replay bound-variable interning with unpacked hint tables. -/
theorem scope_backend.Storage.intern_bound_unpacked_src {s : scope_backend.Storage} {i : U32}
    {out : Option U32 × scope_backend.Storage} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (packed : s.hints.packed = none) (bases : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.intern_bound s i).eval
      (Twin.Body.Kernel.scope_backend.Storage.intern_bound s i).entry q = Result.ok (out, rest)) :
    s.intern_bound i = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.intern_bound.eq_body] at run
  rw [scope_backend.Storage.intern_bound.eq_def]
  iterate 3
    obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
    rw [lifted, bind_ok]
  obtain ⟨_, _, heads, run⟩ := body_bind_ok run
  rw [verified_interner.Interner.get_U32_src (fun _ flat => by rw [bases.1] at flat; cases flat)
    legal heads, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ heads
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
  rw [copied, bind_ok]
  exact intern_bound_loop_unpacked_src wf packed bases legal run

end Leap.Host.Transfer
