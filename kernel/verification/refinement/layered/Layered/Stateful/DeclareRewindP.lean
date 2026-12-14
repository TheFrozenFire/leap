import Layered.Check.MapFlat
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.ScopeBackend
import Layered.Check.HintUnpacked
import Layered.Check.Unwind

/-! Source replay for term-store rewind in validation and worker checking. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Stateful

private abbrev MapU32 := storage.Map U32 U32
private abbrev InternerU32 := verified_interner.Interner U32 U32

private noncomputable abbrev removeMap :=
  storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev removeInterner :=
  verified_interner.Interner.remove_exact U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev removeMapBody :=
  Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11

private noncomputable abbrev removeInternerBody :=
  Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_11

private theorem remove_map_unpacked_src {self : MapU32} {key : U32}
    {out : Bool × MapU32} {o : Option InputId} {q rest : Cursor pureSignature}
    (unpacked : self.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (removeMapBody self key).eval (removeMapBody self key).entry q = Result.ok (out, rest)) :
    removeMap self key = Result.ok out := by
  dsimp only [removeMapBody] at run
  rw [Twin.Body.Kernel.storage.Map.remove.i457470440.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body] at run
  unfold removeMap storage.Map.remove
  obtain ⟨step, choose, run⟩ := body_bind_lift_ok run
  dsimp only
  refine (bind_ok_of choose).trans ?_
  cases step with
  | inr out => exact (body_lift_ok run).1
  | inl _ =>
    obtain ⟨hit, _, contains, run⟩ := body_bind_ok run
    have justLocal : ∀ fm, self.flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro _ flat
      rw [unpacked] at flat
      cases flat
    rw [mapContainsKey_U32_EqU32_Blanket_PairU32U32 justLocal legal contains, bind_ok]
    by_cases found : hit = true
    · rw [ite_eq_left found]
      replace run := (body_dite_pos found).symm.trans run
      obtain ⟨_, removed, run⟩ := body_bind_lift_ok run
      rw [removed, bind_ok]
      obtain ⟨older, _, scan, run⟩ := body_bind_ok run
      rw [Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body] at scan
      obtain ⟨opts, view, scan⟩ := body_bind_lift_ok scan
      have empty : opts = none := by
        simpa only [unpacked, core.option.Option.as_ref] using (Result.ok_injective view).symm
      subst opts
      have baseEq : older = none := (Result.ok_injective (body_lift_ok scan).1).symm
      subst older
      simpa only [storage.Map.get_base, unpacked, core.option.Option.as_ref, bind_ok] using (body_lift_ok run).1
    · rw [ite_eq_right found]
      exact (body_lift_ok ((body_dite_neg found).symm.trans run)).1

private theorem remove_interner_unpacked_src {self : InternerU32} {key : U32}
    {out : Bool × InternerU32} {o : Option InputId} {q rest : Cursor pureSignature}
    (unpacked : (alloc.sync.Arc.deref self.base).flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (removeInternerBody self key).eval (removeInternerBody self key).entry q = Result.ok (out, rest)) :
    removeInterner self key = Result.ok out := by
  dsimp only [removeInternerBody] at run
  rw [Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_11.eq_body] at run
  unfold removeInterner verified_interner.Interner.remove_exact
  obtain ⟨step, _, choose, run⟩ := body_bind_ok run
  refine bind_ok_of (a := step) ?_ |>.trans ?_
  · by_cases privateMap : self.private = true
    · rw [ite_eq_left privateMap]
      exact (body_lift_ok ((body_dite_pos privateMap).symm.trans choose)).1
    rw [ite_eq_right privateMap]
    replace choose := (body_dite_neg privateMap).symm.trans choose
    by_cases unleased : self.leases = 0#usize
    · rw [ite_eq_left unleased]
      replace choose := (body_dite_pos unleased).symm.trans choose
      obtain ⟨⟨_, _⟩, removed, choose⟩ := body_bind_lift_ok choose
      rw [removed, bind_ok]
      dsimp only
      obtain ⟨⟨map, back⟩, _, borrowed, choose⟩ := body_bind_ok choose
      have source := arc_exclusive_mut_transfer .hintMap legal borrowed
      rw [source]
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
      have mapEq : map = self.base := by
        unfold verified_exclusive.arc_exclusive_mut at source
        rw [alloc.sync.Arc.get_mut.eq_source] at source
        simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at source
        exact source.1.symm
      obtain ⟨_, before⟩ := body_prefix _ _ borrowed
      obtain ⟨⟨_, _⟩, _, removal, choose⟩ := body_bind_ok choose
      have eq := remove_map_unpacked_src (mapEq.symm ▸ unpacked) (allReplies_suffix (before ▸ legal)) removal
      refine (bind_ok_of eq).trans ?_
      exact (body_lift_ok choose).1
    · rw [ite_eq_right unleased]
      exact (body_lift_ok ((body_dite_neg unleased).symm.trans choose)).1
  · obtain ⟨_, front⟩ := body_prefix _ _ choose
    replace legal := allReplies_suffix (front ▸ legal)
    cases step with
    | inr out => exact (body_lift_ok run).1
    | inl _ =>
      obtain ⟨map, mapRun, run⟩ := body_bind_lift_ok run
      have mapEq : map = self.base := (Result.ok_injective mapRun).symm
      subst map
      erw [mapRun, bind_ok]
      obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
      change self.base.flat = none at unpacked
      have source := mapGet_U32_EqU32_Blanket_PairU32U32
        (fun _ flat => by rw [unpacked] at flat; cases flat) legal lookup
      erw [source, bind_ok]
      exact (body_lift_ok run).1

/-- Replay the hint rollback for one removed term in a store with unpacked hint maps. -/
theorem scope_backend.TermHints.pop_unpacked_src
    {hints : scope_backend.TermHints} {tag id : U32}
    {out : Bool × scope_backend.TermHints} {o : Option InputId} {q rest : Cursor pureSignature}
    (unpacked : (alloc.sync.Arc.deref hints.heads.base).flat = none ∧
      (alloc.sync.Arc.deref hints.previous.base).flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.TermHints.pop hints tag id).eval
      (Twin.Body.Kernel.scope_backend.TermHints.pop hints tag id).entry q = Result.ok (out, rest)) :
    hints.pop tag id = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.TermHints.pop.eq_body] at run
  rw [scope_backend.TermHints.pop.eq_def]
  obtain ⟨_, _, headRead, run⟩ := body_bind_ok run
  rw [verified_interner.Interner.get_U32_src
    (fun _ flat => by rw [unpacked.1] at flat; cases flat) legal headRead, bind_ok]
  obtain ⟨same, compare, run⟩ := body_bind_lift_ok run
  rw [compare, bind_ok]
  by_cases different : same = true
  · rw [ite_eq_left different]
    exact (body_lift_ok ((body_dite_pos different).symm.trans run)).1
  rw [ite_eq_right different]
  replace run := (body_dite_neg different).symm.trans run
  obtain ⟨_, before⟩ := body_prefix _ _ headRead
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨older, _, olderRead, run⟩ := body_bind_ok run
  rw [verified_interner.Interner.get_U32_src
    (fun _ flat => by rw [unpacked.2] at flat; cases flat) legal olderRead, bind_ok]
  obtain ⟨_, before⟩ := body_prefix _ _ olderRead
  replace legal := allReplies_suffix (before ▸ legal)
  cases older with
  | none =>
    dsimp only
    obtain ⟨⟨_, _⟩, _, removed, run⟩ := body_bind_ok run
    have source := remove_interner_unpacked_src unpacked.1 legal removed
    unfold removeInterner at source
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact (body_lift_ok run).1
  | some older =>
    dsimp only
    obtain ⟨_, _, insert, run⟩ := body_bind_ok run
    erw [verified_interner.Interner.insert_U32_src
      (fun _ flat => by rw [unpacked.1] at flat; cases flat) legal insert, bind_ok]
    obtain ⟨_, before⟩ := body_prefix _ _ insert
    replace legal := allReplies_suffix (before ▸ legal)
    obtain ⟨⟨_, _⟩, _, removed, run⟩ := body_bind_ok run
    have source := remove_interner_unpacked_src unpacked.2 legal removed
    unfold removeInterner at source
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact (body_lift_ok run).1

/-- Replay the newest-first hint removals against unpacked hint maps. -/
theorem scope_backend.Storage.rewind_loop_unpacked_src
    {s : scope_backend.Storage} {sc : scope_backend.StorageCheckpoint} {keep id : Usize}
    {out : Sum scope_backend.Storage scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (hints : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.rewind_loop s sc keep id).eval
      (Twin.Body.Kernel.scope_backend.Storage.rewind_loop s sc keep id).entry q = Result.ok (out, rest)) :
    s.rewind_loop sc keep id = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.rewind_loop.eq_body] at run
  let spec (_ : Unit) (p : scope_backend.Storage × scope_backend.StorageCheckpoint × Usize × Usize)
      (q : Cursor pureSignature) (out : Sum scope_backend.Storage scope_backend.Storage)
      (_ : Cursor pureSignature) : Prop :=
    let (s, sc, keep, id) := p
    TermStoreWF s → HintBasesUnpacked s.hints →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      s.rewind_loop sc keep id = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, sc, keep, id) q out rest run wf hints legal
  intro _ ⟨s, sc, keep, id⟩ cc ih q out rest run wf hints legal
  rw [scope_backend.Storage.rewind_loop.eq_def]
  by_cases removing : id > sc.packed
  · rw [ite_eq_left removing]
    replace run := (evalWith_dite_pos removing).symm.trans run
    obtain ⟨next, sub, run⟩ := bind_lift_ok run
    rw [sub, bind_ok]
    obtain ⟨index, castIndex, run⟩ := bind_lift_ok run
    rw [castIndex, bind_ok]
    obtain ⟨_, _, fingerprint, run⟩ := bind_body_ok run
    rw [scope_backend.Storage.fingerprint_packed_src wf.packed wf.extra wf.level_args wf.nats wf.strs
      legal fingerprint, bind_ok]
    obtain ⟨_, before⟩ := body_prefix _ _ fingerprint
    replace legal := allReplies_suffix (before ▸ legal)
    obtain ⟨_, castTag, run⟩ := bind_lift_ok run
    rw [castTag, bind_ok]
    obtain ⟨index', castAgain, run⟩ := bind_lift_ok run
    have sameIndex : index' = index := Result.ok_injective (castAgain.symm.trans castIndex)
    subst index'
    obtain ⟨⟨good, hints'⟩, _, pop, run⟩ := bind_body_ok run
    have popped := scope_backend.TermHints.pop_unpacked_src hints legal pop
    simp only [popped, bind_ok, Aeneas.Std.uncurry_apply_pair]
    by_cases removed : good = true
    · rw [ite_eq_left removed]
      replace run := (evalWith_dite_pos removed).symm.trans run
      obtain ⟨_, before⟩ := body_prefix _ _ pop
      exact ih () ({ s with hints := hints' }, sc, keep, next) _ _ _ (MBody.evalWith_call_ok run)
        (by exact { wf with }) (Layered.Check.HintUnpacked.termHints_pop_unpacked popped hints) (allReplies_suffix (before ▸ legal))
    · rw [ite_eq_right removed]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg removed).symm.trans run)).1
  · rw [ite_eq_right removing]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg removing).symm.trans run)).1

/-- Cache release empties the map independently of the capacity reply. -/
theorem verified_cache.Cache.release_src {c out : verified_cache.Cache} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.verified_cache.Cache.release c).eval
      (Twin.Body.Kernel.verified_cache.Cache.release c).entry q = Result.ok (out, rest)) :
    c.release = Result.ok out := by
  rw [Twin.Body.Kernel.verified_cache.Cache.release.eq_body] at run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  rw [Leap.Refinement.Models.cache_release_capacity_indep]
  unfold std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default at source
  simp only [bind_ok] at source
  split at source <;> exact source

set_option hygiene false in
local macro "replayArenaRewind " excl:term : tactic => `(tactic| (
  obtain ⟨_, base, run⟩ := body_bind_lift_ok run
  rw [base, bind_ok]
  obtain ⟨length, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  by_cases tailOnly : n ≥ length
  · rw [ite_eq_left tailOnly]
    simpa only [base, len, bind_ok] using (body_lift_ok ((body_dite_pos tailOnly).symm.trans run)).1
  rw [ite_eq_right tailOnly]
  replace run := (body_dite_neg tailOnly).symm.trans run
  by_cases isPrivate : s.private = true
  · rw [ite_eq_left isPrivate]
    exact (body_lift_ok ((body_dite_pos isPrivate).symm.trans run)).1
  rw [ite_eq_right isPrivate]
  replace run := (body_dite_neg isPrivate).symm.trans run
  obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
  rw [test, bind_ok]
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    replace run := (body_dite_pos isEmpty).symm.trans run
    by_cases leased : s.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨_, _, borrow, run⟩ := body_bind_ok run
    rw [arc_exclusive_mut_transfer $excl legal borrow, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right isEmpty]
    exact (body_lift_ok ((body_dite_neg isEmpty).symm.trans run)).1
))

private theorem truncatePacked_src {s : verified_arena.Arena scope_backend.PackedNode} {n : Usize}
    {out : Bool × verified_arena.Arena scope_backend.PackedNode} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q =
        Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .packedBase

private theorem truncatePairs_src {s : verified_arena.Arena (Array U32 2#usize)} {n : Usize}
    {out : Bool × verified_arena.Arena (Array U32 2#usize)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .pairBase

private theorem truncateLevelArgs_src {s : verified_arena.Arena U32} {n : Usize}
    {out : Bool × verified_arena.Arena U32} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .levelArgsBase

private theorem truncateWideMasks_src {s : verified_arena.Arena U64} {n : Usize}
    {out : Bool × verified_arena.Arena U64} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .wideMasksBase

private theorem truncateNats_src {s : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)} {n : Usize}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .natsBase

private theorem truncateStrs_src {s : verified_arena.Arena (alloc.sync.Arc String)} {n : Usize}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc String)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .strsBase

private theorem drainLevels_src {s : verified_arena.Arena level_ast.Univ} {n : Usize}
    {out : Option (alloc.vec.Vec level_ast.Univ) × verified_arena.Arena level_ast.Univ} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8 s n).entry q =
        Result.ok (out, rest)) :
    s.drain_from n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8.eq_body] at run
  rw [verified_arena.Arena.drain_from.eq_def]
  replayArenaRewind .levelBase

set_option hygiene false in
local macro "rewindBind" : tactic => `(tactic| (
  obtain ⟨value, _, first, after⟩ := body_bind_ok run
  refine (bind_ok_of (a := value) ?_).trans ?_
  on_goal 1 =>
    clear run
    have run := first
  on_goal 2 =>
    obtain ⟨_, front⟩ := body_prefix _ _ first
    replace legal := allReplies_suffix (front ▸ legal)
    clear run
    have run := after
))

set_option hygiene false in
local macro "rewindLift" : tactic => `(tactic| (
  obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
  refine (bind_ok_of lifted).trans ?_
  try dsimp only at run ⊢
))

open Lean Elab Tactic Meta in
local elab "recordRewindGuard " guard:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← whnf (← getMainTarget)).consumeMData.eq? |
    throwError "expected a source equation"
  let lhs := lhs.consumeMData
  unless lhs.isAppOf ``ite do throwError "expected a source branch"
  let proof ← mkAppM ``Classical.em #[lhs.getArg! 1]
  let (_, goal) ← (← getMainGoal).note guard.getId proof
  replaceMainGoal [goal]

set_option hygiene false in
local macro "rewindBranch" : tactic => `(tactic| (
  recordRewindGuard guard
  rcases guard with yes | no
  on_goal 1 =>
    rw [ite_eq_left yes]
    replace run := (body_dite_pos yes).symm.trans run
  on_goal 2 =>
    rw [ite_eq_right no]
    replace run := (body_dite_neg no).symm.trans run
))

private theorem hint_clear_local_src {s out : InternerU32} {q rest : Cursor pureSignature}
    (run : let b := Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7 s
      b.eval b.entry q = .ok (out, rest)) :
    verified_interner.Interner.clear_local U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 s = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  unfold verified_interner.Interner.clear_local
  simp only [std.collections.hash.map.HashMap.capacity.eq_source]
  unfold std.collections.hash.map.HashMap.capacity.source
  unfold std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default at source ⊢
  simp only [bind_ok] at source ⊢
  split at source <;> split <;> exact source

set_option hygiene false in
/-- Replay the column truncations of the rewind fast path. -/
local macro "rewindCols" : tactic => `(tactic| exact rewind_cols_src legal run)

set_option hygiene false in
/-- Close a lifted value of `Storage.rewind`. -/
local macro "rewindDone" : tactic => `(tactic| exact (body_lift_ok run).1)

set_option hygiene false in
/-- Replay a twin call of `Storage.rewind` by its source lemma. -/
local macro "rewindCall" : tactic => `(tactic| (
  first
    | exact verified_cache.Cache.release_src run
    | exact hint_clear_local_src run
    | exact scope_backend.Storage.free_bounds_prefix_below_src wf.free_bounds.base legal run
    | exact truncatePacked_src legal run
    | exact truncatePairs_src legal run
    | exact truncateLevelArgs_src legal run
    | exact truncateWideMasks_src legal run
    | exact truncateNats_src legal run
    | exact truncateStrs_src legal run
    | exact scope_backend.Storage.rewind_loop_unpacked_src (by exact { wf with })
        (Layered.Check.HintUnpacked.termHints_clear_unpacked (by assumption) hints) legal run))

set_option hygiene false in
/-- Split the lifted hint-clearing pair of `Storage.rewind`. -/
local macro "rewindPair" : tactic => `(tactic| (
  obtain ⟨pair, lifted, next⟩ := body_bind_lift_ok run
  obtain ⟨_, _⟩ := pair
  refine (bind_ok_of lifted).trans ?_
  clear run
  have run := next
  try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  try dsimp only at run ⊢))

set_option hygiene false in
/-- Case on the intermediate `value` of `Storage.rewind`. -/
local macro "rewindValue" : tactic => `(tactic| (
  first
    | (guard_hyp value : Sum Unit (Bool × scope_backend.Storage)
       cases value <;> (try dsimp only at run ⊢))
    | (guard_hyp value : Sum scope_backend.TermHints (Bool × scope_backend.Storage)
       cases value <;> (try dsimp only at run ⊢))
    | (guard_hyp value : Bool × verified_arena.Arena _
       obtain ⟨_, _⟩ := value
       try dsimp only at run ⊢)
    | dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢))

open Lean Elab Tactic Meta in
/-- One replay step of `Storage.rewind`, chosen by the shape of the twin body in `run`. -/
local elab "rewindStep" : tactic => withMainContext do
  let some run := (← getLCtx).findFromUserName? `run | throwError "rewindStep: no `run`"
  let some (_, lhs, _) := (← instantiateMVars run.type).consumeMData.eq? |
    throwError "rewindStep: `run` is not an equation"
  let body ← match lhs.getAppFn with
    | .proj _ _ b => pure b
    | _ =>
      unless lhs.getAppNumArgs ≥ 3 do throwError "rewindStep: unexpected run shape"
      pure lhs.getAppArgs[2]!
  let fn := body.getAppFn
  if fn.isConstOf ``dite then evalTactic (← `(tactic| first | rewindBranch | rewindValue))
  else if fn.isConstOf ``Leap.Host.Occurrence.Body.lift then
    evalTactic (← `(tactic| first | rewindDone | rewindValue))
  else if fn.isConstOf ``Leap.Host.Occurrence.Body.bind then
    let first := body.getAppArgs[3]!
    if first.getAppFn.isConstOf ``Leap.Host.Occurrence.Body.lift then
      let valueTy ← whnfR (← inferType first.getAppArgs.back!)
      if valueTy.getAppNumArgs == 1 &&
          (valueTy.appArg!.isAppOfArity ``Prod 2) &&
          (valueTy.appArg!.appArg!.isConstOf ``scope_backend.TermHints) then
        evalTactic (← `(tactic| rewindPair))
      else evalTactic (← `(tactic| first | rewindLift | rewindValue))
    else evalTactic (← `(tactic| first | rewindBind | rewindValue))
  else if (fn.constName?.map (·.toString.endsWith "RewindT.cols")).getD false then
    evalTactic (← `(tactic| rewindCols))
  else if (fn.constName?.map (·.toString.startsWith "Leap.Host.Twin.")).getD false then
    evalTactic (← `(tactic| first | rewindCall | rewindValue))
  else evalTactic (← `(tactic| rewindValue))

#decompose scope_backend.Storage.rewind RewindC.split
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (letAt 0 (branch 0 (letAt 0 (branch 0 (afterLets (branch 0 (letAt 2 (full))))))))))))))))))))) => RewindC.cols
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (letAt 0 (full))))))))))))))) => RewindC.fast
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (full))))))))))))))) => RewindC.tail

#decompose Twin.Body.Kernel.scope_backend.Storage.rewind RewindT.split
  argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 3 (argArg 3 (lam 1 (argArg 3 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (full))))))))))))))))))))))))))))))))))))))))))))))))))))) => RewindT.cols
  argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 3 (full))))))))))))))))))))))))))))))))))))))) => RewindT.fast
  argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (full)))))))))))))))))))))))))))))))))))))))) => RewindT.tail

/-- The column truncations of the rewind fast path, each guarded by the previous one. -/
private theorem rewind_cols_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint} {keep : Usize} {b7 : Bool}
    {a : verified_arena.Arena scope_backend.PackedNode} {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {x : verified_arena.Arena (Std.Array U32 2#usize) × verified_arena.Arena U32 ×
      verified_arena.Arena U64 × verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint) ×
      verified_arena.Arena (alloc.sync.Arc String) × verified_arena.Arena (Std.Array U32 2#usize) × Bool}
    (run : (RewindT.cols s cp keep (b7, a)).eval (RewindT.cols s cp keep (b7, a)).entry q =
      Result.ok (x, rest)) :
    RewindC.cols s cp keep b7 = Result.ok x := by
  unfold RewindT.cols at run
  unfold RewindC.cols
  repeat' rewindStep

/-- The rewind fast path that truncates every column back to the checkpoint. -/
private theorem rewind_fast_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    {c c1 c2 : verified_cache.Cache} {v : alloc.vec.Vec U32} {keep : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {x : Unit ⊕ Bool × scope_backend.Storage}
    (run : (RewindT.fast s cp c c1 c2 v keep).eval (RewindT.fast s cp c c1 c2 v keep).entry q =
      Result.ok (x, rest)) :
    RewindC.fast s cp c c1 c2 v keep = Result.ok x := by
  unfold RewindT.fast at run
  unfold RewindC.fast
  repeat' rewindStep

/-- The rewind after the fast path: clear or replay the hint bases, then release the rest. -/
private theorem rewind_tail_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    {c c1 c2 : verified_cache.Cache} {v : alloc.vec.Vec U32} {keep : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (hints : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {value : Unit ⊕ Bool × scope_backend.Storage} {out : Bool × scope_backend.Storage}
    (run : (RewindT.tail s cp c c1 c2 v keep value).eval (RewindT.tail s cp c c1 c2 v keep value).entry q =
      Result.ok (out, rest)) :
    RewindC.tail s cp c c1 c2 v keep value = Result.ok out := by
  unfold RewindT.tail at run
  unfold RewindC.tail
  repeat' rewindStep

set_option pp.maxSteps 700 in
-- The generated rewind nests the fast path, fallback, and per-column truncation branches.
/-- Replay the term-store rewind, including cache release and the hint-removal loop. -/
theorem scope_backend.Storage.rewind_hints_unpacked_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint} {out : Bool × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (hints : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.rewind s cp).eval
      (Twin.Body.Kernel.scope_backend.Storage.rewind s cp).entry q = Result.ok (out, rest)) :
    s.rewind cp = Result.ok out := by
  rw [RewindT.split] at run
  rw [RewindC.split]
  repeat' first
    | exact rewind_fast_src legal run
    | exact rewind_tail_src wf hints legal run
    | rewindStep

/-- Replay the term-store rewind, including cache release and the hint-removal loop. -/
theorem scope_backend.Storage.rewind_unpacked_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint} {out : Bool × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (hints : HintBasesUnpacked s.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.rewind s cp).eval
      (Twin.Body.Kernel.scope_backend.Storage.rewind s cp).entry q = Result.ok (out, rest)) :
    s.rewind cp = Result.ok out :=
  scope_backend.Storage.rewind_hints_unpacked_src wf hints legal run

private abbrev LevelMap := storage.Map level_ast.Univ U32
private abbrev LevelMapBackingOK (s : LevelMap) :=
  ∀ fm, s.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private abbrev LevelInterner := verified_interner.Interner level_ast.Univ U32

private noncomputable abbrev removeLevelMap :=
  storage.Map.remove level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
    PairUnivU32.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev removeLevel :=
  verified_interner.Interner.remove level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
    level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
    PairUnivU32.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev removeLevelMapBody :=
  Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_12

private noncomputable abbrev removeLevelBody :=
  Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_12

private theorem level_map_contains_src {s : LevelMap} {key : level_ast.Univ} {found : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : ∀ fm, s.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.storage.Map.contains_key.i1347377383.LeapRefinement.Host.Twin.Bodies.L000_12 s key).eval
      (Twin.Body.Kernel.storage.Map.contains_key.i1347377383.LeapRefinement.Host.Twin.Bodies.L000_12 s key).entry q =
        Result.ok (found, rest)) :
    storage.Map.contains_key level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreHashHash
      level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket level_ast.Univ) PairUnivU32.Insts.Leap_kernelStoragePageRecord
      s key = Result.ok found := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i1347377383.LeapRefinement.Host.Twin.Bodies.L000_12.eq_body] at run
  rw [storage.Map.contains_key.eq_def]
  obtain ⟨_, _, read, run⟩ := body_bind_ok run
  rw [mapGet_Univ_U32_Blanket_PairUnivU32 flat legal read, bind_ok]
  exact (body_lift_ok run).1

private theorem remove_level_map_src {self : LevelMap} {key : level_ast.Univ}
    {out : Bool × LevelMap} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : LevelMapBackingOK self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (removeLevelMapBody self key).eval (removeLevelMapBody self key).entry q = Result.ok (out, rest)) :
    removeLevelMap self key = Result.ok out := by
  dsimp only [removeLevelMapBody] at run
  rw [Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_12.eq_body] at run
  unfold removeLevelMap storage.Map.remove
  obtain ⟨step, choose, run⟩ := body_bind_lift_ok run
  dsimp only
  refine (bind_ok_of choose).trans ?_
  cases step with
  | inr out => exact (body_lift_ok run).1
  | inl _ =>
    obtain ⟨hit, _, contains, run⟩ := body_bind_ok run
    rw [level_map_contains_src flat legal contains, bind_ok]
    obtain ⟨_, front⟩ := body_prefix _ _ contains
    have legal := allReplies_suffix (front ▸ legal)
    by_cases found : hit = true
    · rw [ite_eq_left found]
      replace run := (body_dite_pos found).symm.trans run
      obtain ⟨_, removed, run⟩ := body_bind_lift_ok run
      rw [removed, bind_ok]
      obtain ⟨older, _, scan, run⟩ := body_bind_ok run
      have source := mapGetBase_Univ_U32_Blanket_PairUnivU32 (key := key) flat legal scan
      rw [source, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right found]
      exact (body_lift_ok ((body_dite_neg found).symm.trans run)).1

private theorem remove_level_src {s : LevelInterner} {key : level_ast.Univ}
    {out : Bool × LevelInterner} {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : LevelMapBackingOK s.base) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (removeLevelBody s key).eval (removeLevelBody s key).entry q = Result.ok (out, rest)) :
    removeLevel s key = Result.ok out := by
  dsimp only [removeLevelBody] at run
  rw [Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_12.eq_body] at run
  unfold removeLevel
  rw [verified_interner.Interner.remove.eq_def]
  obtain ⟨⟨old, _⟩, removed, run⟩ := body_bind_lift_ok run
  rw [removed, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases wasLocal : core.option.Option.is_some old = true
  · rw [ite_eq_left wasLocal]
    exact (body_lift_ok ((body_dite_pos wasLocal).symm.trans run)).1
  rw [ite_eq_right wasLocal]
  replace run := (body_dite_neg wasLocal).symm.trans run
  by_cases privateMap : s.private = true
  · rw [ite_eq_left privateMap]
    exact (body_lift_ok ((body_dite_pos privateMap).symm.trans run)).1
  rw [ite_eq_right privateMap]
  replace run := (body_dite_neg privateMap).symm.trans run
  by_cases leased : s.leases > 0#usize
  · rw [ite_eq_left leased]
    exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
  rw [ite_eq_right leased]
  replace run := (body_dite_neg leased).symm.trans run
  obtain ⟨⟨map, back⟩, _, borrowed, run⟩ := body_bind_ok run
  have borrowSource := arc_exclusive_mut_transfer .levelInterner legal borrowed
  rw [borrowSource, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have sameMap : map = s.base := by
    unfold verified_exclusive.arc_exclusive_mut at borrowSource
    rw [alloc.sync.Arc.get_mut.eq_source] at borrowSource
    simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0]
      at borrowSource
    exact borrowSource.1.symm
  obtain ⟨_, front⟩ := body_prefix _ _ borrowed
  obtain ⟨_, _, removal, run⟩ := body_bind_ok run
  have source := remove_level_map_src (sameMap.symm ▸ flat) (allReplies_suffix (front ▸ legal)) removal
  refine (bind_ok_of source).trans ?_
  exact (body_lift_ok run).1

private theorem rewind_levels_loop_src {s out : LevelInterner} {removed : alloc.vec.Vec level_ast.Univ}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : LevelMapBackingOK s.base) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.rewind_loop s removed).eval
      (Twin.Body.Kernel.verified_level_store.rewind_loop s removed).entry q = Result.ok (out, rest)) :
    verified_level_store.rewind_loop s removed = Result.ok out := by
  rw [Twin.Body.Kernel.verified_level_store.rewind_loop.eq_body] at run
  let spec (_ : Unit) (p : LevelInterner × alloc.vec.Vec level_ast.Univ)
      (q : Cursor pureSignature) (out : LevelInterner) (_ : Cursor pureSignature) : Prop :=
    LevelMapBackingOK p.1.base → AllReplies (LegalReply pureSessionProgram.closures o) q →
      verified_level_store.rewind_loop p.1 p.2 = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, removed) q out rest run flat legal
  intro _ ⟨s, removed⟩ cc ih q out rest run flat legal
  rw [verified_level_store.rewind_loop.eq_def]
  obtain ⟨empty, source, run⟩ := bind_lift_ok run
  rw [source, bind_ok]
  by_cases done : empty = true
  · rw [ite_eq_left done]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos done).symm.trans run)).1
  rw [ite_eq_right done]
  replace run := (evalWith_dite_neg done).symm.trans run
  iterate 2
    obtain ⟨_, lifted, run⟩ := bind_lift_ok run
    refine (bind_ok_of lifted).trans ?_
  obtain ⟨⟨_, next⟩, _, remove, run⟩ := bind_body_ok run
  have source := remove_level_src flat legal remove
  refine (bind_ok_of source).trans ?_
  have sameFlat := Layered.Session.interner_remove_flat source
  have stillOK : LevelMapBackingOK next.base := fun fm hit => flat fm (sameFlat ▸ hit)
  obtain ⟨_, front⟩ := body_prefix _ _ remove
  exact ih () (_, _) _ _ _ (MBody.evalWith_call_ok run) stillOK
    (allReplies_suffix (front ▸ legal))

private theorem rewind_levels_src {s out : term.Universes} {len : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (flat : LevelMapBackingOK s.map.base) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Universes.rewind s len).eval
      (Twin.Body.Kernel.term.Universes.rewind s len).entry q = Result.ok (out, rest)) :
    s.rewind len = Result.ok out := by
  rw [Twin.Body.Kernel.term.Universes.rewind.eq_body,
    Twin.Body.Kernel.verified_level_store.rewind.eq_body] at run
  rw [term.Universes.rewind.eq_def, verified_level_store.rewind.eq_def]
  obtain ⟨out, _, rewind, run⟩ := body_bind_ok run
  refine (bind_ok_of (a := out) ?_).trans (body_lift_ok run).1
  obtain ⟨⟨removed, _⟩, _, drain, rewind⟩ := body_bind_ok rewind
  rw [drainLevels_src legal drain, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases removed with
  | none => exact (body_lift_ok rewind).1
  | some removed =>
    dsimp only
    obtain ⟨_, front⟩ := body_prefix _ _ drain
    obtain ⟨_, _, remove, rewind⟩ := body_bind_ok rewind
    rw [rewind_levels_loop_src flat (allReplies_suffix (front ▸ legal)) remove, bind_ok]
    exact (body_lift_ok rewind).1

private theorem rewind_nodes_src {t out : term.Terms} {cp : scope_backend.StorageCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (hints : HintBasesUnpacked t.scope.hints)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind_nodes t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind_nodes t cp).entry q = Result.ok (out, rest)) :
    t.rewind_nodes cp = Result.ok out ∧ out.u = t.u := by
  rw [Twin.Body.Kernel.term.Terms.rewind_nodes.eq_body] at run
  have source : t.rewind_nodes cp = Result.ok out := by
    rw [term.Terms.rewind_nodes.eq_def]
    iterate 3
      obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
      rw [lifted, bind_ok]
    obtain ⟨⟨_, _⟩, _, storage, run⟩ := body_bind_ok run
    refine (bind_ok_of (scope_backend.Storage.rewind_hints_unpacked_src wf hints legal storage)).trans ?_
    exact (body_lift_ok run).1
  refine ⟨source, ?_⟩
  unfold term.Terms.rewind_nodes at source
  iterate 5 obtain ⟨_, _, source⟩ := bind_eq_ok source
  cases Result.ok_injective source
  rfl

/-- Replay the node and universe rewind, including a worker fork backed by preexisting terms. -/
theorem term.Terms.rewind_src {t out : term.Terms} {cp : term.TermsCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (hints : HintBasesUnpacked t.scope.hints)
    (levels : ∀ fm, t.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind t cp).entry q = Result.ok (out, rest)) :
    t.rewind cp = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.rewind.eq_body] at run
  rw [term.Terms.rewind.eq_def]
  obtain ⟨_, _, rewindNodes, run⟩ := body_bind_ok run
  obtain ⟨source, universes⟩ := rewind_nodes_src wf hints legal rewindNodes
  rw [source, bind_ok]
  obtain ⟨_, front⟩ := body_prefix _ _ rewindNodes
  obtain ⟨_, _, rewindLevels, run⟩ := body_bind_ok run
  rw [rewind_levels_src (universes.symm ▸ levels) (allReplies_suffix (front ▸ legal)) rewindLevels, bind_ok]
  exact (body_lift_ok run).1

/-- Replay validation's rewind of the node and universe stores. -/
theorem term.Terms.rewind_unpacked_src {t out : term.Terms} {cp : term.TermsCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (hints : HintBasesUnpacked t.scope.hints)
    (levels : t.u.map.base.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind t cp).entry q = Result.ok (out, rest)) :
    t.rewind cp = Result.ok out := by
  refine term.Terms.rewind_src wf hints ?_ legal run
  intro fm found
  rw [levels] at found
  cases found

end Leap.Host.Transfer
