import Proof.Native.PackageMatching
import Proof.Native.Authorization
import Proof.Inductive.Needs

open Aeneas Aeneas.Std Result Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Native

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- An occupied arena handle returns its stored node. -/
theorem arena_index_of_read {α : Type} {arena : verified_arena.Arena α} {i : Usize} {node : α}
    (storage : ArenaWF arena) (h : (arenaData arena)[i.val]? = some node) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index arena i = ok node := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [lift, bind_ok]
  rw [Levels.base_get_with_tail storage.base _ _
    (by simpa [arenaData, alloc.vec.Vec.deref, Slice.from_val] using storage.bounded)]
  have stored : (baseData (alloc.sync.Arc.deref arena.base) ++ arena.tail.val)[i.val]? = some node := h
  simp only [alloc.vec.Vec.deref, Slice.from_val, stored, bind_ok,
    core.option.Option.expect, Result.ofOption]

private theorem arena_index_u32_of_read {α : Type} {arena : verified_arena.Arena α}
    {i : U32} {node : α} (storage : ArenaWF arena) (h : (arenaData arena)[i.val]? = some node) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index arena (UScalar.cast .Usize i) = ok node :=
  arena_index_of_read storage (by simpa only [U32.cast_Usize_val_eq] using h)

def LevelTermsFrame (t t' : term.Terms) (a : U32) : Prop :=
  ∀ (m : native.Match) b out,
    native.Match.level {m with actual := t'} a b = ok out →
    native.Match.level {m with actual := t} a b = ok (out.1, {out.2 with actual := t})

macro "level_frame_start " root:ident growth:ident source:ident target:ident call:ident m:ident memo:ident : tactic => `(tactic|
  (intro $m:ident b out $call:ident
   rw [native.Match.level] at $call:ident ⊢
   obtain ⟨⟨fresh, $memo:ident⟩, inserted, $call:ident⟩ := bind_eq_ok $call:ident
   rw [inserted]
   simp only [bind_ok]
   dsimp! (config := {zeta := true, iota := true, proj := true}) only at $call:ident ⊢
   cases fresh
   all_goals try
     (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at $call:ident ⊢
      cases Result.ok_injective $call:ident
      rfl)
   all_goals
     simp only [↓reduceIte, lift, bind_ok] at $call:ident ⊢
     have before := arena_index_u32_of_read $source:ident $root:ident
     have after := arena_index_u32_of_read $target:ident ($growth:ident _ _ $root:ident)
     rw [after] at $call:ident
     rw [before]
     simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at $call:ident ⊢
     obtain ⟨expected, expectedRead, $call:ident⟩ := bind_eq_ok $call:ident
     rw [expectedRead]
     simp only [bind_ok]
     cases expected <;> dsimp! (config := {zeta := true, iota := true, proj := true}) only at $call:ident ⊢
     all_goals try simp only [Aeneas.Std.bind_assoc, bind_ok, Bool.false_eq_true, ↓reduceIte] at $call:ident ⊢
     all_goals try (cases Result.ok_injective $call:ident; rfl)))

/-- Appended universe nodes do not change a comparison rooted in a source reading. -/
theorem match_level_terms {t t' : term.Terms} {names a u}
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (growth : ArenaExtends t.u.levels t'.u.levels)
    (read : LevelReads names t.u.levels a u) : LevelTermsFrame t t' a := by
  induction read with
  | zero root => level_frame_start root growth sourceLevels targetLevels call m memo
  | param root named =>
    level_frame_start root growth sourceLevels targetLevels call m memo
    all_goals
      repeat' first
      | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
      | simp only [bind_ok, Aeneas.Std.bind_assoc, native.Match.name] at call ⊢
      | (guard_cursor_bind call
         obtain ⟨value, equation, call⟩ := bind_eq_ok call
         rw [equation]
         simp only [bind_ok])
      | split at call
      all_goals simp_all only
      all_goals cases Result.ok_injective call; rfl
  | succ root child ih =>
    level_frame_start root growth sourceLevels targetLevels call m memo
    obtain ⟨⟨answer, next⟩, compared, call⟩ := bind_eq_ok call
    have replay := ih {m with levels := memo} _ _ compared
    rw [replay]
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    | simp only [bind_ok, Aeneas.Std.bind_assoc] at call ⊢
    cases Result.ok_injective call
    rfl
  | max root left right ihl ihr | imax root left right ihl ihr =>
    level_frame_start root growth sourceLevels targetLevels call m memo
    obtain ⟨⟨answer, next⟩, compared, call⟩ := bind_eq_ok call
    have replay := ihl {m with levels := memo} _ _ compared
    rw [replay]
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    | simp only [bind_ok, Aeneas.Std.bind_assoc] at call ⊢
    cases answer with
    | false =>
      try simp only [Bool.false_eq_true, ↓reduceIte] at call ⊢
      cases Result.ok_injective call
      rfl
    | true =>
      try simp only [↓reduceIte] at call ⊢
      have frame := (match_level_frame _ _ _ _ compared).1
      have same : {next with actual := t'} = next := by
        cases next
        simp_all only
      exact ihr next _ _ (by simpa only [same] using call)

/-- Replacing an immutable matcher input by its existing value is an identity. -/
theorem actual_update_self {m : native.Match} {t : term.Terms} (h : m.actual = t) :
    {m with actual := t} = m := by
  cases m
  simp_all only

/-- A source universe reading replays a returning comparison in the source store. -/
theorem match_level_terms_replay {t t' : term.Terms} {names a u m b out}
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (growth : ArenaExtends t.u.levels t'.u.levels)
    (read : LevelReads names t.u.levels a u)
    (call : native.Match.level m a b = ok out) (actual : m.actual = t') :
    native.Match.level {m with actual := t} a b = ok (out.1, {out.2 with actual := t}) :=
  match_level_terms sourceLevels targetLevels growth read m b out (by simpa only [actual_update_self actual] using call)

/-- Constant universe-argument comparisons replay every returning verdict in the source store. -/
theorem match_expr_loop_terms {t t' : term.Terms} {names}
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (growth : ArenaExtends t.u.levels t'.u.levels)
    (actual expected a us b vs s s1 s2 s3 target e t1 e1 im im1 im2 i nz
      v v1 v2 s4 v3 checkpoint captures capturing hm hm1) : ∀ iter m out,
    native.Match.expr_loop iter m actual expected a us b vs s s1 s2 s3 target e t1 e1 im im1 im2
      i nz v v1 v2 s4 v3 checkpoint captures capturing hm hm1 = ok out →
    m.actual = t' →
    (∀ p ∈ universePairs iter, ∃ u, LevelReads names t.u.levels p.1 u) →
    ∀ sourceScope source,
    native.Match.expr_loop iter {m with actual := t} actual expected a us b vs sourceScope s1 s2 s3 source e t1 e1 im im1 im2
      i nz v v1 v2 s4 v3 checkpoint captures capturing hm hm1 =
        ok (out.map (fun m => {m with actual := t}) (fun m => {m with actual := t})) := by
  intro iter m out call ha reads sourceScope source
  have ghost :
      native.Match.expr_loop iter {m with actual := t} actual expected a us b vs sourceScope s1 s2 s3 source e t1 e1 im im1 im2
        i nz v v1 v2 s4 v3 checkpoint captures capturing hm hm1 =
      native.Match.expr_loop iter {m with actual := t} actual expected a us b vs s s1 s2 s3 target e t1 e1 im im1 im2
        i nz v v1 v2 s4 v3 checkpoint captures capturing hm hm1 := by
    delta native.Match.expr_loop native.Match.expr_loop.mutual
    rfl
  rw [ghost]
  generalize length : (universePairs iter).length = n
  induction n using Nat.strong_induction_on generalizing iter m out with
  | h n ih =>
    rw [native.Match.expr_loop] at call ⊢
    try dsimp only at call ⊢
    obtain ⟨⟨item, next⟩, hn, call⟩ := bind_eq_ok call
    rw [hn]
    simp only [bind_ok]
    have hnext := universePairs_next hn
    cases item with
    | none =>
      cases Result.ok_injective call
      rfl
    | some pair =>
      obtain ⟨⟨yes, mid⟩, hc, call⟩ := bind_eq_ok call
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
      obtain ⟨u, hu⟩ := reads pair (by rw [hnext]; exact List.mem_cons_self)
      rw [match_level_terms_replay sourceLevels targetLevels growth hu hc ha]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
      simp only [bind_ok]
      cases yes with
      | false =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at call ⊢
        cases Result.ok_injective call
        rfl
      | true =>
        exact ih (universePairs next).length (by rw [← length, hnext]; simp) next mid out call
          ((match_level_frame _ _ _ _ hc).1.trans ha)
          (fun p hp => reads p (by rw [hnext]; exact List.mem_cons_of_mem _ hp))
          (by delta native.Match.expr_loop native.Match.expr_loop.mutual; rfl) rfl

/-- A source expression reading bounds every expression comparison to existing syntax. -/
def ExprTermsFrame (t t' : term.Terms) (a : U32) : Prop :=
  ∀ (m : native.Match) b out, native.Match.expr m a b = ok out → m.actual = t' →
    out.2.actual = t' ∧
    native.Match.expr {m with actual := t} a b = ok (out.1, {out.2 with actual := t})

macro "expr_frame_start " root:ident nodes:ident source:ident target:ident call:ident ha:ident : tactic => `(tactic|
  (intro m b out $call:ident $ha:ident
   rw [native.Match.expr] at $call:ident ⊢
   obtain ⟨⟨fresh, memo⟩, inserted, $call:ident⟩ := bind_eq_ok $call:ident
   rw [inserted]
   simp only [bind_ok]
   dsimp! (config := {zeta := true, iota := true, proj := true}) only at $call:ident ⊢
   cases fresh
   all_goals try
     (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at $call:ident ⊢
      cases Result.ok_injective $call:ident
      exact ⟨$ha:ident, rfl⟩)
   all_goals
     simp only [↓reduceIte, lift, bind_ok, term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at $call:ident ⊢
     have before := arena_index_u32_of_read $source:ident $root:ident
     have after := arena_index_u32_of_read $target:ident ($nodes:ident _ _ $root:ident)
     rw [← $ha:ident] at after
     rw [after] at $call:ident
     rw [before]
     simp only [bind_ok] at $call:ident ⊢
     obtain ⟨expected, expectedRead, $call:ident⟩ := bind_eq_ok $call:ident
     rw [expectedRead]
     simp only [bind_ok] at $call:ident ⊢
     cases expected <;> try dsimp! (config := {zeta := true, iota := true, proj := true}) only at $call:ident ⊢
     all_goals try simp only [Aeneas.Std.bind_assoc, bind_ok] at $call:ident ⊢
     all_goals try (cases Result.ok_injective $call:ident; exact ⟨$ha:ident, rfl⟩)))

macro "frame_reduce " h:ident : tactic => `(tactic|
  (repeat' first
   | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident ⊢
   | simp only [bind_ok, Aeneas.Std.bind_assoc, Bool.false_eq_true, ↓reduceIte, Sum.map, Sum.elim, Function.comp_def] at $h:ident ⊢))

/-- Appended expression and universe nodes preserve returning expression comparisons. -/
theorem match_expr_terms {t t' : term.Terms} {e locals a expr}
    (sourceNodes : ArenaWF t.scope.nodes) (targetNodes : ArenaWF t'.scope.nodes)
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (nodes : ArenaExtends t.scope.nodes t'.scope.nodes)
    (levels : ArenaExtends t.u.levels t'.u.levels)
    (read : ExprReads t e locals a expr) : ExprTermsFrame t t' a := by
  induction read with
  | bound root | free root localRead | nat root natural | str root =>
    expr_frame_start root nodes sourceNodes targetNodes call ha
    all_goals
      repeat' first
      | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
      | simp only [bind_ok, Aeneas.Std.bind_assoc] at call ⊢
      | (guard_cursor_bind call
         obtain ⟨value, equation, call⟩ := bind_eq_ok call
         rw [equation]
         simp only [bind_ok])
      | split at call
      all_goals cases Result.ok_injective call; exact ⟨ha, rfl⟩
  | sort root level =>
    expr_frame_start root nodes sourceNodes targetNodes call ha
    obtain ⟨⟨yes, mid⟩, compared, call⟩ := bind_eq_ok call
    rw [match_level_terms_replay sourceLevels targetLevels levels level compared ha]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    frame_reduce call
    cases Result.ok_injective call
    exact ⟨(match_level_frame _ _ _ _ compared).1.trans ha, rfl⟩
  | app root left right ihl ihr | lam root left right ihl ihr | pi root left right ihl ihr =>
    expr_frame_start root nodes sourceNodes targetNodes call ha
    obtain ⟨⟨yes, mid⟩, compared, call⟩ := bind_eq_ok call
    obtain ⟨hm, replay⟩ := ihl _ _ _ compared ha
    rw [replay]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    simp only [bind_ok]
    cases yes with
    | false =>
      frame_reduce call
      cases Result.ok_injective call
      exact ⟨hm, rfl⟩
    | true => exact ihr _ _ _ call hm
  | letE root first second third ih1 ih2 ih3 =>
    expr_frame_start root nodes sourceNodes targetNodes call ha
    obtain ⟨⟨yes, mid⟩, compared, call⟩ := bind_eq_ok call
    obtain ⟨hm, replay⟩ := ih1 _ _ _ compared ha
    rw [replay]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    simp only [bind_ok]
    cases yes with
    | false =>
      frame_reduce call
      cases Result.ok_injective call
      exact ⟨hm, rfl⟩
    | true =>
      frame_reduce call
      obtain ⟨⟨yes, mid'⟩, compared', call⟩ := bind_eq_ok call
      obtain ⟨hm', replay'⟩ := ih2 _ _ _ compared' hm
      rw [replay']
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
      simp only [bind_ok]
      cases yes with
      | false =>
        frame_reduce call
        cases Result.ok_injective call
        exact ⟨hm', rfl⟩
      | true =>
        frame_reduce call
        obtain ⟨⟨yes, last⟩, compared'', call⟩ := bind_eq_ok call
        obtain ⟨hl, replay''⟩ := ih3 _ _ _ compared'' hm'
        rw [replay'']
        simp only [bind_ok] at call ⊢
        cases Result.ok_injective call
        exact ⟨hl, rfl⟩
  | proj root named child ih =>
    expr_frame_start root nodes sourceNodes targetNodes call ha
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    | simp only [bind_ok, Aeneas.Std.bind_assoc, native.Match.name] at call ⊢
    | (guard_cursor_bind call
       obtain ⟨value, equation, call⟩ := bind_eq_ok call
       first
       | (obtain ⟨hm, replay⟩ := ih _ _ _ equation ha
          rw [replay]
          simp only [bind_ok])
       | (rw [equation]; simp only [bind_ok]))
    | split at call
    all_goals simp_all only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    all_goals cases Result.ok_injective call; exact ⟨by first | rfl | exact hm | exact ha, rfl⟩
  | const root named universes =>
    expr_frame_start root nodes sourceNodes targetNodes call ha
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    | simp only [bind_ok, Aeneas.Std.bind_assoc, native.Match.name, core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter] at call ⊢
    | (guard_cursor_bind call
       obtain ⟨value, equation, call⟩ := bind_eq_ok call
       first
       | (have hf := match_expr_loop_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ equation
          have replay := match_expr_loop_terms sourceLevels targetLevels levels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ equation ha
            (by
              intro p hp
              dsimp only [universePairs] at hp
              simp only [List.drop_zero] at hp
              obtain ⟨u, _, hu⟩ := forall₂_mem_left universes (by
                rw [← Terms.universe_args_slice (by assumption)]
                exact (List.of_mem_zip hp).1)
              exact ⟨u, hu⟩) t.scope t
          rw [replay]
          cases value <;> rcases hf with ⟨hm, _, _, _, _⟩)
       | (rw [equation]; simp only [bind_ok]))
    | split at call
    all_goals simp_all only [bind_ok, Bool.false_eq_true, ↓reduceIte, Sum.map, Sum.elim, Function.comp_def]
    all_goals frame_reduce call
    all_goals cases Result.ok_injective call; exact ⟨by first | rfl | exact hm | exact hm.trans ha | exact ha, rfl⟩

end Kernel.Proof.Native
