import Proof.Native.TermsFrameSyntax
import Proof.Native.TermsFrameNames

open Aeneas Aeneas.Std Result Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Native

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 16777216
set_option backward.isDefEq.respectTransparency false

private noncomputable def sourceKindLoop := native.Match.kind_loop

/-- Recursor-rule matching replays in the arena containing the source rule bodies. -/
theorem match_kind_loop_terms {t t' : term.Terms} {e}
    (sourceNodes : ArenaWF t.scope.nodes) (targetNodes : ArenaWF t'.scope.nodes)
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (nodes : ArenaExtends t.scope.nodes t'.scope.nodes)
    (levels : ArenaExtends t.u.levels t'.u.levels) :
    ∀ iter m a b ap ai am an ar ak i bp bi bm bn br bk j s target environment r out,
      native.Match.kind_loop iter m a b ap ai am an ar ak i bp bi bm bn br bk j s target environment r = ok out →
      m.actual = t' →
      (∀ p ∈ rulePairs iter, ∃ expr, ExprReads t e noLocals p.1.rhs expr) →
      ∀ source,
      sourceKindLoop iter {m with actual := t} a b ap ai am an ar ak i bp bi bm bn br bk j s source environment r =
        ok (out.map (fun m => {m with actual := t}) (fun m => {m with actual := t})) := by
  partial_induct native.Match.kind_loop
  intro rec ih iter m a b ap ai am an ar ak i bp bi bm bn br bk j s target environment r out call ha reads source
  unfold sourceKindLoop
  rw [native.Match.kind_loop]
  dsimp only at call ⊢
  obtain ⟨⟨item, next⟩, hn, call⟩ := bind_eq_ok call
  rw [hn]
  simp only [bind_ok]
  have hnext := rulePairs_next hn
  cases item with
  | none => cases Result.ok_injective call; rfl
  | some pair =>
    frame_reduce call
    obtain ⟨yes, named, call⟩ := bind_eq_ok call
    have named' : native.Match.name {m with actual := t} pair.1.ctor pair.2.ctor = ok yes := named
    rw [named']
    simp only [bind_ok]
    cases yes with
    | false => frame_reduce call; cases Result.ok_injective call; rfl
    | true =>
      frame_reduce call
      split at call
      · rename_i differs
        simp only [differs, ↓reduceIte, bind_ok]
        frame_reduce call
        cases Result.ok_injective call
        rfl
      · rename_i same
        simp only [same, ↓reduceIte, bind_ok]
        frame_reduce call
        obtain ⟨⟨yes, mid⟩, compared, call⟩ := bind_eq_ok call
        obtain ⟨expr, read⟩ := reads pair (by rw [hnext]; exact List.mem_cons_self)
        obtain ⟨hm, replay⟩ := match_expr_terms sourceNodes targetNodes sourceLevels targetLevels nodes levels read _ _ _ compared ha
        rw [replay]
        frame_reduce call
        cases yes with
        | false => frame_reduce call; cases Result.ok_injective call; rfl
        | true =>
          frame_reduce call
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call hm
            (fun p hp => reads p (by rw [hnext]; exact List.mem_cons_of_mem _ hp)) source

/-- Declaration-kind matching reads only definition and recursor bodies that already have source readings. -/
theorem match_kind_terms {t t' : term.Terms} {e cv a ci m b out}
    (sourceNodes : ArenaWF t.scope.nodes) (targetNodes : ArenaWF t'.scope.nodes)
    (sourceLevels : ArenaWF t.u.levels) (targetLevels : ArenaWF t'.u.levels)
    (nodes : ArenaExtends t.scope.nodes t'.scope.nodes)
    (levels : ArenaExtends t.u.levels t'.u.levels)
    (read : KindReads t e cv a ci)
    (call : native.Match.kind m a b = ok out) (ha : m.actual = t') :
    native.Match.kind {m with actual := t} a b = ok (out.1, {out.2 with actual := t}) := by
  unfold native.Match.kind at call ⊢
  cases read
  all_goals cases b
  all_goals
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at call ⊢
    | simp only [bind_ok, lift, Aeneas.Std.bind_assoc, native.Match.name,
        core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter] at call ⊢
    | (guard_cursor_bind call
       obtain ⟨value, equation, call⟩ := bind_eq_ok call
       first
       | (have replay := match_names_terms t equation
          rw [replay]
          simp only [bind_ok])
       | (rw [equation]; simp only [bind_ok]))
    | (split at call <;> simp_all only [↓reduceIte, bind_ok, Bool.false_eq_true])
  all_goals try simp_all only [bind_ok, Bool.false_eq_true, ↓reduceIte, Sum.map, Sum.elim, Function.comp_def]
  all_goals frame_reduce call
  all_goals first
  | exact match_names_terms t call
  | exact (match_expr_terms sourceNodes targetNodes sourceLevels targetLevels nodes levels (by assumption) _ _ _ call ha).2
  | (cases Result.ok_injective call; rfl)
  | skip

  all_goals
    obtain ⟨value, equation, call⟩ := bind_eq_ok call
    have replay := match_kind_loop_terms (e := e) sourceNodes targetNodes sourceLevels targetLevels nodes levels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ equation ha
      (by
        intro p hp
        dsimp only [rulePairs] at hp
        simp [List.drop_zero, alloc.vec.Vec.deref, alloc.vec.Vec.val] at hp
        obtain ⟨_, _, rule⟩ := forall₂_mem_left (r := RuleReads t e)
          (by assumption) (List.of_mem_zip hp).1
        cases rule
        exact ⟨_, by assumption⟩) t
    unfold sourceKindLoop at replay
    rw [replay]
    cases value <;> frame_reduce call
    all_goals cases Result.ok_injective call; rfl

/-- Every declaration found in a readable environment has its source reading. -/
theorem environment_decl_read {t e image n d} (reading : EnvironmentReads t e image)
    (found : lookupDecl e n = ok (some d)) : ∃ ci, DeclReads t e d ci := by
  cases reading with
  | image coverage slots =>
    obtain ⟨slot, _, entry⟩ := forall₂_mem_left slots (List.mem_range.mpr (coverage n d found))
    cases entry with
    | missing bound absent =>
      have absent : lookupDecl e n = ok none := by simpa using absent
      rw [found] at absent
      cases Result.ok_injective absent
    | present bound lookup read =>
      have identity : U32.ofNat n.val bound = n := by scalar_tac
      rw [identity, found] at lookup
      cases Option.some.inj (Result.ok_injective lookup)
      exact ⟨_, read⟩

end Kernel.Proof.Native
