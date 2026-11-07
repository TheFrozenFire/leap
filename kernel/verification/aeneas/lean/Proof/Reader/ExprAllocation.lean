import Proof.Terms.NodeEq
import Proof.Terms.Construction
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A hinted expression handle is returned only after checking its stored syntax against the requested node. -/
theorem find_hinted_loop_reads (t : term.Terms) (e : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (leaf : Bool) :
    ∀ bucket node x out,
      Terms.NodeReads t e locals node x →
      scope_backend.Storage.find_hinted_loop bucket t.scope node leaf = ok out →
      ∀ id, out = some id → ExprReads t e locals id x := by
  partial_induct scope_backend.Storage.find_hinted_loop
  intro loop ih bucket node x out hr h id hout
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases bucket with
  | none => simp_all
  | some found =>
    simp only [lift, bind_ok] at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨old, hget, h⟩ := step
    cases old with
    | none =>
      simp only [bind_ok] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨next, _, h⟩ := step
      exact ih next node x out hr h id hout
    | some old =>
      simp only [Aeneas.Std.bind_assoc] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨respects, _, h⟩ := step
      have step := bind_eq_ok h
      clear h
      obtain ⟨same, hsame, h⟩ := step
      cases same <;> cases respects <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      all_goals try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      all_goals try simp only [bind_ok] at h
      all_goals first
      | (cases Result.ok_injective h
         cases Option.some.inj hout
         apply (Terms.same_node_reads_left hr hsame).at
         simpa using Levels.arena_try_get hget)
      | (have step := bind_eq_ok h
         clear h
         obtain ⟨next, _, h⟩ := step
         exact ih next node x out hr h id hout)

/-- Hint-table allocation, hash values and candidate order do not affect the structural reading of a returned expression. -/
theorem find_hinted_reads {t : term.Terms} {e : env.Environment} {locals hash base node leaf out x}
    (hr : Terms.NodeReads t e locals node x)
    (h : scope_backend.Storage.find_hinted t.scope hash base node leaf = ok out)
    {id} (hi : out = some id) : ExprReads t e locals id x := by
  unfold scope_backend.Storage.find_hinted at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨bucket, _, h⟩ := step
  exact find_hinted_loop_reads t e locals leaf bucket node x out hr h id hi

private theorem hint_choice_reads {t : term.Terms} {e : env.Environment}
    {locals hash node leaf out x} {useHints : Bool}
    (hr : Terms.NodeReads t e locals node x)
    (h : (if useHints then do
      let includeBase ← if t.scope.base_len = 0#usize then ok true
        else verified_node_eq.children_before node t.scope.base_len
      let localHit ← scope_backend.Storage.find_hinted t.scope hash false node leaf
      match localHit with
      | none =>
        if includeBase then do
          let baseHit ← scope_backend.Storage.find_hinted t.scope hash true node leaf
          match baseHit with
          | none => ok (Sum.inl ())
          | some _ => ok (Sum.inr (baseHit, t.scope))
        else ok (Sum.inl ())
      | some _ => ok (Sum.inr (localHit, t.scope))
      else ok (Sum.inl ())) = ok out) :
    out = .inl () ∨ ∃ id, out = .inr (some id, t.scope) ∧ ExprReads t e locals id x := by
  cases useHints with
  | false => cases Result.ok_injective h; exact .inl rfl
  | true =>
    have step := bind_eq_ok h
    clear h
    obtain ⟨includeBase, _, h⟩ := step
    have step := bind_eq_ok h
    clear h
    obtain ⟨localHit, hl, h⟩ := step
    cases localHit with
    | some id =>
      cases Result.ok_injective h
      exact .inr ⟨id, rfl, find_hinted_reads hr hl rfl⟩
    | none =>
      cases includeBase with
      | false => cases Result.ok_injective h; exact .inl rfl
      | true =>
        have step := bind_eq_ok h
        clear h
        obtain ⟨baseHit, hb, h⟩ := step
        cases baseHit with
        | none => cases Result.ok_injective h; exact .inl rfl
        | some id =>
          cases Result.ok_injective h
          exact .inr ⟨id, rfl, find_hinted_reads hr hb rfl⟩

/-- Appending a syntax node preserves prior readings and gives the fresh handle its immediate constructor reading. -/
theorem node_append_reads {before after : term.Terms} {e : env.Environment}
    {locals node x id}
    (hr : Terms.NodeReads before e locals node x)
    (hn : arenaData after.scope.nodes = arenaData before.scope.nodes ++ [node])
    (hi : id.val = (arenaData before.scope.nodes).length)
    (hu : arenaData after.u.levels = arenaData before.u.levels) :
    ReadingExtends before after e e ∧ ExprReads after e locals id x := by
  have he : ReadingExtends before after e e :=
    ⟨arenaExtends_of_prefix (by rw [hn]; exact List.prefix_append _ _),
      fun _ _ h => hu ▸ h, .refl _⟩
  refine ⟨he, (hr.mono he).at ?_⟩
  rw [hn, hi]
  simp

private theorem expression_length_cast {length : Usize} {id : U32}
    (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from length = ok (.Ok id)) :
    id.val = length.val := by
  have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
  rw [h] at hs
  simp only [WP.spec_ok] at hs
  by_cases hb : length.val ≤ U32.max
  · obtain ⟨value, he, hv⟩ := hs.1 hb
    cases core.result.Result.Ok.inj he
    exact hv
  · have he := hs.2 (Nat.lt_of_not_ge hb)
    contradiction

/-- Successful closed-syntax node construction preserves readings and validates every reused hint. -/
theorem storage_node_reads {t : term.Terms} {e : env.Environment} {node leaf useHints x id storage}
    (hr : Terms.NodeReads t e noLocals node x)
    (h : scope_backend.Storage.node t.scope node leaf useHints = ok (some id, storage)) :
    ReadingExtends t {t with scope := storage} e e ∧
      ExprReads {t with scope := storage} e noLocals id x := by
  unfold scope_backend.Storage.node at h
  split at h
  · cases hr with
    | free hl => simp [noLocals] at hl
  · have step := bind_eq_ok h
    clear h
    obtain ⟨length, hlen, h⟩ := step
    have step := bind_eq_ok h
    clear h
    obtain ⟨fits, _, h⟩ := step
    cases fits with
    | false => simp at h
    | true =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨hash, _, h⟩ := step
      have step := bind_eq_ok h
      clear h
      obtain ⟨choice, hc, h⟩ := step
      have hchoice := hint_choice_reads hr hc
      rcases hchoice with hmiss | ⟨candidate, hhit, hread⟩
      · subst choice
        simp only [bind_ok] at h
        have step := bind_eq_ok h
        clear h
        obtain ⟨converted, hcast, h⟩ := step
        cases converted with
        | Err err => simp [core.result.Result.ok] at h
        | Ok fresh =>
          simp only [core.result.Result.ok, bind_ok] at h
          have hf := (expression_length_cast hcast).trans (Levels.arena_len hlen)
          have step := bind_eq_ok h
          clear h
          obtain ⟨metadata, _, h⟩ := step
          cases metadata with
          | none => simp at h
          | some metadata =>
            have step := bind_eq_ok h
            clear h
            obtain ⟨hint, _, h⟩ := step
            have step := bind_eq_ok h
            clear h
            obtain ⟨nodes, hpush, h⟩ := step
            have step := bind_eq_ok h
            clear h
            obtain ⟨metas, _, h⟩ := step
            cases hint with
            | none =>
              cases Result.ok_injective h
              exact node_append_reads hr (Levels.arena_push hpush) hf rfl
            | some hint =>
              have step := bind_eq_ok h
              clear h
              obtain ⟨_, _, h⟩ := step
              cases Result.ok_injective h
              exact node_append_reads hr (Levels.arena_push hpush) hf rfl
      · subst choice
        simp only [bind_ok] at h
        cases Result.ok_injective h
        exact ⟨Terms.readingExtends_refl t e, hread⟩

/-- Importing a closed node validates reused leaves and appends compound syntax without changing its reading. -/
theorem storage_import_reads {t : term.Terms} {e : env.Environment} {node x id storage}
    (hr : Terms.NodeReads t e noLocals node x)
    (h : scope_backend.Storage.import t.scope node t.u.levels = ok (some id, storage)) :
    ReadingExtends t {t with scope := storage} e e ∧
      ExprReads {t with scope := storage} e noLocals id x := by
  unfold scope_backend.Storage.import at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨leaf, _, h⟩ := step
  cases node <;> exact storage_node_reads hr h

/-- The generated importer preserves all existing readings and realizes the requested closed constructor. -/
theorem import_node_reads {before after : term.Terms} {e : env.Environment} {node x id}
    (hr : Terms.NodeReads before e noLocals node x)
    (h : term.Terms.import_node before node = ok (id, after)) :
    ReadingExtends before after e e ∧ ExprReads after e noLocals id x := by
  unfold term.Terms.import_node at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨result, storage⟩, hs, h⟩ := step
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases result with
  | none => simp [core.option.Option.expect] at h
  | some index =>
    simp only [core.option.Option.expect, Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    exact storage_import_reads hr hs

/-- The generated compound importer stores the supplied constructor without changing its children or universe store. -/
theorem import_compound_reads {before after : term.Terms} {e : env.Environment} {node x id}
    (hr : Terms.NodeReads before e noLocals node x)
    (h : term.Terms.import_compound before node = ok (id, after)) :
    ReadingExtends before after e e ∧ ExprReads after e noLocals id x := by
  unfold term.Terms.import_compound at h
  repeat' (first
    | (guard_cursor_call h scope_backend.Storage.append
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨index, storage⟩, hs, h⟩ := step
       cases Result.ok_injective h
       exact Terms.append_reads hr hs)
    | dependency_step h)

end
end Kernel.Proof.Reader
