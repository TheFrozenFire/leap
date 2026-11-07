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

end
end Kernel.Proof.Reader
