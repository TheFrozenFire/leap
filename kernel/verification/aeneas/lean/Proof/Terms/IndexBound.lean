import Proof.Terms.HintEffects

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Every occupied node handle is strictly below the reserved sentinel. -/
def TermIndexBelowMax (nodeAt : U32 → Option expr_ast.Node) : Prop :=
  ∀ e node, nodeAt e = some node → e.val < U32.max

private theorem free_variable_bound {s var out}
    (representation : ArenaWF s.nodes)
    (hw : (arenaData s.nodes).length ≤ U32.max)
    (h : scope_backend.Storage.free_variable s var = ok out) : (arenaData out.2.nodes).length ≤ U32.max := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨cached, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inr pair =>
    cases Result.ok_injective h
    cases cached with
    | none => simp at hc
    | some index =>
      simp only [lift, bind_ok] at hc
      obtain ⟨old, _, hc⟩ := bind_eq_ok hc
      obtain ⟨next, hn, hc⟩ := bind_eq_ok hc
      cases old with
      | none => cases Result.ok_injective hn; simp at hc
      | some old =>
        cases old <;> simp only [bind_ok] at hn
        all_goals try { cases Result.ok_injective hn; simp at hc }
        next found =>
          obtain ⟨choice, ht, hn⟩ := bind_eq_ok hn
          split at ht
          · cases Result.ok_injective ht
            simp only at hn
            cases Result.ok_injective hn
            simp only at hc
            cases Result.ok_injective hc
            exact hw
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl ignored =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp only [hfree, bind_ok] at h; cases Result.ok_injective h; exact hw
    | some bound =>
      rw [hfree] at h
      simp only [bind_ok] at h
      obtain ⟨length, hlen, h⟩ := bind_eq_ok h
      obtain ⟨converted, hindex, h⟩ := bind_eq_ok h
      cases converted with
      | none =>
        cases Result.ok_injective h
        exact hw
      | some index' =>
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hb := (next_index_some.mp hindex).1
        rw [Kernel.Proof.Levels.arena_push hn, List.length_append, List.length_singleton]
        have he := Kernel.Proof.Levels.arena_len hlen representation.base
        omega

private theorem storage_node_bound {s node leaf hints out}
    (representation : ArenaWF s.nodes)
    (hw : (arenaData s.nodes).length ≤ U32.max)
    (h : scope_backend.Storage.node s node leaf hints = ok out) :
    (arenaData out.2.nodes).length ≤ U32.max := by
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_bound representation hw h
  · obtain ⟨length, hlen, h⟩ := bind_eq_ok h
    obtain ⟨fits, _, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact hw
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      cases choice with
      | inr pair =>
        cases Result.ok_injective h
        cases hints with
        | false => simp at hc
        | true =>
          obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
          obtain ⟨cached, _, hc⟩ := bind_eq_ok hc
          cases cached with
          | some i => cases Result.ok_injective hc; exact hw
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨cached, _, hc⟩ := bind_eq_ok hc
              cases cached with
              | none => simp at hc
              | some i => cases Result.ok_injective hc; exact hw
      | inl ignored =>
        obtain ⟨converted, hindex, h⟩ := bind_eq_ok h
        cases converted with
        | none =>
          cases Result.ok_injective h
          exact hw
        | some i =>
          obtain ⟨metadata, _, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact hw
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hnodes, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            have hb : (arenaData nodes).length ≤ U32.max := by
              have hb := (next_index_some.mp hindex).1
              rw [Kernel.Proof.Levels.arena_push hnodes, List.length_append, List.length_singleton]
              have he := Kernel.Proof.Levels.arena_len hlen representation.base
              omega
            cases hint with
            | none => cases Result.ok_injective h; exact hb
            | some bucket =>
              obtain ⟨_, hi, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact hb

private def NodeCountBound (s : scope_backend.Storage) : Prop :=
  ArenaWF s.nodes ∧ (arenaData s.nodes).length ≤ U32.max

private instance boundRequestInvariant : RequestInvariant NodeCountBound where
  node := fun hw h => ⟨storage_node_arena_wf hw.1 h, storage_node_bound hw.1 hw.2 h⟩
  frame := fun hw _ he => by simpa only [NodeCountBound, he] using hw

/-- Successful node construction preserves the reserved source-index bound. -/
theorem node_count_bound {t t' node result} (representation : ArenaWF t.scope.nodes)
    (bound : (arenaData t.scope.nodes).length ≤ U32.max)
    (call : term.Terms.node t node = ok (result, t')) :
    (arenaData t'.scope.nodes).length ≤ U32.max :=
  (request_node (P := NodeCountBound) ⟨representation, bound⟩ call).2

/-- Successful requests preserve the source-term index bound independently of semantic readings. -/
private theorem StoreReachable.node_storage_bound {env locals t} (hr : StoreReachable env locals t) :
    NodeCountBound t.scope := by
  change NodeCountBound t.scope
  induction hr with
  | initial h =>
    unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at h
    obtain ⟨scope, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hs
    obtain ⟨nodes, hn, hs⟩ := bind_eq_ok hs
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    exact ⟨Levels.arena_default_wf hn, by simp [Levels.arena_default_empty hn]⟩
  | node _ _ h ih => exact request_node (P := NodeCountBound) ih h
  | import_node _ _ h ih => exact request_import_node (P := NodeCountBound) ih h
  | append _ _ _ _ _ h ih =>
    have hb := append_index_below_max h
    obtain ⟨hi, hn, _⟩ := append_spec ih.1.base h
    refine ⟨append_node_arena_wf ih.1 h, ?_⟩
    change (arenaData _).length ≤ U32.max
    simp only [hn, List.length_append, List.length_singleton]
    omega
  | shift _ _ h ih => exact request_shift (P := NodeCountBound) ih h
  | subst _ _ _ h ih => exact request_subst (P := NodeCountBound) ih h
  | set_arguments _ _ h ih => exact request_set_arguments (P := NodeCountBound) ih h
  | block _ _ _ h ih => exact request_block (P := NodeCountBound) ih h
  | many _ _ _ h ih => exact request_many (P := NodeCountBound) ih h
  | close _ _ _ h ih => exact request_close (P := NodeCountBound) ih h
  | subst_at _ _ _ h ih => exact request_subst_at (P := NodeCountBound) ih h
  | subst_many _ _ _ h ih => exact request_subst_many (P := NodeCountBound) ih h
  | abstract_free _ _ _ h ih => exact request_abstract_free (P := NodeCountBound) ih h
  | abstract_range _ _ h ih =>
    exact (abstract_range_effect
      (R := fun t t' => NodeCountBound t.scope → NodeCountBound t'.scope) h).holds ih
  | instantiate_levels _ _ _ _ _ h ih =>
    exact instantiate_levels_scope_effect
      (R := fun s s' => NodeCountBound s → NodeCountBound s') h ih
  | apps _ _ _ h ih =>
    exact (apps_effect
      (R := fun t t' => NodeCountBound t.scope → NodeCountBound t'.scope) h).holds ih
  | levels _ _ _ ih => exact ih
  | reserve _ h ih =>
    unfold term.Terms.reserve at h
    obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [NodeCountBound, arena_reserve_eq hn] using ih
  | freeze _ h ih =>
    refine ⟨?_, by simpa only [(terms_freeze_spec h).1] using ih.2⟩
    unfold term.Terms.freeze at h
    obtain ⟨⟨_, _⟩, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact storage_freeze_node_wf ih.1 hs
  | fork _ h ih =>
    refine ⟨?_, by simpa only [(terms_fork_spec h).1] using ih.2⟩
    unfold term.Terms.fork at h
    obtain ⟨_, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact storage_fork_node_wf ih.1 hs
  | rewind _ _ _ _ _ _ h ih ih' =>
    refine ⟨?_, ?_⟩
    · unfold term.Terms.rewind at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨flag, _⟩, hs, h⟩ := bind_eq_ok h
      cases flag with
      | false => simp [massert] at h
      | true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact storage_rewind_node_wf ih'.1 hs
    · rw [terms_rewind_node_spec ih'.1 h, List.length_take]
      exact le_trans (Nat.min_le_right _ _) ih'.2

/-- Reachable syntax storage reserves its sentinel. -/
theorem StoreReachable.node_count_bound {env locals t} (hr : StoreReachable env locals t) :
    (arenaData t.scope.nodes).length ≤ U32.max := hr.node_storage_bound.2

/-- Reachable syntax storage satisfies its physical representation invariant. -/
theorem StoreReachable.node_arena_wf {env locals t} (hr : StoreReachable env locals t) :
    ArenaWF t.scope.nodes := hr.node_storage_bound.1

/-- Reachable term storage reserves the largest source-term index. -/
theorem StoreReachable.termIndexBelowMax {env locals t} (hr : StoreReachable env locals t) :
    TermIndexBelowMax (fun e => (arenaData t.scope.nodes)[e.val]?) := by
  intro e node he
  exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp he).1 hr.node_count_bound

/-- A frozen view of reachable storage also reserves the largest source-term index. -/
theorem StoreReachable.frozen_termIndexBelowMax {env locals t frozen}
    (hr : StoreReachable env locals t) (hf : term.Terms.frozen t = ok frozen) :
    TermIndexBelowMax (fun e => (baseData (alloc.sync.Arc.deref frozen.nodes))[e.val]?) := by
  intro e node he
  exact hr.termIndexBelowMax e node (frozen_node hf he)

/-- Successful simultaneous substitution preserves the reserved source-index bound. -/
theorem subst_many_count_bound {t t' body values result} (representation : ArenaWF t.scope.nodes)
    (bound : (arenaData t.scope.nodes).length ≤ U32.max)
    (call : term.Terms.subst_many t body values = ok (result, t')) :
    (arenaData t'.scope.nodes).length ≤ U32.max :=
  (request_subst_many (P := NodeCountBound) ⟨representation, bound⟩ call).2

/-- Successful single substitution preserves the reserved source-index bound. -/
theorem subst_at_count_bound {t t' body value depth result} (representation : ArenaWF t.scope.nodes)
    (bound : (arenaData t.scope.nodes).length ≤ U32.max)
    (call : term.Terms.subst_at t body value depth = ok (result, t')) :
    (arenaData t'.scope.nodes).length ≤ U32.max :=
  (request_subst_at (P := NodeCountBound) ⟨representation, bound⟩ call).2

/-- Successful local abstraction preserves the syntax representation and the reserved source-index bound. -/
theorem abstract_free_count_bound {t t' body var depth result} (representation : ArenaWF t.scope.nodes)
    (bound : (arenaData t.scope.nodes).length ≤ U32.max)
    (call : term.Terms.abstract_free t body var depth = ok (result, t')) :
    ArenaWF t'.scope.nodes ∧ (arenaData t'.scope.nodes).length ≤ U32.max :=
  request_abstract_free (P := NodeCountBound) ⟨representation, bound⟩ call

/-- Successful range abstraction preserves the syntax representation and the reserved source-index bound. -/
theorem abstract_range_count_bound {t t' body lo hi result} (representation : ArenaWF t.scope.nodes)
    (bound : (arenaData t.scope.nodes).length ≤ U32.max)
    (call : term.Terms.abstract_range t body lo hi = ok (result, t')) :
    ArenaWF t'.scope.nodes ∧ (arenaData t'.scope.nodes).length ≤ U32.max :=
  (abstract_range_effect (R := fun t t' => NodeCountBound t.scope → NodeCountBound t'.scope) call).holds
    ⟨representation, bound⟩

end Kernel.Proof.Terms
