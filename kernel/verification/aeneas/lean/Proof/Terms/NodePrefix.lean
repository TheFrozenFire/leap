import Proof.Terms.PublicConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Free-local construction appends to both occupied syntax arenas. -/
theorem free_variable_prefix {s var out}
    (h : scope_backend.Storage.free_variable s var = ok out) : arenaData s.nodes <+: arenaData out.2.nodes ∧ arenaData s.meta <+: arenaData out.2.meta := by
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
      obtain ⟨old, ho, hc⟩ := bind_eq_ok hc
      obtain ⟨next, hn, hc⟩ := bind_eq_ok hc
      cases old with
      | none =>
        cases Result.ok_injective hn
        simp at hc
      | some old =>
        cases old <;> simp only [bind_ok] at hn
        all_goals try { cases Result.ok_injective hn; simp at hc }
        next found =>
          obtain ⟨choice, ht, hn⟩ := bind_eq_ok hn
          split at ht
          · next heq =>
            subst found
            cases Result.ok_injective ht
            simp only at hn
            cases Result.ok_injective hn
            simp only at hc
            cases Result.ok_injective hc
            exact ⟨List.prefix_rfl, List.prefix_rfl⟩
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl _ =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp only [hfree, bind_ok] at h; cases Result.ok_injective h; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | some bound =>
      rw [hfree] at h
      simp only [bind_ok] at h
      obtain ⟨length, hlen, h⟩ := bind_eq_ok h
      obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
      cases converted with
      | none =>
        cases Result.ok_injective h
        exact ⟨List.prefix_rfl, List.prefix_rfl⟩
      | some index' =>
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
        obtain ⟨cache, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨by rw [Kernel.Proof.Levels.arena_push hn]; exact List.prefix_append _ _, by rw [Kernel.Proof.Levels.arena_push hm]; exact List.prefix_append _ _⟩

/-- Non-free construction appends to both occupied syntax arenas. -/
theorem storage_node_prefix {s node leaf hints out}
    (hfree : ∀ i, node ≠ expr_ast.Node.Free i)
    (h : scope_backend.Storage.node s node leaf hints = ok out) : arenaData s.nodes <+: arenaData out.2.nodes ∧ arenaData s.meta <+: arenaData out.2.meta := by
  unfold scope_backend.Storage.node at h
  split at h
  · next var heq =>
    exact (hfree heq rfl).elim
  · obtain ⟨length, hlen, h⟩ := bind_eq_ok h
    obtain ⟨fits, hfits, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | true =>
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      cases choice with
      | inr pair =>
        cases Result.ok_injective h
        cases hints with
        | false => simp at hc
        | true =>
          obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
          obtain ⟨cachedLocal, hl, hc⟩ := bind_eq_ok hc
          cases cachedLocal with
          | some id =>
            cases Result.ok_injective hc
            exact ⟨List.prefix_rfl, List.prefix_rfl⟩
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨base, hb, hc⟩ := bind_eq_ok hc
              cases base with
              | none => simp at hc
              | some id =>
                cases Result.ok_injective hc
                exact ⟨List.prefix_rfl, List.prefix_rfl⟩
      | inl _ =>
        obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
        cases converted with
        | none =>
          cases Result.ok_injective h
          exact ⟨List.prefix_rfl, List.prefix_rfl⟩
        | some id =>
          obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
            obtain ⟨metas, hmetas, h⟩ := bind_eq_ok h
            cases hint with
            | none =>
              cases Result.ok_injective h
              exact ⟨by rw [Kernel.Proof.Levels.arena_push hn]; exact List.prefix_append _ _, by rw [Kernel.Proof.Levels.arena_push hmetas]; exact List.prefix_append _ _⟩
            | some hint =>
              obtain ⟨interner, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨by rw [Kernel.Proof.Levels.arena_push hn]; exact List.prefix_append _ _, by rw [Kernel.Proof.Levels.arena_push hmetas]; exact List.prefix_append _ _⟩

/-- Public construction retains occupied nodes and metadata and keeps the universe arena. -/
theorem node_prefix {t node result t'} (h : term.Terms.node t node = ok (result, t')) :
    arenaData t.scope.nodes <+: arenaData t'.scope.nodes ∧
    arenaData t.scope.meta <+: arenaData t'.scope.meta ∧ t'.u = t.u := by
  unfold term.Terms.node scope_backend.Storage.construct at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨index, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have growth : arenaData t.scope.nodes <+: arenaData out.2.nodes ∧
      arenaData t.scope.meta <+: arenaData out.2.meta := by
    cases node with
    | Free i => exact free_variable_prefix hc
    | _ => exact storage_node_prefix (by intro i; simp) hc
  exact ⟨growth.1, growth.2, rfl⟩

/-- Syntax construction extends existing readings independently of metadata validity. -/
theorem node_reading_extends {t node result t' env}
    (h : term.Terms.node t node = ok (result, t')) : ReadingExtends t t' env env := by
  obtain ⟨nodes, _, levels⟩ := node_prefix h
  exact ⟨arenaExtends_of_prefix nodes, by rw [levels]; exact .refl _, .refl _⟩

end Kernel.Proof.Terms
