import Proof.Terms.Construction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Free-local construction preserves the physical syntax representation. -/
theorem free_variable_arena_wf {s var out}
    (hw : ArenaWF s.nodes)
    (h : scope_backend.Storage.free_variable s var = ok out) : ArenaWF out.2.nodes := by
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
        apply Kernel.Proof.Levels.ArenaWF.push hw hn
        have hb := (next_index_some.mp hindex).1
        rw [Kernel.Proof.Levels.arena_len hlen hw.base] at hb
        have hmax : U32.max ≤ Usize.max := by scalar_tac
        omega

theorem storage_node_arena_wf {s node leaf hints out}
    (hw : ArenaWF s.nodes)
    (h : scope_backend.Storage.node s node leaf hints = ok out) :
    ArenaWF out.2.nodes := by
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_arena_wf hw h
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
            have hb : ArenaWF nodes := by
              apply Kernel.Proof.Levels.ArenaWF.push hw hnodes
              have hb := (next_index_some.mp hindex).1
              rw [Kernel.Proof.Levels.arena_len hlen hw.base] at hb
              have hmax : U32.max ≤ Usize.max := by scalar_tac
              omega
            cases hint with
            | none => cases Result.ok_injective h; exact hb
            | some bucket =>
              obtain ⟨_, hi, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact hb


/-- Imported syntax appends preserve the syntax arena representation. -/
theorem append_node_arena_wf {s s' node metadata i} (hw : ArenaWF s.nodes)
    (call : scope_backend.Storage.append s node metadata = ok (i, s')) : ArenaWF s'.nodes := by
  have index := append_index_below_max call
  have length := (append_spec hw.base call).1
  have bound : (arenaData s.nodes).length < Usize.max := by
    have max : U32.max ≤ Usize.max := by scalar_tac
    omega
  unfold scope_backend.Storage.append at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, nodes, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact Levels.ArenaWF.push hw nodes bound

/-- Public node construction preserves physical syntax storage. -/
theorem public_node_arena_wf {t t' node result} (hw : ArenaWF t.scope.nodes)
    (call : term.Terms.node t node = ok (result, t')) : ArenaWF t'.scope.nodes := by
  unfold term.Terms.node scope_backend.Storage.construct at call
  obtain ⟨out, hc, call⟩ := bind_eq_ok call
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact storage_node_arena_wf hw hc

end Kernel.Proof.Terms
