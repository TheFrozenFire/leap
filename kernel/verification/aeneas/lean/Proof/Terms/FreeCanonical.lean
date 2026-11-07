import Proof.Terms.FreeSharing

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Every stored free local is the representative recorded by its local-id request. Stale entries for reclaimed handles are permitted. -/
def FreeNamesWF (s : scope_backend.Storage) : Prop :=
  ∀ (var index : U32), (arenaData s.nodes)[index.val]? = some (.Free var) →
    verified_cache.Cache.get s.free_names (var, 0#u32, 0#u32) = ok (some index)

/-- One local id has one stored target handle. This does not assert injectivity of arbitrary term readings. -/
theorem FreeNamesWF.unique {s : scope_backend.Storage} {var first second : U32} (hw : FreeNamesWF s)
    (hf : (arenaData s.nodes)[first.val]? = some (.Free var))
    (hs : (arenaData s.nodes)[second.val]? = some (.Free var)) : first = second := by
  exact Option.some.inj (Result.ok_injective ((hw var first hf).symm.trans (hw var second hs)))

/-- Preserving the local-id table and retaining only existing free nodes preserves canonical targets. -/
theorem FreeNamesWF.frame {s s' : scope_backend.Storage} (hw : FreeNamesWF s)
    (hc : s'.free_names = s.free_names)
    (hn : ∀ (var index : U32), (arenaData s'.nodes)[index.val]? = some (.Free var) →
      (arenaData s.nodes)[index.val]? = some (.Free var)) : FreeNamesWF s' := by
  intro var index hi
  rw [hc]
  exact hw var index (hn var index hi)

/-- A constructor that is not a free local creates no new abstraction targets. -/
theorem free_node_append_inv {nodes nodes' : verified_arena.Arena expr_ast.Node} {node}
    (hn : arenaData nodes' = arenaData nodes ++ [node])
    {var index : U32} (hf : node ≠ .Free var)
    (hi : (arenaData nodes')[index.val]? = some (.Free var)) :
    (arenaData nodes)[index.val]? = some (.Free var) := by
  rw [hn] at hi
  by_cases hlt : index.val < (arenaData nodes).length
  · rwa [List.getElem?_append_left hlt] at hi
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hlt)] at hi
    have hm := List.mem_of_getElem? hi
    simp only [List.mem_singleton] at hm
    exact (hf hm.symm).elim

/-- Appending imported compounds leaves free-local canonicality intact. -/
theorem FreeNamesWF.append {s s' node metadata index} (hw : FreeNamesWF s)
    (hf : ∀ var, node ≠ expr_ast.Node.Free var)
    (h : scope_backend.Storage.append s node metadata = ok (index, s')) : FreeNamesWF s' := by
  have hn := (append_spec h).2.1
  apply hw.frame ?_ (fun _ _ hi => free_node_append_inv hn (hf _) hi)
  unfold scope_backend.Storage.append at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- Free-local construction preserves the complete local-id table. -/
theorem FreeNamesWF.free_variable {s var out} (hw : FreeNamesWF s)
    (h : scope_backend.Storage.free_variable s var = ok out) : FreeNamesWF out.2 := by
  have original := h
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨cached, hcached, h⟩ := bind_eq_ok h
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
      obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
      obtain ⟨index, hi, h⟩ := bind_eq_ok h
      cases converted with
      | Err err =>
        simp only [core.result.Result.ok, bind_ok] at hi
        cases Result.ok_injective hi
        cases Result.ok_injective h
        exact hw
      | Ok index' =>
        simp only [core.result.Result.ok] at hi
        cases Result.ok_injective hi
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
        obtain ⟨cache, hcache, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        intro other found hfound
        by_cases heq : other = var
        · subst other
          have hcnew := free_variable_records original
          have hunique : found = index' := by
            by_cases hlt : found.val < (arenaData s.nodes).length
            · have hold : (arenaData s.nodes)[found.val]? = some (.Free var) := by
                rw [Kernel.Proof.Levels.arena_push hn, List.getElem?_append_left hlt] at hfound
                exact hfound
              have hreused := free_variable_reuses (hw var found hold) hold original
              have hlength := congrArg (fun st => (arenaData st.nodes).length) hreused.2
              simp [Kernel.Proof.Levels.arena_push hn] at hlength
            · rw [Kernel.Proof.Levels.arena_push hn,
                List.getElem?_append_right (Nat.le_of_not_gt hlt)] at hfound
              have hidx := (List.getElem?_eq_some_iff.mp hfound).1
              have hvalue : index'.val = (arenaData s.nodes).length := by
                have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
                rw [hconv, WP.spec_ok] at hs
                by_cases hle : length.val ≤ U32.max
                · obtain ⟨j, hj, hv⟩ := hs.1 hle
                  cases core.result.Result.Ok.inj hj
                  exact hv.trans (Kernel.Proof.Levels.arena_len hlen)
                · have := hs.2 (Nat.lt_of_not_ge hle)
                  contradiction
              apply UScalar.eq_of_val_eq
              simp only [List.length_singleton] at hidx
              omega
          subst found
          exact hcnew
        · have hold : (arenaData s.nodes)[found.val]? = some (.Free other) :=
            free_node_append_inv (Kernel.Proof.Levels.arena_push hn)
              (fun he => heq (expr_ast.Node.Free.inj he).symm) hfound
          rw [packed_memo_insert_other (query := (other, 0#u32, 0#u32)) (by simp [heq]) hcache]
          exact hw other found hold

/-- A canonical free-name table supplies the abstraction target's uniqueness condition. -/
theorem FreeNamesWF.target {t env locals target var ty} (hw : FreeNamesWF t.scope)
    (hr : ExprReads t env locals target (.fvar var.val ty)) : FreeTarget t env locals target var ty :=
  ⟨hr, fun index _ hi => hw.unique (free_read_node hi) (free_read_node hr)⟩

theorem FreeNamesWF.storage_node {s node leaf hints out}
    (hw : FreeNamesWF s)
    (h : scope_backend.Storage.node s node leaf hints = ok out) : FreeNamesWF out.2 := by
  unfold scope_backend.Storage.node at h
  split at h
  · exact hw.free_variable h
  · next hfree =>
    obtain ⟨length, hlen, h⟩ := bind_eq_ok h
    obtain ⟨fits, hfits, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact hw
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
            exact hw
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨base, hb, hc⟩ := bind_eq_ok hc
              cases base with
              | none => simp at hc
              | some id =>
                cases Result.ok_injective hc
                exact hw
      | inl _ =>
        obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
        obtain ⟨index, hi, h⟩ := bind_eq_ok h
        cases converted with
        | Err err =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          cases Result.ok_injective h
          exact hw
        | Ok id =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact hw
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
            obtain ⟨metas, hmetas, h⟩ := bind_eq_ok h
            cases hint with
            | none =>
              cases Result.ok_injective h
              exact hw.frame rfl (fun var _ hi => free_node_append_inv
                (Kernel.Proof.Levels.arena_push hn) (hfree var) hi)
            | some hint =>
              obtain ⟨interner, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact hw.frame rfl (fun var _ hi => free_node_append_inv
                (Kernel.Proof.Levels.arena_push hn) (hfree var) hi)

/-- Canonical construction preserves free-local representatives. -/
theorem FreeNamesWF.node {t t' : term.Terms} {node result} (hw : FreeNamesWF t.scope)
    (h : term.Terms.node t node = ok (result, t')) : FreeNamesWF t'.scope := by
  unfold term.Terms.node scope_backend.Storage.construct at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hw.storage_node hc

end Kernel.Proof.Terms
