import Proof.Terms.AbstractMemo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Constructing a free local retains all scope-operation caches and their argument vector. -/
theorem free_variable_scope_frame {s var out}
    (h : scope_backend.Storage.free_variable s var = ok out) : ScopeFrame s out.2 := by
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
            exact ⟨rfl, rfl, rfl, rfl⟩
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl _ =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp only [hfree, bind_ok] at h; cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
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
        exact ⟨rfl, rfl, rfl, rfl⟩
      | Ok index' =>
        simp only [core.result.Result.ok] at hi
        cases Result.ok_injective hi
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
        obtain ⟨cache, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- Successful free-local construction records the returned handle for the same local-id request. -/
theorem free_variable_records {s var result s'}
    (h : scope_backend.Storage.free_variable s var = ok (some result, s')) :
    verified_cache.Cache.get s'.free_names (var, 0#u32, 0#u32) = ok (some result) := by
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
            exact hcached
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl _ =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp [hfree] at h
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
        simp at h
      | Ok index' =>
        simp only [core.result.Result.ok] at hi
        cases Result.ok_injective hi
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
        obtain ⟨cache, hcache, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact packed_memo_insert_get hcache

/-- A free-local request with a validated existing cache entry returns that exact handle. -/
theorem free_variable_reuses {s var cached result s'}
    (hcache : verified_cache.Cache.get s.free_names (var, 0#u32, 0#u32) = ok (some cached))
    (hnode : (arenaData s.nodes)[cached.val]? = some (.Free var))
    (h : scope_backend.Storage.free_variable s var = ok (some result, s')) :
    result = cached ∧ s' = s := by
  unfold scope_backend.Storage.free_variable at h
  rw [hcache] at h
  simp only [bind_ok] at h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at hc
  obtain ⟨old, ho, hc⟩ := bind_eq_ok hc
  have hi : (arenaData s.nodes)[cached.val]? = old := by
    simpa using Kernel.Proof.Levels.arena_try_get ho
  have hold : old = some (.Free var) := hi.symm.trans hnode
  rw [hold] at hc
  simp only [bind_ok, ↓reduceIte] at hc
  cases Result.ok_injective hc
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- Reading an annotated free local determines the exact stored free-local node. -/
theorem free_read_node {t env locals index ty} {var : U32}
    (hr : ExprReads t env locals index (.fvar var.val ty)) :
    (arenaData t.scope.nodes)[index.val]? = some (.Free var) := by
  generalize he : ConLeche.Expr.fvar var.val ty = y at hr
  cases hr <;> try contradiction
  next stored type' hi hl =>
    have hv : var = stored := UScalar.eq_of_val_eq (ConLeche.Expr.fvar.inj he).1
    subst stored
    assumption

/-- Repeated successful requests for one free local return one handle and retain storage. -/
theorem free_variable_repeated {t : term.Terms} {env : env.Environment}
    {locals : U32 → Option ConLeche.Expr} {var ty first next second final}
    (hl : locals var = some ty)
    (hfirst : scope_backend.Storage.free_variable t.scope var = ok (some first, next))
    (hsecond : scope_backend.Storage.free_variable next var = ok (some second, final)) :
    second = first ∧ final = next := by
  have hr := (free_variable_spec (t := t) (env := env) hl hfirst).2 first rfl
  exact free_variable_reuses (free_variable_records hfirst) (free_read_node hr) hsecond

/-- Constructing the abstraction target retains the scope-operation caches. -/
theorem free_node_scope_frame {t var result t'}
    (h : term.Terms.node t (.Free var) = ok (result, t')) : ScopeFrame t.scope t'.scope := by
  unfold term.Terms.node scope_backend.Storage.construct at h
  obtain ⟨out, hc, h⟩ := bind_eq_ok h
  obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
  simp only [scope_backend.Storage.node] at hc
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact free_variable_scope_frame hc

end Kernel.Proof.Terms
