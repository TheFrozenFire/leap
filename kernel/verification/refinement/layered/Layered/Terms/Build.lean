import LeapRefinement.Terms.NodeEq

/-!
# Term Construction (`scope_backend.rs`, `term.rs`: `Terms::node`)

`Terms::node` hash-conses a node into the term arena. Every index it returns from the hint index
is re-checked against the requested node by `verified_node_eq::same`, and a free variable found in
the cache is re-checked to be that variable, so its specification needs no model of the hint
index: the returned cell holds a node structurally equal (`NodeSame`) to the requested one, and
the arena only grows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

theorem NodeSame.refl (n : expr_ast.Node) : NodeSame n n := by
  cases n <;> simp [NodeSame]

private theorem cast_usize_val (a : U32) : (UScalar.cast .Usize a).val = a.val := by
  simp

/-- A reused index holds a node structurally equal to the requested one. -/
def Found (nodes : verified_arena.Arena expr_ast.Node) (node : expr_ast.Node) (id : U32) : Prop :=
  ∃ old, arenaCell nodes id.val = some old ∧ NodeSame old node

theorem matches_hint_true {s : scope_backend.Storage} {id : U32} {node : expr_ast.Node}
    {leaf : Bool} (hwf : InMemoryArenaWF s.nodes)
    (h : scope_backend.Storage.matches_hint s id node leaf = ok true) : Found s.nodes node id := by
  unfold scope_backend.Storage.matches_hint at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq := arena_try_get ho hwf
  rw [cast_usize_val] at hoEq
  cases o with
  | none => cases Result.ok_injective h
  | some old =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | false => cases Result.ok_injective h
    | true => exact ⟨old, hoEq.symm, verified_node_eq_same_true hb⟩

private theorem find_hinted_loop0_loop0_found (s : scope_backend.Storage) (hash : U64)
    (node : expr_ast.Node) (leaf : Bool) (hwf : InMemoryArenaWF s.nodes) :
    ∀ iter out, scope_backend.Storage.find_hinted_loop0_loop0 iter s hash node leaf = ok out →
      ∀ id, out = .inr id → Found s.nodes node id := by
  partial_induct scope_backend.Storage.find_hinted_loop0_loop0
  intro loop ih iter out h id hout
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; cases hout
  | some id0 =>
    simp only [lift, bind_ok] at h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact ih _ _ h id hout
    | some old =>
      obtain ⟨fp, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true =>
          cases Result.ok_injective h
          cases hout
          exact matches_hint_true hwf hb
        | false => exact ih _ _ h id hout
      · exact ih _ _ h id hout

private theorem find_hinted_loop0_found (s : scope_backend.Storage) (hash : U64) (ib : Bool)
    (node : expr_ast.Node) (leaf : Bool) (hwf : InMemoryArenaWF s.nodes) :
    ∀ (next : Option U32) out,
      scope_backend.Storage.find_hinted_loop0 next s hash ib node leaf = ok out →
      ∀ id, out = some id → Found s.nodes node id := by
  partial_induct scope_backend.Storage.find_hinted_loop0
  intro loop ih next out h id hout
  cases next with
  | none =>
    split at h
    · obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | none => cases Result.ok_injective h; cases hout
      | some val =>
        simp only [lift, bind_ok] at h
        obtain ⟨iter, _, h⟩ := bind_eq_ok h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        cases s1 with
        | inl _ => cases Result.ok_injective h; cases hout
        | inr i =>
          cases Result.ok_injective h
          cases hout
          exact find_hinted_loop0_loop0_found _ _ _ _ hwf _ _ hs1 _ rfl
    · cases Result.ok_injective h; cases hout
  | some id0 =>
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      cases Result.ok_injective h
      cases hout
      exact matches_hint_true hwf hb
    | false =>
      obtain ⟨next1, _, h⟩ := bind_eq_ok h
      exact ih _ _ h id hout

theorem find_hinted_found {s : scope_backend.Storage} {hash : U64} {ib : Bool}
    {node : expr_ast.Node} {leaf : Bool} {id : U32} (hwf : InMemoryArenaWF s.nodes)
    (h : scope_backend.Storage.find_hinted s hash ib node leaf = ok (some id)) :
    Found s.nodes node id := by
  unfold scope_backend.Storage.find_hinted at h
  simp only [lift, bind_ok] at h
  obtain ⟨next, _, h⟩ := bind_eq_ok h
  exact find_hinted_loop0_found _ _ _ _ _ hwf _ _ h id rfl

theorem next_index_some {len : Usize} {v : U32}
    (h : scope_backend.next_index len = ok (some v)) : v.val = len.val := by
  unfold scope_backend.next_index at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec len
  rw [hr, WP.spec_ok] at hsp
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    cases Result.ok_injective h
  | Ok x =>
    unfold core.result.Result.ok at ho
    cases Result.ok_injective ho
    unfold core.option.Option.filter at h
    obtain ⟨keep, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      by_cases hle : len.val ≤ U32.max
      · obtain ⟨x', hx', hval⟩ := hsp.1 hle
        cases hx'
        exact hval
      · cases hsp.2 (by omega)
    · cases Result.ok_injective h


/-- The term storage arenas are in memory and in step: one metadata cell per node. -/
structure StorageWF (s : scope_backend.Storage) : Prop where
  nodes : InMemoryArenaWF s.nodes
  metaWF : InMemoryArenaWF s.«meta»
  len : arenaLen s.«meta» = arenaLen s.nodes

/-- Pushing one node and its metadata at a fresh index keeps `StorageWF` and writes the node
there. -/
private theorem push_both {s : scope_backend.Storage} {node : expr_ast.Node}
    {m : scope_backend.Meta} {a : verified_arena.Arena expr_ast.Node}
    {a1 : verified_arena.Arena scope_backend.Meta} {len : Usize}
    (hwf : StorageWF s) (hlen : verified_arena.Arena.len s.nodes = ok len)
    (ha : verified_arena.Arena.push s.nodes node = ok a)
    (ha1 : verified_arena.Arena.push s.«meta» m = ok a1) :
    InMemoryArenaWF a ∧ InMemoryArenaWF a1 ∧ arenaLen a1 = arenaLen a ∧ ArenaExtends s.nodes a ∧
      arenaCell a len.val = some node := by
  have hl := arena_len_spec hlen
  have hb : arenaLen s.nodes + 1 ≤ Usize.max + 1 := by
    have := len.hBounds
    simp only [UScalarTy.numBits] at this
    have hm : Usize.max + 1 = 2 ^ System.Platform.numBits := by
      simp [Usize.max, Usize.numBits]
    omega
  obtain ⟨hw, hx, hl', hc, _⟩ := arena_push_spec hwf.nodes hb ha
  obtain ⟨hw1, _, hl1', _, _⟩ := arena_push_spec hwf.metaWF (by rw [hwf.len]; exact hb) ha1
  exact ⟨hw, hw1, by rw [hl1', hl', hwf.len], hx, by rw [hl]; exact hc⟩

theorem free_variable_spec {s s' : scope_backend.Storage} {var i : U32}
    (hwf : StorageWF s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    StorageWF s' ∧ ArenaExtends s.nodes s'.nodes ∧ arenaCell s'.nodes i.val = some (.Free var) := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hhit : ∀ p, sm = .inr p → p = (o, s) ∧ ∃ idx, o = some idx ∧
      arenaCell s.nodes idx.val = some (.Free var) := by
    intro p hp
    subst hp
    cases o with
    | none => cases Result.ok_injective hsm
    | some idx =>
      simp only [lift, bind_ok] at hsm
      obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
      have hoEq := arena_try_get ho1 hwf.nodes
      rw [cast_usize_val] at hoEq
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      split at hs1
      · cases Result.ok_injective hs1; cases Result.ok_injective hsm
      · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        split at hs2
        · rename_i found
          split at hs2
          · rename_i hf
            cases Result.ok_injective hs2
            cases Result.ok_injective hs1
            cases Result.ok_injective hsm
            refine ⟨rfl, idx, rfl, ?_⟩
            rw [← hf]
            exact hoEq.symm
          · cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hsm
        · cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hsm
  cases sm with
  | inr p =>
    cases Result.ok_injective h
    obtain ⟨hp, idx, hidx, hcell⟩ := hhit _ rfl
    cases hp
    cases hidx
    exact ⟨hwf, ArenaExtends.refl _, hcell⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨m, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨c, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hw, hw1, hl, hx, hc⟩ := push_both hwf hlen ha ha1
        refine ⟨⟨hw, hw1, hl⟩, hx, ?_⟩
        rw [next_index_some ho2]; exact hc
    · cases Result.ok_injective h

/-- `Storage::node` (`scope_backend.rs`): a returned index holds a node structurally equal to the
requested one, the node arena only grows, and `StorageWF` is kept. -/
theorem storage_node_spec {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    {i : U32} (hwf : StorageWF s)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    StorageWF s' ∧ ArenaExtends s.nodes s'.nodes ∧ Found s'.nodes node i := by
  unfold scope_backend.Storage.node at h
  split at h
  · rename_i var
    obtain ⟨hw, hx, hc⟩ := free_variable_spec hwf h
    exact ⟨hw, hx, _, hc, NodeSame.refl _⟩
  · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      have hhit : ∀ p, sm = .inr p → p.2 = s ∧ ∃ id, p.1 = some id ∧ Found s.nodes node id := by
        intro p hp
        subst hp
        split at hsm
        · obtain ⟨ib, _, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, ho, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some id =>
            cases Result.ok_injective hsm
            exact ⟨rfl, id, rfl, find_hinted_found hwf.nodes ho⟩
        · cases Result.ok_injective hsm
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        obtain ⟨hp2, id, hp1, hf⟩ := hhit _ rfl
        simp only at hp1 hp2
        obtain rfl : i = id := Option.some.inj hp1
        subst hp2
        exact ⟨hwf, ArenaExtends.refl _, hf⟩
      | inl _ =>
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        cases o with
        | none => cases Result.ok_injective h
        | some val =>
          obtain ⟨o1, _, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h
          | some m =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨hw, hw1, hl, hx, hc⟩ := push_both hwf hlen ha ha1
            have hcell : arenaCell a i.val = some node := by
              split at h
              · obtain ⟨_, _, h⟩ := bind_eq_ok h
                obtain ⟨_, _, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                rw [next_index_some ho]; exact hc
              · cases Result.ok_injective h
                rw [next_index_some ho]; exact hc
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨⟨hw, hw1, hl⟩, hx, node, hcell, NodeSame.refl _⟩
            · cases Result.ok_injective h
              exact ⟨⟨hw, hw1, hl⟩, hx, node, hcell, NodeSame.refl _⟩
    · cases Result.ok_injective h

/-- `Terms::node` (`term.rs:182-186`). -/
theorem terms_node_spec {t t' : term.Terms} {node : expr_ast.Node} {i : U32}
    (hwf : StorageWF t.scope) (h : term.Terms.node t node = ok (i, t')) :
    StorageWF t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      Found t'.scope.nodes node i := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    obtain ⟨b, _, hc⟩ := bind_eq_ok hc
    split at hc
    · obtain ⟨leaf, _, hc⟩ := bind_eq_ok hc
      obtain ⟨hw, hx, hf⟩ := storage_node_spec hwf hc
      exact ⟨hw, hx, rfl, hf⟩
    · cases Result.ok_injective hc

#print axioms find_hinted_found
#print axioms next_index_some
#print axioms terms_node_spec

end Layered.Terms
