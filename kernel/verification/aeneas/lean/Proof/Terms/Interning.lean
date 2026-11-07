import Proof.Terms.Construction
import Proof.Terms.NodeEq

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (arena_get arena_try_get arena_push arena_len)

namespace Kernel.Proof.Terms

/-- Arena indexing uses the same logical contents as the expression reading. -/
theorem node_index {α : Type} {a : verified_arena.Arena α} {i x}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x) :
    (arenaData a)[i.val]? = some x := arena_get h

/-- A checked hint realizes the requested expression even when the hint table is stale. -/
theorem find_hinted_loop_reads {t env locals node x leaf}
    (hr : NodeReads t env locals node x) :
    ∀ bucket index, scope_backend.Storage.find_hinted_loop bucket t.scope node leaf = ok (some index) →
      ExprReads t env locals index x := by
  partial_induct scope_backend.Storage.find_hinted_loop
  intro f ih bucket index h
  dsimp only at h
  cases bucket with
  | none => simp at h
  | some found =>
    simp only [lift, bind_ok] at h
    obtain ⟨old, ho, h⟩ := bind_eq_ok h
    obtain ⟨choice, hc, h⟩ := bind_eq_ok h
    cases choice with
    | inl next =>
      obtain ⟨rest, _, h⟩ := bind_eq_ok h
      cases old with
      | none =>
        cases Result.ok_injective hc
        exact ih rest index h
      | some old =>
        obtain ⟨respects, _, hc⟩ := bind_eq_ok hc
        obtain ⟨same, _, hc⟩ := bind_eq_ok hc
        obtain ⟨choice, ht, hc⟩ := bind_eq_ok hc
        cases same <;> cases respects <;> simp_all
        all_goals exact ih rest index h
    | inr answer =>
      cases Result.ok_injective h
      cases old with
      | none => simp at hc
      | some old =>
        obtain ⟨respects, _, hc⟩ := bind_eq_ok hc
        obtain ⟨same, he, hc⟩ := bind_eq_ok hc
        obtain ⟨choice, ht, hc⟩ := bind_eq_ok hc
        cases same <;> cases respects <;> simp_all
        cases ht
        cases Result.ok_injective hc
        exact (same_node_reads_left hr he).at (by simpa using arena_try_get ho)

/-- Hash buckets are validated against node storage before a constructor reuses a handle. -/
theorem find_hinted_reads {t env locals node x hash base leaf index}
    (hr : NodeReads t env locals node x)
    (h : scope_backend.Storage.find_hinted t.scope hash base node leaf = ok (some index)) :
    ExprReads t env locals index x := by
  unfold scope_backend.Storage.find_hinted at h
  obtain ⟨bucket, _, h⟩ := bind_eq_ok h
  exact find_hinted_loop_reads hr bucket index h

/-- Free-local construction validates cache hits and otherwise appends the requested local. -/
theorem free_variable_spec {t : term.Terms} {env locals var ty out}
    (hl : locals var = some ty)
    (h : scope_backend.Storage.free_variable t.scope var = ok out) :
    ArenaExtends t.scope.nodes out.2.nodes ∧
      (∀ i, out.1 = some i → ExprReads {t with scope := out.2} env locals i (.fvar var.val ty)) := by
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
            refine ⟨.refl _, ?_⟩
            intro i hi
            cases Option.some.inj hi
            exact .free (by simpa using arena_try_get ho) hl
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl _ =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp only [hfree, bind_ok] at h; cases Result.ok_injective h; exact ⟨.refl _, by simp⟩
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
        exact ⟨.refl _, by simp⟩
      | Ok index' =>
        simp only [core.result.Result.ok] at hi
        cases Result.ok_injective hi
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
        obtain ⟨cache, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hg := Kernel.Proof.Levels.arena_push_extends hn
        refine ⟨hg, ?_⟩
        intro i hi
        cases Option.some.inj hi
        have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
        rw [hconv] at hs
        simp only [WP.spec_ok] at hs
        have he : index'.val = length.val := by
          by_cases hle : length.val ≤ U32.max
          · obtain ⟨j, hj, hv⟩ := hs.1 hle
            cases core.result.Result.Ok.inj hj
            exact hv
          · have := hs.2 (Nat.lt_of_not_ge hle)
            contradiction
        exact .free (by simp [arena_push hn, he, arena_len hlen]) hl

/-- A successful constructor preserves occupied nodes and realizes the requested syntax. -/
theorem storage_node_spec {t env locals node x leaf hints out}
    (hr : NodeReads t env locals node x)
    (h : scope_backend.Storage.node t.scope node leaf hints = ok out) :
    ArenaExtends t.scope.nodes out.2.nodes ∧
      (∀ i, out.1 = some i → ExprReads {t with scope := out.2} env locals i x) := by
  unfold scope_backend.Storage.node at h
  split at h
  · next var heq =>
    cases hr with
    | free hl => exact free_variable_spec hl h
  · obtain ⟨length, hlen, h⟩ := bind_eq_ok h
    obtain ⟨fits, _, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact ⟨.refl _, by simp⟩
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
            exact ⟨.refl _, fun i hi => by
              cases Option.some.inj hi
              exact find_hinted_reads hr hl⟩
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨base, hb, hc⟩ := bind_eq_ok hc
              cases base with
              | none => simp at hc
              | some id =>
                cases Result.ok_injective hc
                exact ⟨.refl _, fun i hi => by
                  cases Option.some.inj hi
                  exact find_hinted_reads hr hb⟩
      | inl _ =>
        obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
        obtain ⟨index, hi, h⟩ := bind_eq_ok h
        cases converted with
        | Err err =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          cases Result.ok_injective h
          exact ⟨.refl _, by simp⟩
        | Ok id =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact ⟨.refl _, by simp⟩
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
            obtain ⟨metas, _, h⟩ := bind_eq_ok h
            have hg := Kernel.Proof.Levels.arena_push_extends hn
            have hid : id.val = (arenaData t.scope.nodes).length := by
              have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
              rw [hconv] at hs
              simp only [WP.spec_ok] at hs
              by_cases hle : length.val ≤ U32.max
              · obtain ⟨j, hj, hv⟩ := hs.1 hle
                cases core.result.Result.Ok.inj hj
                exact hv.trans (arena_len hlen)
              · have := hs.2 (Nat.lt_of_not_ge hle)
                contradiction
            cases hint with
            | none =>
              cases Result.ok_injective h
              refine ⟨hg, ?_⟩
              intro i hi
              cases Option.some.inj hi
              exact (hr.mono (t' := {t with scope := {t.scope with nodes := nodes, «meta» := metas}})
                ⟨hg, .refl _, .refl _⟩).at (by simp [arena_push hn, hid])
            | some hint =>
              obtain ⟨interner, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              refine ⟨hg, ?_⟩
              intro i hi
              cases Option.some.inj hi
              exact (hr.mono (t' := {t with scope := {t.scope with nodes := nodes, «meta» := metas, hints := interner}})
                ⟨hg, .refl _, .refl _⟩).at (by simp [arena_push hn, hid])

/-- Public construction preserves all existing readings and reads as its immediate node expression. -/
theorem node_spec {t env locals node x index t'}
    (hr : NodeReads t env locals node x)
    (h : term.Terms.node t node = ok (index, t')) :
    ReadingExtends t t' env env ∧ ExprReads t' env locals index x := by
  unfold term.Terms.node at h
  obtain ⟨⟨result, s⟩, hs, h⟩ := bind_eq_ok h
  cases result with
  | none => simp [core.option.Option.expect] at h
  | some id =>
    change (do let i ← Result.ofOption (some id) Error.panic
               ok (i, {t with scope := s})) = ok (index, t') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    unfold scope_backend.Storage.construct at hs
    obtain ⟨leaf, _, hs⟩ := bind_eq_ok hs
    obtain ⟨hg, hi⟩ := storage_node_spec hr hs
    exact ⟨⟨hg, .refl _, .refl _⟩, hi _ rfl⟩

end Kernel.Proof.Terms
