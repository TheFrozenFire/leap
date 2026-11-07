import Proof.Terms.HintCompleteness
import Proof.Terms.TermEffects
import Proof.Terms.Reachable

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Arena growth that retains hint contents and ownership mode. Cache updates are unrestricted. -/
structure HintFrame (s s' : scope_backend.Storage) : Prop where
  nodes : ArenaExtends s.nodes s'.nodes
  hints : s'.hints = s.hints
  base : s'.base_len = s.base_len

theorem HintFrame.refl (s) : HintFrame s s := ⟨.refl _, rfl, rfl⟩

theorem CanonicalRepresentative.hint_frame {s s' node index}
    (hc : CanonicalRepresentative s node index) (hf : HintFrame s s') :
    CanonicalRepresentative s' node index :=
  hc.frame hf.nodes (by intro; simp [localBucket, hf.hints])
    (by intro; simp [baseBucket, hf.hints]) hf.base

/-- Free-local requests leave compound representatives and their routing intact. -/
theorem free_variable_hint_frame {s var out}
    (h : scope_backend.Storage.free_variable s var = ok out) : HintFrame s out.2 := by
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
            exact .refl _
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl ignored =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp only [hfree, bind_ok] at h; cases Result.ok_injective h; exact .refl _
    | some bound =>
      rw [hfree] at h
      simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨converted, _, h⟩ := bind_eq_ok h
      obtain ⟨index, hi, h⟩ := bind_eq_ok h
      cases converted with
      | Err err =>
        simp only [core.result.Result.ok, bind_ok] at hi
        cases Result.ok_injective hi
        cases Result.ok_injective h
        exact .refl _
      | Ok index' =>
        simp only [core.result.Result.ok] at hi
        cases Result.ok_injective hi
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨Kernel.Proof.Levels.arena_push_extends hn, rfl, rfl⟩

/-- Appending imported syntax preserves every canonical collision-chain representative, even when the appended node has the same reading. -/
theorem append_hint_frame {s node metadata index s'}
    (h : scope_backend.Storage.append s node metadata = ok (index, s')) : HintFrame s s' := by
  unfold scope_backend.Storage.append at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨Kernel.Proof.Levels.arena_push_extends hn, rfl, rfl⟩

/-- Every construction/import request preserves previously interned canonical representatives, including requests with colliding fingerprints and imports that bypass interning. -/
theorem CanonicalRepresentative.storage_node {s node index newNode leaf useHints out}
    (hc : CanonicalRepresentative s node index)
    (h : scope_backend.Storage.node s newNode leaf useHints = ok out) :
    CanonicalRepresentative out.2 node index := by
  have original := h
  unfold scope_backend.Storage.node at h
  split at h
  · exact hc.hint_frame (free_variable_hint_frame h)
  · obtain ⟨length, hl, h⟩ := bind_eq_ok h
    obtain ⟨fits, _, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact hc
    | true =>
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hchoice, h⟩ := bind_eq_ok h
      cases choice with
      | inr pair =>
        cases Result.ok_injective h
        cases useHints with
        | false => simp at hchoice
        | true =>
          obtain ⟨includeBase, _, hchoice⟩ := bind_eq_ok hchoice
          obtain ⟨cached, _, hchoice⟩ := bind_eq_ok hchoice
          cases cached with
          | some i => cases Result.ok_injective hchoice; exact hc
          | none =>
            cases includeBase with
            | false => simp at hchoice
            | true =>
              obtain ⟨cached, _, hchoice⟩ := bind_eq_ok hchoice
              cases cached with
              | none => simp at hchoice
              | some i => cases Result.ok_injective hchoice; exact hc
      | inl ignored =>
        obtain ⟨converted, hconvert, h⟩ := bind_eq_ok h
        obtain ⟨index', hi, h⟩ := bind_eq_ok h
        cases converted with
        | Err err =>
          simp only [core.result.Result.ok, bind_ok] at hi
          cases Result.ok_injective hi
          cases Result.ok_injective h
          exact hc
        | Ok index' =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          obtain ⟨metadata, _, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact hc
          | some metadata =>
            obtain ⟨hint, hhint, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
            obtain ⟨metas, _, h⟩ := bind_eq_ok h
            cases hint with
            | none =>
              cases Result.ok_injective h
              exact hc.hint_frame ⟨Kernel.Proof.Levels.arena_push_extends hn, rfl, rfl⟩
            | some bucket =>
              obtain ⟨hints, hinsert, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              have htrue : useHints = true := by
                cases useHints <;> simp_all [core.bool.Bool.then]
              subst useHints
              by_cases heq : newNode = node
              · subst newNode
                have hs := (hc.reuses original).2
                simpa only [hs] using hc
              · simp only [core.bool.Bool.then, ↓reduceIte] at hhint
                obtain ⟨newBucket, hb, hhint⟩ := bind_eq_ok hhint
                cases Result.ok_injective hhint
                unfold scope_backend.Storage.node.closure.Insts.CoreOpsFunctionFnOnceTupleHintBucket.call_once at hb
                change (do let previous ← verified_interner.Interner.get_for_insert
                              U64.Insts.CoreHashHash core.cmp.EqU64 s.hints hash
                           verified_interner.HintBucket.extend previous index') = ok bucket at hb
                rw [get_for_insert_contents, bind_ok, hint_extend_eq] at hb
                cases Result.ok_injective hb
                apply hc.insert_other (Kernel.Proof.Levels.arena_push_extends hn) ?_ heq rfl hinsert
                have hindex : index'.val = (arenaData s.nodes).length := by
                  have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
                  rw [hconvert, WP.spec_ok] at hs
                  by_cases hle : length.val ≤ U32.max
                  · obtain ⟨j, hj, hv⟩ := hs.1 hle
                    cases core.result.Result.Ok.inj hj
                    exact hv.trans (Kernel.Proof.Levels.arena_len hl)
                  · have := hs.2 (Nat.lt_of_not_ge hle)
                    contradiction
                simp [Kernel.Proof.Levels.arena_push hn, hindex]

/-- A successful interned construction either retains storage or installs a canonical representative. Imported compound append operations have no corresponding canonicality claim. -/
theorem storage_node_canonical_or_retained {s next : scope_backend.Storage} {node leaf first}
    (hn : ScopeNode node) (ho : s.base_len = 0#usize ∨ s.hints.private = true)
    (hfirst : scope_backend.Storage.node s node leaf true = ok (some first, next)) :
    next = s ∨ CanonicalRepresentative next node first := by
  have original := hfirst
  unfold scope_backend.Storage.node at hfirst
  split at hfirst
  · simp_all [ScopeNode]
  · obtain ⟨length, hl, hfirst⟩ := bind_eq_ok hfirst
    obtain ⟨fits, _, hfirst⟩ := bind_eq_ok hfirst
    cases fits with
    | false => simp at hfirst
    | true =>
      simp only [↓reduceIte] at hfirst
      obtain ⟨hash, hh, hfirst⟩ := bind_eq_ok hfirst
      obtain ⟨choice, hc, hfirst⟩ := bind_eq_ok hfirst
      cases choice with
      | inr pair =>
        have he : next = s := by
          cases Result.ok_injective hfirst
          obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
          obtain ⟨cached, _, hc⟩ := bind_eq_ok hc
          cases cached with
          | some i => cases Result.ok_injective hc; rfl
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨cached, _, hc⟩ := bind_eq_ok hc
              cases cached with
              | none => simp at hc
              | some i => cases Result.ok_injective hc; rfl
        exact .inl he
      | inl ignored =>
        obtain ⟨converted, hconvert, hfirst⟩ := bind_eq_ok hfirst
        obtain ⟨index, hi, hfirst⟩ := bind_eq_ok hfirst
        cases converted with
        | Err err => simp [core.result.Result.ok] at hi; subst index; simp at hfirst
        | Ok index' =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          obtain ⟨metadata, hm, hfirst⟩ := bind_eq_ok hfirst
          cases metadata with
          | none => simp at hfirst
          | some metadata =>
            obtain ⟨hint, hhint, hfirst⟩ := bind_eq_ok hfirst
            simp only [core.bool.Bool.then, ↓reduceIte] at hhint
            obtain ⟨bucket, hbucket, hhint⟩ := bind_eq_ok hhint
            cases Result.ok_injective hhint
            obtain ⟨nodes, hnodes, hfirst⟩ := bind_eq_ok hfirst
            obtain ⟨metas, _, hfirst⟩ := bind_eq_ok hfirst
            obtain ⟨hints, hinsert, hfirst⟩ := bind_eq_ok hfirst
            cases Result.ok_injective hfirst
            have hid : bucket.id = first := by
              unfold scope_backend.Storage.node.closure.Insts.CoreOpsFunctionFnOnceTupleHintBucket.call_once at hbucket
              obtain ⟨previous, _, hbucket⟩ := bind_eq_ok hbucket
              exact hint_extend_id hbucket
            have hf : first.val = (arenaData s.nodes).length := by
              have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
              rw [hconvert, WP.spec_ok] at hs
              by_cases hle : length.val ≤ U32.max
              · obtain ⟨j, hj, hv⟩ := hs.1 hle
                cases core.result.Result.Ok.inj hj
                exact hv.trans (Kernel.Proof.Levels.arena_len hl)
              · have := hs.2 (Nat.lt_of_not_ge hle)
                contradiction
            have hi : (arenaData nodes)[bucket.id.val]? = some node := by
              simp [hid, Kernel.Proof.Levels.arena_push hnodes, hf]
            have hb : verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 hints hash = ok (some bucket) ∨
                (s.base_len = 0#usize ∧
                 verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 hints hash = ok none ∧
                 verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 hints hash = ok (some bucket)) := by
              rcases interner_insert_lookup hinsert with hlocal | ⟨hprivate, hlocal, hbase⟩
              · exact .inl hlocal
              · right
                refine ⟨?_, hlocal, hbase⟩
                rcases ho with hzero | hprivate'
                · exact hzero
                · have he := (interner_insert_segments u64_eq_spec hinsert).1
                  simp_all
            right
            refine ⟨hn, hash, hh, ?_⟩
            rcases hb with hlocal | ⟨hzero, hlocal, hbase⟩
            · have hlocal' : localBucket {s with nodes := nodes, «meta» := metas, hints := hints} hash = some bucket := by
                simpa [verified_interner.Interner.get_local, map_get_lookup u64_eq_spec, localBucket] using hlocal
              rw [hlocal']
              exact .inl (.head hi hid)
            · have hlocal' : localBucket {s with nodes := nodes, «meta» := metas, hints := hints} hash = none := by
                simpa [verified_interner.Interner.get_local, map_get_lookup u64_eq_spec, localBucket] using hlocal
              have hbase' : baseBucket {s with nodes := nodes, «meta» := metas, hints := hints} hash = some bucket := by
                simpa [verified_interner.Interner.get_base, lift, alloc.sync.Arc.deref,
                  map_get_lookup u64_eq_spec, baseBucket] using hbase
              exact .inr ⟨hlocal' ▸ .nil, .inl hzero, hbase' ▸ .head hi hid⟩


end Kernel.Proof.Terms
