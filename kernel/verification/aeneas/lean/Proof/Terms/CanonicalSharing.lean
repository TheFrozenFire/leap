import Proof.Terms.Sharing
import Proof.Terms.Memo
import Proof.Terms.OverlayMap
import Proof.Terms.Representation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

open Classical

/-- Primitive fingerprint keys have lawful map equality. -/
theorem u64_eq_spec : Model.EqSpec core.cmp.EqU64 := by
  intro a b
  simp [UScalar.eq_equiv]

/-- Insertion updates exactly one segment of the interner and retains its ownership mode. -/
theorem interner_insert_segments {K V : Type} {hashK : core.hash.Hash K} {eqK : core.cmp.Eq K}
    {stable : storage.StableHash K} {clone : core.clone.Clone K}
    (heq : Model.EqSpec eqK) {m m' : verified_interner.Interner K V} {key value}
    (h : verified_interner.Interner.insert hashK eqK stable clone m key value = ok m') :
    m'.private = m.private ∧
      ((m'.tail.contents = m.tail.contents.put key value ∧ m'.base = m.base) ∨
       (m.private = false ∧ m.tail.contents.entries = [] ∧ m'.tail = m.tail ∧
        ∀ query, storage.Map.get hashK eqK stable hashK eqK stable
          (core.borrow.Borrow.Blanket K) (alloc.sync.Arc.deref m'.base) query =
          if query = key then ok (some value) else storage.Map.get hashK eqK stable hashK eqK stable
            (core.borrow.Borrow.Blanket K) (alloc.sync.Arc.deref m.base) query)) := by
  unfold verified_interner.Interner.insert at h
  split at h
  · obtain ⟨⟨_, next⟩, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, .inl ⟨map_insert_contents heq hi, rfl⟩⟩
  · next hprivate =>
    obtain ⟨empty, he, h⟩ := bind_eq_ok h
    cases empty with
    | false =>
      obtain ⟨⟨_, next⟩, hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, .inl ⟨map_insert_contents heq hi, rfl⟩⟩
    | true =>
      obtain ⟨⟨borrowed, back⟩, hb, h⟩ := bind_eq_ok h
      have hs := LibraryModel.arc_get_mut_spec alloc.alloc.Global m.base
      rw [hb, WP.spec_ok] at hs
      cases borrowed with
      | none =>
        obtain ⟨⟨_, next⟩, hi, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨rfl, .inl ⟨map_insert_contents heq hi, hs.1⟩⟩
      | some base =>
        obtain ⟨hbase, hback⟩ := hs.2.resolve_left (by simp)
        cases Option.some.inj hbase
        obtain ⟨next, hi, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        refine ⟨rfl, .inr ⟨Bool.eq_false_iff.mpr hprivate, ?_, rfl, ?_⟩⟩
        · simpa [std.collections.hash.map.HashMap.is_empty] using he
        · intro query
          rw [hback]
          exact overlay_insert_get hashK eqK stable clone heq hi query

/-- A freshly inserted bucket is at the head of either the private or committed lookup. -/
theorem interner_insert_lookup {m m' : verified_interner.Interner U64 verified_interner.HintBucket}
    {hash bucket} (h : verified_interner.Interner.insert U64.Insts.CoreHashHash
      core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 m hash bucket = ok m') :
    verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 m' hash = ok (some bucket) ∨
      (m'.private = false ∧
       verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 m' hash = ok none ∧
       verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 m' hash = ok (some bucket)) := by
  obtain ⟨hp, hs⟩ := interner_insert_segments u64_eq_spec h
  rcases hs with ⟨ht, hb⟩ | ⟨hfalse, hempty, ht, hb⟩
  · left
    simp [verified_interner.Interner.get_local, map_get_lookup u64_eq_spec, ht]
  · right
    refine ⟨hp.trans hfalse, ?_, ?_⟩
    · simp [verified_interner.Interner.get_local, map_get_lookup u64_eq_spec, ht,
        Model.FiniteMap.lookup, hempty]
    · simpa only [verified_interner.Interner.get_base, lift, bind_ok, ↓reduceIte]
        using hb hash

/-- Constructors rebuilt by scope traversals use handle equality for their children. -/
def ScopeNode (node : expr_ast.Node) : Prop :=
  match node with
  | .Bound _ | .App _ _ | .Lam _ _ | .Pi _ _ | .Let _ _ _ | .Proj _ _ _ => True
  | _ => False

/-- A canonical bucket head is found whenever the validated lookup succeeds. -/
theorem find_hinted_head {s : scope_backend.Storage} {bucket node leaf answer}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node)
    (hi : (arenaData s.nodes)[bucket.id.val]? = some node)
    (h : scope_backend.Storage.find_bucket_loop s bucket node leaf = ok answer) :
    answer = some bucket.id := by
  unfold scope_backend.Storage.find_bucket_loop at h
  simp only [lift, bind_ok] at h
  obtain ⟨old, ho, h⟩ := bind_eq_ok h
  have hx : (arenaData s.nodes)[bucket.id.val]? = old := by
    simpa using Kernel.Proof.Levels.arena_try_get ho hw
  rw [hx.symm.trans hi] at h
  cases node <;> simp only [ScopeNode] at hn <;> try cases hn
  all_goals simp [verified_node_eq.same, lift, bind_ok] at h
  all_goals exact h.symm

/-- Lookup completeness for a canonical head in either interner segment. -/
theorem find_hinted_head_lookup {s : scope_backend.Storage} {hash base bucket node leaf answer}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node) (hi : (arenaData s.nodes)[bucket.id.val]? = some node)
    (hb : (if base then verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash
      else verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash) = ok (some bucket))
    (h : scope_backend.Storage.find_hinted s hash base node leaf = ok answer) :
    answer = some bucket.id := by
  unfold scope_backend.Storage.find_hinted at h
  cases base <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb h
  all_goals
    rw [hb] at h
    simp only [bind_ok] at h
    exact find_hinted_head hw hn hi h

/-- Construction finds the canonical representative at a bucket head without an input lookup premise. -/
theorem node_head_reuses {s s' : scope_backend.Storage} {hash bucket node leaf result}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node) (hi : (arenaData s.nodes)[bucket.id.val]? = some node)
    (hh : verified_node_eq.fingerprint node = ok hash)
    (hb : verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash = ok (some bucket) ∨
      (s.base_len = 0#usize ∧
       verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash = ok none ∧
       verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash = ok (some bucket)))
    (h : scope_backend.Storage.node s node leaf true = ok (some result, s')) :
    result = bucket.id ∧ s' = s := by
  unfold scope_backend.Storage.node at h
  split at h
  · simp_all [ScopeNode]
  · obtain ⟨length, _, h⟩ := bind_eq_ok h
    obtain ⟨fits, _, h⟩ := bind_eq_ok h
    cases fits with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, hh, bind_ok] at h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      rcases hb with hlocal | ⟨hzero, hlocal, hbase⟩
      · obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
        obtain ⟨cached, hcached, hc⟩ := bind_eq_ok hc
        have he := find_hinted_head_lookup hw hn hi (base := false) hlocal hcached
        subst cached
        cases Result.ok_injective hc
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
      · simp only [hzero, ↓reduceIte, bind_ok] at hc
        have hf : scope_backend.Storage.find_hinted s hash false node leaf = ok none := by
          simp [scope_backend.Storage.find_hinted, hlocal,
            scope_backend.Storage.find_bucket]
        rw [hf] at hc
        simp only [bind_ok] at hc
        obtain ⟨cached, hcached, hc⟩ := bind_eq_ok hc
        have he := find_hinted_head_lookup hw hn hi (base := true) hbase hcached
        subst cached
        cases Result.ok_injective hc
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩

/-- Extending a collision bucket installs the new canonical handle at its head. -/
theorem hint_extend_id {previous index bucket}
    (h : verified_interner.HintBucket.extend previous index = ok bucket) : bucket.id = index := by
  unfold verified_interner.HintBucket.extend at h
  cases previous with
  | none => cases Result.ok_injective h; rfl
  | some previous =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    rfl

/-- Consecutive successful construction requests share one canonical representative, including collision-bucket insertion. Imported duplicates do not enter this claim. -/
theorem storage_node_repeated {s next final : scope_backend.Storage} {node leaf first second}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node) (ho : s.base_len = 0#usize ∨ s.hints.private = true)
    (hfirst : scope_backend.Storage.node s node leaf true = ok (some first, next))
    (hsecond : scope_backend.Storage.node next node leaf true = ok (some second, final)) :
    second = first ∧ final = next := by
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
        subst next
        cases Result.ok_injective (original.symm.trans hsecond)
        exact ⟨rfl, rfl⟩
      | inl ignored =>
        obtain ⟨converted, hconvert, hfirst⟩ := bind_eq_ok hfirst
        cases converted with
        | none => simp at hfirst
        | some index' =>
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
              exact (next_index_some.mp hconvert).2.trans (Kernel.Proof.Levels.arena_len hl hw.base)
            have hi : (arenaData nodes)[bucket.id.val]? = some node := by
              simp [hid, Kernel.Proof.Levels.arena_push hnodes, hf]
            have hb : verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 hints hash = ok (some bucket) ∨
                (s.base_len = 0#usize ∧
                 verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 hints hash = ok none ∧
                 verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 hints hash = ok (some bucket)) := by
              rcases interner_insert_lookup hinsert with hlocal | ⟨hprivate, hlocal, hbase⟩
              · exact .inl hlocal
              · right
                refine ⟨?_, hlocal, hbase⟩
                rcases ho with hzero | hprivate'
                · exact hzero
                · have he := (interner_insert_segments u64_eq_spec hinsert).1
                  simp_all
            have nextWf := storage_node_arena_wf hw original
            have hr := node_head_reuses nextWf hn hi hh hb hsecond
            exact ⟨hr.1.trans hid, hr.2⟩

/-- Scope constructors carry no universe-parameter leaf flag. -/
theorem scope_node_parameters {node} (hn : ScopeNode node) (levels) :
    verified_leaf_scope.parameters node levels = ok false := by
  cases node <;> simp_all [ScopeNode, verified_leaf_scope.parameters, Array.to_slice, lift, bind_ok]

/-- A public scope-node request is canonical construction with unchanged universe storage. -/
theorem scope_node_request {t t' : term.Terms} {node index}
    (hn : ScopeNode node) (h : term.Terms.node t node = ok (index, t')) :
    scope_backend.Storage.node t.scope node false true = ok (some index, t'.scope) ∧
      t' = {t with scope := t'.scope} := by
  unfold term.Terms.node scope_backend.Storage.construct at h
  simp only [scope_node_parameters hn, bind_ok] at h
  obtain ⟨⟨result, next⟩, hs, h⟩ := bind_eq_ok h
  cases result with
  | none => simp [core.option.Option.expect] at h
  | some found =>
    change (do let i ← Result.ofOption (some found) Error.panic
               ok (i, {t with scope := next})) = ok (index, t') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨hs, rfl⟩

/-- Equal consecutive public compound-construction requests return the same handle and retain the canonical representative. -/
theorem node_repeated {t next final : term.Terms} {node first second}
    (hw : ArenaWF t.scope.nodes) (hn : ScopeNode node) (ho : t.scope.base_len = 0#usize ∨ t.scope.hints.private = true)
    (hfirst : term.Terms.node t node = ok (first, next))
    (hsecond : term.Terms.node next node = ok (second, final)) :
    second = first ∧ final = next := by
  obtain ⟨hf, ht⟩ := scope_node_request hn hfirst
  obtain ⟨hs, hu⟩ := scope_node_request hn hsecond
  obtain ⟨hi, hscope⟩ := storage_node_repeated hw hn ho hf hs
  refine ⟨hi, ?_⟩
  rw [hu, hscope]

end Kernel.Proof.Terms
