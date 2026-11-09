import Proof.Terms.CanonicalSharing

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

noncomputable section
open Classical

/-- Scope constructors compare their immediate syntax by handle equality. -/
theorem scope_same (node old : expr_ast.Node) (hn : ScopeNode node) :
    verified_node_eq.same old node = ok (decide (old = node)) := by
  cases node <;> cases old <;>
    simp_all [ScopeNode, verified_node_eq.same, lift, bind_ok, UScalar.eq_equiv]
  all_goals repeat' (split <;> simp_all)

/-- A collision-chain path to the first representative of an immediate scope node. Every skipped entry is occupied by different syntax. Imported duplicates outside the chain impose no condition. -/
inductive HintPath (nodes : List expr_ast.Node) (node : expr_ast.Node) (index : U32) :
    Option verified_interner.HintBucket → Prop
  | head {bucket} : nodes[bucket.id.val]? = some node → bucket.id = index → HintPath nodes node index (some bucket)
  | skip {bucket old} : nodes[bucket.id.val]? = some old → old ≠ node →
      HintPath nodes node index bucket.rest → HintPath nodes node index (some bucket)

/-- A collision chain with no occurrence of the requested immediate syntax. -/
inductive HintMiss (nodes : List expr_ast.Node) (node : expr_ast.Node) :
    Option verified_interner.HintBucket → Prop
  | nil : HintMiss nodes node none
  | skip {bucket old} : nodes[bucket.id.val]? = some old → old ≠ node →
      HintMiss nodes node bucket.rest → HintMiss nodes node (some bucket)

/-- Extending the arena preserves an occupied collision-chain path. -/
theorem HintPath.mono {nodes nodes' node index bucket}
    (hp : HintPath nodes node index bucket)
    (he : ∀ (i : Nat) old, nodes[i]? = some old → nodes'[i]? = some old) :
    HintPath nodes' node index bucket := by
  induction hp with
  | head hi eq => exact .head (he _ _ hi) eq
  | skip hi ne _ ih => exact .skip (he _ _ hi) ne ih

theorem HintMiss.mono {nodes nodes' node bucket} (hp : HintMiss nodes node bucket)
    (he : ∀ (i : Nat) old, nodes[i]? = some old → nodes'[i]? = some old) : HintMiss nodes' node bucket := by
  induction hp with
  | nil => exact .nil
  | skip hi ne _ ih => exact .skip (he _ _ hi) ne ih

/-- An optional collision chain is scanned only when its head is present. -/
def scanBucket (s : scope_backend.Storage) (bucket : Option verified_interner.HintBucket)
    (node : expr_ast.Node) (leaf : Bool) : Result (Option U32) :=
  match bucket with
  | none => ok none
  | some head => scope_backend.Storage.find_bucket_loop s head node leaf

private theorem hint_scan_skip {s bucket node old leaf answer}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node) (hi : (arenaData s.nodes)[bucket.id.val]? = some old)
    (hne : old ≠ node)
    (h : scanBucket s (some bucket) node leaf = ok answer) :
    scanBucket s bucket.rest node leaf = ok answer := by
  unfold scanBucket scope_backend.Storage.find_bucket_loop at h
  simp only [lift, bind_ok] at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  have he : (arenaData s.nodes)[bucket.id.val]? = found := by
    simpa using Kernel.Proof.Levels.arena_try_get hf hw
  rw [he.symm.trans hi] at h
  have hs := scope_same node old hn
  cases node <;> simp only [ScopeNode] at hn <;> try cases hn
  all_goals
    simp only [bind_ok, hs, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    cases rest : bucket.rest with
    | none => simpa [scanBucket, rest] using h
    | some next => simpa [scanBucket, rest, lift, alloc.sync.Arc.deref, bind_ok] using h

/-- Collision-chain completeness, independent of the number of colliding entries. -/
theorem HintPath.complete {s node index bucket leaf answer}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node) (hp : HintPath (arenaData s.nodes) node index bucket)
    (h : scanBucket s bucket node leaf = ok answer) : answer = some index := by
  induction hp with
  | head hi eq => exact (find_hinted_head hw hn hi h).trans (congrArg some eq)
  | skip hi ne path ih => exact ih (hint_scan_skip hw hn hi ne h)

/-- A chain certified to contain only different syntax cannot produce a positive hit. -/
theorem HintMiss.complete {s node bucket leaf answer}
    (hw : ArenaWF s.nodes) (hn : ScopeNode node) (hp : HintMiss (arenaData s.nodes) node bucket)
    (h : scanBucket s bucket node leaf = ok answer) : answer = none := by
  induction hp with
  | nil => simpa [scanBucket] using h.symm
  | skip hi ne path ih => exact ih (hint_scan_skip hw hn hi ne h)

/-- The mathematical contents of the local hint segment. -/
def localBucket (s : scope_backend.Storage) (hash : U64) := s.hints.tail.contents.lookup hash
/-- The mathematical contents of the committed hint segment. -/
private def successfulBucket (call : Result (Option verified_interner.HintBucket)) :
    Option verified_interner.HintBucket :=
  if found : ∃ bucket, call = ok bucket then found.choose else none

private theorem successfulBucket_ok {call : Result (Option verified_interner.HintBucket)}
    {bucket} (h : call = ok bucket) : successfulBucket call = bucket := by
  unfold successfulBucket
  have found : ∃ value, call = ok value := ⟨bucket, h⟩
  rw [dif_pos found]
  exact Result.ok_injective (found.choose_spec.symm.trans h)

def baseBucket (s : scope_backend.Storage) (hash : U64) : Option verified_interner.HintBucket :=
  successfulBucket (storage.Map.get U64.Insts.CoreHashHash core.cmp.EqU64
    U64.Insts.Leap_kernelStorageStableHash U64.Insts.CoreHashHash core.cmp.EqU64
    U64.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U64) s.hints.base hash)

/-- A successful frozen hint lookup identifies its logical bucket. -/
theorem baseBucket_read {s : scope_backend.Storage} {hash bucket}
    (call : verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64
      U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash = ok bucket) :
    baseBucket s hash = bucket := by
  apply successfulBucket_ok
  simpa only [verified_interner.Interner.get_base, lift, bind_ok, alloc.sync.Arc.deref] using call



/-- A canonical interned representative is the first matching entry on the actual construction route. This is immediate-node sharing, not injectivity of expression readings; imported compound duplicates are permitted. -/
structure CanonicalRepresentative (s : scope_backend.Storage) (node : expr_ast.Node) (index : U32) : Prop where
  scope : ScopeNode node
  storage : ArenaWF s.nodes
  route : ∃ hash, verified_node_eq.fingerprint node = ok hash ∧
    (HintPath (arenaData s.nodes) node index (localBucket s hash) ∨
      (HintMiss (arenaData s.nodes) node (localBucket s hash) ∧
        (s.base_len = 0#usize ∨ Earlier node s.base_len.val) ∧
        HintPath (arenaData s.nodes) node index (baseBucket s hash)))

/-- Lookup is complete for canonical representatives; neither global interning completeness nor distinct-handle injectivity is required. -/
theorem CanonicalRepresentative.reuses {s s' node index leaf result}
    (hc : CanonicalRepresentative s node index)
    (h : scope_backend.Storage.node s node leaf true = ok (some result, s')) : result = index ∧ s' = s := by
  obtain ⟨hn, storage, hash, hh, route⟩ := hc
  unfold scope_backend.Storage.node at h
  split at h
  · simp_all [ScopeNode]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨fits, _, h⟩ := bind_eq_ok h
    cases fits with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, hh, bind_ok] at h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      obtain ⟨includeBase, hb, hc⟩ := bind_eq_ok hc
      obtain ⟨cached, hl, hc⟩ := bind_eq_ok hc
      unfold scope_backend.Storage.find_hinted at hl
      simp only [verified_interner.Interner.get_local, map_get_lookup u64_eq_spec, Bool.false_eq_true, ↓reduceIte, bind_ok] at hl
      rcases route with path | ⟨miss, eligible, path⟩
      · have he := path.complete storage hn hl
        subst cached
        cases Result.ok_injective hc
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
      · have he := miss.complete storage hn hl
        subst cached
        have hbase : includeBase = true := by
          rcases eligible with hz | he
          · simpa [hz] using hb.symm
          · split at hb
            · simpa using hb.symm
            · simpa [children_before_spec, he] using hb.symm
        subst includeBase
        simp only [↓reduceIte] at hc
        obtain ⟨cached, hl, hc⟩ := bind_eq_ok hc
        unfold scope_backend.Storage.find_hinted at hl
        simp only [↓reduceIte] at hl
        obtain ⟨bucket, hbucket, hl⟩ := bind_eq_ok hl
        rw [baseBucket_read (s := s) hbucket] at path
        have he := path.complete storage hn hl
        subst cached
        cases Result.ok_injective hc
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩

/-- Changes to caches, metadata, or physical layout preserve canonical representatives when the logical arena and hint routing are retained. -/
theorem CanonicalRepresentative.frame {s s' node index}
    (hc : CanonicalRepresentative s node index)
    (he : ArenaExtends s.nodes s'.nodes)
    (hl : ∀ hash, localBucket s' hash = localBucket s hash)
    (hb : ∀ hash, baseBucket s' hash = baseBucket s hash)
    (hz : s'.base_len = s.base_len) (hw : ArenaWF s'.nodes) : CanonicalRepresentative s' node index := by
  obtain ⟨hn, storage, hash, hh, route⟩ := hc
  refine ⟨hn, hw, hash, hh, ?_⟩
  rcases route with path | ⟨miss, eligible, path⟩
  · exact .inl (hl hash ▸ path.mono he)
  · exact .inr ⟨hl hash ▸ miss.mono he, hz ▸ eligible, hb hash ▸ path.mono he⟩

/-- Copying and extending a hint bucket preserve its complete collision chain. -/
theorem hint_extend_eq (previous : Option verified_interner.HintBucket) (index : U32) :
    verified_interner.HintBucket.extend previous index = ok (.mk index previous) := by
  cases previous with
  | none => rfl
  | some bucket =>
    cases bucket with
    | mk id rest =>
      cases rest <;> simp [verified_interner.HintBucket.extend, verified_interner.HintBucket.copy,
        lift, alloc.sync.Arc.clone, alloc.sync.Arc.new]

/-- The insertion chain includes the committed segment exactly when it is mutable. -/
theorem get_for_insert_contents {s : scope_backend.Storage} {hash bucket}
    (call : verified_interner.Interner.get_for_insert U64.Insts.CoreHashHash core.cmp.EqU64
      U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash = ok bucket) :
    bucket = if s.hints.private then localBucket s hash
      else (localBucket s hash).orElse (fun _ => baseBucket s hash) := by
  unfold verified_interner.Interner.get_for_insert verified_interner.Interner.get at call
  simp only [map_get_lookup u64_eq_spec, lift, bind_ok] at call
  cases hp : s.hints.private <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at call ⊢
  · cases hl : s.hints.tail.contents.lookup hash with
    | none =>
      rw [hl] at call
      simp only [localBucket, hl, Option.orElse_none]
      exact (successfulBucket_ok call).symm
    | some value =>
      rw [hl] at call
      simp only [localBucket, hl, Option.orElse_some]
      exact (Result.ok_injective call).symm
  · exact (Result.ok_injective call).symm


/-- Inserting different syntax preserves a canonical representative even when fingerprints collide. -/
theorem CanonicalRepresentative.insert_other {s node index nodes metadata hints hash bucket newNode}
    (hc : CanonicalRepresentative s node index) (he : ArenaExtends s.nodes nodes)
    (hw : ArenaWF nodes)
    (hnew : (arenaData nodes)[bucket.id.val]? = some newNode) (hne : newNode ≠ node)
    (hrest : bucket.rest = if s.hints.private then localBucket s hash
      else (localBucket s hash).orElse (fun _ => baseBucket s hash))
    (hi : verified_interner.Interner.insert U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints hash bucket = ok hints) :
    CanonicalRepresentative {s with nodes := nodes, «meta» := metadata, hints := hints} node index := by
  obtain ⟨hn, oldStorage, key, hh, route⟩ := hc
  obtain ⟨hp, seg⟩ := interner_insert_segments u64_eq_spec hi
  refine ⟨hn, hw, key, hh, ?_⟩
  by_cases hk : key = hash
  · subst key
    rcases seg with ⟨ht, hb⟩ | ⟨hprivate, hempty, ht, hb⟩
    · have hl : localBucket {s with nodes := nodes, «meta» := metadata, hints := hints} hash = some bucket := by
        simp [localBucket, ht]
      rw [hl]
      rcases route with path | ⟨miss, eligible, path⟩
      · left
        apply HintPath.skip hnew hne
        rw [hrest]
        cases hpv : s.hints.private <;> simp only [hpv, Bool.false_eq_true, ↓reduceIte]
        · cases hm : localBucket s hash with
          | none => rw [hm] at path; cases path
          | some old => simpa only [hm, Option.orElse_some] using path.mono he
        · exact path.mono he
      · cases hpv : s.hints.private with
        | true =>
          right
          refine ⟨HintMiss.skip hnew hne ?_, eligible, ?_⟩
          · simpa only [hrest, hpv, ↓reduceIte] using miss.mono he
          · simpa only [baseBucket, hb] using path.mono he
        | false =>
          cases hm : localBucket s hash with
          | none =>
            left
            apply HintPath.skip hnew hne
            simpa only [hrest, hpv, Bool.false_eq_true, ↓reduceIte, hm, Option.orElse_none] using path.mono he
          | some old =>
            right
            refine ⟨HintMiss.skip hnew hne ?_, eligible, ?_⟩
            · simpa only [hrest, hpv, Bool.false_eq_true, ↓reduceIte, hm, Option.orElse_some] using miss.mono he
            · simpa only [baseBucket, hb] using path.mono he
    · have hl : localBucket s hash = none := by simp [localBucket, Model.FiniteMap.lookup, hempty]
      have hl' : localBucket {s with nodes := nodes, «meta» := metadata, hints := hints} hash = none := by
        simp [localBucket, ht, Model.FiniteMap.lookup, hempty]
      rcases route with path | ⟨miss, eligible, path⟩
      · rw [hl] at path; cases path
      · right
        refine ⟨hl' ▸ HintMiss.nil, eligible, ?_⟩
        have hb' : baseBucket {s with nodes := nodes, «meta» := metadata, hints := hints} hash = some bucket := by
          apply baseBucket_read
          simpa only [verified_interner.Interner.get_base, lift, bind_ok, ↓reduceIte]
            using hb hash
        rw [hb']
        apply HintPath.skip hnew hne
        simpa only [hrest, hprivate, Bool.false_eq_true, ↓reduceIte, hl, Option.orElse_none] using path.mono he
  · have hl : localBucket {s with nodes := nodes, «meta» := metadata, hints := hints} key = localBucket s key := by
      rcases seg with ⟨ht, hb⟩ | ⟨_, _, ht, _⟩
      · simp [localBucket, ht, hk]
      · simp [localBucket, ht]
    have hb : baseBucket {s with nodes := nodes, «meta» := metadata, hints := hints} key = baseBucket s key := by
      rcases seg with ⟨_, hb⟩ | ⟨_, _, _, hb⟩
      · simp [baseBucket, hb]
      · have same : verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64
            U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 hints key =
            verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64
              U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 s.hints key := by
          simpa only [verified_interner.Interner.get_base, lift, bind_ok, if_neg hk]
            using hb key
        simp only [baseBucket, verified_interner.Interner.get_base, lift, bind_ok, alloc.sync.Arc.deref] at same ⊢
        rw [same]
    rcases route with path | ⟨miss, eligible, path⟩
    · exact .inl (hl ▸ path.mono he)
    · exact .inr ⟨hl ▸ miss.mono he, eligible, hb ▸ path.mono he⟩

end

end Kernel.Proof.Terms
