import Proof.Reader.IndexUpdates

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec Classical

noncomputable section

private theorem with_contents {m : std.collections.hash.map.HashMap K V S A}
    {c : Model.FiniteMap K V} {out}
    (h : Model.withContents m c = ok out) : out.contents = c := by
  unfold Model.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · simp at h

/-- Successful sparse insertion replaces exactly its key, independently of allocation capacity. -/
theorem sparse_insert_result {m out : std.collections.hash.map.HashMap ingest.Index U32
    rustc_hash.FxBuildHasher alloc.alloc.Global} {ix : ingest.Index} {id : U32} {old}
    (h : std.collections.hash.map.HashMap.insert ingest.Index.Insts.CoreCmpEq
      ingest.Index.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      m ix id = ok (old, out)) (q : ingest.Index) :
    out.contents.lookup q = if q = ix then some id else m.contents.lookup q := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [Model.search_identity _ index_eq_spec] at h
  simp only [bind_ok] at h
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = ix)) = found at h
  cases found with
  | none =>
    obtain ⟨out', ho, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hc := with_contents ho
    by_cases hq : q = ix <;> simp [hc, hq]
  | some pair =>
    have hk := Model.find_key _ _ _ hf
    simp only [hk] at h
    obtain ⟨out', ho, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hc := with_contents ho
    by_cases hq : q = ix <;> simp [hc, hq]

/-- Successful sparse removal erases exactly its key and preserves every other lookup. -/
theorem sparse_remove_result {m out : std.collections.hash.map.HashMap ingest.Index U32
    rustc_hash.FxBuildHasher alloc.alloc.Global} {ix : ingest.Index} {old}
    (h : std.collections.hash.map.HashMap.remove ingest.Index.Insts.CoreCmpEq
      ingest.Index.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket ingest.Index) ingest.Index.Insts.CoreHashHash
      ingest.Index.Insts.CoreCmpEq m ix = ok (old, out)) (q : ingest.Index) :
    out.contents.lookup q = if q = ix then none else m.contents.lookup q := by
  have hs := Model.map_remove_spec ingest.Index.Insts.CoreCmpEq ingest.Index.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher index_eq_spec m ix
  erw [h] at hs
  simp only [spec_ok] at hs
  by_cases he : q = ix
  · simpa [he] using hs.2
  · have ho := Model.map_remove_other_spec ingest.Index.Insts.CoreCmpEq ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher index_eq_spec m ix q he
    erw [h] at ho
    simpa [he, spec_ok] using ho

private theorem sparse_write {m out : parse.IndexMap} {ix : ingest.Index} {id : U32}
    (hd : out.dense = m.dense)
    (habsent : ∀ n, ix = .Small n → m.dense.val[n.val]? = none)
    (hs : ∀ q, out.sparse.contents.lookup q =
      if q = ix then some id else m.sparse.contents.lookup q) (q : ingest.Index) :
    indexLookup out q = if q = ix then some id else indexLookup m q := by
  cases q with
  | Big b => simp [indexLookup, hs]
  | Small n =>
    by_cases he : .Small n = ix
    · have hn := habsent n he.symm
      simp [indexLookup, hd, hs, he, hn]
    · simp [indexLookup, hd, hs, he]

private theorem dense_write {m out : parse.IndexMap} {n : U64} {id : U32}
    (hd : ∀ k, out.dense.val[k]? = if k = n.val then some id else m.dense.val[k]?)
    (hs : ∀ q, q ≠ .Small n → out.sparse.contents.lookup q = m.sparse.contents.lookup q)
    (q : ingest.Index) :
    indexLookup out q = if q = .Small n then some id else indexLookup m q := by
  cases q with
  | Big b => simp [indexLookup, hs]
  | Small k =>
    by_cases he : k = n
    · subst k; simp [indexLookup, hd]
    · have hv : k.val ≠ n.val := by
        intro hv
        exact he (UScalar.eq_of_val_eq hv)
      simp [indexLookup, hd, hs, he, hv]

private theorem sparse_logged_write {m out : parse.IndexMap} {ix : ingest.Index}
    {id : U32} (key : Option ingest.Index)
    (absent : ∀ n, ix = .Small n → m.dense.val[n.val]? = none)
    (h : (do
      let (old, sparse) ← std.collections.hash.map.HashMap.insert ingest.Index.Insts.CoreCmpEq
        ingest.Index.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        m.sparse ix id
      match key with
      | none => ok {m with sparse := sparse}
      | some saved =>
        let (o, back) ← core.option.Option.as_mut m.undo
        let (undo, back') ← core.option.Option.unwrapMut0T0 o
        let history ← alloc.vec.Vec.push undo.sparse (saved, old)
        ok {m with sparse := sparse, undo := back (back' {undo with sparse := history})}) = ok out)
    (q : ingest.Index) : indexLookup out q = if q = ix then some id else indexLookup m q := by
  obtain ⟨⟨old, sparse⟩, hs, h⟩ := bind_eq_ok h
  cases key with
  | none =>
    cases Result.ok_injective h
    apply sparse_write (m := m) (ix := ix)
    · rfl
    · exact absent
    · exact sparse_insert_result hs
  | some saved =>
    obtain ⟨⟨o, back⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨undo, back'⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨history, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    apply sparse_write (m := m) (ix := ix)
    · rfl
    · exact absent
    · exact sparse_insert_result hs

private theorem dense_set_write {m : parse.IndexMap} {n : U64} {i : Usize}
    {id old : U32} {back : U32 → alloc.vec.Vec U32} (undo : Option parse.IndexUndo)
    (cast : i.val = n.val) (bound : i.val < m.dense.val.length)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) m.dense i =
      ok (old, back)) (q : ingest.Index) :
    indexLookup {dense := back id, sparse := m.sparse, undo := undo} q =
      if q = .Small n then some id else indexLookup m q := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨value, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  apply dense_write (hs := by intros; rfl)
  intro k
  simp only [alloc.vec.Vec.set_val_eq]
  have bound' : n.val < m.dense.val.length := by omega
  simp [List.getElem?_set, cast, bound', eq_comm]

private theorem dense_push_write {m : parse.IndexMap} {n : U64} {id : U32}
    {dense : alloc.vec.Vec U32} {sparse : std.collections.hash.map.HashMap ingest.Index U32
      rustc_hash.FxBuildHasher alloc.alloc.Global} (undo : Option parse.IndexUndo)
    (length : n.val = m.dense.val.length)
    (hs : ∀ q, sparse.contents.lookup q =
      if q = .Small n then none else m.sparse.contents.lookup q)
    (hp : alloc.vec.Vec.push m.dense id = ok dense) (q : ingest.Index) :
    indexLookup {dense := dense, sparse := sparse, undo := undo} q =
      if q = .Small n then some id else indexLookup m q := by
  apply dense_write (hs := fun query hne => by simpa [hne] using hs query)
  intro k
  rw [Levels.vec_push_val hp]
  by_cases hk : k < m.dense.val.length
  · simp [List.getElem?_append, hk, show k ≠ n.val by omega]
  · by_cases he : k = n.val
    · simp [he, length]
    · simp [List.getElem?_append, hk, length,
        show k ≠ m.dense.val.length by omega,
        show k - m.dense.val.length ≠ 0 by omega]

/-- Every successful generated insertion updates exactly its key in the complete dense/sparse export map. -/
theorem index_insert_result {m out : parse.IndexMap} {ix : ingest.Index} {id : U32}
    (h : parse.IndexMap.insert m ix id = ok out) (q : ingest.Index) :
    indexLookup out q = if q = ix then some id else indexLookup m q := by
  unfold parse.IndexMap.insert at h
  cases ix with
  | Big b =>
    try simp only [bind_ok] at h
    try dsimp! only at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨key, _, h⟩ := bind_eq_ok h
    exact sparse_logged_write key (by intro n he; cases he) h q
  | Small n =>
    simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      core.num.tryFromUScalar] at h
    try dsimp! only at h
    try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
    split at h
    · rename_i hb
      have hc := UScalar.cast_inBounds_spec .Usize n hb
      simp only [lift, spec_ok] at hc
      try simp only [bind_ok, Aeneas.Std.bind_assoc] at h
      split at h
      · rename_i hlt
        have bound : (UScalar.cast .Usize n).val < m.dense.val.length := by scalar_tac
        cases hu : m.undo with
        | none =>
          try simp only [hu, bind_ok] at h
          try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          try dsimp! only at h
          try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          obtain ⟨⟨old, back⟩, hm, h⟩ := bind_eq_ok h
          try simp only [bind_ok] at h
          cases Result.ok_injective h
          exact dense_set_write _ hc bound hm q
        | some undo =>
          try simp only [hu] at h
          split at h
          try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          · obtain ⟨old, _, h⟩ := bind_eq_ok h
            try dsimp! only at h
            try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
            obtain ⟨history, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨old, back⟩, hm, h⟩ := bind_eq_ok h
            try simp only [bind_ok] at h
            cases Result.ok_injective h
            exact dense_set_write _ hc bound hm q
          try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          try dsimp! only at h
          try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          obtain ⟨⟨old, back⟩, hm, h⟩ := bind_eq_ok h
          try simp only [bind_ok] at h
          cases Result.ok_injective h
          exact dense_set_write _ hc bound hm q
      · rename_i hlt
        split at h
        · rename_i heq
          try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
          try dsimp! only at h
          obtain ⟨⟨old, sparse⟩, hs, h⟩ := bind_eq_ok h
          have length : n.val = m.dense.val.length := by scalar_tac
          cases hu : m.undo with
          | none =>
            try simp only [hu, bind_ok] at h
            try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
            obtain ⟨dense, hp, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact dense_push_write _ length (sparse_remove_result hs) hp q
          | some undo =>
            try simp only [hu] at h
            split at h
            try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
            · obtain ⟨history, _, h⟩ := bind_eq_ok h
              obtain ⟨dense, hp, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact dense_push_write _ length (sparse_remove_result hs) hp q
            try simp only [Aeneas.Std.bind_assoc, bind_ok] at h
            · obtain ⟨dense, hp, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact dense_push_write _ length (sparse_remove_result hs) hp q
        · rename_i heq
          try simp only [bind_ok] at h
          obtain ⟨o, _, h⟩ := bind_eq_ok h
          obtain ⟨key, _, h⟩ := bind_eq_ok h
          apply sparse_logged_write key (h := h)
          intro k he
          cases ingest.Index.Small.inj he
          apply List.getElem?_eq_none_iff.mpr
          scalar_tac
    · rename_i hb
      try simp only [bind_ok] at h
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      obtain ⟨key, _, h⟩ := bind_eq_ok h
      apply sparse_logged_write key (h := h)
      intro k he
      cases ingest.Index.Small.inj he
      apply List.getElem?_eq_none_iff.mpr
      have hl := m.dense.property
      scalar_tac

/-- One generated export index has a unique mathematical value, including arbitrary-precision keys. -/
theorem index_value_functional {ix : ingest.Index} {a b : Nat}
    (ha : IndexValue ix a) (hb : IndexValue ix b) : a = b := by
  cases ha <;> cases hb
  · rfl
  · exact NatReads.functional ‹_› ‹_›

/-- The generated map adds one mathematical binding while retaining every existing binding. -/
def IndexAdds (before after : parse.IndexMap) (index : Nat) (id : U32) : Prop :=
  ∀ n handle, IndexResolves after n handle ↔
    (n = index ∧ handle = id) ∨ IndexResolves before n handle

/-- Inserting an absent generated key adds its mathematical binding with complete handle coverage. -/
theorem index_insert_adds {m out : parse.IndexMap} {ix : ingest.Index} {index : Nat} {id : U32}
    (hv : IndexValue ix index) (hf : indexLookup m ix = none)
    (h : parse.IndexMap.insert m ix id = ok out) : IndexAdds m out index id := by
  intro n handle
  constructor
  · rintro ⟨query, hq, hg⟩
    rw [index_get_eq, index_insert_result h] at hg
    by_cases he : query = ix
    · subst query
      simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hg
      exact .inl ⟨index_value_functional hq hv, hg.symm⟩
    · exact .inr ⟨query, hq, by simpa [he, index_get_eq] using hg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨query, hq, hg⟩)
    · exact ⟨ix, hv, by simp [index_get_eq, index_insert_result h]⟩
    · have he : query ≠ ix := by
        intro he
        subst query
        simp [index_get_eq, hf] at hg
      exact ⟨query, hq, by simpa [index_get_eq, index_insert_result h, he] using hg⟩

/-- Appending after a successful fast-path freshness probe adds precisely one mathematical binding. -/
theorem index_fresh_push_adds {m : parse.IndexMap} {n : U64} {id : U32}
    {dense : alloc.vec.Vec U32}
    (hf : parse.IndexMap.fresh m n = ok (some ()))
    (hp : alloc.vec.Vec.push m.dense id = ok dense) :
    IndexAdds m { m with dense := dense } n.val id := by
  obtain ⟨hs, hn⟩ := index_fresh_result hf
  have habsent : indexLookup m (.Small n) = none := by
    simp [indexLookup, hn, Model.FiniteMap.lookup, hs]
  intro k handle
  constructor
  · rintro ⟨query, hq, hg⟩
    rw [index_get_eq, index_fresh_push hf hp] at hg
    by_cases he : query = .Small n
    · subst query
      simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hg
      exact .inl ⟨index_value_functional hq .small, hg.symm⟩
    · exact .inr ⟨query, hq, by simpa [he, index_get_eq] using hg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨query, hq, hg⟩)
    · exact index_fresh_push_resolves hf hp
    · have he : query ≠ .Small n := by
        intro he
        subst query
        simp [index_get_eq, habsent] at hg
      exact ⟨query, hq, by simpa [index_get_eq, index_fresh_push hf hp, he] using hg⟩

/-- A failed generated membership test excludes every representation of the mathematical index. -/
theorem index_contains_false_resolves {map index number}
    (reading : IndexValue index number)
    (called : parse.IndexMap.contains_key map index = ok false) :
    ∀ handle, ¬ IndexResolves map number handle := by
  have checked := index_contains_spec map index
  rw [called, spec_ok] at checked
  have absent : indexLookup map index = none := by
    cases stored : indexLookup map index with
    | none => rfl
    | some value => rw [stored] at checked; cases checked
  rintro handle ⟨other, otherRead, found⟩
  have same := reading.injective otherRead
  cases same
  rw [index_get_eq, absent] at found
  cases Result.ok_injective found

/-- A successful new-key probe certifies absence from the complete source universe table. -/
theorem level_contains_false_source {before tables index number}
    (tablesRead : RecordTablesRead before tables) (indexRead : IndexValue index number)
    (called : parse.IndexMap.contains_key before.levels index = ok false) : tables.levels number = none := by
  cases present : tables.levels number with
  | none => rfl
  | some source =>
    obtain ⟨handle, value, resolved, _, _⟩ := tablesRead.levels number source present
    exact (index_contains_false_resolves indexRead called handle resolved).elim


end

end Kernel.Proof.Reader
