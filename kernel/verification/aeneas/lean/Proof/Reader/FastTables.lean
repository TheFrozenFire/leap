import Proof.Reader.ExprConstants
import Proof.Reader.NameFrames
import Proof.Reader.Utf8

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 65536

/-- A successful dense freshness check excludes every generated binding at its mathematical index. -/
theorem index_fresh_absent {map : parse.IndexMap} {index : U64}
    (h : parse.IndexMap.fresh map index = ok (some ())) :
    ∀ id, ¬ IndexResolves map index.val id := by
  obtain ⟨hs, hn⟩ := index_fresh_result h
  rintro id ⟨ix, hv, hg⟩
  rw [index_get_eq] at hg
  have hempty (q : ingest.Index) : map.sparse.contents.lookup q = none := by
    simp [Model.FiniteMap.lookup, hs]
  cases ix with
  | Small k =>
    have hk := index_value_functional hv (IndexValue.small : IndexValue (.Small k) k.val)
    simp [indexLookup, hempty, ← hk, hn] at hg
  | Big b => simp [indexLookup, hempty] at hg

/-- A fast expression allocation installs its resolved syntax at exactly the fresh source index. -/
theorem fast_expr_tables {before : parse.Input} {tables : RecordTables}
    {index : U64} {id : U32} {terms : term.Terms} {dense : alloc.vec.Vec U32}
    {source value : ConLeche.Expr}
    (ht : RecordTablesRead before tables)
    (hf : parse.IndexMap.fresh before.exprs index = ok (some ()))
    (he : ReadingExtends before.t terms before.env before.env)
    (hr : ExprReads terms before.env noLocals id value) (ha : SyntaxAgrees source value)
    (hp : alloc.vec.Vec.push before.exprs.dense id = ok dense) :
    RecordTablesRead {before with t := terms, exprs := {before.exprs with dense}}
      {tables with exprs := fun k => if k = index.val then some source else tables.exprs k} := by
  have hf' : tables.exprs index.val = none := by
    cases hx : tables.exprs index.val with
    | none => rfl
    | some x =>
      obtain ⟨id, _, hi, _⟩ := ht.exprs _ _ hx
      exact (index_fresh_absent hf id hi).elim
  have base := tables_read_mono (after := {before with t := terms}) ht he rfl rfl rfl
  exact tables_read_add_expr base hf' (index_fresh_push_adds hf hp) hr ha

/-- A fast name allocation installs its canonical structural name and preserves all prior source entries. -/
theorem fast_name_tables {before : parse.Input} {tables : RecordTables}
    {index : U64} {id : U32} {environment : env.Environment} {dense : alloc.vec.Vec U32}
    {source : ConLeche.Name}
    (ht : RecordTablesRead before tables)
    (hf : parse.IndexMap.fresh before.names index = ok (some ()))
    (he : ArenaExtends before.env.name_keys environment.name_keys)
    (hr : CNameReads environment id source)
    (hp : alloc.vec.Vec.push before.names.dense id = ok dense) :
    RecordTablesRead {before with env := environment, names := {before.names with dense}}
      {tables with names := fun k => if k = index.val then some source else tables.names k} := by
  have hf' : tables.names index.val = none := by
    cases hx : tables.names index.val with
    | none => rfl
    | some x =>
      obtain ⟨id, hi, _⟩ := (ht.names _ _).mp hx
      exact (index_fresh_absent hf id hi).elim
  have base := tables_read_mono (after := {before with env := environment}) ht
    ⟨.refl _, .refl _, he⟩ rfl rfl rfl
  exact tables_read_add_name base hf' (index_fresh_push_adds hf hp) hr

/-- A successful generated plain-string probe returns bytes with a complete mathematical reading. -/
theorem plain_string_readable {cursor out : ingest.Exact} {bytes : Str}
    (h : ingest.Exact.plain_string cursor = ok (some bytes, out)) : ∃ text, StrReads bytes text := by
  unfold ingest.Exact.plain_string at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨matched, nextCursor⟩, _, h⟩ := bind_eq_ok h
  cases matched with
  | none => simp at h
  | some unit =>
    obtain ⟨ending, _, h⟩ := bind_eq_ok h
    cases ending with
    | none => simp at h
    | some ending =>
      obtain ⟨slice, _, h⟩ := bind_eq_ok h
      obtain ⟨result, hr, h⟩ := bind_eq_ok h
      cases result with
      | Err error => simp [core.result.Result.ok] at h
      | Ok text =>
        simp only [core.result.Result.ok, bind_ok] at h
        obtain ⟨next, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact from_utf8_readable hr

/-- Successful binder-field parsing resolves its domain and body to their original source expressions. -/
theorem binder_fields_reads {before : parse.Input} {tables : RecordTables}
    {cursor out : ingest.Exact} {domain body : U32}
    (ht : RecordTablesRead before tables)
    (h : parse.Input.binder_fields before cursor = ok (some (domain, body), out)) :
    ∃ D B d b, ExprReads before.t before.env noLocals domain d ∧ SyntaxAgrees D d ∧
      ExprReads before.t before.env noLocals body b ∧ SyntaxAgrees B b := by
  unfold parse.Input.binder_fields at h
  repeat' (first
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | dependency_step h)
  all_goals
    have he := Result.ok_injective h
    simp only [Prod.mk.injEq, Option.some.injEq] at he
    obtain ⟨⟨hdi, hbi⟩, _⟩ := he
    obtain ⟨D, d, _, hd, had⟩ := expr_next_reads (id := domain) ht (by rw [← hdi]; assumption)
    obtain ⟨B, b, _, hb, hab⟩ := expr_next_reads (id := body) ht (by rw [← hbi]; assumption)
    exact ⟨D, B, d, b, hd, had, hb, hab⟩

/-- Appending a resolved universe extends the ordered source readings. -/
theorem source_levels_push {before : parse.Input} {us out : alloc.vec.Vec U32}
    {sources : List ConLeche.Level} {id : U32} {source : ConLeche.Level}
    (hus : List.Forall₂ (SourceLevelReads before) us.val sources)
    (hp : alloc.vec.Vec.push us id = ok out) (hr : SourceLevelReads before id source) :
    List.Forall₂ (SourceLevelReads before) out.val (sources ++ [source]) := by
  rw [Levels.vec_push_val hp]
  exact List.rel_append hus (.cons hr .nil)

/-- The fast constant's universe loop returns only readable handles in their original order. -/
theorem fast_line_loop_reads (tables : RecordTables) :
    ∀ (before : parse.Input) cursor tag constant us a a1 a2 s s1 s2 s3 result,
      parse.Input.fast_line_loop before cursor tag constant us a a1 a2 s s1 s2 s3 = ok result →
      RecordTablesRead before tables → ∀ sources,
      List.Forall₂ (SourceLevelReads before) us.val sources →
      match result with
      | .inl (len, _) => len = none
      | .inr (_, levels) => ∃ tail,
          List.Forall₂ (SourceLevelReads before) levels.val (sources ++ tail) := by
  partial_induct parse.Input.fast_line_loop
  intro loop ih before cursor tag constant us a a1 a2 s s1 s2 s3 result h ht sources hus
  dsimp only at h
  obtain ⟨⟨number, nextCursor⟩, _, h⟩ := bind_eq_ok h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases number with
  | none =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    rfl
  | some index =>
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    try simp only [bind_ok, Aeneas.Std.bind_assoc] at h
    obtain ⟨found, hl, h⟩ := bind_eq_ok h
    cases found with
    | none =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      rfl
    | some id =>
      try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      try simp only [bind_ok, Aeneas.Std.bind_assoc] at h
      obtain ⟨source, value, _, hr, ha⟩ := level_next_reads ht hl
      obtain ⟨next, hp, h⟩ := bind_eq_ok h
      have hus' := source_levels_push hus hp (show SourceLevelReads before id source from ⟨value, hr, ha⟩)
      repeat' dependency_step h
      all_goals first
      | (have hi := ih before _ _ _ _ _ _ _ _ _ _ _ result h ht (sources ++ [source]) hus'
         cases result with
         | inl pair => exact hi
         | inr pair =>
           obtain ⟨tail, htail⟩ := hi
           exact ⟨source :: tail, by simpa [List.append_assoc] using htail⟩)
      | (cases Result.ok_injective h
         first | rfl | exact ⟨[source], hus'⟩)

end
end Kernel.Proof.Reader
