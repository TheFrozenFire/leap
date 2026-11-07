module

public import Proof.Reader.Indices
import all Kernel.Funs
import all Aeneas.Std.Scalar.EqOrd

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Fast export lookup reads precisely the dense entry, including out-of-range indices. -/
theorem index_next_eq (m : parse.IndexMap) (n : U64) :
    parse.IndexMap.next m n = ok (m.dense.val[n.val]?) := by
  unfold parse.IndexMap.next
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar]
  split
  · rename_i hb
    have hc := UScalar.cast_inBounds_spec .Usize n hb
    simp only [lift, spec_ok] at hc
    simp only [bind_ok, core.result.Result.ok, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, alloc.vec.Vec.deref,
      hc, core.option.OptionShared0T.copied]
    simp only [Slice.from_val]
  · rename_i hb
    have hn : m.dense.val[n.val]? = none := by
      apply List.getElem?_eq_none_iff.mpr
      have hl := m.dense.property
      scalar_tac
    simp [bind_ok, core.result.Result.ok, hn]

/-- A successful fast lookup is an actual binding of the same export index in the complete map. -/
theorem index_next_resolves {m : parse.IndexMap} {n : U64} {id : U32}
    (h : parse.IndexMap.next m n = ok (some id)) : IndexResolves m n.val id := by
  have hd : m.dense.val[n.val]? = some id := by simpa [index_next_eq] using h
  refine ⟨.Small n, .small, ?_⟩
  simp [index_get_eq, indexLookup, hd]

/-- Name access returns the source name at the actual generated handle. -/
theorem name_index_reads {before : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) {ix : ingest.Index} {n : Nat} {id : U32}
    (hn : IndexValue ix n) (h : parse.Input.name_index before ix = ok (.Ok id)) :
    ∃ nm, tables.names n = some nm ∧ CNameReads before.env id nm := by
  apply ht.nameCoverage n id
  exact ⟨ix, hn, by simp [index_get_eq, (name_index_ok_iff before ix id).mp h]⟩

/-- Universe access returns a reading of the actual handle with the source universe's value under every valuation. -/
theorem level_index_reads {before : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) {ix : ingest.Index} {n : Nat} {id : U32}
    (hn : IndexValue ix n) (h : parse.Input.level_index before ix = ok (.Ok id)) :
    ∃ source value, tables.levels n = some source ∧
      LevelReads before.env.name_keys before.t.u.levels id value ∧ LevelsAgree source value := by
  apply ht.levelCoverage n id
  exact ⟨ix, hn, by simp [index_get_eq, (level_index_ok_iff before ix id).mp h]⟩

/-- Expression access reads the actual handle with the source expression's syntax up to universe normalization. -/
theorem expr_index_reads {before : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) {ix : ingest.Index} {n : Nat} {id : U32}
    (hn : IndexValue ix n) (h : parse.Input.expr_index before ix = ok (.Ok id)) :
    ∃ source value, tables.exprs n = some source ∧
      ExprReads before.t before.env noLocals id value ∧ SyntaxAgrees source value := by
  apply ht.exprCoverage n id
  exact ⟨ix, hn, by simp [index_get_eq, (expr_index_ok_iff before ix id).mp h]⟩

/-- A successful name fast path resolves the complete source table at its returned handle. -/
theorem name_next_reads {before : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) {n : U64} {id : U32}
    (h : parse.IndexMap.next before.names n = ok (some id)) :
    ∃ nm, tables.names n.val = some nm ∧ CNameReads before.env id nm :=
  ht.nameCoverage _ _ (index_next_resolves h)

/-- A successful universe fast path retains the source universe's interpretation. -/
theorem level_next_reads {before : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) {n : U64} {id : U32}
    (h : parse.IndexMap.next before.levels n = ok (some id)) :
    ∃ source value, tables.levels n.val = some source ∧
      LevelReads before.env.name_keys before.t.u.levels id value ∧ LevelsAgree source value :=
  ht.levelCoverage _ _ (index_next_resolves h)

/-- A successful expression fast path retains the source expression and all of its syntax. -/
theorem expr_next_reads {before : parse.Input} {tables : RecordTables}
    (ht : RecordTablesRead before tables) {n : U64} {id : U32}
    (h : parse.IndexMap.next before.exprs n = ok (some id)) :
    ∃ source value, tables.exprs n.val = some source ∧
      ExprReads before.t before.env noLocals id value ∧ SyntaxAgrees source value :=
  ht.exprCoverage _ _ (index_next_resolves h)

end

end Kernel.Proof.Reader
