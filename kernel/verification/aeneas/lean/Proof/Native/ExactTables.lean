import Proof.Reader.GeneralIndexUpdates
import Proof.Reader.NameRecords
import Proof.Reader.ExprAllocation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native
open Spec Reader

/-- Every installed export-table binding has its exact fixed source syntax.
The fixed tables may also describe records not yet installed. This invariant
therefore composes record certificates without computing allocation identities
or requiring a successful initializer independently of the accepting run. -/
structure ExactTablesRead (input : parse.Input) (tables : RecordTables) : Prop where
  names : ∀ index id, IndexResolves input.names index id →
    ∃ source, tables.names index = some source ∧ CNameReads input.env id source
  levels : ∀ index id, IndexResolves input.levels index id →
    ∃ source, tables.levels index = some source ∧
      LevelReads input.env.name_keys input.t.u.levels id source
  exprs : ∀ index id, IndexResolves input.exprs index id →
    ∃ source, tables.exprs index = some source ∧ ExprReads input.t input.env noLocals id source

/-- Arena growth preserves exact readings for unchanged source tables. -/
theorem ExactTablesRead.mono {before after : parse.Input} {tables}
    (ht : ExactTablesRead before tables)
    (he : ReadingExtends before.t after.t before.env after.env)
    (hn : after.names = before.names) (hl : after.levels = before.levels)
    (hx : after.exprs = before.exprs) : ExactTablesRead after tables := by
  refine ⟨?_, ?_, ?_⟩
  · intro index id hi
    obtain ⟨source, hs, hr⟩ := ht.names index id (hn ▸ hi)
    exact ⟨source, hs, hr.mono he⟩
  · intro index id hi
    obtain ⟨source, hs, hr⟩ := ht.levels index id (hl ▸ hi)
    exact ⟨source, hs, hr.mono he.names he.levels⟩
  · intro index id hi
    obtain ⟨source, hs, hr⟩ := ht.exprs index id (hx ▸ hi)
    exact ⟨source, hs, hr.mono he⟩

/-- A successful index insertion returns either its inserted binding or an
unchanged binding. This direction also covers replacement of an old index. -/
theorem index_insert_binding {before after : parse.IndexMap} {ix index id}
    (hv : IndexValue ix index) (h : parse.IndexMap.insert before ix id = ok after)
    {n handle} (hi : IndexResolves after n handle) :
    (n = index ∧ handle = id) ∨ IndexResolves before n handle := by
  obtain ⟨query, hq, hg⟩ := hi
  rw [index_get_eq, index_insert_result h] at hg
  by_cases he : query = ix
  · subst query
    simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hg
    exact .inl ⟨index_value_functional hq hv, hg.symm⟩
  · exact .inr ⟨query, hq, by simpa [index_get_eq, he] using hg⟩

/-- Installing a name binding with the fixed source reading preserves the
entire exact input-table invariant. -/
theorem ExactTablesRead.add_name {before : parse.Input} {tables : RecordTables}
    {map ix index id source}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.names index = some source) (hr : CNameReads before.env id source)
    (hm : parse.IndexMap.insert before.names ix id = ok map) :
    ExactTablesRead {before with names := map} tables := by
  refine ⟨?_, ht.levels, ht.exprs⟩
  intro n handle hi
  rcases index_insert_binding hv hm hi with ⟨rfl, rfl⟩ | hi
  · exact ⟨source, hs, hr⟩
  · exact ht.names _ _ hi

/-- Installing an exact universe binding preserves every source-table reading. -/
theorem ExactTablesRead.add_level {before : parse.Input} {tables : RecordTables}
    {map ix index id source}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.levels index = some source)
    (hr : LevelReads before.env.name_keys before.t.u.levels id source)
    (hm : parse.IndexMap.insert before.levels ix id = ok map) :
    ExactTablesRead {before with levels := map} tables := by
  refine ⟨ht.names, ?_, ht.exprs⟩
  intro n handle hi
  rcases index_insert_binding hv hm hi with ⟨rfl, rfl⟩ | hi
  · exact ⟨source, hs, hr⟩
  · exact ht.levels _ _ hi

/-- Installing an exact expression binding preserves every source-table reading. -/
theorem ExactTablesRead.add_expr {before : parse.Input} {tables : RecordTables}
    {map ix index id source}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.exprs index = some source)
    (hr : ExprReads before.t before.env noLocals id source)
    (hm : parse.IndexMap.insert before.exprs ix id = ok map) :
    ExactTablesRead {before with exprs := map} tables := by
  refine ⟨ht.names, ht.levels, ?_⟩
  intro n handle hi
  rcases index_insert_binding hv hm hi with ⟨rfl, rfl⟩ | hi
  · exact ⟨source, hs, hr⟩
  · exact ht.exprs _ _ hi

/-- Successful name resolution reads exactly the fixed source name. -/
theorem ExactTablesRead.name_index {before : parse.Input} {tables : RecordTables}
    {ix index id source} (ht : ExactTablesRead before tables)
    (hv : IndexValue ix index) (hs : tables.names index = some source)
    (h : parse.Input.name_index before ix = ok (.Ok id)) : CNameReads before.env id source := by
  obtain ⟨value, he, hr⟩ := ht.names index id
    ⟨ix, hv, by simp [index_get_eq, (name_index_ok_iff before ix id).mp h]⟩
  cases Option.some.inj (he.symm.trans hs)
  exact hr

/-- Successful universe resolution reads exactly the fixed source universe. -/
theorem ExactTablesRead.level_index {before : parse.Input} {tables : RecordTables}
    {ix index id source} (ht : ExactTablesRead before tables)
    (hv : IndexValue ix index) (hs : tables.levels index = some source)
    (h : parse.Input.level_index before ix = ok (.Ok id)) :
    LevelReads before.env.name_keys before.t.u.levels id source := by
  obtain ⟨value, he, hr⟩ := ht.levels index id
    ⟨ix, hv, by simp [index_get_eq, (level_index_ok_iff before ix id).mp h]⟩
  cases Option.some.inj (he.symm.trans hs)
  exact hr

/-- Successful expression resolution reads exactly the fixed source expression. -/
theorem ExactTablesRead.expr_index {before : parse.Input} {tables : RecordTables}
    {ix index id source} (ht : ExactTablesRead before tables)
    (hv : IndexValue ix index) (hs : tables.exprs index = some source)
    (h : parse.Input.expr_index before ix = ok (.Ok id)) :
    ExprReads before.t before.env noLocals id source := by
  obtain ⟨value, he, hr⟩ := ht.exprs index id
    ⟨ix, hv, by simp [index_get_eq, (expr_index_ok_iff before ix id).mp h]⟩
  cases Option.some.inj (he.symm.trans hs)
  exact hr

/-- Successful syntax import retains the universe store exactly. -/
theorem import_node_universes {before after : term.Terms} {node id}
    (h : term.Terms.import_node before node = ok (id, after)) : after.u = before.u := by
  unfold term.Terms.import_node at h
  obtain ⟨⟨result, storage⟩, _, h⟩ := bind_eq_ok h
  dsimp! only at h
  cases result with
  | none => simp [core.option.Option.expect] at h
  | some index =>
    simp only [core.option.Option.expect, Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    rfl

/-- Importing a resolved node preserves its exact syntax regardless of hint
collisions, handle reuse or allocation capacity. -/
theorem exact_expr_import {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {node : expr_ast.Node} {source : ConLeche.Expr}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.exprs index = some source)
    (hr : Terms.NodeReads before.t before.env noLocals node source)
    (h : (do
      let (id, terms) ← term.Terms.import_node before.t node
      let map ← parse.IndexMap.insert before.exprs ix id
      ok (core.result.Result.Ok (E := error_ast.Error) (), {before with t := terms, exprs := map})) =
      ok (core.result.Result.Ok (), after)) :
    ExactTablesRead after tables ∧ ReadingExtends before.t after.t before.env after.env ∧
      after.t.u = before.t.u := by
  obtain ⟨⟨id, terms⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨map, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨he, hread⟩ := import_node_reads hr hi
  exact ⟨(ht.mono (after := {before with t := terms}) he rfl rfl rfl).add_expr hv hs hread hm,
    he, import_node_universes hi⟩

end Kernel.Proof.Native
