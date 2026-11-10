import Proof.Reader.LevelRecords
import Proof.Reader.ExprConstants

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- The decoded universe constructor retains the mathematical JSON indices. The caller supplies this decoder contract. -/
inductive LevelRecordDecoded : String → RecordJson → ingest.LevelRecord → Prop
  | succ {part ix index} : part.nat = some index → IndexValue ix index →
      LevelRecordDecoded "succ" part (.Succ ix)
  | param {part ix index} : part.nat = some index → IndexValue ix index →
      LevelRecordDecoded "param" part (.Param ix)
  | max {part a b ai bi av bv} : part.elements = some [av, bv] →
      av.nat = some ai → bv.nat = some bi → IndexValue a ai → IndexValue b bi →
      LevelRecordDecoded "max" part (.Max a b)
  | imax {part a b ai bi av bv} : part.elements = some [av, bv] →
      av.nat = some ai → bv.nat = some bi → IndexValue a ai → IndexValue b bi →
      LevelRecordDecoded "imax" part (.IMax a b)

/-- Record-order universe resolution supplies all decoded argument premises. -/
theorem level_record_resolves {tables tag part record source}
    (hd : LevelRecordDecoded tag part record)
    (hr : readRecordLevel tables tag part = some source) : LevelRecordReads tables record source := by
  cases hd with
  | succ hp hv =>
    simp [readRecordLevel, hp, Option.bind_eq_some_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact .succ hv hu
  | param hp hv =>
    simp [readRecordLevel, hp, Option.bind_eq_some_iff] at hr
    obtain ⟨n, hn, rfl⟩ := hr
    exact .param hv hn
  | max hp ha hb hva hvb =>
    simp [readRecordLevel, hp, ha, hb, Option.bind_eq_some_iff] at hr
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    exact .max hva hvb hu hv
  | imax hp ha hb hva hvb =>
    simp [readRecordLevel, hp, ha, hb, Option.bind_eq_some_iff] at hr
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    exact .imax hva hvb hu hv

/-- Successful decoded universe records implement the declarative record-order update. Freshness and argument resolution are discharged by the source record, with only decoded index agreement supplied by the caller. -/
theorem level_record_order_tables {before after : parse.Input} {tables : RecordTables}
    {j part : RecordJson} {tag : String} {ix : ingest.Index} {record : ingest.LevelRecord}
    {index : Nat} {source : ConLeche.Level}
    (ht : RecordTablesRead before tables) (hw : Levels.UniversesWF before.env.name_keys before.t.u)
    (hv : IndexValue ix index) (hf : tables.levels index = none)
    (hd : LevelRecordDecoded tag part record)
    (hj : j.exact ["il", tag] = some ()) (hi : j.num "il" = some index)
    (hp : j.field tag = some part) (hr : readRecordLevel tables tag part = some source)
    (h : parse.Input.level_record before ix record = ok (.Ok (), after)) :
    ∃ next, RecordStep tables j next none ∧ RecordTablesRead after next ∧
      Levels.UniversesWF after.env.name_keys after.t.u := by
  obtain ⟨hread, hw'⟩ := level_record_tables ht hw hv hf (level_record_resolves hd hr) h
  exact ⟨_, .level hj hi hp hf hr, hread, hw'⟩

/-- Complete decoded expression resolution, including constant universe lists and erased metadata. -/
inductive DecodedExprReads (tables : RecordTables) : ingest.ExprRecord → ConLeche.Expr → Prop
  | constructor {record source} : ExprRecordReads tables record source → DecodedExprReads tables record source
  | const {nm args index sourceName sources} : IndexValue nm index → tables.names index = some sourceName →
      List.Forall₂ (LevelIndexReads tables) args.val sources →
      DecodedExprReads tables (.Const nm args) (.const sourceName sources)
  | mdata {arg index source} : IndexValue arg index → tables.exprs index = some source →
      DecodedExprReads tables (.MData arg) source

/-- Every decoded expression constructor preserves complete coverage and adds precisely its resolved source expression. -/
theorem expr_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {record : ingest.ExprRecord} {source : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (storage : ArenaWF before.t.scope.nodes) (hv : IndexValue ix index)
    (hf : tables.exprs index = none) (hr : DecodedExprReads tables record source)
    (h : parse.Input.expr_record before ix record = ok (.Ok (), after)) :
    RecordTablesRead after
      {tables with exprs := fun k => if k = index then some source else tables.exprs k} := by
  cases hr with
  | constructor hr => exact expr_constructor_tables ht storage hv hf hr h
  | const hn hs hu => exact const_record_tables ht storage hv hf hn hs hu h
  | mdata ha hs => exact mdata_record_tables ht hv hf ha hs h

end
end Kernel.Proof.Reader
