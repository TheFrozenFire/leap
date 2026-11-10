import Proof.Reader.ExprConstructors
import Proof.Reader.ExprRecords
import Proof.Terms.UniverseArgs

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A decoded universe argument resolves against the preceding record-order table. -/
def LevelIndexReads (tables : RecordTables) (ix : ingest.Index) (source : ConLeche.Level) : Prop :=
  ∃ index, IndexValue ix index ∧ tables.levels index = some source

/-- A resolved universe handle retains its source value under every valuation. -/
def SourceLevelReads (before : parse.Input) (id : U32) (source : ConLeche.Level) : Prop :=
  ∃ value, LevelReads before.env.name_keys before.t.u.levels id value ∧ LevelsAgree source value

/-- The constant-argument loop resolves every decoded index in order and preserves the reader state. -/
theorem expr_record_loop_reads (before : parse.Input) (tables : RecordTables)
    (ht : RecordTablesRead before tables) (storage : ArenaWF before.t.scope.nodes) :
    ∀ iter levels after result sources accum,
      List.Forall₂ (LevelIndexReads tables) (iter.slice.val.drop iter.i) sources →
      List.Forall₂ (SourceLevelReads before) levels.val accum →
      parse.Input.expr_record_loop iter before levels = ok (.inl (after, result)) →
      after = before ∧ List.Forall₂ (SourceLevelReads before) result.val (accum ++ sources) := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels after result sources accum hs ha h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    rw [List.drop_eq_getElem_cons hlt] at hs
    cases hs with
    | @cons ix source rest sources hsource htail =>
      obtain ⟨index, hv, hlookup⟩ := hsource
      obtain ⟨found, hl, h⟩ := bind_eq_ok h
      cases found with
      | Err error => simp at h
      | Ok id =>
        obtain ⟨original, value, horiginal, hr, he⟩ := level_index_reads ht hv hl
        have hsame := Option.some.inj (horiginal.symm.trans hlookup)
        subst original
        obtain ⟨next, hp, h⟩ := bind_eq_ok h
        have ha' : List.Forall₂ (SourceLevelReads before) next.val (accum ++ [source]) := by
          rw [Levels.vec_push_val hp]
          exact List.rel_append ha (.cons ⟨value, hr, he⟩ .nil)
        have hi := ih _ next after result _ _ htail ha' h
        exact ⟨hi.1, by simpa only [List.append_assoc, List.singleton_append] using hi.2⟩
  · next hge =>
    cases Result.ok_injective hn
    cases Result.ok_injective h
    rw [List.drop_eq_nil_iff.mpr (by simpa using hge)] at hs
    cases hs
    exact ⟨rfl, by simpa using ha⟩

/-- The universe-argument loop's early-exit branch always carries a reader error. -/
theorem expr_record_loop_no_success (before : parse.Input) : ∀ iter levels after,
    parse.Input.expr_record_loop iter before levels ≠ ok (.inr (.Ok (), after)) := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels after h
  dsimp only at h
  obtain ⟨⟨item, rest⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => simp at h
  | some ix =>
    obtain ⟨found, _, h⟩ := bind_eq_ok h
    cases found with
    | Err error => simp at h
    | Ok id =>
      obtain ⟨next, _, h⟩ := bind_eq_ok h
      exact ih rest next after h

/-- Pointwise source readings provide an ordered list of actual universes and their semantic agreements. -/
theorem source_levels_values {before ids sources}
    (h : List.Forall₂ (SourceLevelReads before) ids sources) :
    ∃ values, List.Forall₂ (LevelReads before.env.name_keys before.t.u.levels) ids values ∧
      List.Forall₂ LevelsAgree sources values := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hr _ ih =>
    obtain ⟨value, hv, ha⟩ := hr
    obtain ⟨values, hvs, has⟩ := ih
    exact ⟨value :: values, .cons hv hvs, .cons ha has⟩

/-- Constant records retain every decoded universe argument, including normalized universes, and preserve complete table coverage. -/
theorem const_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix nm : ingest.Index} {index nameIndex : Nat} {args : Slice ingest.Index}
    {sourceName : ConLeche.Name} {sources : List ConLeche.Level}
    (ht : RecordTablesRead before tables) (storage : ArenaWF before.t.scope.nodes) (hv : IndexValue ix index)
    (hf : tables.exprs index = none) (hn : IndexValue nm nameIndex)
    (hs : tables.names nameIndex = some sourceName)
    (hus : List.Forall₂ (LevelIndexReads tables) args.val sources)
    (h : parse.Input.expr_record before ix (.Const nm args) = ok (.Ok (), after)) :
    RecordTablesRead after {tables with exprs := fun k =>
      if k = index then (Option.some (ConLeche.Expr.const sourceName sources)) else tables.exprs k} := by
  unfold parse.Input.expr_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
  | false =>
    obtain ⟨result, hl, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok nameId =>
      obtain ⟨original, horiginal, parentName, hname, he⟩ := name_index_reads ht hn hl
      have hsame : original = sourceName := Option.some.inj (horiginal.symm.trans hs)
      subst original
      subst sourceName
      simp only [SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter, bind_ok] at h
      obtain ⟨out, ho, h⟩ := bind_eq_ok h
      cases out with
      | inr error =>
        cases Result.ok_injective h
        exact (expr_record_loop_no_success before _ _ _ ho).elim
      | inl pair =>
        obtain ⟨state, levels⟩ := pair
        obtain ⟨hstate, hlevels⟩ := expr_record_loop_reads before tables ht _ _ _ _ sources []
          (by simpa using hus) .nil ho
        subst state
        obtain ⟨values, hr, ha⟩ := source_levels_values hlevels
        obtain ⟨ua, hu, h⟩ := bind_eq_ok h
        have hua := Terms.universe_args_new hu
        apply expr_import_tables ht storage hv hf (.const hname (by simpa [hua] using hr))
          (.const (by simpa using ha)) h

end
end Kernel.Proof.Reader
