import Proof.Native.ExactExprRecords
import Proof.Reader.RecordResolution

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native
open Spec Reader
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The constant-argument loop resolves every decoded index in order and preserves the reader state. -/
theorem exact_expr_record_loop (before : parse.Input) (tables : RecordTables)
    (ht : ExactTablesRead before tables) :
    ∀ iter levels after result sources accum,
      List.Forall₂ (LevelIndexReads tables) (iter.slice.val.drop iter.i) sources →
      List.Forall₂ (LevelReads before.env.name_keys before.t.u.levels) levels.val accum →
      parse.Input.expr_record_loop iter before levels = ok (.inl (after, result)) →
      after = before ∧ List.Forall₂ (LevelReads before.env.name_keys before.t.u.levels) result.val (accum ++ sources) := by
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
        have hr := ht.level_index hv hlookup hl
        obtain ⟨next, hp, h⟩ := bind_eq_ok h
        have ha' : List.Forall₂ (LevelReads before.env.name_keys before.t.u.levels) next.val (accum ++ [source]) := by
          rw [Levels.vec_push_val hp]
          exact List.rel_append ha (.cons hr .nil)
        have hi := ih _ next after result _ _ htail ha' h
        exact ⟨hi.1, by simpa only [List.append_assoc, List.singleton_append] using hi.2⟩
  · next hge =>
    cases Result.ok_injective hn
    cases Result.ok_injective h
    rw [List.drop_eq_nil_iff.mpr (by simpa using hge)] at hs
    cases hs
    exact ⟨rfl, by simpa using ha⟩


/-- Constant records retain the exact structural reading of every decoded universe argument. -/
theorem exact_const_record {before after : parse.Input} {tables : RecordTables}
    {ix nm : ingest.Index} {index nameIndex : Nat} {args : Slice ingest.Index}
    {sourceName : ConLeche.Name} {sources : List ConLeche.Level}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.exprs index = some (.const sourceName sources)) (hn : IndexValue nm nameIndex)
    (hs : tables.names nameIndex = some sourceName)
    (hus : List.Forall₂ (LevelIndexReads tables) args.val sources)
    (h : parse.Input.expr_record before ix (.Const nm args) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧ ReadingExtends before.t after.t before.env after.env ∧
      after.t.u = before.t.u := by
  unfold parse.Input.expr_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
  | false =>
    obtain ⟨result, hl, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok nameId =>
      obtain ⟨parentName, hname, rfl⟩ := ht.name_index hn hs hl
      simp only [SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        core.slice.Slice.iter, bind_ok] at h
      obtain ⟨out, ho, h⟩ := bind_eq_ok h
      cases out with
      | inr error =>
        cases Result.ok_injective h
        exact (expr_record_loop_no_success before _ _ _ ho).elim
      | inl pair =>
        obtain ⟨state, levels⟩ := pair
        obtain ⟨hstate, hlevels⟩ := exact_expr_record_loop before tables ht _ _ _ _ sources []
          (by simpa using hus) .nil ho
        subst state
        obtain ⟨ua, hu, h⟩ := bind_eq_ok h
        have hua := Terms.universe_args_new hu
        apply exact_expr_import ht hv hf (.const hname (by simpa [hua] using hlevels)) h

/-- Erasing source metadata retains the exact earlier expression reading. -/
theorem exact_mdata_record {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {source : ConLeche.Expr}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.exprs index = some source) (ha : IndexValue arg argIndex)
    (hs : tables.exprs argIndex = some source)
    (h : parse.Input.expr_record before ix (.MData arg) = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧ ReadingExtends before.t after.t before.env after.env ∧
      after.t.u = before.t.u := by
  unfold parse.Input.expr_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
  | false =>
    obtain ⟨result, hlookup, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok id =>
      have hr := ht.expr_index ha hs hlookup
      obtain ⟨map, hmap, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨ht.add_expr hv hf hr hmap, ⟨.refl _, .refl _, .refl _⟩, rfl⟩

/-- Every resolved expression record preserves its complete exact fixed table,
including constant argument lists and erased metadata. -/
theorem exact_expr_record {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {record : ingest.ExprRecord} {source : ConLeche.Expr}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hs : tables.exprs index = some source) (hr : DecodedExprReads tables record source)
    (h : parse.Input.expr_record before ix record = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧ ReadingExtends before.t after.t before.env after.env ∧
      after.t.u = before.t.u := by
  cases hr with
  | constructor hr => exact exact_expr_constructor ht hv hs hr h
  | const hn hn' hu => exact exact_const_record ht hv hs hn hn' hu h
  | mdata ha ha' => exact exact_mdata_record ht hv hs ha ha' h

end
end Kernel.Proof.Native
