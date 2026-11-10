import Proof.Reader.TermReachability
import Proof.Reader.RecordResolution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Reader

open Terms

noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Importing a readable node retains executable term-store reachability. -/
theorem expr_import_reachable {before after : parse.Input} {ix node value}
    (reachable : StoreReachable before.env noLocals before.t)
    (reading : Terms.NodeReads before.t before.env noLocals node value)
    (called : (do
      let (id, terms) ← term.Terms.import_node before.t node
      let map ← parse.IndexMap.insert before.exprs ix id
      ok (core.result.Result.Ok (E := error_ast.Error) (), {before with t := terms, exprs := map})) =
      ok (core.result.Result.Ok (), after)) : StoreReachable after.env noLocals after.t := by
  obtain ⟨⟨_, terms⟩, built, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  cases Result.ok_injective called
  exact .import_node reachable reading built

/-- Every resolved nonconstant source constructor preserves reachable term storage. -/
theorem expr_constructor_reachable {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {record : ingest.ExprRecord} {source : ConLeche.Expr}
    (ht : RecordTablesRead before tables)
    (reachable : StoreReachable before.env noLocals before.t)
    (hr : ExprRecordReads tables record source)
    (h : parse.Input.expr_record before ix record = ok (.Ok (), after)) :
    StoreReachable after.env noLocals after.t := by
  cases hr with
  | bvar index =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      exact expr_import_reachable reachable (.bound) h
  | @sort arg ai u ha hs =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨result, hl, h⟩ := step
      cases result with
      | Err error => simp at h
      | Ok level =>
        obtain ⟨original, U, hsource, hreadU, hagreeU⟩ := level_index_reads ht ha hl
        have he : original = _ := Option.some.inj (hsource.symm.trans hs)
        subst original
        exact expr_import_reachable reachable (.sort hreadU) h
  | @app f a fi ai F A hfi hai hF hA =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨result, hl, h⟩ := step
      cases result with
      | Err error => simp at h
      | Ok fId =>
        obtain ⟨original, Fv, hsource, hreadFv, hagreeFv⟩ := expr_index_reads ht hfi hl
        have he : original = _ := Option.some.inj (hsource.symm.trans hF)
        subst original
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok aId =>
          obtain ⟨original, Av, hsource, hreadAv, hagreeAv⟩ := expr_index_reads ht hai hl
          have he : original = _ := Option.some.inj (hsource.symm.trans hA)
          subst original
          exact expr_import_reachable reachable (.app hreadFv hreadAv) h
  | @lam nm d b ni di bi nmSource D B hn hd hb hsN hsD hsB =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨result, hl, h⟩ := step
      cases result with
      | Err error => simp at h
      | Ok nameId =>
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok dId =>
          obtain ⟨original, Dv, hsource, hreadDv, hagreeDv⟩ := expr_index_reads ht hd hl
          have he : original = _ := Option.some.inj (hsource.symm.trans hsD)
          subst original
          have step := bind_eq_ok h
          clear h
          obtain ⟨result, hl, h⟩ := step
          cases result with
          | Err error => simp at h
          | Ok bId =>
            obtain ⟨original, Bv, hsource, hreadBv, hagreeBv⟩ := expr_index_reads ht hb hl
            have he : original = _ := Option.some.inj (hsource.symm.trans hsB)
            subst original
            exact expr_import_reachable reachable (.lam hreadDv hreadBv) h
  | @pi nm d b ni di bi nmSource D B hn hd hb hsN hsD hsB =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨result, hl, h⟩ := step
      cases result with
      | Err error => simp at h
      | Ok nameId =>
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok dId =>
          obtain ⟨original, Dv, hsource, hreadDv, hagreeDv⟩ := expr_index_reads ht hd hl
          have he : original = _ := Option.some.inj (hsource.symm.trans hsD)
          subst original
          have step := bind_eq_ok h
          clear h
          obtain ⟨result, hl, h⟩ := step
          cases result with
          | Err error => simp at h
          | Ok bId =>
            obtain ⟨original, Bv, hsource, hreadBv, hagreeBv⟩ := expr_index_reads ht hb hl
            have he : original = _ := Option.some.inj (hsource.symm.trans hsB)
            subst original
            exact expr_import_reachable reachable (.pi hreadDv hreadBv) h
  | @letE nm d v b ni di vi bi nmSource D V B hn hd hvb hb hsN hsD hsV hsB =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨result, hl, h⟩ := step
      cases result with
      | Err error => simp at h
      | Ok nameId =>
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok dId =>
          obtain ⟨original, Dv, hsource, hreadDv, hagreeDv⟩ := expr_index_reads ht hd hl
          have he : original = _ := Option.some.inj (hsource.symm.trans hsD)
          subst original
          have step := bind_eq_ok h
          clear h
          obtain ⟨result, hl, h⟩ := step
          cases result with
          | Err error => simp at h
          | Ok vId =>
            obtain ⟨original, Vv, hsource, hreadVv, hagreeVv⟩ := expr_index_reads ht hvb hl
            have he : original = _ := Option.some.inj (hsource.symm.trans hsV)
            subst original
            have step := bind_eq_ok h
            clear h
            obtain ⟨result, hl, h⟩ := step
            cases result with
            | Err error => simp at h
            | Ok bId =>
              obtain ⟨original, Bv, hsource, hreadBv, hagreeBv⟩ := expr_index_reads ht hb hl
              have he : original = _ := Option.some.inj (hsource.symm.trans hsB)
              subst original
              exact expr_import_reachable reachable (.letE hreadDv hreadVv hreadBv) h
  | @proj nm arg ni ai nmSource A field hn ha hsN hsA =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      have step := bind_eq_ok h
      clear h
      obtain ⟨result, hl, h⟩ := step
      cases result with
      | Err error => simp at h
      | Ok nameId =>
        obtain ⟨original, hsource, parentName, hname, he⟩ := name_index_reads ht hn hl
        have hnSource : original = nmSource := Option.some.inj (hsource.symm.trans hsN)
        subst original
        subst nmSource
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok aId =>
          obtain ⟨original, Av, hsource, hreadAv, hagreeAv⟩ := expr_index_reads ht ha hl
          have he : original = _ := Option.some.inj (hsource.symm.trans hsA)
          subst original
          exact expr_import_reachable reachable (.proj hname hreadAv) h
  | @nat number k hp =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      simp only [lift, bind_ok, alloc.sync.Arc.new] at h
      exact expr_import_reachable reachable (.nat hp) h
  | @str bytes text hp =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      simp only [core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromBoxStr,
        alloc.string.String.Insts.CoreConvertFromBoxStr.from] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨value, hc, h⟩ := step
      have he := string_of_str_reads hp hc
      subst value
      simp only [lift, bind_ok, alloc.sync.Arc.new] at h
      exact expr_import_reachable reachable (.str) h


/-- Resolving a constant's entire universe list preserves reachable term storage. -/
theorem const_record_reachable {before after : parse.Input} {tables : RecordTables}
    {ix nm : ingest.Index} {nameIndex : Nat} {args : Slice ingest.Index}
    {sourceName : ConLeche.Name} {sources : List ConLeche.Level}
    (ht : RecordTablesRead before tables)
    (reachable : StoreReachable before.env noLocals before.t)
    (hn : IndexValue nm nameIndex) (hs : tables.names nameIndex = some sourceName)
    (hus : List.Forall₂ (LevelIndexReads tables) args.val sources)
    (h : parse.Input.expr_record before ix (.Const nm args) = ok (.Ok (), after)) :
    StoreReachable after.env noLocals after.t := by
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
        exact expr_import_reachable reachable (.const hname (by simpa [hua] using hr)) h


/-- Metadata erasure changes only the expression-index map. -/
theorem mdata_record_reachable {before after : parse.Input} {ix arg}
    (reachable : StoreReachable before.env noLocals before.t)
    (called : parse.Input.expr_record before ix (.MData arg) = ok (.Ok (), after)) :
    StoreReachable after.env noLocals after.t := by
  unfold parse.Input.expr_record at called
  repeat' dependency_step called
  all_goals cases Result.ok_injective called
  exact reachable

/-- Every successfully resolved source expression preserves the complete reachable term-store invariant. -/
theorem expr_record_reachable {before after : parse.Input} {tables : RecordTables} {ix record source}
    (readings : RecordTablesRead before tables)
    (reachable : StoreReachable before.env noLocals before.t)
    (sourceRead : DecodedExprReads tables record source)
    (called : parse.Input.expr_record before ix record = ok (.Ok (), after)) :
    StoreReachable after.env noLocals after.t := by
  cases sourceRead with
  | constructor source => exact expr_constructor_reachable readings reachable source called
  | const nameRead nameAt levels => exact const_record_reachable readings reachable nameRead nameAt levels called
  | mdata _ _ => exact mdata_record_reachable reachable called

end
end Kernel.Proof.Reader
