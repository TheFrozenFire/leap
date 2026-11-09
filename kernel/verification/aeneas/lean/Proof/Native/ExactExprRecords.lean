import Proof.Native.ExactTables
import Proof.Reader.ExprConstructors

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native
open Spec Reader
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Every resolved nonconstant constructor is committed with its exact fixed syntax. Source universe operands retain their structural reading. -/
theorem exact_expr_constructor {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {record : ingest.ExprRecord} {source : ConLeche.Expr}
    (ht : ExactTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.exprs index = some source) (hr : ExprRecordReads tables record source)
    (h : parse.Input.expr_record before ix record = ok (.Ok (), after)) :
    ExactTablesRead after tables ∧ ReadingExtends before.t after.t before.env after.env ∧
      after.t.u = before.t.u := by
  cases hr with
  | bvar index =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      exact exact_expr_import ht hv hf .bound h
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
        have hreadU := ht.level_index ha hs hl
        exact exact_expr_import ht hv hf (.sort hreadU) h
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
        have hreadFv := ht.expr_index hfi hF hl
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok aId =>
          have hreadAv := ht.expr_index hai hA hl
          exact exact_expr_import ht hv hf (.app hreadFv hreadAv) h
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
          have hreadDv := ht.expr_index hd hsD hl
          have step := bind_eq_ok h
          clear h
          obtain ⟨result, hl, h⟩ := step
          cases result with
          | Err error => simp at h
          | Ok bId =>
            have hreadBv := ht.expr_index hb hsB hl
            exact exact_expr_import ht hv hf (.lam hreadDv hreadBv) h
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
          have hreadDv := ht.expr_index hd hsD hl
          have step := bind_eq_ok h
          clear h
          obtain ⟨result, hl, h⟩ := step
          cases result with
          | Err error => simp at h
          | Ok bId =>
            have hreadBv := ht.expr_index hb hsB hl
            exact exact_expr_import ht hv hf (.pi hreadDv hreadBv) h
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
          have hreadDv := ht.expr_index hd hsD hl
          have step := bind_eq_ok h
          clear h
          obtain ⟨result, hl, h⟩ := step
          cases result with
          | Err error => simp at h
          | Ok vId =>
            have hreadVv := ht.expr_index hvb hsV hl
            have step := bind_eq_ok h
            clear h
            obtain ⟨result, hl, h⟩ := step
            cases result with
            | Err error => simp at h
            | Ok bId =>
              have hreadBv := ht.expr_index hb hsB hl
              exact exact_expr_import ht hv hf (.letE hreadDv hreadVv hreadBv) h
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
        obtain ⟨parentName, hname, rfl⟩ := ht.name_index hn hsN hl
        have step := bind_eq_ok h
        clear h
        obtain ⟨result, hl, h⟩ := step
        cases result with
        | Err error => simp at h
        | Ok aId =>
          have hreadAv := ht.expr_index ha hsA hl
          exact exact_expr_import ht hv hf (.proj hname hreadAv) h
  | @nat number k hp =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      simp only [lift, bind_ok, alloc.sync.Arc.new] at h
      exact exact_expr_import ht hv hf (.nat hp) h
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
      exact exact_expr_import ht hv hf .str h

end
end Kernel.Proof.Native
