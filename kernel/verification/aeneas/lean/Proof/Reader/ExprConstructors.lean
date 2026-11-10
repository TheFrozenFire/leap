import Proof.Reader.ExprAllocation
import Proof.Reader.TableUpdates

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Decoded expression fields resolve against the preceding source tables, including binder names erased from mathematical expressions. -/
inductive ExprRecordReads (tables : RecordTables) : ingest.ExprRecord → ConLeche.Expr → Prop
  | bvar (index : U32) : ExprRecordReads tables (.BVar index) (.bvar index.val)
  | sort {arg index u} : IndexValue arg index → tables.levels index = some u →
      ExprRecordReads tables (.Sort arg) (.sort u)
  | app {f a fi ai F A} : IndexValue f fi → IndexValue a ai →
      tables.exprs fi = some F → tables.exprs ai = some A →
      ExprRecordReads tables (.App f a) (.app F A)
  | lam {nm d b ni di bi sourceName D B} : IndexValue nm ni → IndexValue d di → IndexValue b bi →
      tables.names ni = some sourceName → tables.exprs di = some D → tables.exprs bi = some B →
      ExprRecordReads tables (.Binder nm true d b) (.lam D B)
  | pi {nm d b ni di bi sourceName D B} : IndexValue nm ni → IndexValue d di → IndexValue b bi →
      tables.names ni = some sourceName → tables.exprs di = some D → tables.exprs bi = some B →
      ExprRecordReads tables (.Binder nm false d b) (.forallE D B)
  | letE {nm d v b ni di vi bi sourceName D V B} :
      IndexValue nm ni → IndexValue d di → IndexValue v vi → IndexValue b bi →
      tables.names ni = some sourceName → tables.exprs di = some D → tables.exprs vi = some V →
      tables.exprs bi = some B → ExprRecordReads tables (.Let nm d v b) (.letE D V B)
  | proj {nm arg ni ai sourceName A} (field : U32) : IndexValue nm ni → IndexValue arg ai →
      tables.names ni = some sourceName → tables.exprs ai = some A →
      ExprRecordReads tables (.Proj nm field arg) (.proj sourceName field.val A)
  | nat {number k} : NatReads number k → ExprRecordReads tables (.Nat number) (.lit (.natVal k))
  | str {bytes text} : StrReads bytes text → ExprRecordReads tables (.Str bytes) (.lit (.strVal text))

/-- UTF-8 decoding by the generated boxed-string conversion preserves the mathematical string. -/
theorem string_of_str_reads {bytes : Str} {text value : String}
    (hr : StrReads bytes text) (h : StdModel.stringOfStr bytes = ok value) : value = text := by
  unfold StdModel.stringOfStr at h
  change String.fromUTF8? (strBytes bytes) = some text at hr
  change (match String.fromUTF8? (strBytes bytes) with
    | some decoded => ok decoded | none => fail Error.panic) = ok value at h
  rw [hr] at h
  exact (Result.ok_injective h).symm

private theorem expr_record_insert {before : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {t : term.Terms} {id : U32}
    {map : parse.IndexMap} {source value : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.exprs index = none) (he : ReadingExtends before.t t before.env before.env)
    (hr : ExprReads t before.env noLocals id value) (ha : SyntaxAgrees source value)
    (hm : parse.IndexMap.insert before.exprs ix id = ok map) :
    RecordTablesRead {before with t, exprs := map}
      {tables with exprs := fun k => if k = index then some source else tables.exprs k} := by
  have habsent : indexLookup before.exprs ix = none := by
    cases hg : indexLookup before.exprs ix with
    | none => rfl
    | some handle =>
      obtain ⟨_, _, hs, _⟩ := ht.exprCoverage index handle
        ⟨ix, hv, by simp [index_get_eq, hg]⟩
      simp [hf] at hs
  have hbase := tables_read_mono (after := {before with t}) ht he rfl rfl rfl
  exact tables_read_add_expr hbase hf (index_insert_adds hv habsent hm) hr ha

/-- Committing a successfully imported expression extends precisely its source index and preserves every coverage field. -/
theorem expr_import_tables {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {node : expr_ast.Node} {source value : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (storage : ArenaWF before.t.scope.nodes) (hv : IndexValue ix index)
    (hf : tables.exprs index = none)
    (hr : Terms.NodeReads before.t before.env noLocals node value) (ha : SyntaxAgrees source value)
    (h : (do
      let (id, terms) ← term.Terms.import_node before.t node
      let map ← parse.IndexMap.insert before.exprs ix id
      ok (core.result.Result.Ok (E := error_ast.Error) (), {before with t := terms, exprs := map})) =
      ok (core.result.Result.Ok (), after)) :
    RecordTablesRead after
      {tables with exprs := fun k => if k = index then some source else tables.exprs k} := by
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨id, terms⟩, hi, h⟩ := step
  have step := bind_eq_ok h
  clear h
  obtain ⟨map, hm, h⟩ := step
  cases Result.ok_injective h
  obtain ⟨he, hread⟩ := import_node_reads storage hr hi
  exact expr_record_insert ht hv hf he hread ha hm

/-- Every resolved nonconstant constructor is committed with its original syntax, up to universe normalization. -/
theorem expr_constructor_tables {before after : parse.Input} {tables : RecordTables}
    {ix : ingest.Index} {index : Nat} {record : ingest.ExprRecord} {source : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (storage : ArenaWF before.t.scope.nodes) (hv : IndexValue ix index)
    (hf : tables.exprs index = none) (hr : ExprRecordReads tables record source)
    (h : parse.Input.expr_record before ix record = ok (.Ok (), after)) :
    RecordTablesRead after
      {tables with exprs := fun k => if k = index then some source else tables.exprs k} := by
  cases hr with
  | bvar index =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      exact expr_import_tables ht storage hv hf (.bound) (.bvar _) h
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
        exact expr_import_tables ht storage hv hf (.sort hreadU) (.sort hagreeU) h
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
          exact expr_import_tables ht storage hv hf (.app hreadFv hreadAv) (.app hagreeFv hagreeAv) h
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
            exact expr_import_tables ht storage hv hf (.lam hreadDv hreadBv) (.lam hagreeDv hagreeBv) h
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
            exact expr_import_tables ht storage hv hf (.pi hreadDv hreadBv) (.pi hagreeDv hagreeBv) h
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
              exact expr_import_tables ht storage hv hf (.letE hreadDv hreadVv hreadBv) (.letE hagreeDv hagreeVv hagreeBv) h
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
          exact expr_import_tables ht storage hv hf (.proj hname hreadAv) (.proj hagreeAv) h
  | @nat number k hp =>
    unfold parse.Input.expr_record at h
    have step := bind_eq_ok h
    clear h
    obtain ⟨duplicate, _, h⟩ := step
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      simp only [lift, bind_ok, alloc.sync.Arc.new] at h
      exact expr_import_tables ht storage hv hf (.nat hp) (.lit _) h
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
      exact expr_import_tables ht storage hv hf (.str) (.lit _) h

end
end Kernel.Proof.Reader
