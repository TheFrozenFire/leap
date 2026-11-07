import Proof.Reader.TableUpdates

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Metadata expression records retain the resolved earlier expression at its actual handle and preserve every table's coverage. -/
theorem mdata_record_tables {before after : parse.Input} {tables : RecordTables}
    {ix arg : ingest.Index} {index argIndex : Nat} {source : ConLeche.Expr}
    (ht : RecordTablesRead before tables) (hv : IndexValue ix index)
    (hf : tables.exprs index = none) (ha : IndexValue arg argIndex)
    (hs : tables.exprs argIndex = some source)
    (h : parse.Input.expr_record before ix (.MData arg) = ok (.Ok (), after)) :
    RecordTablesRead after
      { tables with exprs := fun k => if k = index then some source else tables.exprs k } := by
  unfold parse.Input.expr_record at h
  obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
  cases duplicate with
  | true =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    obtain ⟨result, hlookup, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok id =>
      obtain ⟨expr, value, hsource, hread, hagree⟩ := expr_index_reads ht ha hlookup
      have he : expr = source := Option.some.inj (hsource.symm.trans hs)
      subst expr
      obtain ⟨map, hmap, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have habsent : indexLookup before.exprs ix = none := by
        cases hg : indexLookup before.exprs ix with
        | none => rfl
        | some handle =>
          have hi : IndexResolves before.exprs index handle :=
            ⟨ix, hv, by simp [index_get_eq, hg]⟩
          obtain ⟨u, _, hu, _⟩ := ht.exprCoverage _ _ hi
          simp [hf] at hu
      exact tables_read_add_expr ht hf (index_insert_adds hv habsent hmap) hread hagree

end

end Kernel.Proof.Reader
