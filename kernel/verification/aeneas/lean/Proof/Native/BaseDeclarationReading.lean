import Proof.Reader.TableLookups
import Proof.Reader.NaturalAccessors
import Proof.Native.PackageTrace

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.Native

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Every successfully decoded export index has its exact mathematical value. -/
theorem indexValue_exists {value index}
    (decoded : ingest.index value = ok (.Ok index)) : ∃ n, Spec.IndexValue index n := by
  cases index with
  | Small n => exact ⟨n.val, .small⟩
  | Big n => exact ⟨n.val, .big rfl (Reader.index_big_overflow decoded)⟩

/-- Successful generic JSON name lookup resolves to a structurally readable
name in the complete reader tables, independently of source index size. -/
theorem input_name_readable {input : parse.Input} {tables : Spec.RecordTables} {value id}
    (ht : Spec.RecordTablesRead input tables)
    (h : parse.Input.name input value = ok (.Ok id)) :
    ∃ nm, Spec.CNameReads input.env id nm := by
  unfold parse.Input.name at h
  obtain ⟨status, hi, h⟩ := bind_eq_ok h
  cases status with
  | Err error => simp at h
  | Ok index =>
    obtain ⟨found, hf, h⟩ := bind_eq_ok h
    cases found with
    | none =>
      simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | some found =>
      simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else,
        Result.ok.injEq, core.result.Result.Ok.injEq] at h
      subst id
      obtain ⟨n, hn⟩ := indexValue_exists hi
      obtain ⟨nm, _, hr⟩ := ht.nameCoverage n found ⟨index, hn, hf⟩
      exact ⟨nm, hr⟩

/-- Successful generic JSON expression lookup reads the actual stored syntax;
the original source expression may differ only by universe normalization. -/
theorem input_expr_readable {input : parse.Input} {tables : Spec.RecordTables} {value id}
    (ht : Spec.RecordTablesRead input tables)
    (h : parse.Input.expr input value = ok (.Ok id)) :
    ∃ expression, Spec.ExprReads input.t input.env Spec.noLocals id expression := by
  unfold parse.Input.expr at h
  obtain ⟨status, hi, h⟩ := bind_eq_ok h
  cases status with
  | Err error => simp at h
  | Ok index =>
    obtain ⟨found, hf, h⟩ := bind_eq_ok h
    cases found with
    | none =>
      simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | some found =>
      simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else,
        Result.ok.injEq, core.result.Result.Ok.injEq] at h
      subst id
      obtain ⟨n, hn⟩ := indexValue_exists hi
      obtain ⟨_, expression, _, hr, _⟩ := ht.exprCoverage n found ⟨index, hn, hf⟩
      exact ⟨expression, hr⟩

/-- The generated name-list loop retains every successful parameter lookup
in order and can propagate only an error through its early-return branch. -/
theorem input_names_loop_readable {input : parse.Input} {tables : Spec.RecordTables}
    (ht : Spec.RecordTablesRead input tables) :
    ∀ iter names result, parse.Input.impl.names_loop iter input names = ok result →
      ∀ original, List.Forall₂ (Spec.CNameReads input.env) names.val original →
      match result with
      | .inl pair => ∃ ns, List.Forall₂ (Spec.CNameReads input.env) pair.1.val ns
      | .inr (.Ok _) => False
      | .inr (.Err _) => True := by
  partial_induct parse.Input.impl.names_loop
  intro loop ih iter names result h original hn
  dsimp only at h
  obtain ⟨⟨item, next⟩, hi, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; exact ⟨original, hn⟩
  | some value =>
    obtain ⟨status, hs, h⟩ := bind_eq_ok h
    cases status with
    | Err error => cases Result.ok_injective h; trivial
    | Ok id =>
      obtain ⟨nm, hr⟩ := input_name_readable ht hs
      obtain ⟨pushed, hp, h⟩ := bind_eq_ok h
      apply ih next pushed result h (original ++ [nm])
      rw [Levels.vec_push_val hp]
      exact List.rel_append hn (.cons hr .nil)

/-- A successful generated parameter list has a complete ordered structural
name reading, with no extra parser or mathematical-list hypothesis. -/
theorem input_names_readable {input : parse.Input} {tables : Spec.RecordTables} {value names}
    (ht : Spec.RecordTablesRead input tables)
    (h : parse.Input.impl.names input value = ok (.Ok names)) :
    ∃ ns, List.Forall₂ (Spec.CNameReads input.env) names.val ns := by
  unfold parse.Input.impl.names at h
  obtain ⟨status, he, h⟩ := bind_eq_ok h
  cases status with
  | Err error => simp at h
  | Ok iter =>
    obtain ⟨result, hl, h⟩ := bind_eq_ok h
    have hr := input_names_loop_readable ht iter _ result hl [] .nil
    cases result with
    | inl pair =>
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact hr
    | inr status =>
      cases status with
      | Err error => simp at h
      | Ok names => exact hr.elim

/-- Every successful native base declaration has an exact readable signature
in the parser snapshot: name, ordered universe binders and stored type. This
does not assert a meaning for a caller-supplied declaration kind. -/
theorem base_decl_signature_readable {input : parse.Input} {tables : Spec.RecordTables}
    {value kind decl} (ht : Spec.RecordTablesRead input tables)
    (h : parse.Input.base_decl input value kind = ok (.Ok decl)) :
    ∃ cv, Spec.ConstantValReads input.t input.env decl cv := by
  unfold parse.Input.base_decl at h
  package_decompose h
  all_goals
    obtain ⟨ns, hns⟩ := input_names_readable ht (by assumption)
    obtain ⟨nm, hnm⟩ := input_name_readable ht (by assumption)
    obtain ⟨expression, hexpr⟩ := input_expr_readable ht (by assumption)
    exact ⟨⟨nm, ns, expression⟩, hnm, hns, hexpr⟩

end
end Kernel.Proof.Native
