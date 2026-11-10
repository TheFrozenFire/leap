import Proof.Reader.DeclAccessSource
import Proof.Reader.ExpressionDecoderSource

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Missing generated object lookup certifies source-field absence. -/
theorem object_get_absent {value fields key text}
    (reading : JsonValueReads value (.object fields)) (keyRead : StrReads key text)
    (called : json.Value.get value key = ok none) : (RecordJson.object fields).field text = none := by
  have absent := get_object_reads reading keyRead called
  cases fieldAt : (RecordJson.object fields).field text with
  | none => rfl
  | some source => rw [fieldAt] at absent; exact absent.elim

/-- A decoded declaration signature retains exact source names, parameter order, type syntax and safety flags. -/
structure SignatureSourceReads (before : parse.Input) (decl : env.Decl) (source : SourceDecl) : Prop where
  nameRead : CNameReads before.env decl.name source.name
  params : List.Forall₂ (CNameReads before.env) decl.params.val source.params
  typeRead : ∃ expression, ExprReads before.t before.env noLocals decl.ty expression ∧ SyntaxAgrees source.type expression
  unsafeEq : decl.unsafe_ = source.isUnsafe
  partialEq : decl.partial = false

/-- Generated base-declaration parsing composes every source field into the complete original signature. -/
theorem base_decl_source {before tables value fields kind decl}
    (tablesRead : RecordTablesRead before tables) (reading : JsonValueReads value (.object fields))
    (called : parse.Input.base_decl before value kind = ok (.Ok decl))
    (sourceKind : SourceKind) (sourceValue : Option ConLeche.Expr) (allNames : List ConLeche.Name) :
    ∃ source, readSignature tables (.object fields) sourceKind sourceValue allNames = some source ∧
      SignatureSourceReads before decl source ∧ source.kind = sourceKind ∧ source.value = sourceValue ∧
      source.all = allNames ∧ decl.kind = kind := by
  unfold parse.Input.base_decl at called
  repeat' dependency_step called
  all_goals try cases Result.ok_injective called
  all_goals
    obtain ⟨paramsPart, paramsAt, paramsRead⟩ := field_object_reads reading
      (source_key_reads (key := "levelParams") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨raw, parameters, rfl, paramsResolved, parameterRead⟩ := names_source tablesRead paramsRead (by assumption)
    obtain ⟨namePart, nameAt, namePartRead⟩ := field_object_reads reading
      (source_key_reads (key := "name") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨nm, nameResolved, nameRead⟩ := name_source tablesRead namePartRead (by assumption)
    obtain ⟨typePart, typeAt, typePartRead⟩ := field_object_reads reading
      (source_key_reads (key := "type") (by rw [U32.max_eq]; decide)) (by assumption)
    obtain ⟨type, typeValue, typeResolved, typeRead, typeAgreement⟩ := expr_source tablesRead typePartRead (by assumption)
    have sourceName : tables.name (.object fields) "name" = some nm := by
      simpa only [RecordTables.name, RecordJson.num, nameAt, Option.bind_eq_bind', Option.bind_some] using nameResolved
    have sourceParams : tables.nameList (.object fields) "levelParams" = some parameters := by
      simpa only [RecordTables.nameList, paramsAt, Option.bind_some, Option.bind_eq_bind', RecordJson.elements, Option.bind_some] using paramsResolved
    have sourceType : tables.expr (.object fields) "type" = some type := by
      simpa only [RecordTables.expr, RecordJson.num, typeAt, Option.bind_eq_bind', Option.bind_some] using typeResolved
  all_goals first
    | (have absent := object_get_absent reading
         (source_key_reads (key := "isUnsafe") (by rw [U32.max_eq]; decide)) (by assumption)
       exact ⟨⟨nm, sourceKind, parameters, type, sourceValue, allNames, false⟩,
         by simp [readSignature, sourceName, sourceParams, sourceType, absent],
         ⟨nameRead, parameterRead, ⟨typeValue, typeRead, typeAgreement⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨flagPart, flagAt, flagRead⟩ := object_get_source reading
         (source_key_reads (key := "isUnsafe") (by rw [U32.max_eq]; decide)) (by assumption)
       have original := map_err_success (by assumption)
       subst_vars
       obtain ⟨flag, flagValue⟩ : ∃ flag, flagPart = .bool flag :=
         ⟨_, as_bool_reads_iff flagRead |>.mp (by assumption)⟩
       exact ⟨⟨nm, sourceKind, parameters, type, sourceValue, allNames, flag⟩,
         by simp [readSignature, sourceName, sourceParams, sourceType, flagAt, flagValue, RecordJson.boolean],
         ⟨nameRead, parameterRead, ⟨typeValue, typeRead, typeAgreement⟩,
           by apply RecordJson.bool.inj; exact ((as_bool_reads_iff flagRead).mp (by assumption)).symm.trans flagValue,
           rfl⟩, rfl, rfl, rfl, rfl⟩)

/-- A successful signature read has an object source, as witnessed by its required parameter field. -/
theorem base_decl_source_object {before value source kind decl}
    (reading : JsonValueReads value source)
    (called : parse.Input.base_decl before value kind = ok (.Ok decl)) :
    ∃ fields, source = .object fields := by
  unfold parse.Input.base_decl at called
  obtain ⟨result, accessed, called⟩ := bind_eq_ok called
  cases result with
  | Err error => cases Result.ok_injective called
  | Ok child =>
    obtain ⟨fields, part, shape, _, _⟩ := field_source reading
      (source_key_reads (key := "levelParams") (by rw [U32.max_eq]; decide)) accessed
    exact ⟨fields, shape⟩

end
end Kernel.Proof.Reader
