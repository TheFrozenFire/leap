import Proof.Reader.BinderDecoderSource
import Proof.Reader.LiteralDecoderSource
import Proof.Reader.DeclarationHeight

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Error mapping preserves every successful checked integer conversion. -/
theorem u32_map_err_value {n : U64} {value : U32} {result : core.result.Result U32 core.num.error.TryFromIntError}
    {C E : Type} {mapper : core.ops.function.FnOnce C core.num.error.TryFromIntError E} {state : C}
    (converted : U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from n = ok result)
    (mapped : core.result.Result.map_err mapper result state = ok (.Ok value)) : value.val = n.val := by
  cases result with
  | Err error =>
    unfold core.result.Result.map_err at mapped
    obtain ⟨_, _, mapped⟩ := bind_eq_ok mapped
    cases Result.ok_injective mapped
  | Ok output =>
    cases core.result.Result.Ok.inj (Result.ok_injective mapped)
    exact declaration_height_value converted rfl

/-- A successful mapped result has exactly the same successful payload. -/
theorem map_err_success {A B E C : Type} {mapper : core.ops.function.FnOnce C B E}
    {result : core.result.Result A B} {state : C} {value : A}
    (mapped : core.result.Result.map_err mapper result state = ok (.Ok value)) : result = .Ok value := by
  cases result with
  | Ok output => exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective mapped))
  | Err error =>
    unfold core.result.Result.map_err at mapped
    obtain ⟨_, _, mapped⟩ := bind_eq_ok mapped
    cases Result.ok_injective mapped

/-- Successful expression decoding retains its selected source constructor and complete payload. -/
theorem expression_decoder_source {value fields record}
    (reading : JsonValueReads value (.object fields))
    (called : ingest.expression value = ok (.Ok record)) :
    ∃ tag part, (RecordJson.object fields).field tag = some part ∧ ExprRecordDecoded tag part record := by
  unfold ingest.expression at called
  repeat' dependency_step called
  all_goals try cases Result.ok_injective called
  all_goals first
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "bvar") (by rw [U32.max_eq]; decide)) (by assumption)
       have natural := as_u64_source partRead (by assumption)
       have converted := u32_map_err_value (by assumption) (by assumption)
       exact ⟨"bvar", part, partAt, .bvar (by rw [converted]; exact natural)⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "sort") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨number, numberAt, indexRead⟩ := index_reads partRead (by assumption)
       exact ⟨"sort", part, partAt, .sort ⟨number, numberAt, indexRead⟩⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "lam") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨inner, nm, domain, body, ni, di, bi, info, partEq, shape,
         nameAt, nameRead, domainAt, domainRead, bodyAt, bodyRead, infoAt, infoValid, recordEq⟩ :=
         binder_decoder_source partRead called
       subst record
       exact ⟨"lam", part, partAt, .binder (lambda := true) shape
         ⟨ni, nameAt, nameRead⟩ ⟨di, domainAt, domainRead⟩ ⟨bi, bodyAt, bodyRead⟩ infoAt infoValid⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "forallE") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨inner, nm, domain, body, ni, di, bi, info, partEq, shape,
         nameAt, nameRead, domainAt, domainRead, bodyAt, bodyRead, infoAt, infoValid, recordEq⟩ :=
         binder_decoder_source partRead called
       subst record
       exact ⟨"forallE", part, partAt, .binder (lambda := false) shape
         ⟨ni, nameAt, nameRead⟩ ⟨di, domainAt, domainRead⟩ ⟨bi, bodyAt, bodyRead⟩ infoAt infoValid⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "app") (by rw [U32.max_eq]; decide)) (by assumption)
       have preserved := exactly_value (by assumption)
       subst_vars
       obtain ⟨inner, firstNumber, rfl, firstAt, firstRead⟩ := index_field_source_object partRead
         (source_key_reads (key := "fn") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨_, shape⟩ := exactly_object_reads partRead
         (keys := (Array.make 2#usize [toStr "fn", toStr "arg"] (by decide)).to_slice)
         (texts := ["fn", "arg"])
         (by change List.Forall₂ StrReads [toStr "fn", toStr "arg"] ["fn", "arg"]
             exact .cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.nil)))
         (by decide) (by assumption)
       obtain ⟨number1, at1, read1⟩ := index_field_source partRead
         (source_key_reads (key := "arg") (by rw [U32.max_eq]; decide)) (by assumption)
       exact ⟨"app", .object inner, partAt, .app shape ⟨firstNumber, firstAt, firstRead⟩ ⟨number1, at1, read1⟩⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "mdata") (by rw [U32.max_eq]; decide)) (by assumption)
       have preserved := exactly_value (by assumption)
       subst_vars
       obtain ⟨inner, firstNumber, rfl, firstAt, firstRead⟩ := index_field_source_object partRead
         (source_key_reads (key := "expr") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨_, shape⟩ := exactly_object_reads partRead
         (keys := (Array.make 2#usize [toStr "expr", toStr "data"] (by decide)).to_slice)
         (texts := ["expr", "data"])
         (by change List.Forall₂ StrReads [toStr "expr", toStr "data"] ["expr", "data"]
             exact .cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.nil)))
         (by decide) (by assumption)
       exact ⟨"mdata", .object inner, partAt, .mdata shape ⟨firstNumber, firstAt, firstRead⟩⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "letE") (by rw [U32.max_eq]; decide)) (by assumption)
       have preserved := exactly_value (by assumption)
       subst_vars
       obtain ⟨inner, firstNumber, rfl, firstAt, firstRead⟩ := index_field_source_object partRead
         (source_key_reads (key := "name") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨_, shape⟩ := exactly_object_reads partRead
         (keys := (Array.make 5#usize [toStr "name", toStr "type", toStr "value", toStr "body", toStr "nondep"] (by decide)).to_slice)
         (texts := ["name", "type", "value", "body", "nondep"])
         (by change List.Forall₂ StrReads [toStr "name", toStr "type", toStr "value", toStr "body", toStr "nondep"] ["name", "type", "value", "body", "nondep"]
             exact .cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.nil))))))
         (by decide) (by assumption)
       obtain ⟨number1, at1, read1⟩ := index_field_source partRead
         (source_key_reads (key := "type") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨number2, at2, read2⟩ := index_field_source partRead
         (source_key_reads (key := "value") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨number3, at3, read3⟩ := index_field_source partRead
         (source_key_reads (key := "body") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨flagPart, flagAt, flagRead⟩ := field_object_reads partRead
         (source_key_reads (key := "nondep") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨flag, flagValue⟩ : ∃ flag, flagPart = .bool flag := by
         exact ⟨_, as_bool_reads_iff flagRead |>.mp (by assumption)⟩
       exact ⟨"letE", .object inner, partAt, .letE (flag := flag) shape ⟨firstNumber, firstAt, firstRead⟩
         ⟨number1, at1, read1⟩ ⟨number2, at2, read2⟩ ⟨number3, at3, read3⟩
         (by simp [RecordJson.flag, flagAt, flagValue, RecordJson.boolean])⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "proj") (by rw [U32.max_eq]; decide)) (by assumption)
       have preserved := exactly_value (by assumption)
       subst_vars
       obtain ⟨inner, firstNumber, rfl, firstAt, firstRead⟩ := index_field_source_object partRead
         (source_key_reads (key := "typeName") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨_, shape⟩ := exactly_object_reads partRead
         (keys := (Array.make 3#usize [toStr "typeName", toStr "idx", toStr "struct"] (by decide)).to_slice)
         (texts := ["typeName", "idx", "struct"])
         (by change List.Forall₂ StrReads [toStr "typeName", toStr "idx", toStr "struct"] ["typeName", "idx", "struct"]
             exact .cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.nil))))
         (by decide) (by assumption)
       obtain ⟨number1, at1, read1⟩ := index_field_source partRead
         (source_key_reads (key := "struct") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨fieldPart, fieldAt, fieldRead⟩ := field_object_reads partRead
         (source_key_reads (key := "idx") (by rw [U32.max_eq]; decide)) (by assumption)
       refine ⟨"proj", .object inner, partAt, .proj shape ⟨firstNumber, firstAt, firstRead⟩
         ?_ ⟨number1, at1, read1⟩⟩
       simp only [RecordJson.num, fieldAt]
       have natural := as_u64_source fieldRead (by assumption)
       have converted := u32_map_err_value (by assumption) (by assumption)
       rw [converted]
       exact natural)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "const") (by rw [U32.max_eq]; decide)) (by assumption)
       have preserved := exactly_value (by assumption)
       subst_vars
       obtain ⟨inner, arrayPart, rfl, arrayAt, arrayRead⟩ := field_source partRead
         (source_key_reads (key := "us") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨_, shape⟩ := exactly_object_reads partRead
         (keys := (Array.make 2#usize [toStr "name", toStr "us"] (by decide)).to_slice)
         (texts := ["name", "us"])
         (by change List.Forall₂ StrReads [toStr "name", toStr "us"] ["name", "us"]
             exact .cons (source_key_reads (by rw [U32.max_eq]; decide)) (.cons (source_key_reads (by rw [U32.max_eq]; decide)) (.nil)))
         (by decide) (by assumption)
       obtain ⟨sources, rfl, elementsRead⟩ := elements_source arrayRead (by assumption)
       have loopRead := expression_loop_source _ _ _ _ _ [] sources (by assumption) partRead elementsRead .nil
       dsimp only [ExpressionArraySource, List.nil_append] at loopRead
       first
       | exact ⟨"const", .object inner, partAt, .const shape loopRead.1 (by simp [arrayAt, RecordJson.elements]) loopRead.2⟩
       | (obtain ⟨error, impossible⟩ := loopRead; cases impossible))
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "strVal") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨text, rfl, cowRead⟩ := as_str_source partRead (by assumption)
       exact ⟨"strVal", .string text, partAt, .str (box_cow_reads cowRead (by assumption))⟩)
    | (obtain ⟨part, partAt, partRead⟩ := object_get_source reading
         (source_key_reads (key := "natVal") (by rw [U32.max_eq]; decide)) (by assumption)
       obtain ⟨text, rfl, cowRead⟩ := as_str_source partRead (by assumption)
       have bytesRead := cow_deref_reads cowRead (by assumption)
       have original := map_err_success (by assumption)
       subst_vars
       refine ⟨"natVal", .string text, partAt, ?_⟩
       exact literal_decimal_source_result bytesRead (by assumption) (by assumption) (by assumption) (by assumption))

end
end Kernel.Proof.Reader
