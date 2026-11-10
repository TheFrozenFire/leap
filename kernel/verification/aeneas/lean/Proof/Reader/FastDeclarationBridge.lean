import Proof.Reader.DeclarationSource
import Proof.Reader.DeclarationJson
import Proof.Reader.DeclarationHeight

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- A complete exact UTF-8 spelling supplies the declarative line reading. -/
theorem record_line_encoding {bytes : List U8} {chars : List Char} {j : RecordJson}
    (he : bytes = jsonUtf8 chars) (hj : JsonText chars j) : RecordLine bytes j := by
  refine ⟨String.ofList chars, ?_, by simpa only [String.toList_ofList] using hj⟩
  have hb : (⟨(bytes.map (fun b => UInt8.ofNat b.val)).toArray⟩ : ByteArray) =
      (String.ofList chars).toByteArray := by
    apply ByteArray.ext
    simp only [he, jsonUtf8_native, String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray]
  rw [hb]
  unfold String.fromUTF8?
  split
  · congr 1
  · next hn => exact (hn (String.ofList chars).isValidUTF8).elim

macro "declaration_prefix_step" h:ident acc:ident : tactic => `(tactic|
  first
  | (guard_cursor_call $h ingest.Exact.literal
     have step := bind_eq_ok $h
     clear $h
     obtain ⟨⟨found, cursor⟩, hr, $h⟩ := step
     cases found <;> first
     | (have he := (literal_result hr).2
        rw [he] at $h:ident)
     | (have henc := literal_ascii_encoding (h := hr) (by decide)
        replace $acc := CursorEncoding.trans $acc henc)))

macro "declaration_bridge_step" h:ident acc:ident pc:ident pj:ident pn:ident : tactic => `(tactic|
  first
  | (guard_cursor_call $h parse.Input.name_list
     have step := bind_eq_ok $h
     clear $h
     obtain ⟨⟨found, cursor⟩, hr, $h⟩ := step
     cases found <;> first
     | (obtain ⟨$pc, $pj, $pn, henc, hjson, hresolve, hread⟩ := name_list_source (by assumption) hr
        replace $acc := CursorEncoding.trans $acc henc)
     | skip)
  | declaration_source_step $h $acc)

open Lean Elab Tactic Meta in
/-- Name the original numeric spelling associated with a resolved source-table index. -/
elab "name_decimal_spelling" resolution:ident output:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId resolution))
  let args := ht.getAppArgs
  unless ht.isAppOfArity ``Eq 3 do throwError "expected a source-table equality"
  let index := args[1]!.getAppArgs.back!
  for decl in (← getLCtx) do
    let ty := decl.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let eqargs := ty.getAppArgs
    let lhs := eqargs[1]!
    let rhs := eqargs[2]!
    unless lhs.isAppOfArity ``RecordJson.nat 1 && rhs.isAppOfArity ``Option.some 2 do continue
    unless ← isDefEq rhs.getAppArgs.back! index do continue
    let number := lhs.getAppArgs[0]!
    unless number.isAppOfArity ``RecordJson.number 1 do continue
    let text := number.getAppArgs[0]!
    unless text.isFVar do continue
    replaceMainGoal [← (← getMainGoal).rename text.fvarId! output.getId]
    return
  throwError "no original decimal spelling for the resolved index"

open Lean Elab Tactic Meta in
/-- Name the generated regular hint height at the declaration boundary. -/
elab "name_regular_height" equality:ident output:ident : tactic => withMainContext do
  let ht ← inferType (mkFVar (← getFVarId equality))
  let args := ht.getAppArgs
  unless ht.isAppOfArity ``Eq 3 do throwError "expected a declaration equality"
  let decl := args[1]!
  unless decl.isAppOfArity ``env.Decl.mk 7 do throwError "expected a declaration constructor"
  let kind := decl.getAppArgs[3]!
  unless kind.isAppOfArity ``env.Kind.Definition 2 do throwError "expected a definition"
  let hint := kind.getAppArgs[1]!
  unless hint.isAppOfArity ``env.Hints.Regular 1 do throwError "expected a regular hint"
  let height := hint.getAppArgs[0]!
  replaceMainGoal [← (← getMainGoal).rename height.fvarId! output.getId]

open Lean Elab Tactic Meta in
/-- Name the decimal token whose value was preserved by the checked hint conversion. -/
elab "name_height_spelling" equality:ident output:ident : tactic => withMainContext do
  let ht ← whnf (← inferType (mkFVar (← getFVarId equality)))
  let args := ht.getAppArgs
  unless ht.isAppOfArity ``Eq 3 do throwError "expected a checked conversion equality, got {ht}"
  let index := args[2]!
  for decl in (← getLCtx) do
    let ty := decl.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let eqargs := ty.getAppArgs
    let lhs := eqargs[1]!
    let rhs := eqargs[2]!
    unless lhs.isAppOfArity ``RecordJson.nat 1 && rhs.isAppOfArity ``Option.some 2 do continue
    unless ← isDefEq rhs.getAppArgs.back! index do continue
    let number := lhs.getAppArgs[0]!
    unless number.isAppOfArity ``RecordJson.number 1 do continue
    let text := number.getAppArgs[0]!
    replaceMainGoal [← (← getMainGoal).rename text.fvarId! output.getId]
    return
  throwError "no decimal token for the checked regular hint"

/-- Exact fast declaration bytes resolve the same complete declaration as record-order interpretation. -/
theorem fastDeclarationBridge : FastDeclarationBridge := by
  intro before tables rest decl value theoremFlag len ht h
  have hlen := fastDeclarationLength before rest decl value theoremFlag len h
  have consumed : CursorEncoding ⟨rest, 0#usize⟩ ⟨rest, 0#usize⟩ [] := .refl _ (by simp)
  unfold parse.Input.fast_declaration at h
  simp only [ingest.Exact.new, lift, bind_ok] at h
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, core.option.Option.is_some, Option.isSome, reduceCtorEq, ↓reduceIte] at h
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | declaration_prefix_step h consumed)
  all_goals
    have step := bind_eq_ok h
    clear h
    obtain ⟨⟨alls, allCursor⟩, hall, h⟩ := step
    cases alls <;> try simp at h
  all_goals
    obtain ⟨allChars, allJs, allNames, allEnc, allJson, allResolve, allRead⟩ := name_list_source ht hall
    replace consumed := consumed.trans allEnc
    repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, core.option.Option.is_some, Option.isSome, reduceCtorEq, ↓reduceIte] at h
    | (simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h; done)
    | declaration_bridge_step h consumed paramChars paramJs paramNames)
  all_goals
    have hout := Option.some.inj (Result.ok_injective h)
    simp only [Prod.mk.injEq] at hout
    obtain ⟨hd, hvout, hflag, hlout⟩ := hout
    obtain ⟨sourceName, hsourceName, nameRead⟩ := name_next_reads (id := decl.name) ht (by rw [←hd]; assumption)
    obtain ⟨sourceType, actualType, hsourceType, typeRead, typeAgree⟩ :=
      expr_next_reads (id := decl.ty) ht (by rw [←hd]; assumption)
    obtain ⟨sourceValue, actualValue, hsourceValue, valueRead, valueAgree⟩ :=
      expr_next_reads (id := value) ht (by rw [←hvout]; assumption)
    name_decimal_spelling hsourceName nm
    name_decimal_spelling hsourceType ty
    name_decimal_spelling hsourceValue vl
    have nmJson : JsonText nm.toList (.number nm) := by assumption
    have tyJson : JsonText ty.toList (.number ty) := by assumption
    have vlJson : JsonText vl.toList (.number vl) := by assumption
    have nmResolve : (RecordJson.number nm).nat >>= tables.names = some sourceName := by
      change Option.bind _ _ = _
      exact Option.bind_eq_some_iff.mpr ⟨_, by assumption, hsourceName⟩
    have tyResolve : (RecordJson.number ty).nat >>= tables.exprs = some sourceType := by
      change Option.bind _ _ = _
      exact Option.bind_eq_some_iff.mpr ⟨_, by assumption, hsourceType⟩
    have vlResolve : (RecordJson.number vl).nat >>= tables.exprs = some sourceValue := by
      change Option.bind _ _ = _
      exact Option.bind_eq_some_iff.mpr ⟨_, by assumption, hsourceValue⟩
    have paramsRead : List.Forall₂ (CNameReads before.env) decl.params.val paramNames := by
      rw [← hd]
      assumption
    have allMap := name_resolutions_mapM allResolve
    have paramMap : paramJs.mapM (fun j => j.nat >>= tables.names) = some paramNames :=
      name_resolutions_mapM (by assumption)
  on_goal 4 =>
    let source : SourceDecl := ⟨sourceName, .theoremK, paramNames, sourceType, some sourceValue, allNames, false⟩
    have jobRead : JobReads before.t before.env ⟨decl, some value, theoremFlag⟩ source := by
      refine ⟨nameRead, paramsRead, ⟨actualType, typeRead, typeAgree⟩,
        ⟨actualValue, valueRead, valueAgree⟩, ?_, ?_, ?_, ?_, rfl, ?_, by simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag, source]⟩
      · exact hflag.symm
      · rw [←hd]; exact .theoremK
      · simp [←hd]
      · simp [←hd]
      · simp [←hd]
    let fields := theoremFields allChars paramChars allJs paramJs nm ty vl
    have fieldsJson := theorem_fields_json allJson (by assumption) nmJson tyJson vlJson
    have fieldsResolve := theorem_fields_resolve (allChars := allChars) (paramChars := paramChars)
      allMap paramMap nmResolve tyResolve vlResolve
    let j : RecordJson := .object [("thm", .object (fields.map (fun f => (f.1,f.2.2))))]
    have jJson := JsonText.singletonObject (JsonText.plainString "thm" (by decide)) fieldsJson
    refine ⟨j, source, ?_, ?_, jobRead⟩
    · apply record_line_encoding (chars := _ ) ?_ jJson
      have he := consumed.encoding
      change rest.val.slice 0 _ = _ at he
      have hp := line_end_position (by assumption)
      rw [hlout] at hp
      rw [← hp] at he
      have hf : rest.val.take len.val = Shell.firstLine rest.val := by
        rw [hlen]
        have hb : Shell.firstLine rest.val ++ rest.val.dropWhile (· ≠ Shell.newline) = rest.val :=
          List.takeWhile_append_dropWhile
        exact (congrArg (List.take (Shell.firstLine rest.val).length) hb.symm).trans (by simp)
      rw [←hf]
      simpa [fields, fieldsChars, fieldChars, theoremFields, List.slice, List.append_assoc,
        Array.to_slice, Array.make] using he
    · exact .declaration (by simp [j, RecordJson.exact]) (by rfl) fieldsResolve
  on_goal 3 =>
    let source : SourceDecl := ⟨sourceName, .definition .abbrev "safe", paramNames, sourceType, some sourceValue, allNames, false⟩
    have jobRead : JobReads before.t before.env ⟨decl, some value, theoremFlag⟩ source := by
      refine ⟨nameRead, paramsRead, ⟨actualType, typeRead, typeAgree⟩,
        ⟨actualValue, valueRead, valueAgree⟩, ?_, ?_, ?_, ?_, rfl, ?_, by simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag, source]⟩
      · exact hflag.symm
      · rw [←hd]; exact .definition
      · simp [←hd]
      · simp [←hd]
      · simp [←hd, hvout]
    let fields := definitionFields allChars paramChars "\"abbrev\"".toList allJs paramJs (.string "abbrev") nm ty vl
    have fieldsJson := definition_fields_json allJson (by assumption) (JsonText.plainString "abbrev" (by decide)) nmJson tyJson vlJson
    have fieldsResolve := definition_fields_resolve (allChars := allChars) (paramChars := paramChars) (hintChars := "\"abbrev\"".toList)
      allMap paramMap nmResolve tyResolve vlResolve (hh := .abbrev)
    let j : RecordJson := .object [("def", .object (fields.map (fun f => (f.1,f.2.2))))]
    have jJson := JsonText.singletonObject (JsonText.plainString "def" (by decide)) fieldsJson
    refine ⟨j, source, ?_, ?_, jobRead⟩
    · apply record_line_encoding (chars := _ ) ?_ jJson
      have he := consumed.encoding
      change rest.val.slice 0 _ = _ at he
      have hp := line_end_position (by assumption)
      rw [hlout] at hp
      rw [← hp] at he
      have hf : rest.val.take len.val = Shell.firstLine rest.val := by
        rw [hlen]
        have hb : Shell.firstLine rest.val ++ rest.val.dropWhile (· ≠ Shell.newline) = rest.val :=
          List.takeWhile_append_dropWhile
        exact (congrArg (List.take (Shell.firstLine rest.val).length) hb.symm).trans (by simp)
      rw [←hf]
      simpa [fields, fieldsChars, fieldChars, definitionFields, List.slice, List.append_assoc,
        Array.to_slice, Array.make] using he
    · exact .declaration (by simp [j, RecordJson.exact]) (by rfl) fieldsResolve
  on_goal 2 =>
    let source : SourceDecl := ⟨sourceName, .definition .opaque "safe", paramNames, sourceType, some sourceValue, allNames, false⟩
    have jobRead : JobReads before.t before.env ⟨decl, some value, theoremFlag⟩ source := by
      refine ⟨nameRead, paramsRead, ⟨actualType, typeRead, typeAgree⟩,
        ⟨actualValue, valueRead, valueAgree⟩, ?_, ?_, ?_, ?_, rfl, ?_, by simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag, source]⟩
      · exact hflag.symm
      · rw [←hd]; exact .definition
      · simp [←hd]
      · simp [←hd]
      · simp [←hd, hvout]
    let fields := definitionFields allChars paramChars "\"opaque\"".toList allJs paramJs (.string "opaque") nm ty vl
    have fieldsJson := definition_fields_json allJson (by assumption) (JsonText.plainString "opaque" (by decide)) nmJson tyJson vlJson
    have fieldsResolve := definition_fields_resolve (allChars := allChars) (paramChars := paramChars) (hintChars := "\"opaque\"".toList)
      allMap paramMap nmResolve tyResolve vlResolve (hh := .opaque)
    let j : RecordJson := .object [("def", .object (fields.map (fun f => (f.1,f.2.2))))]
    have jJson := JsonText.singletonObject (JsonText.plainString "def" (by decide)) fieldsJson
    refine ⟨j, source, ?_, ?_, jobRead⟩
    · apply record_line_encoding (chars := _ ) ?_ jJson
      have he := consumed.encoding
      change rest.val.slice 0 _ = _ at he
      have hp := line_end_position (by assumption)
      rw [hlout] at hp
      rw [← hp] at he
      have hf : rest.val.take len.val = Shell.firstLine rest.val := by
        rw [hlen]
        have hb : Shell.firstLine rest.val ++ rest.val.dropWhile (· ≠ Shell.newline) = rest.val :=
          List.takeWhile_append_dropWhile
        exact (congrArg (List.take (Shell.firstLine rest.val).length) hb.symm).trans (by simp)
      rw [←hf]
      simpa [fields, fieldsChars, fieldChars, definitionFields, List.slice, List.append_assoc,
        Array.to_slice, Array.make] using he
    · exact .declaration (by simp [j, RecordJson.exact]) (by rfl) fieldsResolve
  on_goal 1 =>
    name_regular_height hd height
    have heightValue := declaration_height_value (height := height) (by assumption) (by assumption)
    name_height_spelling heightValue heightText
    have heightNat : (RecordJson.number heightText).nat = some height.val := by
      rw [heightValue]
      assumption
    have heightTokenJson : JsonText heightText.toList (.number heightText) := by assumption
    have heightJson : JsonText ("{\"regular\":".toList ++ heightText.toList ++ ['}'])
        (.object [("regular", .number heightText)]) := by
      simpa [List.append_assoc] using
        JsonText.singletonObject (JsonText.plainString "regular" (by decide)) heightTokenJson
    let source : SourceDecl := ⟨sourceName, .definition (.regular height.val) "safe", paramNames, sourceType, some sourceValue, allNames, false⟩
    have jobRead : JobReads before.t before.env ⟨decl, some value, theoremFlag⟩ source := by
      refine ⟨nameRead, paramsRead, ⟨actualType, typeRead, typeAgree⟩,
        ⟨actualValue, valueRead, valueAgree⟩, ?_, ?_, ?_, ?_, rfl, ?_, by simp [SourceDecl.Safe, SourceDecl.unsafeFlag, SourceDecl.partialFlag, source]⟩
      · exact hflag.symm
      · rw [←hd]; exact .definition
      · simp [←hd]
      · simp [←hd]
      · simp [←hd, hvout]
    let fields := definitionFields allChars paramChars ("{\"regular\":".toList ++ heightText.toList ++ ['}']) allJs paramJs (.object [("regular", .number heightText)]) nm ty vl
    have fieldsJson := definition_fields_json allJson (by assumption) heightJson nmJson tyJson vlJson
    have fieldsResolve := definition_fields_resolve (allChars := allChars) (paramChars := paramChars) (hintChars := "{\"regular\":".toList ++ heightText.toList ++ ['}'])
      allMap paramMap nmResolve tyResolve vlResolve (hh := .regular heightNat)
    let j : RecordJson := .object [("def", .object (fields.map (fun f => (f.1,f.2.2))))]
    have jJson := JsonText.singletonObject (JsonText.plainString "def" (by decide)) fieldsJson
    refine ⟨j, source, ?_, ?_, jobRead⟩
    · apply record_line_encoding (chars := _ ) ?_ jJson
      have he := consumed.encoding
      change rest.val.slice 0 _ = _ at he
      have hp := line_end_position (by assumption)
      rw [hlout] at hp
      rw [← hp] at he
      have hf : rest.val.take len.val = Shell.firstLine rest.val := by
        rw [hlen]
        have hb : Shell.firstLine rest.val ++ rest.val.dropWhile (· ≠ Shell.newline) = rest.val :=
          List.takeWhile_append_dropWhile
        exact (congrArg (List.take (Shell.firstLine rest.val).length) hb.symm).trans (by simp)
      rw [←hf]
      simpa [fields, fieldsChars, fieldChars, definitionFields, List.slice, List.append_assoc,
        Array.to_slice, Array.make] using he
    · exact .declaration (by simp [j, RecordJson.exact]) (by rfl) fieldsResolve
end
end Kernel.Proof.Reader
