import Proof.Native.ExactTables
import Proof.Native.FixedInitial

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native
open Spec Reader
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- A concrete JSON source index resolves to its exact fixed structural nm.
The decoder equality is checked against the generated parser. -/
structure JsonNameResolved (tables : RecordTables) (value : json.Value) (nm : ConLeche.Name) where
  index : ingest.Index
  sourceIndex : Nat
  decoded : ingest.index value = ok (.Ok index)
  valueOfIndex : IndexValue index sourceIndex
  source : tables.names sourceIndex = some nm

/-- A concrete JSON source index resolves to its exact fixed expression. -/
structure JsonExprResolved (tables : RecordTables) (value : json.Value) (expr : ConLeche.Expr) where
  index : ingest.Index
  sourceIndex : Nat
  decoded : ingest.index value = ok (.Ok index)
  valueOfIndex : IndexValue index sourceIndex
  source : tables.exprs sourceIndex = some expr

/-- The ordinary declaration nm parser retains the certified source reading. -/
theorem ExactTablesRead.name_json {before : parse.Input} {tables : RecordTables}
    {value source id} (ht : ExactTablesRead before tables)
    (hr : JsonNameResolved tables value source)
    (h : parse.Input.name before value = ok (.Ok id)) : CNameReads before.env id source := by
  unfold parse.Input.name at h
  rw [hr.decoded, bind_ok] at h
  obtain ⟨found, hg, h⟩ := bind_eq_ok h
  cases found with
  | none =>
    simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | some handle =>
    simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else] at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    obtain ⟨nm, hs, hn⟩ := ht.names hr.sourceIndex id ⟨hr.index, hr.valueOfIndex, hg⟩
    cases Option.some.inj (hs.symm.trans hr.source)
    exact hn

/-- The ordinary declaration expression parser retains the certified source reading. -/
theorem ExactTablesRead.expr_json {before : parse.Input} {tables : RecordTables}
    {value source id} (ht : ExactTablesRead before tables)
    (hr : JsonExprResolved tables value source)
    (h : parse.Input.expr before value = ok (.Ok id)) : ExprReads before.t before.env noLocals id source := by
  unfold parse.Input.expr at h
  rw [hr.decoded, bind_ok] at h
  obtain ⟨found, hg, h⟩ := bind_eq_ok h
  cases found with
  | none =>
    simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | some handle =>
    simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.ok_or_else] at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    obtain ⟨expr, hs, he⟩ := ht.exprs hr.sourceIndex id ⟨hr.index, hr.valueOfIndex, hg⟩
    cases Option.some.inj (hs.symm.trans hr.source)
    exact he

/-- A complete concrete JSON nm-array iterator. Every next operation and
every source index is retained, including the terminal iterator step. -/
inductive JsonNamesResolved (tables : RecordTables) : json.Elements → List ConLeche.Name → Prop where
  | nil {iter next} : json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next iter = ok (none, next) →
      JsonNamesResolved tables iter []
  | cons {iter next value nm tail} :
      json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next iter = ok (some value, next) →
      JsonNameResolved tables value nm → JsonNamesResolved tables next tail →
      JsonNamesResolved tables iter (nm :: tail)

/-- A complete fixed nm-array reading from its generated elements accessor. -/
structure JsonNameArrayResolved (tables : RecordTables) (value : json.Value)
    (names : List ConLeche.Name) where
  iter : json.Elements
  elements : json.Value.elements value = ok (.Ok iter)
  names : JsonNamesResolved tables iter names

/-- Certified nm-array iteration resolves every returned nm in order.
The generated loop cannot produce a successful early-error exit. -/
theorem exact_json_names_loop {before : parse.Input} {tables : RecordTables}
    {iter sources} (ht : ExactTablesRead before tables) (hr : JsonNamesResolved tables iter sources) :
    ∀ (names : alloc.vec.Vec U32) (accum : List ConLeche.Name) result,
      List.Forall₂ (CNameReads before.env) names.val accum →
      parse.Input.impl.names_loop iter before names = ok result →
      match result with
      | .inl (out, _) => List.Forall₂ (CNameReads before.env) out.val (accum ++ sources)
      | .inr (.Ok _) => False
      | .inr (.Err _) => True := by
  induction hr with
  | nil hn =>
    intro names accum result ha h
    rw [parse.Input.impl.names_loop, hn, bind_ok] at h
    cases Result.ok_injective h
    simpa using ha
  | @cons iter next value nm tail hn hs _ ih =>
    intro names accum result ha h
    rw [parse.Input.impl.names_loop, hn, bind_ok] at h
    obtain ⟨found, hf, h⟩ := bind_eq_ok h
    cases found with
    | Err error => cases Result.ok_injective h; trivial
    | Ok id =>
      have hname := ht.name_json hs hf
      obtain ⟨next, hp, h⟩ := bind_eq_ok h
      have ha' : List.Forall₂ (CNameReads before.env) next.val (accum ++ [nm]) := by
        rw [Levels.vec_push_val hp]
        exact List.rel_append ha (.cons hname .nil)
      have hi := ih next _ result ha' h
      cases result with
      | inr r => cases r <;> exact hi
      | inl pair => simpa only [List.append_assoc, List.singleton_append] using hi

/-- The native declaration parser's complete parameter/nm-array reading. -/
theorem ExactTablesRead.names_json {before : parse.Input} {tables : RecordTables}
    {value sources names} (ht : ExactTablesRead before tables)
    (hr : JsonNameArrayResolved tables value sources)
    (h : parse.Input.impl.names before value = ok (.Ok names)) :
    List.Forall₂ (CNameReads before.env) names.val sources := by
  unfold parse.Input.impl.names at h
  rw [hr.elements, bind_ok] at h
  obtain ⟨result, hl, h⟩ := bind_eq_ok h
  have hs := exact_json_names_loop ht hr.names (alloc.vec.Vec.new _) [] result .nil hl
  cases result with
  | inr r =>
    cases Result.ok_injective h
    exact hs.elim
  | inl pair =>
    obtain ⟨out, next⟩ := pair
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact hs

/-- Exact fixed JSON fields of a native declaration signature. Flags are
checked by the loader but are erased by the denotation reading. -/
structure JsonSignatureResolved (tables : RecordTables) (value : json.Value)
    (cv : ConLeche.ConstantVal) where
  params : json.Value
  paramsField : json.Value.field value (toStr "levelParams") = ok (.Ok params)
  paramsRead : JsonNameArrayResolved tables params cv.levelParams
  nm : json.Value
  nameField : json.Value.field value (toStr "name") = ok (.Ok nm)
  nameRead : JsonNameResolved tables nm cv.name
  type : json.Value
  typeField : json.Value.field value (toStr "type") = ok (.Ok type)
  typeRead : JsonExprResolved tables type cv.type

/-- A successful native base-declaration parse preserves the exact fixed
signature and the supplied kind reading. This theorem covers both optional
unsafe flags and every admitted hash/allocation choice. -/
theorem exact_base_decl_signature {before : parse.Input} {tables : RecordTables}
    {value cv kind decl} (ht : ExactTablesRead before tables)
    (hr : JsonSignatureResolved tables value cv)
    (h : parse.Input.base_decl before value kind = ok (.Ok decl)) :
    ConstantValReads before.t before.env decl cv ∧ decl.kind = kind := by
  unfold parse.Input.base_decl at h
  simp only [hr.paramsField, bind_ok] at h
  obtain ⟨params, hp, h⟩ := bind_eq_ok h
  cases params with
  | Err error => simp at h
  | Ok params =>
    have hparams := ht.names_json hr.paramsRead hp
    obtain ⟨duplicate, _, h⟩ := bind_eq_ok h
    cases duplicate with
    | true => obtain ⟨_, _, h⟩ := bind_eq_ok h; simp at h
    | false =>
      simp only [hr.nameField, bind_ok] at h
      obtain ⟨nm, hn, h⟩ := bind_eq_ok h
      cases nm with
      | Err error => simp at h
      | Ok nm =>
        have hname := ht.name_json hr.nameRead hn
        simp only [hr.typeField, bind_ok] at h
        obtain ⟨type, hty, h⟩ := bind_eq_ok h
        cases type with
        | Err error => simp at h
        | Ok type =>
          have htype := ht.expr_json hr.typeRead hty
          repeat' dependency_step h
          all_goals first
          | (simp at h; done)
          | (cases core.result.Result.Ok.inj (Result.ok_injective h)
             exact ⟨⟨hname, hparams, htype⟩, rfl⟩)

/-- A successful native declaration combines its exact signature with the
structural reading of the kind supplied by the loader. -/
theorem exact_base_decl {before : parse.Input} {tables : RecordTables}
    {value cv kind ci decl} (ht : ExactTablesRead before tables)
    (hr : JsonSignatureResolved tables value cv)
    (hk : KindReads before.t before.env cv kind ci)
    (h : parse.Input.base_decl before value kind = ok (.Ok decl)) :
    DeclReads before.t before.env decl ci := by
  obtain ⟨hs, he⟩ := exact_base_decl_signature ht hr h
  exact .decl hs (he ▸ hk)

end
end Kernel.Proof.Native
