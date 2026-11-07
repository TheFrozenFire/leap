module

public import Proof.Reader.Json
import all Kernel.Funs
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.EqOrd
import all Aeneas.Std.Core.Cmp
import all Aeneas.Std.Primitives
import all Init.Data.List.Control

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec

set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

/-- The bytes of the invalid JSON Unicode escape `\u+001`. -/
@[expose] public def plusEscape : Str :=
  Slice.from [92#u8, 117#u8, 43#u8, 48#u8, 48#u8, 49#u8] (by scalar_tac)

private theorem zero_add (n : Usize) : (0#usize + n) = ok n := by
  have hs := Usize.add_spec (x := 0#usize) (y := n) (by scalar_tac)
  rcases Shell.result_cases (0#usize + n) with ⟨v, hv⟩ | ⟨e, he⟩ | he
  · rw [hv, Aeneas.Std.WP.spec_ok] at hs
    have hn : v = n := by scalar_tac
    simpa [hn] using hv
  · simp [he] at hs
  · simp [he] at hs

private theorem add_eq (a b c : Usize) (hc : a.val + b.val = c.val) : a + b = ok c := by
  have hs := Usize.add_spec (x := a) (y := b) (by scalar_tac)
  rcases Shell.result_cases (a + b) with ⟨v, hv⟩ | ⟨e, he⟩ | he
  · rw [hv, Aeneas.Std.WP.spec_ok] at hs
    have hn : v = c := by scalar_tac
    simpa [hn] using hv
  · simp [he] at hs
  · simp [he] at hs

private theorem unicode_plus : json.unicode_escape plusEscape 0#usize = ok (.Ok 1#u32) := by
  simp only [json.unicode_escape, zero_add, bind_ok, plusEscape]
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, Array.to_slice, lift]
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq,
    core.slice.cmp.PartialEqSlice.eq, List.allM]
  simp [core.option.Option.ok_or_else, core.str.converts.from_utf8, StdModel.utf8Error,
    core.result.Result.map_err, core.num.U32.from_str_radix, StdModel.parseUnsigned,
    StdModel.parseDigits, StdModel.digit, U32.max_eq]
  rfl

/-- The generated Unicode scanner accepts `\u+001`, although its four-character payload has no interpretation as a declarative `HexQuad`. Rust's unsigned radix parser permits a leading plus. -/
public theorem unicode_escape_not_hexquad :
    json.unicode_escape plusEscape 0#usize = ok (.Ok 1#u32) ∧
      ∀ n, ¬ Spec.HexQuad ['+', '0', '0', '1'] n :=
  ⟨unicode_plus, fun n => plus_not_quad _ _ _ n⟩

/-- A complete quoted JSON string token containing the invalid escape `\u+001`. -/
@[expose] public def plusString : Str :=
  Slice.from [34#u8, 92#u8, 117#u8, 43#u8, 48#u8, 48#u8, 49#u8, 34#u8] (by scalar_tac)

private theorem quoted_unicode_plus : json.unicode_escape plusString 1#usize = ok (.Ok 1#u32) := by
  have h3 := add_eq 1#usize 2#usize 3#usize (by scalar_tac)
  have h7 := add_eq 1#usize 6#usize 7#usize (by scalar_tac)
  simp only [json.unicode_escape, h3, h7, bind_ok, plusString]
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, Array.to_slice, lift]
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq,
    core.slice.cmp.PartialEqSlice.eq, List.allM]
  simp [core.option.Option.ok_or_else, core.str.converts.from_utf8, StdModel.utf8Error,
    core.result.Result.map_err, core.num.U32.from_str_radix, StdModel.parseUnsigned,
    StdModel.parseDigits, StdModel.digit, U32.max_eq]
  rfl

private theorem string_end :
    json.string_loop plusString 7#usize 1#usize true = ok (.Ok (1#u32, 7#u32, true), 8#usize) := by
  have h8 := add_eq 7#usize 1#usize 8#usize (by scalar_tac)
  erw [json.string_loop.eq_def]
  simp [core.slice.Slice.get, core.slice.index.Usize.get, plusString, h8, lift]
  dsimp!
  simp [UScalar.ofNatCore]
  constructor <;> apply UScalar.eq_of_val_eq <;>
    simp [UScalar.val]

private theorem string_escape :
    json.string_loop plusString 1#usize 1#usize false = ok (.Ok (1#u32, 7#u32, true), 8#usize) := by
  have h2 := add_eq 1#usize 1#usize 2#usize (by scalar_tac)
  have h7 := add_eq 1#usize 6#usize 7#usize (by scalar_tac)
  erw [json.string_loop.eq_def]
  simp [core.slice.Slice.get, core.slice.index.Usize.get, h2, h7,
    plusString]
  dsimp!
  simp [UScalar.ofNatCore]
  erw [quoted_unicode_plus]
  have hlo : core.cmp.impls.PartialOrdU32.le 56320#u32 1#u32 = false := by rfl
  simp only [core.ops.range.Range.contains, bind_ok]
  erw [hlo]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  exact string_end

/-- The generated string scanner accepts the entire quoted `\u+001` token and marks it escaped. -/
public theorem string_accepts_nonhex :
    json.string plusString 0#usize = ok (.Ok (1#u32, 7#u32, true), 8#usize) := by
  simp only [json.string, zero_add, bind_ok]
  exact string_escape

private theorem whitespace_start : json.skip_whitespace plusString 0#usize = ok 0#usize := by
  unfold json.skip_whitespace
  erw [json.skip_whitespace_loop.eq_def]
  simp [core.slice.Slice.get, core.slice.index.Usize.get, plusString]
  simp [UScalar.ofNatCore]

private theorem whitespace_end : json.skip_whitespace plusString 8#usize = ok 8#usize := by
  unfold json.skip_whitespace
  erw [json.skip_whitespace_loop.eq_def]
  simp [core.slice.Slice.get, core.slice.index.Usize.get, plusString]

/-- A document containing the quoted nonhex escape as its root string. -/
@[expose] public def plusDocument : json.Document :=
  ⟨alloc.vec.Vec.from [.String 1#u32 7#u32 true] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private def emptyDocument : json.Document :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private theorem one_sub_one : (1#usize - 1#usize) = ok 0#usize := by
  have hs := Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac)
  rcases Shell.result_cases (1#usize - 1#usize) with ⟨v, hv⟩ | ⟨e, he⟩ | he
  · rw [hv, Aeneas.Std.WP.spec_ok] at hs
    have hn : v = 0#usize := by scalar_tac
    simpa [hn] using hv
  · simp [he] at hs
  · simp [he] at hs

private theorem push_string :
    json.Document.push emptyDocument (.String 1#u32 7#u32 true) = ok (0#u32, plusDocument) := by
  have hb : 1 ≤ U32.max ∨ 1 ≤ Usize.max := by left; scalar_tac
  simp [json.Document.push, emptyDocument, plusDocument, alloc.vec.Vec.push, hb,
    alloc.vec.Vec.new, alloc.vec.Vec.len, lift]
  erw [one_sub_one]
  simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, and_true]
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

private theorem value_plus :
    json.Document.value emptyDocument plusString 0#usize 0#usize =
      ok (.Ok 0#u32, plusDocument, 8#usize) := by
  erw [json.Document.value.eq_def]
  simp only [whitespace_start, bind_ok]
  simp [core.slice.Slice.get, core.slice.index.Usize.get, plusString]
  dsimp!
  simp [UScalar.ofNatCore]
  erw [string_accepts_nonhex]
  simp only [bind_ok]
  dsimp!
  erw [push_string]
  simp only [bind_ok]
  dsimp!
  simp only [bind_ok]
  rfl

/-- The generated document parser accepts a root string containing `\u+001`. -/
public theorem document_accepts_nonhex (doc : json.Document) :
    json.Document.parse doc plusString =
      ok (.Ok ⟨plusString, plusDocument, 0#u32⟩, plusDocument) := by
  simp only [json.Document.parse, alloc.vec.Vec.clear, bind_ok, core.str.Str.as_bytes]
  have hm : core.num.U32.MAX.val = 4294967295 := by
    simp [core.num.U32.MAX, U32.rMax]
  have hc : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    have hs := UScalar.cast_inBounds_spec .Usize core.num.U32.MAX (by rw [hm]; scalar_tac)
    simp only [lift, Aeneas.Std.WP.spec_ok] at hs
    exact hs.trans hm
  simp only [lift, bind_ok]
  have hb : ¬ Slice.len (plusString : Slice U8) ≥ UScalar.cast .Usize core.num.U32.MAX := by
    change ¬ (Slice.len (plusString : Slice U8)).val ≥ (UScalar.cast .Usize core.num.U32.MAX).val
    rw [hc]
    simp [plusString]
  erw [ite_eq_right hb]
  erw [value_plus]
  simp only [bind_ok]
  dsimp!
  erw [whitespace_end]
  simp [plusString]

private theorem nonhex_chunk {chunk rest : List Char} {c : Char}
    (h : JsonChar chunk c) (he : chunk ++ rest = ['\\', 'u', '+', '0', '0', '1']) : False := by
  cases h with
  | plain _ _ hb =>
    simp only [List.singleton_append, List.cons.injEq] at he
    exact hb he.1
  | escape hm =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    simp_all
  | unicode hq _ _ _ =>
    obtain ⟨a,b,c,d,x,y,z,w,hcs,ha,hb,hc,hd,_⟩ := hq
    subst hcs
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨_, _, rfl, _⟩ := he
    exact Reader.plus_not_hex x ha
  | surrogate hhi hlo _ _ _ _ _ =>
    obtain ⟨a,b,c,d,x,y,z,w,hcs,_⟩ := hhi
    obtain ⟨a',b',c',d',x',y',z',w',hcs',_⟩ := hlo
    subst hcs hcs'
    simp at he

/-- The accepted escape payload has no decoded string in the declarative grammar. -/
public theorem nonhex_string {decoded} : ¬ JsonString ['\\', 'u', '+', '0', '0', '1'] decoded := by
  intro h
  generalize he : ['\\', 'u', '+', '0', '0', '1'] = src at h
  cases h with
  | nil => simp at he
  | cons hc _ => exact nonhex_chunk hc he.symm

private theorem atom_of_no_space {text j}
    (hn : ∀ c ∈ text, ¬ (c = ' ' ∨ c = '\t' ∨ c = '\r'))
    (h : JsonText text j) : JsonAtom text j := by
  cases h with
  | @space l text r j hl ha hr =>
    have he_l : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      exact hn c (by simp [hc]) (hl c hc)
    have he_r : r = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      exact hn c (by simp [hc]) (hr c hc)
    simpa [he_l, he_r] using ha

private theorem number_head {c cs} (h : JsonNumber (c :: cs)) :
    c = '-' ∨ ('0' ≤ c ∧ c ≤ '9') := by
  obtain ⟨sign, int, frac, exp, he, hsign, hint, _⟩ := h
  rcases hsign with rfl | rfl
  · rcases hint with hzero | ⟨d, tail, rfl, hlo, hhi, _⟩
    · subst int
      simp only [List.nil_append, List.cons_append, List.nil_append, List.cons.injEq] at he
      exact .inr (by rw [he.1]; decide)
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      exact .inr (by simpa [he.1] using And.intro (by exact Char.le_trans (by decide) hlo) hhi)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    exact .inl he.1

/-- The accepted quoted text has no value in the declarative JSON grammar. -/
public theorem nonhex_text (j) : ¬ JsonText ['"', '\\', 'u', '+', '0', '0', '1', '"'] j := by
  intro ht
  have ha := atom_of_no_space (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) ht
  generalize he : ['"', '\\', 'u', '+', '0', '0', '1', '"'] = src at ha
  cases ha with
  | null => simp at he
  | bool b => cases b <;> simp at he
  | number hnum =>
    rw [← he] at hnum
    have hh := number_head hnum
    simp at hh
  | string hs =>
    rename_i cs decoded
    change '"' :: ['\\', 'u', '+', '0', '0', '1', '"'] = '"' :: (cs ++ ['"']) at he
    have ht := (List.cons.inj he).2
    change ['\\', 'u', '+', '0', '0', '1'] ++ ['"'] = cs ++ ['"'] at ht
    have hp := List.append_cancel_right ht
    exact Reader.nonhex_string (hp ▸ hs)
  | array => simp at he
  | object => simp at he

/-- The counterexample bytes decode to the quoted text used by the grammar obstruction. -/
public theorem plusString_reads : StrReads plusString "\"\\u+001\"" := by
  unfold StrReads strBytes plusString
  decide

/-- The bytes accepted by the document parser have no source-record interpretation. -/
public theorem plusString_not_recordLine (j) : ¬ RecordLine plusString.val j := by
  rintro ⟨text, hutf8, hjson⟩
  have htext : text = "\"\\u+001\"" := Option.some.inj (hutf8.symm.trans plusString_reads)
  subst text
  exact nonhex_text j hjson

/-- Acceptance-direction refinement from the generated document parser to `RecordLine` is false. -/
public theorem json_acceptance_obstruction (doc : json.Document) :
    (∃ value after, json.Document.parse doc plusString = ok (.Ok value, after)) ∧
      ∀ j, ¬ RecordLine plusString.val j :=
  ⟨⟨_, _, document_accepts_nonhex doc⟩, plusString_not_recordLine⟩

end Kernel.Proof.Reader
