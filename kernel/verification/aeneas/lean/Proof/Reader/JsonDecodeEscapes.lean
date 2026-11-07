import Proof.Reader.JsonDecodeSupport

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- The generated decoder's Unicode escape computation. -/
def json_decode_unicode_step (bytes : Slice U8) (at_ : Usize) :
    Result (Sum (Usize × Char) (core.result.Result (alloc.borrow.Cow Str String) error_ast.Error)) :=
do
let r ← json.unicode_escape bytes at_
let s2 : _root_.Sum (core.result.Result (alloc.borrow.Cow Str String)
  error_ast.Error) _ ←
  match r with
  | core.result.Result.Ok val =>
    do
    let b ←
      core.ops.range.Range.contains core.cmp.PartialOrdU32
        core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
        { start := 55296#u32, «end» := 56320#u32 } val
    let s3 : _root_.Sum _ (core.result.Result (alloc.borrow.Cow Str
      String) error_ast.Error) ←
      if b
      then
        do
        let at1 ← at_ + 6#usize
        let i4 ← val - 55296#u32
        let i5 ← i4 <<< 10#i32
        let i6 ← 65536#u32 + i5
        let r1 ← json.unicode_escape bytes at1
        match r1 with
        | core.result.Result.Ok val1 =>
          let i7 ← val1 - 56320#u32
          let code ← i6 + i7
          ok (Sum.inl (at1, code))
        | core.result.Result.Err e =>
          ok (Sum.inr (core.result.Result.Err e))
      else ok (Sum.inl (at_, val))
    match s3 with
    | Sum.inl p =>
      let (at1, code) := p
      let at2 ← at1 + 4#usize
      let o ← core.char.methods.Char.from_u32 code
      let c ←
        core.option.Option.expect o (toStr
          "scanned escapes denote characters")
      ok (Sum.inr (at2, c))
    | Sum.inr r1 => ok (Sum.inl r1)
  | core.result.Result.Err e =>
    ok (Sum.inl (core.result.Result.Err e))
match s2 with
| Sum.inl r1 => ok (Sum.inr r1)
| Sum.inr p => ok (Sum.inl p)

/-- The generated decoder's single-escape continuation, before its final two-byte advance. -/
def json_decode_escape_step (bytes : Slice U8) (at_ : Usize) (marker : U8) :
    Result (Sum (Usize × Char) (core.result.Result (alloc.borrow.Cow Str String) error_ast.Error)) :=
  match marker with
  | 98#uscalar => ok (Sum.inl (at_, Char.ofNat 8))
  | 102#uscalar => ok (Sum.inl (at_, Char.ofNat 12))
  | 110#uscalar => ok (Sum.inl (at_, Char.ofNat 10))
  | 114#uscalar => ok (Sum.inl (at_, Char.ofNat 13))
  | 116#uscalar => ok (Sum.inl (at_, Char.ofNat 9))
  | 117#uscalar => json_decode_unicode_step bytes at_
  | _ =>
    do
    let c ← Char.Insts.CoreConvertFromU8.from marker
    ok (Sum.inl (at_, c))

private theorem range_u32 (lo hi x : U32) :
    core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      core.cmp.PartialOrdU32 ⟨lo, hi⟩ x = ok (decide (lo ≤ x ∧ x < hi)) := by
  change (do
    let lower ← ok (decide (lo ≤ x))
    if lower then ok (decide (x < hi)) else ok false) = _
  by_cases hl : lo ≤ x <;> simp [hl]

/-- The decoder maps each ordinary JSON escape to its prescribed character. -/
theorem json_decode_simple_escape (bytes : Slice U8) (at_ : Usize) (marker : U8) (c : Char)
    (h : (marker, c) ∈ [(34#u8,'"'), (92#u8,'\\'), (47#u8,'/'), (98#u8,'\x08'),
      (102#u8,'\x0c'), (110#u8,'\n'), (114#u8,'\r'), (116#u8,'\t')]) :
    json_decode_escape_step bytes at_ marker = ok (.inl (at_, c)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    (simp only [json_decode_escape_step, Char.Insts.CoreConvertFromU8.from, bind_ok]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- A validated scalar Unicode escape decodes successfully to its exact scalar character. -/
@[step] theorem json_decode_unicode_scalar {bytes : Slice U8} {at_ : Usize} {unit : U32}
    (h : json.unicode_escape bytes at_ = ok (.Ok unit))
    (hscalar : unit.val < 55296 ∨ 57344 ≤ unit.val) :
    json_decode_escape_step bytes at_ 117#u8 ⦃ r => ∃ pos,
      r = .inl (pos, Char.ofNat unit.val) ∧ pos.val + 2 = at_.val + 6 ⦄ := by
  obtain ⟨hbound, _, _, hunit⟩ := json_unicode_escape_result h
  have hnotHigh : ¬ (55296#u32 ≤ unit ∧ unit < 56320#u32) := by scalar_tac
  change json_decode_unicode_step bytes at_ ⦃ _ ⦄
  simp only [json_decode_unicode_step, h, bind_ok, range_u32, decide_eq_true_eq,
    hnotHigh, ↓reduceIte]
  dsimp! only
  step as ⟨pos, hp⟩
  have hvalid : unit.val < 1114112 ∧ (unit.val < 55296 ∨ 57343 < unit.val) := by omega
  simp only [core.char.methods.Char.from_u32, hvalid, ↓reduceIte, bind_ok,
    core.option.Option.expect, true_and, ↓reduceIte, ofOption, bind_ok, spec_ok]
  exact ⟨pos, rfl, by scalar_tac⟩

set_option backward.isDefEq.respectTransparency false in
/-- Validated paired UTF-16 surrogates decode successfully with the exact supplementary-plane formula. -/
@[step] theorem json_decode_unicode_surrogate {bytes : Slice U8} {at_ lowAt : Usize} {high low : U32}
    (hh : json.unicode_escape bytes at_ = ok (.Ok high))
    (hl : json.unicode_escape bytes lowAt = ok (.Ok low))
    (hat : lowAt.val = at_.val + 6)
    (hhigh : 55296 ≤ high.val ∧ high.val < 56320)
    (hlow : 56320 ≤ low.val ∧ low.val < 57344) :
    json_decode_escape_step bytes at_ 117#u8 ⦃ r => ∃ pos,
      r = .inl (pos, Char.ofNat (65536 + (high.val - 55296)*1024 + (low.val - 56320))) ∧
      pos.val + 2 = at_.val + 12 ⦄ := by
  obtain ⟨hbound, _, _, _⟩ := json_unicode_escape_result hl
  have hHigh : 55296#u32 ≤ high ∧ high < 56320#u32 := by scalar_tac
  change json_decode_unicode_step bytes at_ ⦃ _ ⦄
  simp only [json_decode_unicode_step, hh, bind_ok, range_u32, decide_eq_true_eq,
    hHigh, true_and, ↓reduceIte, Std.bind_assoc]
  dsimp! only
  step as ⟨pos, hp⟩
  have hpos : pos = lowAt := UScalar.eq_of_val_eq (by scalar_tac)
  subst pos
  step as ⟨diff, hd⟩
  step as ⟨shifted, hs⟩
  have hshift : shifted.val = (high.val - 55296)*1024 := by
    have hv := hs
    simp only [Nat.shiftLeft_eq, Nat.reducePow] at hv
    have hdiff : diff.val = high.val - 55296 := by scalar_tac
    rw [hdiff, Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits_eq]; omega)] at hv
    exact hv
  step as ⟨base, hb⟩
  simp only [hl, bind_ok]
  step as ⟨loDiff, hld⟩
  step as ⟨code, hc⟩
  have hcode : code.val = 65536 + (high.val - 55296)*1024 + (low.val - 56320) := by scalar_tac
  step as ⟨pos, hp'⟩
  have hvalid : code.val < 1114112 ∧ (code.val < 55296 ∨ 57343 < code.val) := by omega
  simp only [core.char.methods.Char.from_u32, hvalid, ↓reduceIte, bind_ok,
    core.option.Option.expect, true_and, ↓reduceIte, ofOption, bind_ok, spec_ok]
  rw [hcode]
  exact ⟨pos, rfl, by scalar_tac⟩

end

end Kernel.Proof.Reader
