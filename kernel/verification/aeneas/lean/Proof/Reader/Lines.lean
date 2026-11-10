module

public import Proof.Spec.Public
import all Kernel.Funs

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Kernel.Proof.Reader

noncomputable section

universe u

set_option maxRecDepth 2000

/-- The first newline ends a prefix containing no newline. -/
theorem firstLine_append {pre suffix : List U8} (h : Shell.newline ∉ pre) :
    Shell.firstLine (pre ++ Shell.newline :: suffix) = pre := by
  induction pre with
  | nil => simp [Shell.firstLine]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    change List.takeWhile (fun b => b ≠ Shell.newline) (x :: (xs ++ Shell.newline :: suffix)) = x :: xs
    rw [List.takeWhile_cons_of_pos (by simpa using Ne.symm h.1)]
    exact congrArg (x :: ·) (ih h.2)

/-- Without a newline, the first line is the complete input. -/
theorem firstLine_all {bytes : List U8} (h : Shell.newline ∉ bytes) :
    Shell.firstLine bytes = bytes := by
  induction bytes with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    have hx : x ≠ Shell.newline := Ne.symm h.1
    change List.takeWhile (fun b => b ≠ Shell.newline) (x :: xs) = x :: xs
    rw [List.takeWhile_cons_of_pos (by simpa using hx)]
    exact congrArg (x :: ·) (ih h.2)

/-- The generated general reader's `memchr` length is exactly the first line's length. -/
theorem memchr_length {rest : Slice U8} {found : Option Usize}
    (h : memchr.memchr.memchr 10#u8 rest = ok found) :
    (found.getD (Slice.len rest)).val = (Shell.firstLine rest.val).length := by
  have spec := LibraryModel.memchr_spec 10#u8 rest
  rw [h] at spec
  simp only [spec_ok] at spec
  cases found with
  | none => simp [firstLine_all spec]
  | some index =>
    obtain ⟨pre, suffix, he, hn, hi⟩ := spec
    simpa [he, firstLine_append hn] using hi

/-- A fast cursor has consumed only bytes of the first line. -/
def BeforeNewline (c : ingest.Exact) : Prop :=
  c.at.val ≤ c.bytes.val.length ∧ Shell.newline ∉ c.bytes.val.take c.at.val

/-- A successful end check returns the first line's length when all consumed bytes precede its newline. -/
theorem exact_line_end {c : ingest.Exact} {len : Usize} (hc : BeforeNewline c)
    (h : ingest.Exact.line_end c = ok (some len)) :
    len.val = (Shell.firstLine c.bytes.val).length := by
  simp only [ingest.Exact.line_end, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    bind_ok] at h
  cases he : c.bytes.val[c.at.val]? with
  | none =>
    simp [he] at h
    subst len
    have hb := List.getElem?_eq_none_iff.mp he
    have hl : c.at.val = c.bytes.val.length := by have := hc.1; omega
    have hn : Shell.newline ∉ c.bytes.val := by simpa [hl] using hc.2
    simp [firstLine_all hn, hl]
  | some b =>
    simp only [he] at h
    split at h <;> simp_all only [Result.ok.injEq, Option.some.injEq, reduceCtorEq]
    subst len
    have hi : c.at.val < c.bytes.val.length := (List.getElem?_eq_some_iff.mp he).1
    have hs : c.bytes.val = c.bytes.val.take c.at.val ++ Shell.newline :: c.bytes.val.drop (c.at.val + 1) := by
      have := List.take_append_drop (c.at.val + 1) c.bytes.val
      rw [List.take_add_one, he] at this
      have hn : (10#8#uscalar : U8) = Shell.newline := by rfl
      simpa only [Option.toList_some, List.append_assoc, List.singleton_append, hn] using this.symm
    rw [hs, firstLine_append hc.2, List.length_take]
    omega

/-- Length contract for successful term and name fast paths. -/
def FastLineLength : Prop :=
  ∀ input rest len output, parse.Input.fast_line input rest = ok (some len, output) →
    len.val = (Shell.firstLine rest.val).length

/-- Length contract for successful declaration fast paths. -/
def FastDeclarationLength : Prop :=
  ∀ input rest decl value theoremFlag len,
    parse.Input.fast_declaration input rest = ok (some (decl, value, theoremFlag, len)) →
    len.val = (Shell.firstLine rest.val).length

private theorem map_err_ok {T E F C : Type} (fn : core.ops.function.FnOnce C E F)
    {r : core.result.Result T E} {c : C} {v : T}
    (h : core.result.Result.map_err fn r c = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok x => simpa [core.result.Result.map_err] using h
  | Err e =>
    simp only [core.result.Result.map_err] at h
    obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
    simp at h

private theorem map_constant_ok {T E C : Type} (fn : core.ops.function.FnOnce C T Usize)
    {r : core.result.Result T E} {c : C} {v len : Usize}
    (hf : ∀ x, fn.call_once c x = ok len)
    (h : core.result.Result.map fn r c = ok (.Ok v)) : v = len := by
  cases r with
  | Ok x => simpa [core.result.Result.map, hf] using h.symm
  | Err e => simp [core.result.Result.map] at h

/-- The general reader supplies the length contract outright; the complete consumer contract reduces to the two fast-path length contracts. -/
theorem lineConsumerLength_of_fast_paths (fast : FastLineLength)
    (decl : FastDeclarationLength) : Spec.LineConsumerLength.{u} := by
  intro T R c line rest len c' h
  unfold Shell.readStep at h
  obtain ⟨⟨r, state, back, back1, back2⟩, hcall, hout⟩ := Shell.bind_eq_ok h
  clear h
  change ok (r, state) = ok (.Ok len, c') at hout
  simp only [Result.ok.injEq, Prod.mk.injEq] at hout
  obtain ⟨rfl, rfl⟩ := hout
  have h := hcall
  clear hcall
  rcases c with ⟨lineCount, input, doc⟩
  unfold parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeError.call_mut at h
  dsimp! (config := { zeta := true, iota := true, proj := true }) at h
  split at h
  · obtain ⟨⟨o, input2⟩, ho, h⟩ := Shell.bind_eq_ok h
    cases o with
    | some n =>
      dsimp! only at h
      simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      exact h.1 ▸ fast input rest n input2 ho
    | none =>
      obtain ⟨o, ho, h⟩ := Shell.bind_eq_ok h
      cases o with
      | some fields =>
        rcases fields with ⟨d, value, theoremFlag, n⟩
        obtain ⟨⟨r, input3⟩, _, h⟩ := Shell.bind_eq_ok h
        obtain ⟨mapped, hm, h⟩ := Shell.bind_eq_ok h
        obtain ⟨mappedError, he, h⟩ := Shell.bind_eq_ok h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        have hr := map_err_ok _ (h.1 ▸ he)
        rw [hr] at hm
        have hn := map_constant_ok _ (fun _ => rfl) hm
        exact hn ▸ decl input2 rest d value theoremFlag n ho
      | none =>
        obtain ⟨found, hm, h⟩ := Shell.bind_eq_ok h
        obtain ⟨n, hn, h⟩ := Shell.bind_eq_ok h
        obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
        obtain ⟨⟨r, input3, doc3⟩, _, h⟩ := Shell.bind_eq_ok h
        obtain ⟨mapped, hmap, h⟩ := Shell.bind_eq_ok h
        obtain ⟨mappedError, he, h⟩ := Shell.bind_eq_ok h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        have hr := map_err_ok _ (h.1 ▸ he)
        rw [hr] at hmap
        have hlen := map_constant_ok _ (fun _ => rfl) hmap
        simp only [core.option.Option.unwrap_or, lift, Result.ok.injEq] at hn
        subst n
        have hn' : found.getD rest.len = len := by cases found <;> exact hn
        simpa only [hn'] using memchr_length hm
  · obtain ⟨found, hm, h⟩ := Shell.bind_eq_ok h
    obtain ⟨n, hn, h⟩ := Shell.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
    obtain ⟨⟨r, input2, doc2⟩, _, h⟩ := Shell.bind_eq_ok h
    obtain ⟨mapped, hmap, h⟩ := Shell.bind_eq_ok h
    obtain ⟨mappedError, he, h⟩ := Shell.bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    have hr := map_err_ok _ (h.1 ▸ he)
    rw [hr] at hmap
    have hlen := map_constant_ok _ (fun _ => rfl) hmap
    simp only [core.option.Option.unwrap_or, lift, Result.ok.injEq] at hn
    subst n
    have hn' : found.getD rest.len = len := by cases found <;> exact hn
    simpa only [hn'] using memchr_length hm

end

end Kernel.Proof.Reader
