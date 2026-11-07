import Proof.Reader.JsonParser

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- The ASCII interpretation of a byte interval used by the JSON number grammar. -/
def jsonAscii (bytes : Slice U8) (start stop : Nat) : List Char :=
  (bytes.val.slice start stop).map (fun b => Char.ofNat b.val)

/-- Splitting a consumed interval splits its ASCII character sequence. -/
theorem jsonAscii_split (bytes : Slice U8) {start mid stop : Nat}
    (hl : start ≤ mid) (hr : mid ≤ stop) :
    jsonAscii bytes start stop = jsonAscii bytes start mid ++ jsonAscii bytes mid stop := by
  unfold jsonAscii
  rw [← List.map_append]
  congr 1
  simp only [List.slice]
  have hs : stop - start = (mid - start) + (stop - mid) := by omega
  rw [hs, List.take_add, List.drop_drop]
  have he : start + (mid - start) = mid := by omega
  rw [he]

/-- A one-byte interval reads its actual ASCII character. -/
theorem jsonAscii_one {bytes : Slice U8} {at_ : Nat} {b : U8}
    (h : bytes.val[at_]? = some b) : jsonAscii bytes at_ (at_ + 1) = [Char.ofNat b.val] := by
  have hb := List.getElem?_eq_some_iff.mp h
  simp only [jsonAscii, List.slice, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons hb.1]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, hb.2]

/-- An ASCII interpretation of an empty interval is empty. -/
@[simp] theorem jsonAscii_self (bytes : Slice U8) (at_ : Nat) : jsonAscii bytes at_ at_ = [] := by
  simp [jsonAscii, List.slice]

private theorem byte_char_nat (b : U8) : (Char.ofNat b.val).toNat = b.val := by
  have hb := b.hBounds
  have hv : b.val.isValidChar := Or.inl (by scalar_tac)
  simp only [Char.ofNat, dite_eq_left hv]
  rfl

private theorem byte_test (o : Option U8) (b : U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some b) = ok (decide (o = some b)) := by
  cases o with
  | none => rfl
  | some x =>
    change ok (decide (x = b)) = ok (decide (some x = some b))
    simp

private def exponentMark (o : Option U8) : Result Bool :=
  match o with
  | none => ok false
  | some b => match b with
    | 101#uscalar => ok true
    | 69#uscalar => ok true
    | _ => ok false

private def signMark (o : Option U8) : Result Bool :=
  match o with
  | none => ok false
  | some b => match b with
    | 43#uscalar => ok true
    | 45#uscalar => ok true
    | _ => ok false

private theorem exponentMark_eq (o : Option U8) :
    exponentMark o = ok (decide (o = some 101#u8 ∨ o = some 69#u8)) := by
  cases o with
  | none => rfl
  | some b =>
    have h101 : (101#uscalar : U8) = 101#u8 := rfl
    have h69 : (69#uscalar : U8) = 69#u8 := rfl
    simp only [exponentMark]
    split <;> simp_all

private theorem signMark_eq (o : Option U8) :
    signMark o = ok (decide (o = some 43#u8 ∨ o = some 45#u8)) := by
  cases o with
  | none => rfl
  | some b =>
    have h43 : (43#uscalar : U8) = 43#u8 := rfl
    have h45 : (45#uscalar : U8) = 45#u8 := rfl
    simp only [signMark]
    split <;> simp_all

namespace NumberAssembly

private def finish (start stop : Usize) :
    Result ((core.result.Result (U32 × U32) error_ast.Error) × Usize) := do
  let lo ← lift (UScalar.cast .U32 start)
  let hi ← lift (UScalar.cast .U32 stop)
  ok (.Ok (lo, hi), stop)

private def exponent (bytes : Slice U8) (start cursor : Usize) :
    Result ((core.result.Result (U32 × U32) error_ast.Error) × Usize) := do
  let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes cursor
  let marked ← exponentMark o
  if marked then
    let afterMark ← cursor + 1#usize
    let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes afterMark
    let signed ← signMark o
    let afterSign ← if signed then afterMark + 1#usize else ok afterMark
    let (count, stop) ← json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes afterSign
    if count = 0#usize then
      let e ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str (toStr "invalid JSON number")
      ok (.Err e, stop)
    else finish start stop
  else finish start cursor

private def fraction (bytes : Slice U8) (start cursor : Usize) :
    Result ((core.result.Result (U32 × U32) error_ast.Error) × Usize) := do
  let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes cursor
  let marked ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
    (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some 46#u8)
  let tail : Usize ⊕ ((core.result.Result (U32 × U32) error_ast.Error) × Usize) ← if marked then do
      let afterMark ← cursor + 1#usize
      let (count, stop) ← json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes afterMark
      if count = 0#usize then
        let e ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str (toStr "invalid JSON number")
        ok (Sum.inr (core.result.Result.Err e, stop))
      else ok (Sum.inl stop)
    else ok (Sum.inl cursor)
  match tail with
  | Sum.inl tailCursor => exponent bytes start tailCursor
  | Sum.inr error => ok error

private def integer (bytes : Slice U8) (start cursor : Usize) :
    Result ((core.result.Result (U32 × U32) error_ast.Error) × Usize) := do
  let (count, stop) ← json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor
  if count = 0#usize then
    let e ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str (toStr "invalid JSON number")
    ok (.Err e, stop)
  else
    let tail : Usize ⊕ ((core.result.Result (U32 × U32) error_ast.Error) × Usize) ← if count > 1#usize then do
        let b ← Slice.index_usize bytes cursor
        if b = 48#u8 then
          let e ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str (toStr "invalid JSON number")
          ok (Sum.inr (core.result.Result.Err e, stop))
        else ok (Sum.inl stop)
      else ok (Sum.inl stop)
    match tail with
    | Sum.inl tailCursor => fraction bytes start tailCursor
    | Sum.inr error => ok error

/-- Factoring the generated number parser at its lexical phase boundaries preserves its exact computation. -/
private theorem number_eq (bytes : Slice U8) (cursor : Usize) :
    json.number bytes cursor = (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes cursor
      let negative ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some 45#u8)
      let afterSign ← if negative then cursor + 1#usize else ok cursor
      integer bytes cursor afterSign) := by
  simp only [json.number, integer, fraction, exponent, finish]
  congr 1
  funext o
  congr 1
  funext negative
  congr 1
  funext afterSign
  congr 1
  funext pair
  rcases pair with ⟨count, stop⟩
  dsimp! only [uncurry]
  split
  · rfl
  · congr 1
    funext tail
    cases tail <;> rfl

private theorem finish_result {bytes : Slice U8} {start stop out : Usize} {lo hi : U32}
    (hsize : bytes.val.length < U32.max) (hstart : start.val ≤ bytes.val.length)
    (hstop : stop.val ≤ bytes.val.length)
    (h : finish start stop = ok (.Ok (lo, hi), out)) :
    out = stop ∧ lo.val = start.val ∧ hi.val = stop.val := by
  unfold finish at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  exact ⟨rfl, by scalar_tac, by scalar_tac⟩

private theorem sign_result {bytes : Slice U8} {start stop : Usize}
    (hb : start.val ≤ bytes.val.length)
    (h : (if bytes.val[start.val]? = some 43#u8 ∨ bytes.val[start.val]? = some 45#u8
      then start + 1#usize else ok start) = ok stop) :
    start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
      (jsonAscii bytes start.val stop.val = [] ∨
       jsonAscii bytes start.val stop.val = ['+'] ∨
       jsonAscii bytes start.val stop.val = ['-']) := by
  split at h
  · rename_i hm
    have ha := UScalar.add_equiv start 1#usize
    rw [h] at ha
    simp only [Result.match.ok] at ha
    have hstop : stop.val = start.val + 1 := by scalar_tac
    rcases hm with hm | hm
    · have hi := (List.getElem?_eq_some_iff.mp hm).1
      exact ⟨by scalar_tac, by scalar_tac, Or.inr (Or.inl (hstop ▸ jsonAscii_one hm))⟩
    · have hi := (List.getElem?_eq_some_iff.mp hm).1
      exact ⟨by scalar_tac, by scalar_tac, Or.inr (Or.inr (hstop ▸ jsonAscii_one hm))⟩
  · cases Result.ok_injective h
    exact ⟨Nat.le_refl _, hb, Or.inl (jsonAscii_self _ _)⟩

private theorem exponent_result {bytes : Slice U8} {start cursor out : Usize} {lo hi : U32}
    (hsize : bytes.val.length < U32.max) (hstart : start.val ≤ bytes.val.length)
    (hcursor : cursor.val ≤ bytes.val.length)
    (h : exponent bytes start cursor = ok (.Ok (lo, hi), out)) :
    cursor.val ≤ out.val ∧ out.val ≤ bytes.val.length ∧ lo.val = start.val ∧ hi.val = out.val ∧
      (jsonAscii bytes cursor.val out.val = [] ∨ ∃ e sign digits,
        jsonAscii bytes cursor.val out.val = e :: (sign ++ digits) ∧
        (e = 'e' ∨ e = 'E') ∧ (sign = [] ∨ sign = ['+'] ∨ sign = ['-']) ∧ DecimalDigits digits) := by
  unfold exponent at h
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    exponentMark_eq, signMark_eq, bind_ok, decide_eq_true_eq] at h
  split at h
  · rename_i hm
    obtain ⟨afterMark, ha, h⟩ := bind_eq_ok h
    have hadd := UScalar.add_equiv cursor 1#usize
    rw [ha] at hadd
    simp only [Result.match.ok] at hadd
    have ham : afterMark.val = cursor.val + 1 := by scalar_tac
    have hmark : ∃ e, bytes.val[cursor.val]? = some e ∧
        (Char.ofNat e.val = 'e' ∨ Char.ofNat e.val = 'E') := by
      rcases hm with hm | hm
      · exact ⟨101#u8, hm, Or.inl rfl⟩
      · exact ⟨69#u8, hm, Or.inr rfl⟩
    obtain ⟨e, he, hechar⟩ := hmark
    have hc := (List.getElem?_eq_some_iff.mp he).1
    have hamb : afterMark.val ≤ bytes.val.length := by omega
    obtain ⟨afterSign, hs, h⟩ := bind_eq_ok h
    obtain ⟨hsl, hsr, hsign⟩ := sign_result hamb hs
    obtain ⟨⟨count, stop⟩, hd, h⟩ := bind_eq_ok h
    dsimp! only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    · rename_i hne
      obtain ⟨hdl, hdr, _, hdigits⟩ := json_digits_count hd hsr
      obtain ⟨rfl, hlo, hhi⟩ := finish_result hsize hstart hdr h
      refine ⟨by omega, hdr, hlo, hhi, Or.inr ?_⟩
      refine ⟨Char.ofNat e.val, jsonAscii bytes afterMark.val afterSign.val,
        jsonAscii bytes afterSign.val out.val, ?_, hechar, hsign, hdigits hne⟩
      rw [jsonAscii_split bytes (by omega : cursor.val ≤ afterMark.val) (by omega),
        ham, jsonAscii_one he]
      rw [← ham, jsonAscii_split bytes hsl hdl]
      rfl
  · obtain ⟨rfl, hlo, hhi⟩ := finish_result hsize hstart hcursor h
    exact ⟨Nat.le_refl _, hcursor, hlo, hhi, Or.inl (jsonAscii_self _ _)⟩

private theorem fraction_result {bytes : Slice U8} {start cursor out : Usize} {lo hi : U32}
    (hsize : bytes.val.length < U32.max) (hstart : start.val ≤ bytes.val.length)
    (hcursor : cursor.val ≤ bytes.val.length)
    (h : fraction bytes start cursor = ok (.Ok (lo, hi), out)) :
    cursor.val ≤ out.val ∧ out.val ≤ bytes.val.length ∧ lo.val = start.val ∧ hi.val = out.val ∧
      ∃ frac exp, jsonAscii bytes cursor.val out.val = frac ++ exp ∧
        (frac = [] ∨ ∃ ds, frac = '.' :: ds ∧ DecimalDigits ds) ∧
        (exp = [] ∨ ∃ e sign ds, exp = e :: (sign ++ ds) ∧ (e = 'e' ∨ e = 'E') ∧
          (sign = [] ∨ sign = ['+'] ∨ sign = ['-']) ∧ DecimalDigits ds) := by
  unfold fraction at h
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    byte_test, bind_ok, decide_eq_true_eq] at h
  by_cases hm : bytes.val[cursor.val]? = some 46#u8
  · simp only [hm, ↓reduceIte, Std.bind_assoc] at h
    obtain ⟨afterMark, ha, h⟩ := bind_eq_ok h
    have hadd := UScalar.add_equiv cursor 1#usize
    rw [ha] at hadd
    simp only [Result.match.ok] at hadd
    have ham : afterMark.val = cursor.val + 1 := by scalar_tac
    have hc := (List.getElem?_eq_some_iff.mp hm).1
    have hamb : afterMark.val ≤ bytes.val.length := by omega
    obtain ⟨⟨count, stop⟩, hd, h⟩ := bind_eq_ok h
    dsimp! only at h
    split at h
    · simp only [Std.bind_assoc, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    · rename_i hne
      simp only [bind_ok] at h
      obtain ⟨hdl, hdr, _, hdigits⟩ := json_digits_count hd hamb
      obtain ⟨hl, hr, hlo, hhi, hexp⟩ := exponent_result hsize hstart hdr h
      refine ⟨by omega, hr, hlo, hhi, ?_⟩
      refine ⟨'.' :: jsonAscii bytes afterMark.val stop.val, jsonAscii bytes stop.val out.val,
        ?_, Or.inr ⟨_, rfl, hdigits hne⟩, hexp⟩
      rw [jsonAscii_split bytes (by omega : cursor.val ≤ stop.val) hl,
        jsonAscii_split bytes (by omega : cursor.val ≤ afterMark.val) hdl,
        ham, jsonAscii_one hm]
      rfl
  · simp only [hm, ↓reduceIte, bind_ok] at h
    obtain ⟨hl, hr, hlo, hhi, hexp⟩ := exponent_result hsize hstart hcursor h
    exact ⟨hl, hr, hlo, hhi, [], _, by simp, Or.inl rfl, hexp⟩

private theorem integer_of_digits {cs : List Char} (hd : DecimalDigits cs)
    (hz : cs.length ≤ 1 ∨ cs.head? ≠ some '0') : JsonInteger cs := by
  cases cs with
  | nil => exact (hd.1 rfl).elim
  | cons c tail =>
    have hc := hd.2 c (by simp)
    by_cases he : c = '0'
    · subst c
      rcases hz with hz | hz
      · have ht : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hz; omega)
        exact Or.inl (ht ▸ rfl)
      · exact (hz rfl).elim
    · refine Or.inr ⟨c, tail, rfl, ?_, hc.2, ?_⟩
      · change 49 ≤ c.toNat
        have hl : 48 ≤ c.toNat := hc.1
        have hne : c.toNat ≠ 48 := by
          intro h
          exact he (Char.toNat_inj.mp h)
        omega
      · intro d hmem
        exact hd.2 d (by simp [hmem])

private theorem digits_integer {bytes : Slice U8} {cursor count stop : Usize}
    (hcursor : cursor.val ≤ bytes.val.length)
    (h : json.number.closure.Insts.CoreOpsFunctionFnTupleMut1UsizeUsize.call bytes cursor = ok (count, stop))
    (hne : count ≠ 0#usize)
    (hz : count.val ≤ 1 ∨ bytes.val[cursor.val]? ≠ some 48#u8) :
    JsonInteger (jsonAscii bytes cursor.val stop.val) := by
  obtain ⟨hl, hr, hc, hd⟩ := json_digits_count h hcursor
  apply integer_of_digits (hd hne)
  have hlength : (jsonAscii bytes cursor.val stop.val).length = count.val := by
    simp only [jsonAscii, List.length_map, List.slice, List.length_take, List.length_drop]
    omega
  rcases hz with hz | hz
  · exact Or.inl (hlength ▸ hz)
  · apply Or.inr
    intro hhead
    have hnonzero : count.val ≠ 0 := by intro hc; exact hne (UScalar.eq_of_val_eq hc)
    have hbound : cursor.val < bytes.val.length := by omega
    let b := bytes.val[cursor.val]
    have hb : bytes.val[cursor.val]? = some b := List.getElem?_eq_some_iff.mpr ⟨hbound, rfl⟩
    have hsplit := jsonAscii_split bytes (mid := cursor.val + 1) (by omega : cursor.val ≤ cursor.val + 1)
      (by omega : cursor.val + 1 ≤ stop.val)
    rw [jsonAscii_one hb] at hsplit
    change (jsonAscii bytes cursor.val stop.val).head? = some '0' at hhead
    rw [hsplit] at hhead
    have heq : Char.ofNat b.val = '0' := by simpa only [List.singleton_append, List.head?_cons, Option.some.injEq] using hhead
    have heval : b.val = 48 := by
      have he := congrArg Char.toNat heq
      rw [byte_char_nat] at he
      exact he
    have hbzero : b = 48#u8 := UScalar.eq_of_val_eq heval
    exact hz (hbzero ▸ hb)

private theorem integer_result {bytes : Slice U8} {start cursor out : Usize} {lo hi : U32}
    (hsize : bytes.val.length < U32.max) (hstart : start.val ≤ bytes.val.length)
    (hcursor : cursor.val ≤ bytes.val.length)
    (h : integer bytes start cursor = ok (.Ok (lo, hi), out)) :
    cursor.val ≤ out.val ∧ out.val ≤ bytes.val.length ∧ lo.val = start.val ∧ hi.val = out.val ∧
      ∃ int frac exp, jsonAscii bytes cursor.val out.val = int ++ frac ++ exp ∧ JsonInteger int ∧
        (frac = [] ∨ ∃ ds, frac = '.' :: ds ∧ DecimalDigits ds) ∧
        (exp = [] ∨ ∃ e sign ds, exp = e :: (sign ++ ds) ∧ (e = 'e' ∨ e = 'E') ∧
          (sign = [] ∨ sign = ['+'] ∨ sign = ['-']) ∧ DecimalDigits ds) := by
  unfold integer at h
  obtain ⟨⟨count, stop⟩, hd, h⟩ := bind_eq_ok h
  dsimp! only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  · rename_i hne
    obtain ⟨hdl, hdr, hcount, _⟩ := json_digits_count hd hcursor
    have finishInteger (hz : count.val ≤ 1 ∨ bytes.val[cursor.val]? ≠ some 48#u8)
        (h : fraction bytes start stop = ok (.Ok (lo, hi), out)) :
        cursor.val ≤ out.val ∧ out.val ≤ bytes.val.length ∧ lo.val = start.val ∧ hi.val = out.val ∧
          ∃ int frac exp, jsonAscii bytes cursor.val out.val = int ++ frac ++ exp ∧ JsonInteger int ∧
            (frac = [] ∨ ∃ ds, frac = '.' :: ds ∧ DecimalDigits ds) ∧
            (exp = [] ∨ ∃ e sign ds, exp = e :: (sign ++ ds) ∧ (e = 'e' ∨ e = 'E') ∧
              (sign = [] ∨ sign = ['+'] ∨ sign = ['-']) ∧ DecimalDigits ds) := by
      obtain ⟨hl, hr, hlo, hhi, frac, exp, hspan, hfrac, hexp⟩ := fraction_result hsize hstart hdr h
      refine ⟨by omega, hr, hlo, hhi, jsonAscii bytes cursor.val stop.val, frac, exp, ?_,
        digits_integer hcursor hd hne hz, hfrac, hexp⟩
      rw [jsonAscii_split bytes hdl hl, hspan, List.append_assoc]
    split at h
    · rename_i hmany
      simp only [Std.bind_assoc] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · simp only [Std.bind_assoc, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      · rename_i hzero
        simp only [bind_ok] at h
        apply finishInteger (Or.inr ?_) h
        intro hget
        have hindex : Slice.index_usize bytes cursor = ok 48#u8 := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hget]
        have he : b = 48#u8 := Result.ok_injective (hb.symm.trans hindex)
        exact hzero he
    · rename_i hmany
      simp only [bind_ok] at h
      apply finishInteger (Or.inl (by scalar_tac)) h

end NumberAssembly

/-- Successful generated number scanning consumes precisely a JSON number and returns its exact byte span. -/
theorem json_number_result {bytes : Slice U8} {cursor out : Usize} {lo hi : U32}
    (hsize : bytes.val.length < U32.max) (hcursor : cursor.val ≤ bytes.val.length)
    (h : json.number bytes cursor = ok (.Ok (lo, hi), out)) :
    cursor.val ≤ out.val ∧ out.val ≤ bytes.val.length ∧
      lo.val = cursor.val ∧ hi.val = out.val ∧ JsonNumber (jsonAscii bytes cursor.val out.val) := by
  rw [NumberAssembly.number_eq] at h
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    byte_test, bind_ok, decide_eq_true_eq] at h
  obtain ⟨afterSign, hs, h⟩ := bind_eq_ok h
  have hsign : ∃ sign, cursor.val ≤ afterSign.val ∧ afterSign.val ≤ bytes.val.length ∧
      jsonAscii bytes cursor.val afterSign.val = sign ∧ (sign = [] ∨ sign = ['-']) := by
    split at hs
    · rename_i hm
      have ha := UScalar.add_equiv cursor 1#usize
      rw [hs] at ha
      simp only [Result.match.ok] at ha
      have hb := (List.getElem?_eq_some_iff.mp hm).1
      refine ⟨['-'], by scalar_tac, by scalar_tac, ?_, Or.inr rfl⟩
      have he : afterSign.val = cursor.val + 1 := by scalar_tac
      rw [he]
      exact jsonAscii_one hm
    · cases Result.ok_injective hs
      exact ⟨[], Nat.le_refl _, hcursor, jsonAscii_self _ _, Or.inl rfl⟩
  obtain ⟨sign, hsl, hsr, hsgn, hsign⟩ := hsign
  obtain ⟨hl, hr, hlo, hhi, int, frac, exp, hspan, hint, hfrac, hexp⟩ :=
    NumberAssembly.integer_result hsize hcursor hsr h
  refine ⟨by omega, hr, hlo, hhi, sign, int, frac, exp, ?_, hsign, hint, hfrac, hexp⟩
  rw [jsonAscii_split bytes hsl hl, hsgn, hspan]
  simp only [List.append_assoc]

end

end Kernel.Proof.Reader
