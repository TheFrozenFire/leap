import Proof.Reader.JsonStringGrammar

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

private theorem fold_hex_ge (digits : List Nat) (n : Nat) :
    n ≤ digits.foldl (fun acc d => 16 * acc + d) n := by
  induction digits generalizing n with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have := ih (16*n+d)
    omega

private theorem byte_char_nat (b : U8) : (Char.ofNat b.val).toNat = b.val := by
  have hv : b.val.isValidChar := Or.inl (by have := b.hBounds; scalar_tac)
  simp only [Char.ofNat, dite_eq_left hv]
  rfl

/-- A valid hexadecimal iterator evaluates to its exact base-sixteen accumulation whenever the result fits. -/
@[step] theorem json_unicode_digits_complete (digits : List Nat)
    (iter : core.slice.iter.Iter U8) (unit : U32)
    (hd : List.Forall₂ HexDigit ((iter.slice.val.drop iter.i).map (fun b => Char.ofNat b.val)) digits)
    (hlimit : digits.foldl (fun acc d => 16*acc+d) unit.val ≤ U32.max) :
    json.unicode_escape_loop iter unit ⦃ r => ∃ out,
      r = .inl out ∧ out.val = digits.foldl (fun acc d => 16*acc+d) unit.val ⦄ := by
  induction digits generalizing iter unit with
  | nil =>
    have hnone : iter.slice.val.length ≤ iter.i := by
      have he := hd.length_eq
      simp only [List.length_map, List.length_drop, List.length_nil] at he
      omega
    have hnext : core.slice.iter.IteratorSliceIter.next iter = ok (none, iter) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hi
        have hi' : iter.i < iter.slice.val.length := hi
        omega
      · rfl
    unfold json.unicode_escape_loop
    rw [hnext]
    simp [spec_ok]
  | cons n digits ih =>
    have hi : iter.i < iter.slice.val.length := by
      have he := hd.length_eq
      simp only [List.length_map, List.length_drop, List.length_cons] at he
      omega
    rw [List.drop_eq_getElem_cons hi, List.map_cons] at hd
    obtain ⟨hbyte, hrest⟩ := List.forall₂_cons.mp hd
    let b := iter.slice.val[iter.i]
    change HexDigit (Char.ofNat b.val) n at hbyte
    let nextIter : core.slice.iter.Iter U8 := { iter with i := iter.i + 1 }
    have hfinal : 16*unit.val+n ≤ digits.foldl (fun acc d => 16*acc+d) (16*unit.val+n) :=
      fold_hex_ge digits _
    simp only [List.foldl_cons] at hlimit ⊢
    have finish (digit : U8) (hdigit : digit.val = n) :
        (do
          let product ← unit * 16#u32
          let digit32 ← lift (core.convert.num.FromU32U8.from digit)
          let nextUnit ← product + digit32
          json.unicode_escape_loop nextIter nextUnit) ⦃ r => ∃ out,
            r = .inl out ∧ out.val = digits.foldl (fun acc d => 16*acc+d) (16*unit.val+n) ⦄ := by
      step as ⟨product, hp⟩
      simp only [lift, bind_ok]
      step as ⟨nextUnit, hn⟩
      have hnext : nextUnit.val = 16*unit.val+n := by
        have hc := core.convert.num.FromU32U8.from_val_eq digit
        scalar_tac
      apply spec_mono (ih nextIter nextUnit hrest (by simpa only [hnext] using hlimit))
      rintro _ ⟨out, rfl, he⟩
      exact ⟨out, rfl, by simpa only [hnext] using he⟩
    have hnext : core.slice.iter.IteratorSliceIter.next iter = ok (some b, nextIter) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rfl
      · rename_i hn
        exact (hn (by exact hi)).elim
    unfold json.unicode_escape_loop
    rw [hnext]
    simp only [bind_ok]
    dsimp! only
    change HexDigit (Char.ofNat b.val) n at hbyte
    rcases hbyte with ⟨hl, hr, he⟩ | ⟨hl, hr, he⟩ | ⟨hl, hr, he⟩
    · change 48 ≤ (Char.ofNat b.val).toNat at hl
      change (Char.ofNat b.val).toNat ≤ 57 at hr
      change n = (Char.ofNat b.val).toNat - 48 at he
      rw [byte_char_nat] at hl hr he
      have h0 : 48#u8 ≤ b := by scalar_tac
      have h1 : b ≤ 57#u8 := by scalar_tac
      simp only [h0, h1, ↓reduceIte, Std.bind_assoc, bind_ok]
      step as ⟨digit, hdigit⟩
      exact finish digit (by scalar_tac)
    · change 97 ≤ (Char.ofNat b.val).toNat at hl
      change (Char.ofNat b.val).toNat ≤ 102 at hr
      change n = (Char.ofNat b.val).toNat - 97 + 10 at he
      rw [byte_char_nat] at hl hr he
      have h0 : 48#u8 ≤ b := by scalar_tac
      have h1 : ¬ b ≤ 57#u8 := by scalar_tac
      have h2 : 97#u8 ≤ b := by scalar_tac
      have h3 : b ≤ 102#u8 := by scalar_tac
      simp only [h0, h1, h2, h3, ↓reduceIte, Std.bind_assoc, bind_ok]
      step as ⟨diff, hd⟩
      step as ⟨digit, hdigit⟩
      exact finish digit (by scalar_tac)
    · change 65 ≤ (Char.ofNat b.val).toNat at hl
      change (Char.ofNat b.val).toNat ≤ 70 at hr
      change n = (Char.ofNat b.val).toNat - 65 + 10 at he
      rw [byte_char_nat] at hl hr he
      have h0 : 48#u8 ≤ b := by scalar_tac
      have h1 : ¬ b ≤ 57#u8 := by scalar_tac
      have h2 : ¬ 97#u8 ≤ b := by scalar_tac
      have h4 : 65#u8 ≤ b := by scalar_tac
      have h5 : b ≤ 70#u8 := by scalar_tac
      simp only [h0, h1, h2, h4, h5, ↓reduceIte, Std.bind_assoc, bind_ok]
      step as ⟨diff, hd⟩
      step as ⟨digit, hdigit⟩
      exact finish digit (by scalar_tac)

/-- Option-of-byte-slice inequality agrees with exact byte inequality. -/
@[step] theorem json_option_slice_ne_spec (actual : Option (Slice U8)) (expected : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      actual (some expected) ⦃ b => b = decide (actual ≠ some expected) ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  cases actual with
  | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, spec_ok]
  | some actual =>
    change (do
      let equal ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 actual expected
      ok (!equal)) ⦃ b => b = decide (some actual ≠ some expected) ⦄
    have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 actual expected
      (by intro x y; simp [core.cmp.impls.PartialEqU8.ne, spec_ok])
    apply spec_bind hs
    intro equal he
    cases equal <;> simp_all [spec_ok]

/-- A lexical Unicode escape evaluates successfully to precisely the hex quad's value. -/
@[step] theorem json_unicode_escape_complete {bytes : Slice U8} {at_ : Usize} {n : Nat}
    (hb : at_.val + 6 ≤ bytes.val.length)
    (hp : bytes.val.slice at_.val (at_.val + 2) = [92#u8, 117#u8])
    (hq : HexQuad (jsonAscii bytes (at_.val + 2) (at_.val + 6)) n) :
    json.unicode_escape bytes at_ ⦃ r => ∃ unit, r = .Ok unit ∧ unit.val = n ⦄ := by
  obtain ⟨a,b,c,d,x,y,z,w,hcs,ha,hb',hc,hd,hn⟩ := hq
  have hx := json_hex_digit_bound ha
  have hy := json_hex_digit_bound hb'
  have hz := json_hex_digit_bound hc
  have hw := json_hex_digit_bound hd
  have hmax : n < 65536 := by omega
  unfold json.unicode_escape
  step as ⟨mid, hm⟩
  have hmval : mid.val = at_.val + 2 := by scalar_tac
  have hmid : at_ ≤ mid ∧ mid.val ≤ bytes.val.length := by scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
    hmid, and_self, ↓reduceIte, bind_ok, lift]
  step as ⟨different, hdiff⟩
  have heq : different = false := by
    rw [hdiff]
    simp only [Option.some.injEq, Slice.eq_iff, Slice.from_val, Array.val_to_slice,
      Array.make_val, hmval, hp, ne_eq, not_true_eq_false, decide_false]
  simp only [heq, Bool.false_eq_true, ↓reduceIte]
  step as ⟨stop, hs⟩
  have hsval : stop.val = at_.val + 6 := by scalar_tac
  have hstop : mid ≤ stop ∧ stop.val ≤ bytes.val.length := by scalar_tac
  simp only [hstop, and_self, ↓reduceIte, bind_ok, core.option.Option.ok_or_else,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  let hex := bytes.val.slice (at_.val + 2) (at_.val + 6)
  have hdigits : List.Forall₂ HexDigit
      (hex.map (fun b => Char.ofNat b.val)) [x,y,z,w] := by
    change List.Forall₂ HexDigit (jsonAscii bytes (at_.val+2) (at_.val+6)) _
    rw [hcs]
    exact .cons ha (.cons hb' (.cons hc (.cons hd .nil)))
  have hfold : [x,y,z,w].foldl (fun acc d => 16*acc+d) 0 = n := by
    simp only [List.foldl_cons, List.foldl_nil]
    omega
  let hexSlice : Slice U8 := .from (bytes.val.slice mid.val stop.val) (by
    have := bytes.property
    simp only [List.slice, List.length_take, List.length_drop]
    omega)
  apply spec_bind (json_unicode_digits_complete [x,y,z,w] ⟨hexSlice,0⟩ 0#u32
    (by simpa only [List.drop_zero, hexSlice, Slice.from_val, hmval, hsval] using hdigits)
    (by simpa only [UScalar.ofNatCore_val_eq, hfold] using (show n ≤ U32.max by scalar_tac)))
  rintro _ ⟨unit, rfl, hu⟩
  simp only [spec_ok]
  exact ⟨unit, rfl, by simpa only [UScalar.ofNatCore_val_eq, hfold] using hu⟩

end

end Kernel.Proof.Reader
