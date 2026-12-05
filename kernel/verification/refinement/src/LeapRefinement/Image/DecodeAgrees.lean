module

public import LeapRefinement.Image.LoaderAgrees

/-!
# The extracted record decoders agree with the reading

Over an image `from_mapped` returned on an observed backing (`Loaded`), each decoder of
`snapshot/decode.rs` as extracted `Matches` its reading in `Records.lean`: it returns exactly when
the reading is `some`, and then the two values correspond.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- A specified computation returns its witness. -/
theorem spec_eq_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- An extracted computation agrees with a reading: it returns exactly when the reading is `some`,
and the two values are related by `R`. -/
def Matches {α β : Type} (r : Result α) (o : Option β) (R : α → β → Prop) : Prop :=
  (∀ x, r = ok x → ∃ y, o = some y ∧ R x y) ∧ (∀ y, o = some y → ∃ x, r = ok x ∧ R x y)

namespace Matches

theorem bind {α β γ δ : Type} {r : Result α} {o : Option β} {R : α → β → Prop}
    {f : α → Result γ} {g : β → Option δ} {S : γ → δ → Prop} (h : Matches r o R)
    (hf : ∀ x y, R x y → Matches (f x) (g y) S) :
    Matches (Std.bind r f) (o.bind g) S := by
  constructor
  · intro z hz
    obtain ⟨x, hx, hfx⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hz
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    obtain ⟨w, hw, hzw⟩ := (hf x y hxy).1 z hfx
    exact ⟨w, by rw [hy]; exact hw, hzw⟩
  · intro w hw
    obtain ⟨y, hy, hgy⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨x, hx, hxy⟩ := h.2 y hy
    obtain ⟨z, hz, hzw⟩ := (hf x y hxy).2 w hgy
    exact ⟨z, by rw [hx, Std.bind_ok]; exact hz, hzw⟩

theorem pure {α β : Type} {x : α} {y : β} {R : α → β → Prop} (h : R x y) :
    Matches (ok x) (some y) R :=
  ⟨fun _ hx => ⟨y, rfl, by cases Result.ok_injective hx; exact h⟩,
    fun _ hy => ⟨x, rfl, by cases Option.some.inj hy; exact h⟩⟩

theorem fail {α β : Type} {e : Error} {R : α → β → Prop} : Matches (Result.fail e) none R :=
  ⟨fun _ hx => by simp at hx, fun _ hy => by cases hy⟩

/-- Agreement from a total specification under a condition both sides imply when they return. -/
theorem of_spec {α β : Type} {r : Result α} {o : Option β} {R : α → β → Prop} (P : Prop)
    (hspec : P → r ⦃ x => ∃ y, o = some y ∧ R x y ⦄) (hr : ∀ x, r = ok x → P)
    (ho : ∀ y, o = some y → P) : Matches r o R := by
  constructor
  · intro x hx
    obtain ⟨x', hx', hy⟩ := spec_eq_ok (hspec (hr x hx))
    rw [hx] at hx'
    cases Result.ok_injective hx'
    exact hy
  · intro y hy
    obtain ⟨x, hx, y', hy', hxy⟩ := spec_eq_ok (hspec (ho y hy))
    rw [hy] at hy'
    cases Option.some.inj hy'
    exact ⟨x, hx, hxy⟩

end Matches

/-- An image `from_mapped` returned on a backing observed as `all`, with the directory `d` the
reading loads from it. -/
def Loaded (all : Slice U8) (d : Directory) (img : alloc.sync.Arc Kernel.flat.Image) : Prop :=
  ∃ (mapped : _root_.flat.Mapped) (f : ImageFormat), _root_.flat.observe mapped = ok (all, true) ∧
    loadDirectory f (bytesOf all) = .ok d ∧ ImageOf mapped (.Ok img) (.ok d)

theorem section_aligned (d : Directory) (id : Nat) (h : widths.getD (id - 1) 0 % 4 = 0) :
    (d.hi id - d.lo id) % 4 = 0 := by
  simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left]
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem WORDS_val : Kernel.flat.WORDS.val = WORDS := by
  unfold Kernel.flat.WORDS; rfl

theorem DECLS_val : Kernel.flat.DECLS.val = DECLS := by
  unfold Kernel.flat.DECLS; rfl

theorem u32_usize_cast_val (w64 : System.Platform.numBits = 64) (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hs := usize_size_64 w64
  have hx := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  rw [UScalar.size_def] at hs
  simp only [UScalarTy.numBits] at hx
  omega

/-- The slice `[start, start + len)` of a list, element by element. -/
theorem slice_range {α : Type} [Inhabited α] (l : List α) (start len : Nat)
    (h : start + len ≤ l.length) :
    l.slice start (start + len) = (List.range len).map (fun k => l[start + k]!) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len
  · rw [slice_getElem? _ _ _ _ (by omega), List.getElem?_map, List.getElem?_range hk]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show start + k < l.length by omega)]
  · rw [List.getElem?_eq_none (by simp [List.slice]; omega), List.getElem?_eq_none (by simp; omega)]

/-- `decode::words`: the reading's `poolWords`. -/
theorem words_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (off len : U32) :
    Matches (Kernel.snapshot.decode.words img off len) (poolWords (bytesOf all) d off.val len.val)
      (fun s ws => s.val.map (·.val) = ws) := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hL
  have hw : (d.hi Kernel.flat.WORDS.val - d.lo Kernel.flat.WORDS.val) % 4 = 0 := by
    rw [WORDS_val]; exact section_aligned d WORDS (by decide)
  obtain ⟨ws, hws, hwl, hwv⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg
    Kernel.flat.WORDS (by rw [WORDS_val]; decide) (by rw [WORDS_val]; decide) hw)
  rw [WORDS_val] at hwl hwv
  have hoff := u32_usize_cast_val w64 off
  have hlen := u32_usize_cast_val w64 len
  have hend : (Usize.wrapping_add (UScalar.cast .Usize off) (UScalar.cast .Usize len)).val =
      off.val + len.val := by
    have hs := usize_size_64 w64
    have := off.hBounds; have := len.hBounds
    simp only [UScalarTy.numBits] at *
    rw [Usize.wrapping_add_val_eq, hoff, hlen, Nat.mod_eq_of_lt (by omega)]
  unfold Kernel.snapshot.decode.words
  simp only [hws, lift, Std.bind_ok, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  unfold poolWords u32Slice
  have hlen' : ws.length = ws.val.length := rfl
  split
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hend, hlen'] at hc
    rw [if_pos (by omega), mapM_some_map _ (fun k => (ws.val[off.val + k]!).val) _
      (fun k hk => by rw [List.mem_range] at hk; exact hwv _ (by omega))]
    apply Matches.pure
    simp only [Slice.from_val, hoff, hend, slice_range ws.val off.val len.val (by omega), List.map_map]
    rfl
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hend, hlen'] at hc
    rw [if_neg (by omega)]
    exact Matches.fail

/-- `decode::record`: the reading's `record`, failing exactly where the offset overflows or the
record leaves the section. -/
theorem record_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 4 = 0) (width i : Usize) :
    Matches (Kernel.snapshot.decode.record img id width i)
      (record (bytesOf all) d id.val width.val i.val) (fun s l => s.val.map (·.val) = l) := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hL
  obtain ⟨ws, hws, hwl, hwv⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg id h1 h17 hw)
  have hs := usize_size_64 w64
  have hmaxv : Usize.max = 2 ^ 64 - 1 := by
    have : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    omega
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  have hlen := Slice.length_ineq all
  have hlen' : ws.length = ws.val.length := rfl
  unfold Kernel.snapshot.decode.record record u32Slice
  have hmul := Usize.checked_mul_bv_spec i width
  rcases hm : i.checked_mul width with _ | z
  · rw [hm] at hmul
    simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption, Std.bind_fail]
    rw [if_neg (by omega)]
    exact Matches.fail
  rw [hm] at hmul
  obtain ⟨-, hz, -⟩ := hmul
  simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption, hws,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hend : (Usize.wrapping_add z width).val = (i.val * width.val + width.val) % 2 ^ 64 := by
    rw [Usize.wrapping_add_val_eq, hz, hs]
  have hwb := width.hBounds
  simp only [UScalarTy.numBits] at hwb
  rw [w64] at hwb
  split
  · rename_i hc
    simp only [UScalar.le_equiv, hend, hz, hlen'] at hc
    have hno : i.val * width.val + width.val < 2 ^ 64 := by
      by_contra hn
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hc
      omega
    rw [Nat.mod_eq_of_lt hno] at hc
    rw [if_pos (by omega), mapM_some_map _ (fun k => (ws.val[i.val * width.val + k]!).val) _
      (fun k hk => by rw [List.mem_range] at hk; exact hwv _ (by omega))]
    apply Matches.pure
    simp only [Slice.from_val, hz, hend, Nat.mod_eq_of_lt hno,
      slice_range ws.val (i.val * width.val) width.val (by omega), List.map_map]
    rfl
  · rename_i hc
    simp only [UScalar.le_equiv, hend, hz, hlen'] at hc
    rw [if_neg (by
      intro hr
      apply hc
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)]
    exact Matches.fail

theorem BYTES_val : Kernel.flat.BYTES.val = BYTES := by
  unfold Kernel.flat.BYTES; rfl

/-- A word widened to 64 bits and shifted left by 32 keeps its bits. -/
theorem shl32_val (x : U32) :
    (Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x) 32#i32).val = x.val * 2 ^ 32 := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hc : (UScalar.cast .U64 x).val = x.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hs : (32#i32 : I32).bv.toNat % UScalarTy.U64.numBits = 32 := by decide
  simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs] at hc ⊢
  change ((UScalar.cast .U64 x).bv <<< 32).toNat = _
  rw [BitVec.toNat_shiftLeft, hc, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.numBits]
  calc x.bv.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos 32)
    _ = 2 ^ 64 := by norm_num

theorem slice_slice {α : Type} (l : List α) (a b o n : Nat) (h : a + o + n ≤ b) :
    (l.slice a b).slice o (o + n) = l.slice (a + o) (a + o + n) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [slice_getElem? _ _ _ _ (by omega), slice_getElem? _ _ _ _ (by omega),
      slice_getElem? _ _ _ _ (by omega)]
    congr 1; omega
  · rw [List.getElem?_eq_none (by simp [List.slice]; omega),
      List.getElem?_eq_none (by simp [List.slice]; omega)]

/-- `decode::bytes`: the reading's `poolBytes`. -/
theorem bytes_matches (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img) (lo hi len : U32) :
    Matches (Kernel.snapshot.decode.bytes img lo hi len)
      (poolBytes (bytesOf all) d lo.val hi.val len.val)
      (fun s l => s.val.map (fun x => UInt8.ofNat x.val) = l) := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hL
  have h1 : 1 ≤ Kernel.flat.BYTES.val := by rw [BYTES_val]; decide
  have h17 : Kernel.flat.BYTES.val ≤ sectionCount := by rw [BYTES_val]; decide
  obtain ⟨sb, hsb, hsbv⟩ := spec_eq_ok (section_bytes_spec mapped all hobs hd himg _ h1 h17)
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  rw [BYTES_val] at hle hsbv
  change sb.val = List.slice (d.lo BYTES) (d.hi BYTES) all.val at hsbv
  have hlohi : d.lo BYTES ≤ d.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  change d.hi BYTES ≤ _ at hle
  have hlen := Slice.length_ineq all
  have hs := usize_size_64 w64
  have hmaxv : Usize.max = 2 ^ 64 - 1 := by
    have : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    omega
  have hlo : lo.val < 2 ^ 32 := by have := lo.hBounds; simpa [UScalarTy.numBits] using this
  have hhi : hi.val < 2 ^ 32 := by have := hi.hBounds; simpa [UScalarTy.numBits] using this
  have hlov : (UScalar.cast .U64 lo).val = lo.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hoffv : (UScalar.cast .U64 lo ||| Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hi) 32#i32).val =
      lo.val + hi.val * 2 ^ 32 := by
    rw [UScalar.val_or, hlov, shl32_val, ← Nat.shiftLeft_eq, or_shl_add _ _ _ hlo, Nat.shiftLeft_eq]
  obtain ⟨r, hr, hrv⟩ := spec_eq_ok (try_from_usize_spec
    (UScalar.cast .U64 lo ||| Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hi) 32#i32))
  rw [if_pos (by rw [hoffv, hmaxv]; omega)] at hrv
  obtain ⟨off, rfl, hoff⟩ := hrv
  rw [hoffv] at hoff
  have hlenv := u32_usize_cast_val w64 len
  have hbytes : Kernel.flat.Image.bytes img = Kernel.flat.Image.section_bytes img Kernel.flat.BYTES := rfl
  unfold Kernel.snapshot.decode.bytes
  simp only [lift, Std.bind_ok, hr, core.result.Result.expect, hbytes, hsb]
  unfold poolBytes
  simp only [bytesAt_bytesOf, bytesOf_size]
  have hadd := Usize.checked_add_bv_spec off (UScalar.cast .Usize len)
  rcases ha : off.checked_add (UScalar.cast .Usize len) with _ | z
  · rw [ha] at hadd
    simp only [core.option.Option.expect, ofOption, Std.bind_fail]
    rw [if_neg (by rw [hoff, hlenv] at hadd; omega)]
    exact Matches.fail
  rw [ha] at hadd
  obtain ⟨-, hz, -⟩ := hadd
  rw [hoff, hlenv] at hz
  simp only [core.option.Option.expect, ofOption, Std.bind_ok, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hsbl : sb.length = sb.val.length := rfl
  have hsbl' : sb.val.length = d.hi BYTES - d.lo BYTES := by
    rw [hsbv]; simp only [List.slice, List.length_take, List.length_drop]; omega
  split
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hz, hsbl, hsbl'] at hc
    rw [if_pos (by omega), if_pos (by omega)]
    apply Matches.pure
    simp only [Slice.from_val, hoff, hz, hsbv]
    rw [slice_slice _ _ _ _ _ (by omega)]
  · rename_i hc
    simp only [UScalar.le_equiv, hoff, hz, hsbl, hsbl'] at hc
    rw [if_neg (by omega)]
    exact Matches.fail

end Leap.Image
