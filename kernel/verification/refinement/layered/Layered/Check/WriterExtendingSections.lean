import Layered.Check.WriterFreshSections

/-!
# Extending-Branch Section Decomposition for Row 16 (`WriterDecodes`)

Decomposes `ExtendingWriterDecodes` (`Layered.Check.WriterDecodes`) into per-section writer specs for
`encode` over an input that extends a loaded flat image `baseImg`. Every term, level and name
section is the base image's section bytes followed by records for the arena suffix past the base's
record count (`BaseSectionAppended`). `LEVEL_TABLE`, `NAME_TABLE` and `DISPLAY_TABLE` restart from the
base tables (`HashesFromBaseTableSpec`). `DECLS` merges the base records that the input neither
overrides nor removes with the input's local declarations, in ascending name order (`WriteDeclsExtendingSpec`,
over `IsOverriddenOrRemovedSpec` and `SortedLocalEntriesSpec`). `HINTS`/`HINT_TABLE` merge each key's base
bucket with the input's own hints (`WriteHintsExtendingSpec`). `WORDS` and `BYTES` are the base's
pools followed by the pools the suffix records extend (`BasePoolsPrefix`).

`base_image_reads` ties the base image's accessors to the backing `ExtendingBaseWitness` loaded
it from, so the base sections decode to the witness's `baseV`, which agrees with the input's
arena prefixes.
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Refinement.Models

/-! ### 1. The base image and its backing -/

private theorem flatDecode_aligned {α : Type} {width : Usize} {word : Array U8 width → α}
    {bs : List U8} {ws : Slice α} (h : KernelModel.FlatCast.decode word bs = some ws) :
    bs.length % width.val = 0 := by
  unfold KernelModel.FlatCast.decode at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, ne_eq, Decidable.not_not] at hc
    exact hc.2

/-- The accessors of a loaded image return (`u32s` on word-aligned sections), and read the sections of
the backing it was loaded from. -/
theorem base_image_reads {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20) :
    (∃ sb, flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb ∧
      sectionBytes (bytesOf all) d sec.val = some (bytesN sb.val)) ∧
    (∃ n, flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok n ∧ n.val = d.countOf sec.val) ∧
    (widths.getD (sec.val - 1) 0 % 4 = 0 → ∃ ws, flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) ∧
    (∀ ws, flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws →
      ∀ j (hj : j < ws.val.length), u32At (bytesOf all) d sec.val j = some (ws.val[j]'hj).val) ∧
    (∀ ws, flat.Image.u64s (alloc.sync.Arc.deref img) sec = Result.ok ws →
      ∀ j (hj : j < ws.val.length), u64At (bytesOf all) d sec.val j = some (ws.val[j]'hj).val) := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hderef : alloc.sync.Arc.deref img = img := rfl
  simp only [hderef]
  have h17 : sec.val ≤ sectionCount := h20
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  have hlohi : d.lo sec.val ≤ d.hi sec.val := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hhi : (d.rangeOf sec.val).2 = d.hi sec.val := rfl
  have hlo : (d.rangeOf sec.val).1 = d.lo sec.val := rfl
  rw [hhi] at hle
  obtain ⟨sb, hsb, hsbv⟩ := spec_eq_ok (section_bytes_spec mapped all hobs hd himg sec h1 h17)
  rw [hlo, hhi] at hsbv
  have hsbl : sb.val.length = d.hi sec.val - d.lo sec.val := by rw [hsbv]; simp [List.slice]; omega
  refine ⟨⟨sb, hsb, ?_⟩, spec_eq_ok (records_spec mapped all hobs hd himg sec h1 h17), ?_, ?_, ?_⟩
  · unfold sectionBytes
    rw [bytesAt_bytesOf, ite_eq_left (by omega), hsbv, Nat.add_sub_cancel' hlohi]
    rfl
  · intro hw
    obtain ⟨ws, hws, -⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg sec h1 h17 (section_aligned d _ hw))
    exact ⟨ws, hws⟩
  · intro ws hws j hj
    have hws' := hws
    rw [u32s_eq, hsb, Std.bind_ok] at hws'
    simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32] at hws'
    have hal : sb.val.length % (4#usize : Usize).val = 0 := by
      split at hws'
      · rename_i xs hx; exact flatDecode_aligned hx
      · simp at hws'
    have h4 : (4#usize : Usize).val = 4 := by scalar_tac
    rw [h4, hsbl] at hal
    obtain ⟨ws', hws'', -, hv⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg sec h1 h17 hal)
    have hww : ws' = ws := Result.ok_injective (hws''.symm.trans hws)
    subst hww
    rw [hv j hj, getElem!_pos ws'.val j hj]
  · intro ws hws j hj
    have hws' := hws
    rw [u64s_eq, hsb, Std.bind_ok] at hws'
    simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU64] at hws'
    have hal : sb.val.length % (8#usize : Usize).val = 0 := by
      split at hws'
      · rename_i xs hx; exact flatDecode_aligned hx
      · simp at hws'
    have h8 : (8#usize : Usize).val = 8 := by scalar_tac
    rw [h8, hsbl] at hal
    obtain ⟨ws', hws'', -, hv⟩ := spec_eq_ok (u64s_spec mapped all hobs hd himg sec h1 h17 hal)
    have hww : ws' = ws := Result.ok_injective (hws''.symm.trans hws)
    subst hww
    rw [hv j hj, getElem!_pos ws'.val j hj]

/-- Section `sec` of the writer moved from `(d0, c0)` to `(d1, c1)` by appending the base image's bytes
of `sec` and then `suffix`, leaving every other section alone; `n` is the base's record count. -/
def BaseSectionAppended (img : alloc.sync.Arc flat.Image) (sec : Usize) (n : Nat)
    (d0 : List (List U8)) (c0 : List U8) (d1 : List (List U8)) (c1 : List U8) (suffix : List U8) : Prop :=
  ∃ sb rn, flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb ∧
    flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok rn ∧ rn.val = n ∧
    d0.length ≤ d1.length ∧
    (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
    secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ sb.val ++ suffix

/-- An image's `WORDS` and `BYTES` pools start with the base image's. -/
def BasePoolsPrefix (img : alloc.sync.Arc flat.Image) (Wd : List Nat) (Bd : List UInt8) : Prop :=
  ∃ ws bs, flat.Image.u32s (alloc.sync.Arc.deref img) flat.WORDS = Result.ok ws ∧
    flat.Image.section_bytes (alloc.sync.Arc.deref img) flat.BYTES = Result.ok bs ∧
    wordsN ws.val <+: Wd ∧ bytesN bs.val <+: Bd

/-! ### 2. Extending-branch section writer specs (mechanical for the prover) -/

/-- Extending `write_packed_nodes`: copies the base's `PACKED_NODES`, appends 4 words per suffix node,
and returns the base's canonical `FREE_NAMES` pairs and all its `FREE_BOUNDS` pairs followed by the
suffix's, in increasing node-id order. -/
def WritePackedNodesExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (fnames fbounds : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_packed_nodes wi si x0 input (some baseImg) = Result.ok (.Ok (fnames, fbounds), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (packedWords : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.PACKED_NODES n d0 c0 d1 c1 (leBytes32 packedWords) ∧
        n ≤ arenaLen input.t.scope.packed ∧
        packedWords.length = 4 * (arenaLen input.t.scope.packed - n) ∧
        (∀ i (p : scope_backend.PackedNode), n ≤ i → i < arenaLen input.t.scope.packed →
          arenaCell input.t.scope.packed i = some p →
          ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
            (packedWords.drop (4 * (i - n))).take 4 = rw.val) ∧
        (∃ fnPairs : List (Nat × Nat),
          fnames.val.length = 2 * fnPairs.length ∧
          (∀ k (hk : k < fnPairs.length) (h0 : 2 * k < fnames.val.length) (h1 : 2 * k + 1 < fnames.val.length),
            (fnames.val[2 * k]'h0).val = fnPairs[k].1 ∧
            (fnames.val[2 * k + 1]'h1).val = fnPairs[k].2) ∧
          fnPairs.Perm
            ((List.range (arenaLen input.t.scope.packed)).filterMap fun i =>
              match termCell input.t.scope i with
              | some (.Free v) => some (v.val, i)
              | _ => none)) ∧
        (∃ fbPairs : List (Nat × Nat),
          fbounds.val.length = 2 * fbPairs.length ∧
          (∀ k (hk : k < fbPairs.length) (h0 : 2 * k < fbounds.val.length) (h1 : 2 * k + 1 < fbounds.val.length),
            (fbounds.val[2 * k]'h0).val = fbPairs[k].1 ∧
            (fbounds.val[2 * k + 1]'h1).val = fbPairs[k].2) ∧
          freeBoundsOK (arenaLen input.t.scope.packed) fbPairs = true ∧
          ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode) (e f : U32),
            e.val = i →
            arenaCell input.t.scope.packed i = some p →
            ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
            scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
            (i, f.val) ∈ fbPairs)


theorem writePackedNodesExtendingSpec : WritePackedNodesExtendingSpec := by
  sorry
/-- Extending `write_extra`: copies the base's `EXTRA` and appends 2 words per suffix entry. -/
def WriteExtraExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_extra wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.EXTRA n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.extra ∧
        ws.length = 2 * (arenaLen input.t.scope.extra - n) ∧
        ∀ i (pair : Array U32 2#usize), n ≤ i → i < arenaLen input.t.scope.extra →
          arenaCell input.t.scope.extra i = some pair →
          (ws.drop (2 * (i - n))).take 2 = pair.val


theorem writeExtraExtendingSpec : WriteExtraExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_extra at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.extra :=
      arena_len_eq hn (Nat.le_trans hok.extraBound u32_max_le_usize_max)
    have hrnVal : rn.val = hb.baseDir.countOf flat.EXTRA.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_EXTRA_val]; decide) (by rw [sec_EXTRA_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.EXTRA.val = EXTRA from sec_EXTRA_val]; exact hb.extraLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_extra_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl x2 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hcell⟩ := hspec dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun i pair hge hi hc => hcell i pair hge (hnVal ▸ hi) hc⟩
      · rw [hother1 j (by rw [← show flat.EXTRA.val = EXTRA from sec_EXTRA_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.EXTRA.val = EXTRA from sec_EXTRA_val, hsec1, ← show flat.EXTRA.val = EXTRA from sec_EXTRA_val, hsec0, ite_eq_left rfl]
/-- Extending `write_level_args`: copies the base's `LEVEL_ARGS` and appends 1 word per suffix entry. -/
def WriteLevelArgsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_level_args wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.LEVEL_ARGS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.level_args ∧
        ws.length = arenaLen input.t.scope.level_args - n ∧
        ∀ i (hi : i - n < ws.length) (w : U32), n ≤ i →
          arenaCell input.t.scope.level_args i = some w →
          ws[i - n]'hi = w


theorem writeLevelArgsExtendingSpec : WriteLevelArgsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_level_args at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.level_args :=
      arena_len_eq hn (Nat.le_trans (by have := hok.levelArgsBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max)
    have hrnVal : rn.val = hb.baseDir.countOf flat.LEVEL_ARGS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_LEVEL_ARGS_val]; decide) (by rw [sec_LEVEL_ARGS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val]; exact hb.levelArgsLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_level_args_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl x2 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hcell⟩ := hspec dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun i hi w hge hc => hcell i hi w hge hc⟩
      · rw [hother1 j (by rw [← show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val, hsec1, ← show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val, hsec0, ite_eq_left rfl]
/-- Extending `write_wide_masks`: copies the base's `WIDE_MASKS` and appends 1 `u64` per suffix entry. -/
def WriteWideMasksExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_wide_masks wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U64),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.WIDE_MASKS n d0 c0 d1 c1 (leBytes64 ws) ∧
        n ≤ arenaLen input.t.scope.wide_masks ∧
        ws.length = arenaLen input.t.scope.wide_masks - n ∧
        ∀ i (hi : i - n < ws.length) (w : U64), n ≤ i →
          arenaCell input.t.scope.wide_masks i = some w →
          ws[i - n]'hi = w


theorem writeWideMasksExtendingSpec : WriteWideMasksExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_wide_masks at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.wide_masks :=
      arena_len_eq hn (Nat.le_trans (by have := hok.wideMasksBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max)
    have hrnVal : rn.val = hb.baseDir.countOf flat.WIDE_MASKS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_WIDE_MASKS_val]; decide) (by rw [sec_WIDE_MASKS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val]; exact hb.wideMasksLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_wide_masks_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl x2 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hcell⟩ := hspec dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun i hi w hge hc => hcell i hi w hge hc⟩
      · rw [hother1 j (by rw [← show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val, hsec1, ← show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val, hsec0, ite_eq_left rfl]
/-- Extending `write_nats`: copies the base's `NATS` and appends 3 words per suffix entry, whose byte
ranges the extended `pool` (based past the base's `BYTES`) holds. -/
def WriteNatsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_nats wi si x0 input (some baseImg) p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.NATS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.nats ∧
        ws.length = 3 * (arenaLen input.t.scope.nats - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NATS = arenaLen input.t.scope.nats →
          (∀ i, n ≤ i → i < arenaLen input.t.scope.nats →
            record b dir NATS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (nv : alloc.sync.Arc _root_.num_bigint.biguint.BigUint), n ≤ i → i < arenaLen input.t.scope.nats →
            arenaCell input.t.scope.nats i = some nv →
            decodeNat b dir i = some nv.val


theorem writeNatsExtendingSpec : WriteNatsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 hs hok ⟨hb⟩ hcall
  unfold snapshot.encode.write_nats at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.nats :=
      arena_len_eq hn (Nat.le_trans hok.natsBound u32_max_le_usize_max)
    have hrnVal : rn.val = hb.baseDir.countOf flat.NATS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_NATS_val]; decide) (by rw [sec_NATS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.NATS.val = NATS from sec_NATS_val]; exact hb.natsLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_nats_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid p0 s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl pair =>
      rcases pair with ⟨x2, p2⟩
      obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      obtain ⟨hext, hbody⟩ := hspec
      refine ⟨hext, fun d0 c0 hx0 => ?_⟩
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun b dir Wd Bd hpr hpin _ hrecs i nv hge hi hc =>
          hdec b dir Wd Bd hpr hpin (fun j hj1 hj2 => hrecs j hj1 (hnVal ▸ hj2))
            i nv hge (hnVal ▸ hi) hc⟩
      · rw [hother1 j (by rw [← show flat.NATS.val = NATS from sec_NATS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.NATS.val = NATS from sec_NATS_val, hsec1, ← show flat.NATS.val = NATS from sec_NATS_val, hsec0, ite_eq_left rfl]
/-- Extending `write_strs`: as `WriteNatsExtendingSpec` for `STRS`. -/
def WriteStrsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_strs wi si x0 input (some baseImg) p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.STRS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.strs ∧
        ws.length = 3 * (arenaLen input.t.scope.strs - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf STRS = arenaLen input.t.scope.strs →
          (∀ i, n ≤ i → i < arenaLen input.t.scope.strs →
            record b dir STRS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (s : alloc.sync.Arc String), n ≤ i → i < arenaLen input.t.scope.strs →
            arenaCell input.t.scope.strs i = some s →
            decodeStr b dir i = some s


theorem writeStrsExtendingSpec : WriteStrsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 hs hok ⟨hb⟩ hcall
  unfold snapshot.encode.write_strs at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.strs :=
      arena_len_eq hn (Nat.le_trans hok.strsBound u32_max_le_usize_max)
    have hrnVal : rn.val = hb.baseDir.countOf flat.STRS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_STRS_val]; decide) (by rw [sec_STRS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.STRS.val = STRS from sec_STRS_val]; exact hb.strsLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_strs_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid p0 s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl pair =>
      rcases pair with ⟨x2, p2⟩
      obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      obtain ⟨hext, hbody⟩ := hspec
      refine ⟨hext, fun d0 c0 hx0 => ?_⟩
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun b dir Wd Bd hpr hpin _ hrecs i sv hge hi hc =>
          hdec b dir Wd Bd hpr hpin (fun j hj1 hj2 => hrecs j hj1 (hnVal ▸ hj2))
            i sv hge (hnVal ▸ hi) hc⟩
      · rw [hother1 j (by rw [← show flat.STRS.val = STRS from sec_STRS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.STRS.val = STRS from sec_STRS_val, hsec1, ← show flat.STRS.val = STRS from sec_STRS_val, hsec0, ite_eq_left rfl]
/-- `hashes_from_base_table`: from a base table whose nonzero slots name ids of `H` under their
hashes (the slot clause of `BaseHashTableOK`), a returning call recovers `H` in its first `|H|` slots
of a vector of length `totalLen`; its own assertions give each id once and every id. -/
def HashesFromBaseTableSpec : Prop :=
  ∀ (old : Slice U64) (baseLen totalLen : Usize) (hs : alloc.vec.Vec U32) (H : List Nat),
    (∀ s (hsl : s < old.val.length), (old.val[s]'hsl).val ≠ 0 →
      0 < (old.val[s]'hsl).val % 2 ^ 32 ∧
      ∃ hlt : (old.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
        (old.val[s]'hsl).val / 2 ^ 32 = H[(old.val[s]'hsl).val % 2 ^ 32 - 1]'hlt) →
    H.length = baseLen.val →
    baseLen.val ≤ totalLen.val →
    snapshot.encode.hashes_from_base_table old baseLen totalLen = Result.ok hs →
    hs.val.length = totalLen.val ∧
    ∀ i (hH : i < H.length) (h : i < hs.val.length), (hs.val[i]'h).val = H[i]'hH

/-- Extending `write_levels`: copies the base's `LEVELS`, appends 3 words per suffix level, and returns
`level_hashes` matching `levelHash ∘ levelView` on every level. -/
def WriteLevelsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (lh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_levels wi si x0 input (some baseImg) = Result.ok (.Ok lh, x1) →
    lh.val.length = arenaLen input.t.u.levels ∧
    (∀ i (hi : i < lh.val.length) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u →
      (lh.val[i]'hi).val = levelHash (levelView u)) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.LEVELS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.u.levels ∧
        ws.length = 3 * (arenaLen input.t.u.levels - n) ∧
        ∀ (b : ByteArray) (dir : Directory),
          dir.countOf LEVELS = arenaLen input.t.u.levels →
          (∀ i, n ≤ i → i < arenaLen input.t.u.levels →
            record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (u : level_ast.Univ), n ≤ i → i < arenaLen input.t.u.levels →
            arenaCell input.t.u.levels i = some u →
            decodeLevel b dir i = some (levelView u)


private def bitSet (bits : alloc.vec.Vec U64) (id : Nat) : Prop :=
  ∃ h : id / 64 < bits.val.length, (bits.val[id / 64]'h).val.testBit (id % 64) = true

private theorem not_mem_erase_of_nodup {a : Nat} : ∀ {l : List Nat}, l.Nodup → a ∉ l.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    unfold List.erase
    by_cases h : x == a
    · have hxa : x = a := of_decide_eq_true h
      subst hxa; simp [hnd.1]
    · simp only [h, List.mem_cons, not_or]
      exact ⟨fun hax => h (decide_eq_true hax.symm), not_mem_erase_of_nodup hnd.2⟩

private theorem nodup_length_le_range :
    ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, a :: _, _, hsub => absurd (hsub a (List.mem_cons_self ..)) (by omega)
  | n + 1, l, hnd, hsub => by
    by_cases hmem : n ∈ l
    · have heraseNd : (l.erase n).Nodup := hnd.erase n
      have heraseSub : ∀ x ∈ l.erase n, x < n := by
        intro x hx
        have hxL : x ∈ l := List.mem_of_mem_erase hx
        have hlt := hsub x hxL
        have hne : x ≠ n := fun hEq => not_mem_erase_of_nodup hnd (hEq ▸ hx)
        omega
      have ih := nodup_length_le_range n (l.erase n) heraseNd heraseSub
      have hlen := List.length_erase_of_mem hmem
      omega
    · have hsub' : ∀ x ∈ l, x < n := by
        intro x hx
        have hlt := hsub x hx
        have hne : x ≠ n := fun hEq => hmem (hEq ▸ hx)
        omega
      exact Nat.le_succ_of_le (nodup_length_le_range n l hnd hsub')

private theorem u64At_lt_countOf {b : ByteArray} {d : Directory} {sec i v : Nat}
    (hw : widths.getD (sec - 1) 0 = 8) (h : u64At b d sec i = some v) :
    i < d.countOf sec := by
  unfold u64At wordAt at h
  split at h
  · rename_i hle
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, hw] at hle
    omega
  · cases h

private theorem u64_and_val (a b : U64) : (a &&& b).val = a.val &&& b.val :=
  BitVec.toNat_and a.bv b.bv

private theorem u64_or_val (a b : U64) : (a ||| b).val = a.val ||| b.val :=
  BitVec.toNat_or a.bv b.bv

private theorem usize_and_val (a b : Usize) : (a &&& b).val = a.val &&& b.val :=
  BitVec.toNat_and a.bv b.bv

private theorem hashes_from_base_table_loop_spec (baseLen totalLen : Usize) (H : List Nat)
    (hHlen : H.length = baseLen.val) (hle : baseLen.val ≤ totalLen.val) :
    ∀ (iter : core.slice.iter.Iter U64)
      (hs0 : alloc.vec.Vec U32) (bits0 : alloc.vec.Vec U64) (seen0 : Usize)
      (hs1 : alloc.vec.Vec U32) (seen1 : Usize) (seenL : List Nat),
      (∀ s (hsl : s < iter.slice.val.length), iter.i ≤ s → (iter.slice.val[s]'hsl).val ≠ 0 →
        0 < (iter.slice.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (iter.slice.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
          (iter.slice.val[s]'hsl).val / 2 ^ 32 = H[(iter.slice.val[s]'hsl).val % 2 ^ 32 - 1]'hlt) →
      hs0.val.length = totalLen.val →
      (∀ id, id < baseLen.val → id / 64 < bits0.val.length) →
      seenL.Nodup →
      (∀ id ∈ seenL, id < baseLen.val) →
      seenL.length = seen0.val →
      (∀ id, id < baseLen.val → (id ∈ seenL ↔ bitSet bits0 id)) →
      (∀ id ∈ seenL, ∀ (h1 : id < hs0.val.length) (h2 : id < H.length), (hs0.val[id]'h1).val = H[id]'h2) →
      snapshot.encode.hashes_from_base_table_loop iter baseLen hs0 bits0 seen0 = Result.ok (hs1, seen1) →
      hs1.val.length = totalLen.val ∧
      ∃ seenL' : List Nat,
        seenL'.Nodup ∧
        (∀ id ∈ seenL', id < baseLen.val) ∧
        seenL'.length = seen1.val ∧
        ∀ id ∈ seenL', ∀ (h1 : id < hs1.val.length) (h2 : id < H.length), (hs1.val[id]'h1).val = H[id]'h2 := by
  partial_induct snapshot.encode.hashes_from_base_table_loop
  intro loop ih iter hs0 bits0 seen0 hs1 seen1 seenL hOld hhs0 hbitsLen hnd hmemLt hseenLen hbitsIff hhsVal hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hOld1 : ∀ s (hsl : s < iter.slice.val.length), iter.i + 1 ≤ s → (iter.slice.val[s]'hsl).val ≠ 0 →
        0 < (iter.slice.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (iter.slice.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
          (iter.slice.val[s]'hsl).val / 2 ^ 32 = H[(iter.slice.val[s]'hsl).val % 2 ^ 32 - 1]'hlt :=
      fun s hsl hs => hOld s hsl (by omega)
    change (if _ then _ else _) = _ at hcall
    set entry := iter.slice.val[iter.i]'hlt'
    have hentryEq : entry = iter.slice.val[iter.i]'hlt' := rfl
    split at hcall
    · rename_i hne
      have heNe : entry.val ≠ 0 := by
        intro hz
        have h0 : entry = 0#u64 := UScalar.eq_of_val_eq hz
        change (entry != 0#u64) = true at hne
        rw [h0] at hne
        exact absurd hne (by decide)
      obtain ⟨hmodPos, hltH, hdivEq⟩ := hOld iter.i hlt' (Nat.le_refl _) (by rwa [← hentryEq])
      simp only [← hentryEq] at hmodPos hltH hdivEq
      simp only [lift, Std.bind_ok] at hcall
      obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
      have hi1Val : i1.val = entry.val % 2 ^ 32 - 1 := by
        have hcast : (UScalar.cast .U32 entry).val = entry.val % 2 ^ 32 := by
          rw [UScalar.cast_val_eq]; rfl
        have hsp := core.num.checked_sub_UScalar_bv_spec (UScalar.cast .U32 entry) 1#u32
        change core.option.Option.expect (U32.checked_sub (UScalar.cast .U32 entry) 1#u32)
          (toStr "invalid base table slot") = Result.ok i1 at hi1
        cases ho : U32.checked_sub (UScalar.cast .U32 entry) 1#u32 with
        | none => rw [ho] at hi1; simp [core.option.Option.expect] at hi1
        | some v =>
          rw [ho] at hi1
          have ho' : core.num.checked_sub_UScalar (UScalar.cast .U32 entry) 1#u32 = some v := ho
          rw [ho'] at hsp
          simp only [core.option.Option.expect] at hi1
          cases Result.ok_injective hi1
          have h1 : (1#u32 : U32).val = 1 := by scalar_tac
          omega
      have hidVal : (UScalar.cast .Usize i1).val = entry.val % 2 ^ 32 - 1 := by
        rw [UScalar.cast_val_eq, hi1Val]
        have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
          rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
        have : i1.val < 2 ^ 32 := i1.bv.isLt
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨_, hltB, hcall⟩ := bind_eq_ok hcall
      have hidLt : (UScalar.cast .Usize i1).val < baseLen.val := by
        unfold massert at hltB
        split at hltB
        · rename_i hc; simpa [UScalar.lt_equiv] using hc
        · exact (fail_not_ok hltB).elim
      set id := UScalar.cast .Usize i1
      have hshr6 : (UScalar.wrapping_shr_IScalar id 6#i32).val = id.val / 64 := by
        change (id.bv >>> (6 % UScalarTy.Usize.numBits)).toNat = _
        have h6 : 6 % UScalarTy.Usize.numBits = 6 := by
          rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
        rw [h6, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hmod64 : (id &&& 63#usize).val = id.val % 64 := by
        rw [usize_and_val]
        have h63 : (63#usize : Usize).val = 2 ^ 6 - 1 := by scalar_tac
        rw [h63, Nat.and_two_pow_sub_one_eq_mod]
      have hmaskVal : (UScalar.wrapping_shl_UScalar 1#u64 (id &&& 63#usize)).val = 2 ^ (id.val % 64) := by
        change ((1#u64 : U64).bv <<< ((id &&& 63#usize).val % 64)).toNat = _
        rw [hmod64, Nat.mod_mod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).bv.toNat = 1 := by decide
        have hlt64 : 2 ^ (id.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
        rw [h1, Nat.one_mul]
        change (2 ^ (id.val % 64)) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt hlt64
      obtain ⟨word0, hword0, hcall⟩ := bind_eq_ok hcall
      have hword0Eq : word0 = bits0.val[id.val / 64]'(hbitsLen id.val hidLt) := by
        rw [alloc.vec.Vec.index_slice_index] at hword0
        unfold alloc.vec.Vec.index_usize at hword0
        have hltW : (UScalar.wrapping_shr_IScalar id 6#i32).val < bits0.val.length := by
          rw [hshr6]; exact hbitsLen id.val hidLt
        have hok := Result.ok_injective (by simpa [Slice.index_usize, hltW] using hword0)
        simpa [hshr6] using hok.symm
      obtain ⟨_, hnotSeen, hcall⟩ := bind_eq_ok hcall
      have hbitZero : (bits0.val[id.val / 64]'(hbitsLen id.val hidLt)).val.testBit (id.val % 64) = false := by
        unfold massert at hnotSeen
        split at hnotSeen
        · rename_i hz
          have hzw : (word0 &&& UScalar.wrapping_shl_UScalar 1#u64 (id &&& 63#usize)).val = 0 := by
            rw [hz]; rfl
          have ht := congrArg (fun x => x.testBit (id.val % 64)) hzw
          rw [u64_and_val, Nat.testBit_and, hmaskVal, Nat.testBit_two_pow_self, Bool.and_true, hword0Eq, Nat.zero_testBit] at ht
          exact ht
        · exact (fail_not_ok hnotSeen).elim
      have hidNotMem : id.val ∉ seenL := by
        intro hmem
        obtain ⟨_, ht⟩ := (hbitsIff id.val hidLt).mp hmem
        rw [hbitZero] at ht; cases ht
      obtain ⟨⟨word1, backB⟩, himutB, hcall⟩ := bind_eq_ok hcall
      have hword1Eq : word1 = bits0.val[id.val / 64]'(hbitsLen id.val hidLt) := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himutB
        unfold alloc.vec.Vec.index_mut_usize at himutB
        obtain ⟨x, hx, himutB⟩ := bind_eq_ok himutB
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective himutB)
        unfold alloc.vec.Vec.index_usize at hx
        have hltW : (UScalar.wrapping_shr_IScalar id 6#i32).val < bits0.val.length := by
          rw [hshr6]; exact hbitsLen id.val hidLt
        have hok := Result.ok_injective (by simpa [Slice.index_usize, hltW] using hx)
        simpa [hshr6] using hok.symm
      have hbackB : ∀ v, (backB v).val = bits0.val.set (id.val / 64) v := by
        intro v
        rw [alloc.vec.Vec.index_mut_slice_index] at himutB
        unfold alloc.vec.Vec.index_mut_usize at himutB
        obtain ⟨_, _, himutB⟩ := bind_eq_ok himutB
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective himutB)
        simp [hshr6]
      obtain ⟨⟨_, backH⟩, himutH, hcall⟩ := bind_eq_ok hcall
      have hbackH : ∀ v, (backH v).val = hs0.val.set id.val v := by
        intro v
        rw [alloc.vec.Vec.index_mut_slice_index] at himutH
        unfold alloc.vec.Vec.index_mut_usize at himutH
        obtain ⟨_, _, himutH⟩ := bind_eq_ok himutH
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective himutH)
        exact alloc.vec.Vec.set_val_eq hs0 id v
      set hVal := UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32)
      have hhVal : hVal.val = H[id.val]'(by omega) := by
        rw [UScalar.cast_val_eq]
        change (entry.bv >>> (32 % 64)).toNat % 2 ^ 32 = _
        rw [show (32 % 64 : Nat) = 32 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hlt64 : entry.bv.toNat < 2 ^ 64 := entry.bv.isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        simpa [hidVal] using hdivEq
      have hseenLt : seen0.val < baseLen.val := by
        have hle' : (id.val :: seenL).length ≤ baseLen.val :=
          nodup_length_le_range baseLen.val (id.val :: seenL) (List.nodup_cons.mpr ⟨hidNotMem, hnd⟩)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hidLt
              · exact hmemLt x hx)
        simp only [List.length_cons] at hle'
        omega
      have hseen1Val : (Usize.wrapping_add seen0 1#usize).val = seen0.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have h1 : (1#usize : Usize).val = 1 := by scalar_tac
        have hlt : baseLen.val < 2 ^ UScalarTy.Usize.numBits := baseLen.bv.isLt
        rw [h1, UScalar.size_def, Nat.mod_eq_of_lt (by omega)]
      refine ih _ _ _ _ hs1 seen1 (id.val :: seenL) hOld1 (by rw [hbackH, List.length_set, hhs0])
        (fun j hj => by rw [hbackB, List.length_set]; exact hbitsLen j hj)
        (List.nodup_cons.mpr ⟨hidNotMem, hnd⟩)
        (fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hidLt
          · exact hmemLt j hj)
        (by rw [List.length_cons, hseenLen, hseen1Val]) ?_ ?_ hcall
      · intro j hj
        constructor
        · intro hmem
          refine ⟨by rw [hbackB, List.length_set]; exact hbitsLen j hj, ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [hbackB, List.getElem_set_self, u64_or_val, Nat.testBit_or, hmaskVal,
              Nat.testBit_two_pow_self, Bool.or_true]
          · obtain ⟨_, htj⟩ := (hbitsIff j hj).mp hmem
            by_cases hdiv : j / 64 = id.val / 64
            · simp only [hbackB, hdiv, List.getElem_set_self, u64_or_val, Nat.testBit_or]
              simp only [hword1Eq, ← hdiv, htj, Bool.true_or]
            · simp only [hbackB, List.getElem_set_ne (Ne.symm hdiv)]; exact htj
        · rintro ⟨_, htj⟩
          by_cases hdiv : j / 64 = id.val / 64
          · simp only [hbackB, hdiv, List.getElem_set_self, u64_or_val, Nat.testBit_or,
              hmaskVal, Nat.testBit_two_pow] at htj
            rcases Bool.or_eq_true _ _ |>.mp htj with hOldB | hNewB
            · exact List.mem_cons_of_mem _ ((hbitsIff j hj).mpr ⟨hbitsLen j hj, by
                simpa only [hword1Eq, ← hdiv] using hOldB⟩)
            · have hmodEq : id.val % 64 = j % 64 := of_decide_eq_true hNewB
              have : j = id.val := by omega
              subst this; exact List.mem_cons_self ..
          · simp only [hbackB, List.getElem_set_ne (Ne.symm hdiv)] at htj
            exact List.mem_cons_of_mem _ ((hbitsIff j hj).mpr ⟨hbitsLen j hj, htj⟩)
      · intro j hj h1 h2
        rcases List.mem_cons.mp hj with rfl | hj
        · simp only [hbackH, List.getElem_set_self]
          exact hhVal
        · have hneJ : j ≠ id.val := fun h => hidNotMem (h ▸ hj)
          simp only [hbackH, List.getElem_set_ne (Ne.symm hneJ)]
          exact hhsVal j hj (by rw [hhs0]; omega) h2
    · exact ih _ hs0 bits0 seen0 hs1 seen1 seenL hOld1 hhs0 hbitsLen hnd hmemLt hseenLen hbitsIff hhsVal hcall
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨hhs0, seenL, hnd, hmemLt, hseenLen, hhsVal⟩

theorem hashesFromBaseTableSpec : HashesFromBaseTableSpec := by
  intro old baseLen totalLen hs H hOld hHlen hle hcall
  unfold snapshot.encode.hashes_from_base_table at hcall
  obtain ⟨hs0, hhs0, hcall⟩ := bind_eq_ok hcall
  have hhs0Len : hs0.val.length = totalLen.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 totalLen rfl
    rw [hhs0, WP.spec_ok] at hsp; exact hsp.2
  obtain ⟨nWords, hnWords, hcall⟩ := bind_eq_ok hcall
  have hnWordsVal : nWords.val = (baseLen.val + 63) / 64 := by
    unfold core.num.Usize.div_ceil at hnWords
    have h64 : (64#usize : Usize).val = 64 := by scalar_tac
    obtain ⟨q, hq, hnWords⟩ := bind_eq_ok hnWords
    obtain ⟨r, hr, hnWords⟩ := bind_eq_ok hnWords
    have hqVal : q.val = baseLen.val / 64 := by
      have hsp := Usize.div_spec (x := baseLen) (y := 64#usize) (by omega)
      rw [hq, WP.spec_ok] at hsp; rw [h64] at hsp; exact hsp
    have hrVal : r.val = baseLen.val % 64 := by
      have hsp := Usize.rem_spec (x := baseLen) (y := 64#usize) (by omega)
      rw [hr, WP.spec_ok] at hsp; rw [h64] at hsp; exact hsp
    split at hnWords
    · rename_i hr0
      cases Result.ok_injective hnWords
      have hrz : baseLen.val % 64 = 0 := by rw [← hrVal, hr0]; rfl
      omega
    · rename_i hrne
      have hrnz : baseLen.val % 64 ≠ 0 := by
        intro hz; exact hrne (UScalar.eq_of_val_eq (by rw [hrVal, hz]; rfl))
      have h1 : (1#usize : Usize).val = 1 := by scalar_tac
      have hmax64 : 64 ≤ Usize.max := by scalar_tac
      have hbaseLe : baseLen.val ≤ Usize.max := by scalar_tac
      have hltM : q.val + 1 ≤ Usize.max := by omega
      have hsp := Usize.add_spec (x := q) (y := 1#usize) (by omega)
      rw [hnWords, WP.spec_ok] at hsp
      omega
  obtain ⟨bits0, hbits0, hcall⟩ := bind_eq_ok hcall
  have hbits0Spec := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 nWords rfl
  rw [hbits0, WP.spec_ok] at hbits0Spec
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨hs1, seen1⟩, hloop, hcall⟩ := bind_eq_ok hcall
  change (if _ then _ else _) = _ at hcall
  split at hcall
  · rename_i hseenEq
    cases Result.ok_injective hcall
    have hbitsLen : ∀ id, id < baseLen.val → id / 64 < bits0.val.length := by
      intro id hid; rw [hbits0Spec.1, List.length_replicate, hnWordsVal]; omega
    have hbits0Iff : ∀ id, id < baseLen.val → (id ∈ ([] : List Nat) ↔ bitSet bits0 id) := by
      intro id hid
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨h, ht⟩
      simp only [hbits0Spec.1, List.getElem_replicate] at ht
      change (0 : Nat).testBit (id % 64) = true at ht
      simp at ht
    obtain ⟨hhs1Len, seenL, hnd, hmemLt, hseenLen, hhsVal⟩ :=
      hashes_from_base_table_loop_spec baseLen totalLen H hHlen hle _ hs0 bits0 0#usize hs seen1 ([])
        (fun s hsl _ => hOld s hsl) hhs0Len hbitsLen List.nodup_nil (by simp) rfl hbits0Iff (by simp) hloop
    refine ⟨hhs1Len, fun i hH h => ?_⟩
    have hiMem : i ∈ seenL := by
      by_contra hnot
      have hle' : (i :: seenL).length ≤ baseLen.val :=
        nodup_length_le_range baseLen.val (i :: seenL) (List.nodup_cons.mpr ⟨hnot, hnd⟩)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact hmemLt x hx)
      simp only [List.length_cons, hseenLen, hseenEq] at hle'
      omega
    exact hhsVal i hiMem h hH
  · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    exact (fail_not_ok hcall).elim

/-- Extending `write_names`: copies the base's `NAMES`, restores `name_hashes` and `display_hashes`
from the base's `NAME_TABLE` and `DISPLAY_TABLE`, and appends suffix records and hashes. -/
def WriteNamesExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (nh dh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_names wi si x0 input (some baseImg) p0 tn = Result.ok (.Ok (nh, dh), x1, p1) →
    PoolExt p0 p1 ∧
    nh.val.length = tn.val ∧ dh.val.length = tn.val ∧
    (∀ i (hi : i < nh.val.length) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv →
      (nh.val[i]'hi).val = keyHash kv) ∧
    (∀ i (hi : i < dh.val.length) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds →
      (dh.val[i]'hi).val = strHash ds) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.NAMES n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ tn.val ∧
        ws.length = 8 * (tn.val - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NAMES = tn.val →
          (∀ i, n ≤ i → i < tn.val →
            record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * (i - n))).take 8))) →
          (∀ i (k : env.NameKey) (kv : KeyView Nat), n ≤ i → i < tn.val →
            arenaCell input.env.name_keys i = some k → keyView k = some kv →
            decodeName b dir i = some kv) ∧
          (∀ i (s : alloc.sync.Arc Str) (ds : String), n ≤ i → i < tn.val →
            arenaCell input.env.names i = some s → displayView s = some ds →
            decodeDisplay b dir i = some ds)

/-- `Map::is_overridden_or_removed` on the declaration map answers whether a key has a local entry or
is removed. -/
def IsOverriddenOrRemovedSpec : Prop :=
  ∀ (m : storage.Map U32 (alloc.sync.Arc env.Decl)) (k : U32) (b : Bool),
    storage.producer.Map.is_overridden_or_removed U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash m k = Result.ok b →
    (b = true ↔ ((∃ v, m.«local».contents.lookup k = some v) ∨ m.removed.map.contents.lookup k = some ()))


theorem isOverriddenOrRemovedSpec : IsOverriddenOrRemovedSpec := by
  intro m k b h
  unfold storage.producer.Map.is_overridden_or_removed at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  erw [hashMap_contains_key_spec _ _ _ eqSpec_u32] at hb1
  cases Result.ok_injective hb1
  split at h
  · rename_i h1
    cases Result.ok_injective h
    exact ⟨fun _ => .inl (Option.isSome_iff_exists.mp h1), fun _ => rfl⟩
  · rename_i h1
    erw [hashSet_contains_spec _ _ _ eqSpec_u32] at h
    cases Result.ok_injective h
    constructor
    · intro h2
      obtain ⟨⟨⟩, hu⟩ := Option.isSome_iff_exists.mp h2
      exact .inr hu
    · rintro (⟨v, hv⟩ | hr)
      · rw [hv] at h1; simp at h1
      · rw [hr]; rfl
/-- `Map::sorted_local_entries` (over `SortUnstableByLaw`) lists the local entries of the map once
each, in strictly ascending key order. -/
def SortedLocalEntriesSpec : Prop :=
  ∀ (m : storage.Map U32 (alloc.sync.Arc env.Decl)) (es : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)),
    SortUnstableByLaw →
    storage.producer.Map.sorted_local_entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 m = Result.ok es →
    es.val.Pairwise (fun a b => a.1.val < b.1.val) ∧
    ∀ k d, (k, d) ∈ es.val ↔ m.«local».contents.lookup k = some d


private theorem collect_map_iter {K V : Type} (xs : List (K × V))
    {v : alloc.vec.Vec (K × V)}
    (h : core.iter.traits.iterator.Iterator.collect.default
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        (core.iter.traits.collect.FromIteratorVec (K × V)) ⟨xs⟩ = Result.ok v) :
    v.val = xs := by
  have hruns : ∀ (l acc : List (K × V)),
      alloc.vec.FromIteratorVec.iterToList
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        ⟨l⟩ acc = Result.ok (acc.reverse ++ l) := by
    intro l
    induction l with
    | nil =>
      intro acc
      rw [alloc.vec.FromIteratorVec.iterToList]
      simp [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV,
        std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
    | cons x tl ih =>
      intro acc
      rw [alloc.vec.FromIteratorVec.iterToList]
      have hnext : (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V).next
          { remaining := x :: tl } = Result.ok (some x, { remaining := tl }) := by
        simp [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
      rw [hnext, Std.bind_ok]
      change alloc.vec.FromIteratorVec.iterToList
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        { remaining := tl } (x :: acc) = Result.ok (acc.reverse ++ x :: tl)
      rw [ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Std.bind_ok, hruns, List.reverse_nil, List.nil_append] at h
  split at h
  · cases Result.ok_injective h; exact Slice.from_val _ _
  · exact (fail_not_ok h).elim

theorem sortedLocalEntriesSpec : SortedLocalEntriesSpec := by
  intro m es hsort h
  unfold storage.producer.Map.sorted_local_entries at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.iter at hit
  cases Result.ok_injective hit
  obtain ⟨entries, hent, h⟩ := bind_eq_ok h
  have hentVal : entries.val = KernelModel.mapOrder m.«local» := collect_map_iter _ hent
  simp only [lift, alloc.vec.Vec.deref_mut, Std.bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hpre : TotalPreorder (fun a b : U32 × alloc.sync.Arc env.Decl => compare a.1.val b.1.val) := by
    refine ⟨fun _ => by simp,
      fun a b => by
        simp only [Ord.compare, compareOfLessAndEq]
        split <;> split <;> (try split) <;> simp <;> omega,
      fun a b c hab hbc => by
        simp only [Ord.compare, compareOfLessAndEq] at hab hbc ⊢
        split at hab <;> [skip; (split at hab <;> [skip; exact absurd rfl hab])]
        · split at hbc <;> [skip; (split at hbc <;> [skip; exact absurd rfl hbc])]
          · split <;> [simp; (split <;> [simp; omega])]
          · split <;> [simp; (split <;> [simp; omega])]
        · split at hbc <;> [skip; (split at hbc <;> [skip; exact absurd rfl hbc])]
          · split <;> [simp; (split <;> [simp; omega])]
          · split <;> [simp; (split <;> [simp; omega])]⟩
  have hfn : ∀ a b : U32 × alloc.sync.Arc env.Decl,
      (storage.producer.Map.sorted_local_entries.closure.Insts.CoreOpsFunctionFnMutPairShared4PairShared0KShared1VShared5PairShared2KShared3VOrdering
        (alloc.sync.Arc env.Decl) U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32).call_mut () (a, b) =
      Result.ok (compare a.1.val b.1.val, ()) := by
    rintro ⟨ka, va⟩ ⟨kb, vb⟩
    simp [storage.producer.Map.sorted_local_entries.closure.Insts.CoreOpsFunctionFnMutPairShared4PairShared0KShared1VShared5PairShared2KShared3VOrdering.call_mut,
      Std.bind_ok]
  obtain ⟨hperm, hpw⟩ := hsort _ _ () _ s1 hpre hfn hs1
  have hpermM : s1.val.Perm m.«local».contents.entries :=
    hperm.trans (by change entries.val.Perm m.«local».contents.entries; rw [hentVal]; exact KernelModel.mapOrder_perm m.«local»)
  have hndKeys : (s1.val.map Prod.fst).Nodup :=
    (hpermM.map Prod.fst).nodup_iff.mpr m.«local».contents.unique
  refine ⟨?_, fun k d => ?_⟩
  · have hstrict : ∀ (l : List (U32 × alloc.sync.Arc env.Decl)),
        (l.map Prod.fst).Nodup →
        l.Pairwise (fun a b => compare a.1.val b.1.val ≠ .gt) →
        l.Pairwise (fun a b => a.1.val < b.1.val) := by
      intro l hnd hp
      induction hp with
      | nil => exact .nil
      | @cons x xs hrel _ ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hnd.2⟩
        have hle : x.1.val ≤ y.1.val := by
          have hng := hrel y hy
          simp only [Ord.compare, compareOfLessAndEq] at hng
          split at hng
          · omega
          · split at hng <;> [omega; exact absurd rfl hng]
        have hne : x.1 ≠ y.1 := fun hEq => hnd.1 (List.mem_map.mpr ⟨y, hy, hEq.symm⟩)
        have hneV : x.1.val ≠ y.1.val := fun hEq => hne (UScalar.eq_of_val_eq hEq)
        omega
    exact hstrict s1.val hndKeys hpw
  · change (k, d) ∈ s1.val ↔ m.«local».contents.lookup k = some d
    rw [hpermM.mem_iff, ← finite_lookup_some]
/-- Extending `write_decls`: writes `DECLS` as the declarations of the input in strictly ascending name
order: the base's records whose names the input neither overrides nor removes, copied word for word,
merged with the input's local declarations, encoded; `DECL_INDEX` maps each name to its one-based
record. Each record decodes to its declaration under an image whose pools start with the base's. -/
def WriteDeclsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (idx : alloc.vec.Vec U32),
    SortUnstableByLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_decls wi si x0 input (some baseImg) p0 tn = Result.ok (.Ok idx, x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (es : List (U32 × env.Decl)) (recs : List (List U32)),
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ DECLS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (DECLS - 1) = secView d0 c0 (DECLS - 1) ++ leBytes32 recs.flatten ∧
        es.Pairwise (fun a b => a.1.val < b.1.val) ∧
        (∀ k d, (k, d) ∈ es ↔ lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
        (∀ k, (∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) ∧
        recs.length = es.length ∧ (∀ r ∈ recs, r.length = 8) ∧
        wordsN idx.val = idxAfter (List.replicate tn.val 0) 0 es ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 → BasePoolsPrefix baseImg Wd Bd →
          dir.countOf DECLS = recs.length →
          (∀ i (hi : i < recs.length), record b dir DECLS 8 i = some (wordsN (recs[i]'hi))) →
          ∀ i (hi : i < es.length), ∃ row,
            decodeDecl b dir i = some ((es[i]'hi).1.val, row) ∧ declK row = some (es[i]'hi).2


theorem writeDeclsExtendingSpec : WriteDeclsExtendingSpec := by
  sorry
/-- Extending `write_hints_extending`: writes `HINTS` and `HINT_TABLE` for every hinted node, the
base's and the input's own, under its key in the extended image, with the conclusions of
`WriteHintsFreshSpec`. -/
def WriteHintsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (nodeCount nameCount totalKeys : U32),
    SortUnstableByKeyLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    nodeCount.val = arenaLen input.t.scope.packed →
    nameCount.val = arenaLen input.env.names →
    totalKeys.val = hintKeys nodeCount.val nameCount.val →
    snapshot.encode.write_hints_extending wi si x0 input (alloc.sync.Arc.deref baseImg)
      nodeCount nameCount totalKeys = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ hintWs tableWs : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ HINTS - 1 → j ≠ HINT_TABLE - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 hintWs ∧
        secView d1 c1 (HINT_TABLE - 1) = secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 tableWs ∧
        hintWs.length % 2 = 0 ∧
        tableWs.length = totalKeys.val + 1 ∧
        ∀ (b : ByteArray) (dir : Directory) (V : ImageProjection),
          dir.countOf PACKED_NODES = nodeCount.val →
          dir.countOf NAMES = nameCount.val →
          dir.countOf HINTS = hintWs.length / 2 →
          dir.countOf HINT_TABLE = tableWs.length →
          (∀ j (hj : j < hintWs.length), u32At b dir HINTS j = some (hintWs[j]'hj).val) →
          (∀ j (hj : j < tableWs.length), u32At b dir HINT_TABLE j = some (tableWs[j]'hj).val) →
          (termList input.t.scope).map (·.bind nodeView) = V.nodes.toList.map some →
          V.keys.size = nameCount.val →
          BaseHintTableOK b dir V ∧
          ∃ ids, hintIds b dir = some ids ∧
            ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome


theorem writeHintsExtendingSpec : WriteHintsExtendingSpec := by
  sorry
private theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-! ### Reads inside a section prefix -/

private theorem mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (by simp),
      mapM_congr_mem l (fun y hy => h y (by simp [hy]))]

private theorem foldr_congr_mem {α β : Type} {f g : α → β → β} (init : β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ y, f x y = g x y) → l.foldr f init = l.foldr g init
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.foldr_cons]
    rw [foldr_congr_mem init l (fun y hy => h y (by simp [hy])), h x (by simp)]

theorem sectionBytes_eq {b : ByteArray} {d : Directory} {id : Nat} {S : List UInt8}
    (hS : sectionBytes b d id = some S) :
    S = (List.range (d.hi id - d.lo id)).map (fun i => b.get! (d.lo id + i)) ∧
      d.lo id + (d.hi id - d.lo id) ≤ b.size := by
  unfold sectionBytes bytesAt at hS
  split at hS
  · rename_i hc; exact ⟨(Option.some.inj hS).symm, hc⟩
  · cases hS

/-- A word of a section, read from the section's bytes. -/
theorem wordAt_of_sectionBytes {b : ByteArray} {d : Directory} {id w j : Nat} {S : List UInt8}
    (hS : sectionBytes b d id = some S) :
    wordAt b d id w j = if w * (j + 1) ≤ S.length then
      some ((List.range w).foldr (fun i acc => (S[w * j + i]!).toNat + 256 * acc) 0)
    else none := by
  have hlohi : d.lo id ≤ d.hi id := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  obtain ⟨hSv, hsz⟩ := sectionBytes_eq hS
  have hlen : S.length = d.hi id - d.lo id := by rw [hSv]; simp
  unfold wordAt
  by_cases hc : w * (j + 1) ≤ S.length
  · rw [ite_eq_left (by omega), ite_eq_left hc]
    unfold leNat
    rw [ite_eq_left (by rw [Nat.mul_succ] at hc; omega)]
    congr 1
    apply foldr_congr_mem
    intro i hi y
    have hi' : i < w := List.mem_range.mp hi
    have hk : w * j + i < S.length := by rw [Nat.mul_succ] at hc; omega
    rw [getElem!_pos S (w * j + i) hk]
    simp only [hSv, List.getElem_map, List.getElem_range, Nat.add_assoc]
  · rw [ite_eq_right (by omega), ite_eq_right hc]

/-- A word inside a section's prefix reads the same in any section extending that prefix. -/
theorem wordAt_prefix {b b' : ByteArray} {d d' : Directory} {id id' w j : Nat} {S T : List UInt8}
    (hS : sectionBytes b d id = some S) (hS' : sectionBytes b' d' id' = some (S ++ T))
    (hj : w * (j + 1) ≤ S.length) : wordAt b' d' id' w j = wordAt b d id w j := by
  rw [wordAt_of_sectionBytes hS, wordAt_of_sectionBytes hS', ite_eq_left hj,
    ite_eq_left (by simp; omega)]
  congr 1
  apply foldr_congr_mem
  intro i hi y
  have hk : w * j + i < S.length := by
    have := List.mem_range.mp hi; rw [Nat.mul_succ] at hj; omega
  rw [getElem!_pos S _ hk, getElem!_pos (S ++ T) _ (by simp; omega), List.getElem_append_left hk]

/-- A record inside a section's prefix reads the same in any section extending that prefix. -/
theorem record_prefix {b b' : ByteArray} {d d' : Directory} {id id' width i : Nat}
    {S T : List UInt8} {r : List Nat}
    (hS : sectionBytes b d id = some S) (hS' : sectionBytes b' d' id' = some (S ++ T))
    (h : record b d id width i = some r) : record b' d' id' width i = some r := by
  have hlohi : d.lo id ≤ d.hi id := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hlohi' : d'.lo id' ≤ d'.hi id' := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hlen : S.length = d.hi id - d.lo id := by rw [(sectionBytes_eq hS).1]; simp
  have hlen' : (S ++ T).length = d'.hi id' - d'.lo id' := by rw [(sectionBytes_eq hS').1]; simp
  unfold record u32Slice at h ⊢
  split at h
  · rename_i hc
    have hc' : i * width + width ≤ (d'.hi id' - d'.lo id') / 4 := by
      rw [← hlen'] at *; rw [← hlen] at hc; simp only [List.length_append]
      exact le_trans hc (Nat.div_le_div_right (by omega))
    rw [ite_eq_left hc', ← h]
    apply mapM_congr_mem
    intro k hk
    have hk' := List.mem_range.mp hk
    unfold u32At
    apply wordAt_prefix hS hS'
    rw [hlen]
    have : (i * width + k + 1) * 4 ≤ (d.hi id - d.lo id) / 4 * 4 := by
      apply Nat.mul_le_mul_right; omega
    have := Nat.div_mul_le_self (d.hi id - d.lo id) 4
    rw [Nat.mul_comm 4]; omega
  · cases h

/-- Bytes inside a section, read from the section's bytes. -/
theorem bytesAt_in_section {b : ByteArray} {d : Directory} {id off len : Nat} {S : List UInt8}
    (hS : sectionBytes b d id = some S) (h : off + len ≤ S.length) :
    bytesAt b (d.lo id + off) len = some ((List.range len).map fun i => S[off + i]!) := by
  obtain ⟨hSv, hsz⟩ := sectionBytes_eq hS
  have hlen : S.length = d.hi id - d.lo id := by rw [hSv]; simp
  unfold bytesAt
  rw [ite_eq_left (by omega)]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [getElem!_pos S (off + i) (by omega)]
  simp only [hSv, List.getElem_map, List.getElem_range, Nat.add_assoc]

/-- Pool bytes inside `BYTES`' prefix read the same in any image extending that prefix. -/
theorem poolBytes_prefix {b b' : ByteArray} {d d' : Directory} {S T : List UInt8}
    (hS : sectionBytes b d BYTES = some S) (hS' : sectionBytes b' d' BYTES = some (S ++ T))
    {lo hi len : Nat} {r : List UInt8} (h : poolBytes b d lo hi len = some r) :
    poolBytes b' d' lo hi len = some r := by
  have hlohi : d.lo BYTES ≤ d.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hlen : S.length = d.hi BYTES - d.lo BYTES := by rw [(sectionBytes_eq hS).1]; simp
  have hlen' : (S ++ T).length = d'.hi BYTES - d'.lo BYTES := by rw [(sectionBytes_eq hS').1]; simp
  have hlohi' : d'.lo BYTES ≤ d'.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  unfold poolBytes at h ⊢
  simp only at h ⊢
  split at h
  · rename_i hc
    have hin : lo + hi * 2 ^ 32 + len ≤ S.length := by omega
    rw [ite_eq_left (by simp only [List.length_append] at hlen'; omega), ← h,
      bytesAt_in_section hS hin, bytesAt_in_section hS' (by simp; omega)]
    congr 1
    apply List.map_congr_left
    intro i hi'
    have := List.mem_range.mp hi'
    rw [getElem!_pos S _ (by omega), getElem!_pos (S ++ T) _ (by simp; omega),
      List.getElem_append_left (by omega)]
  · cases h

/-- Section `sec` of `(b', d')` starts with section `sec` of `(b, d)`. -/
def SectionExtends (b : ByteArray) (d : Directory) (b' : ByteArray) (d' : Directory) (sec : Nat) : Prop :=
  ∃ S T, sectionBytes b d sec = some S ∧ sectionBytes b' d' sec = some (S ++ T)

theorem record_ext {b b' : ByteArray} {d d' : Directory} {sec width i : Nat} {r : List Nat}
    (hx : SectionExtends b d b' d' sec) (h : record b d sec width i = some r) :
    record b' d' sec width i = some r := by
  obtain ⟨S, T, hS, hS'⟩ := hx; exact record_prefix hS hS' h

theorem poolBytes_ext {b b' : ByteArray} {d d' : Directory} (hx : SectionExtends b d b' d' BYTES)
    {lo hi len : Nat} {r : List UInt8} (h : poolBytes b d lo hi len = some r) :
    poolBytes b' d' lo hi len = some r := by
  obtain ⟨S, T, hS, hS'⟩ := hx; exact poolBytes_prefix hS hS' h

theorem decodeNat_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' NATS)
    (hB : SectionExtends b d b' d' BYTES) {i v : Nat} (h : decodeNat b d i = some v) :
    decodeNat b' d' i = some v := by
  unfold decodeNat at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, poolBytes_ext hB hp,
    Option.bind_some]
  exact h

theorem decodeStr_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' STRS)
    (hB : SectionExtends b d b' d' BYTES) {i : Nat} {v : String} (h : decodeStr b d i = some v) :
    decodeStr b' d' i = some v := by
  unfold decodeStr at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, poolBytes_ext hB hp,
    Option.bind_some]
  exact h

theorem decodeLevel_ext {b b' : ByteArray} {d d' : Directory} (hL : SectionExtends b d b' d' LEVELS)
    {i : Nat} {v : LevelView Nat} (h : decodeLevel b d i = some v) : decodeLevel b' d' i = some v := by
  unfold decodeLevel at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hL hr, Option.bind_some]
  exact h

theorem decodeDisplay_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' NAMES)
    (hB : SectionExtends b d b' d' BYTES) {i : Nat} {v : String} (h : decodeDisplay b d i = some v) :
    decodeDisplay b' d' i = some v := by
  unfold decodeDisplay at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, poolBytes_ext hB hp,
    Option.bind_some]
  exact h

theorem decodeName_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' NAMES)
    (hB : SectionExtends b d b' d' BYTES) {i : Nat} {v : KeyView Nat} (h : decodeName b d i = some v) :
    decodeName b' d' i = some v := by
  unfold decodeName at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  rw [ht, Option.bind_some]
  split at h
  · exact h
  · obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      poolBytes_ext hB hp, Option.bind_some]
    exact h
  · obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      poolBytes_ext hB hp, Option.bind_some]
    exact h
  · cases h

/-! ### Reads past a section prefix -/

section suffix
variable {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}

/-- A `u32` word appended after a prefix of `k` words reads back at index `k + j`. -/
theorem u32At_sec_suffix (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 20) {P : List U8} {ws : List U32} {k : Nat}
    (hsec : secs.getD (id - 1) List.nil = P ++ leBytes32 ws) (hP : P.length = 4 * k)
    (hdiv : (P ++ leBytes32 ws).length % widths.getD (id - 1) 0 = 0) {j : Nat} (hj : j < ws.length) :
    u32At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id (k + j) = some ws[j].val := by
  unfold u32At wordAt
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec,
    List.length_append, leBytes32_length, ite_eq_left (by omega)]
  obtain ⟨A, B, hst, hA⟩ := stream_split fp source c secs h20 (id - 1) (by omega)
  have hget : secs[id - 1]'(by omega) = P ++ leBytes32 ws := by
    rw [← hsec]; simp [List.getD, List.getElem?_eq_getElem (show id - 1 < secs.length by omega)]
  rw [hget, ← List.append_assoc] at hst
  rw [hst] at hmax ⊢
  have hw := word32_in (A ++ P) B ws j hj hmax
  rw [List.length_append, hA, hP] at hw
  rw [show natOff secs (id - 1) + 4 * (k + j) = natOff secs (id - 1) + 4 * k + 4 * j by omega]
  exact hw

/-- A `u64` word appended after a prefix of `k` words reads back at index `k + j`. -/
theorem u64At_sec_suffix (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 20) {P : List U8} {ws : List U64} {k : Nat}
    (hsec : secs.getD (id - 1) List.nil = P ++ leBytes64 ws) (hP : P.length = 8 * k)
    (hdiv : (P ++ leBytes64 ws).length % widths.getD (id - 1) 0 = 0) {j : Nat} (hj : j < ws.length) :
    u64At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id (k + j) = some ws[j].val := by
  unfold u64At wordAt
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec,
    List.length_append, leBytes64_length, ite_eq_left (by omega)]
  obtain ⟨A, B, hst, hA⟩ := stream_split fp source c secs h20 (id - 1) (by omega)
  have hget : secs[id - 1]'(by omega) = P ++ leBytes64 ws := by
    rw [← hsec]; simp [List.getD, List.getElem?_eq_getElem (show id - 1 < secs.length by omega)]
  rw [hget, ← List.append_assoc] at hst
  rw [hst] at hmax ⊢
  have hw := word_in (A ++ P) B ws j hj hmax
  rw [List.length_append, hA, hP] at hw
  rw [show natOff secs (id - 1) + 8 * (k + j) = natOff secs (id - 1) + 8 * k + 8 * j by omega]
  exact hw

end suffix

/-- Records past `n` whose words are `ws` from word `width * n` on read back from `ws`. -/
theorem record_of_suffix {b : ByteArray} {dir : Directory} {sec width n N : Nat}
    {ws : List U32} (hsec : ∀ j (hj : j < ws.length), u32At b dir sec (width * n + j) = some (ws[j]'hj).val)
    (hhi : width * N ≤ (dir.hi sec - dir.lo sec) / 4)
    (hlen : ws.length = width * (N - n)) {i : Nat} (hni : n ≤ i) (hi : i < N) :
    record b dir sec width i = some (wordsN ((ws.drop (width * (i - n))).take width)) := by
  unfold record u32Slice
  have hle : i * width + width ≤ (dir.hi sec - dir.lo sec) / 4 := by
    have : i * width + width ≤ width * N := by nlinarith
    omega
  rw [ite_eq_left hle]
  have haux : ∀ k (hk : k ≤ width),
      (List.range k).mapM (fun j => u32At b dir sec (i * width + j)) =
      some (wordsN ((ws.drop (width * (i - n))).take k)) := by
    intro k
    induction k with
    | zero => intro _; simp [wordsN]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      have hidx : width * (i - n) + k < ws.length := by
        rw [hlen]
        have : width * (i - n) + width ≤ width * (N - n) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have heq : i * width + k = width * n + (width * (i - n) + k) := by
        rw [Nat.mul_comm i width, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hni]
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
        heq, hsec _ hidx, Option.pure_def]
      have htake : (ws.drop (width * (i - n))).take (k + 1) =
          (ws.drop (width * (i - n))).take k ++ [ws[width * (i - n) + k]'hidx] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_drop]
      simp only [htake, wordsN, List.map_append, List.map_singleton]
  exact haux width (Nat.le_refl _)

/-- An image reads pools `Wd` and `SB` when `WORDS` reads `Wd` word by word and `BYTES` holds `SB`. -/
theorem poolReads_of_sections {b : ByteArray} {dir : Directory} {Wd : List Nat} {SB : List UInt8}
    (hW : ∀ j (hj : j < Wd.length), u32At b dir WORDS j = some (Wd[j]'hj))
    (hWlen : 4 * Wd.length ≤ dir.hi WORDS - dir.lo WORDS)
    (hB : sectionBytes b dir BYTES = some SB) : PoolReads b dir Wd SB := by
  have hBlen : SB.length = dir.hi BYTES - dir.lo BYTES := by rw [(sectionBytes_eq hB).1]; simp
  have hlohi : dir.lo BYTES ≤ dir.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  constructor
  · intro off len hl
    unfold poolWords u32Slice
    rw [ite_eq_left (by omega), record_mapM_some (f := fun k => Wd.getD (off + k) 0)]
    · congr 1
      apply List.ext_getElem (by simp; omega)
      intro k h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [List.getD, List.getElem?_eq_getElem (show off + k < Wd.length by omega)]
    · intro k hk
      have hk' : off + k < Wd.length := by simp at hk; omega
      rw [hW _ hk']
      simp [List.getD, List.getElem?_eq_getElem hk']
  · intro lo hi len hl
    unfold poolBytes
    simp only
    rw [ite_eq_left (by omega), bytesAt_in_section hB (by omega)]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos SB _ (by omega)]

/-- `u32Slice` of `k` words from a section reading `L` word by word. -/
theorem u32At_list_reads {b : ByteArray} {dir : Directory} {sec : Nat} {L : List Nat}
    (hL : ∀ j (hj : j < L.length), u32At b dir sec j = some (L[j]'hj)) (j : Nat) (hj : j < L.length) :
    4 * (j + 1) ≤ dir.hi sec - dir.lo sec := by
  have h := hL j hj
  unfold u32At wordAt at h
  split at h
  · omega
  · cases h

/-! ### The loaded directory does not depend on the format -/

private theorem checkedU64_some {x y : Nat} (h : checkedU64 x = some y) : y = x := by
  unfold checkedU64 at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

private theorem readEntry_val {f : ImageFormat} {b : ByteArray} {i e p : Nat}
    {r : (Nat × Nat × Nat) × Nat} (h : readEntry f b i e p = .ok r) :
    ∃ id w n off p1 p2 p3 p4, readWord b p = .ok (id, p1) ∧ readWord b p1 = .ok (w, p2) ∧
      readWord b p2 = .ok (n, p3) ∧ readWord b p3 = .ok (off, p4) ∧
      r = ((n, off, alignDown8 (off + n * w + 7)), p4) := by
  unfold readEntry at h
  obtain ⟨⟨id, p1⟩, h1, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨w, p2⟩, h2, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨n, p3⟩, h3, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨off, p4⟩, h4, h⟩ := Leap.Image.bind_ok h
  refine ⟨id, w, n, off, p1, p2, p3, p4, h1, h2, h3, h4, ?_⟩
  cases hb : checkedU64 (n * w) with
  | none => simp [hb] at h
  | some bytes =>
    simp only [hb] at h
    obtain ⟨-, h⟩ := Leap.Image.ite_ok h
    cases hs : checkedU64 (off + bytes) with
    | none => simp [hs] at h
    | some sum =>
      simp only [hs] at h
      cases hpd : checkedU64 (sum + 7) with
      | none => simp [hpd] at h
      | some padded =>
        simp only [hpd] at h
        obtain ⟨-, h⟩ := Leap.Image.ite_ok h
        obtain ⟨-, h⟩ := Leap.Image.ite_ok h
        cases h
        rw [checkedU64_some hpd, checkedU64_some hs, checkedU64_some hb]

private theorem readEntries_det {f f' : ImageFormat} {b : ByteArray} :
    ∀ (fuel i e p : Nat) {r r' : List Nat × List Nat × Nat},
      readEntries f b fuel i e p = .ok r → readEntries f' b fuel i e p = .ok r' → r = r'
  | 0, i, e, p, r, r', h, h' => by
    simp only [readEntries] at h h'; cases h; cases h'; rfl
  | fuel + 1, i, e, p, r, r', h, h' => by
    simp only [readEntries] at h h'
    obtain ⟨⟨⟨n, off, nx⟩, q⟩, e1, h⟩ := Leap.Image.bind_ok h
    obtain ⟨⟨⟨n', off', nx'⟩, q'⟩, e1', h'⟩ := Leap.Image.bind_ok h'
    obtain ⟨_, _, _, _, _, _, _, _, a1, a2, a3, a4, ar⟩ := readEntry_val e1
    obtain ⟨_, _, _, _, _, _, _, _, b1, b2, b3, b4, br⟩ := readEntry_val e1'
    rw [a1] at b1; cases b1; rw [a2] at b2; cases b2; rw [a3] at b3; cases b3; rw [a4] at b4; cases b4
    cases ar.trans br.symm
    obtain ⟨⟨ns, offs, last⟩, e2, h⟩ := Leap.Image.bind_ok h
    obtain ⟨⟨ns', offs', last'⟩, e2', h'⟩ := Leap.Image.bind_ok h'
    cases readEntries_det fuel _ _ _ e2 e2'
    cases h; cases h'; rfl

/-- Two loads of the same bytes return the same directory. -/
theorem loadDirectory_det {f f' : ImageFormat} {b : ByteArray} {d d' : Directory}
    (h : loadDirectory f b = .ok d) (h' : loadDirectory f' b = .ok d') : d = d' := by
  unfold loadDirectory at h h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  cases readEntries_det _ _ _ _ e e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  cases h; cases h'; rfl

/-! ### Reading the base projection -/

private theorem mapM_some_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → List.Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil] at h
    cases Option.some.inj h; exact .nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact .cons hb (mapM_some_forall₂ hbs)

/-- Each element of a `decodeAll` decodes at its index. -/
theorem decodeAll_at {α : Type} {dec : Nat → Option α} {n : Nat} {arr : Array α}
    (h : decodeAll dec n = some arr) :
    arr.size = n ∧ ∀ i (hi : i < arr.size), dec i = some (arr[i]'hi) := by
  unfold decodeAll at h
  obtain ⟨l, hl, harr⟩ := Option.map_eq_some_iff.mp h
  subst harr
  have hf := mapM_some_forall₂ hl
  have hlen := hf.length_eq
  simp only [List.length_range] at hlen
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  have hi' : i < l.length := by simpa using hi
  have := (List.forall₂_iff_get.mp hf).2 i (by simp; omega) hi'
  simpa using this

/-- The directory and the decoded name, display and level rows of a decoded projection. -/
theorem decodeProjection_rows {f : ImageFormat} {b : ByteArray} {V : ImageProjection}
    (h : decodeProjection f b = some V) :
    ∃ d, loadDirectory f b = .ok d ∧
      decodeAll (decodeName b d) (d.countOf NAMES) = some V.keys ∧
      decodeAll (decodeDisplay b d) (d.countOf NAMES) = some V.display ∧
      decodeAll (decodeLevel b d) (d.countOf LEVELS) = some V.levels := by
  unfold decodeProjection at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  have hld : loadDirectory f b = .ok d := by
    unfold Except.toOption at hd
    split at hd
    · rename_i d' hl; cases hd; exact hl
    · cases hd
  obtain ⟨keys, hk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨disp, hds, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lv, hlv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fb, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp at h
  obtain ⟨nodes, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mt, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨decls, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨boot, -, h⟩ := Option.bind_eq_some_iff.mp h
  have hV : V.keys = keys ∧ V.display = disp ∧ V.levels = lv := by
    split at h
    · obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
    · split at h
      · obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
      · simp at h
  obtain ⟨h1, h2, h3⟩ := hV
  rw [h1, h2, h3]
  exact ⟨d, hld, hk, hds, hlv⟩

theorem writeLevelsExtendingSpec : WriteLevelsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 lh hs hok ⟨hb⟩ hcall
  unfold snapshot.encode.write_levels at hcall
  obtain ⟨total, htotal, hcall⟩ := bind_eq_ok hcall
  have htotVal : total.val = arenaLen input.t.u.levels := arena_len_eq htotal hok.levelsBound
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    obtain ⟨oldTbl, holdTbl, hs0⟩ := bind_eq_ok hs0
    obtain ⟨v0, hv0, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    have hrnVal : rn.val = hb.baseDir.countOf LEVELS := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_LEVELS_val]; decide) (by rw [sec_LEVELS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval
      rwa [show flat.LEVELS.val = LEVELS from sec_LEVELS_val] at hval
    have hle : rn.val ≤ total.val := by rw [hrnVal, htotVal]; exact hb.levelsLe
    obtain ⟨dR, hdR, _, _, hdecLvl⟩ := decodeProjection_rows hb.decoded
    obtain ⟨_, _, _, hldBase, _⟩ := hb.loaded
    have hdEq : dR = hb.baseDir := loadDirectory_det hdR hldBase
    subst hdEq
    have hbaseLen : hb.baseV.levels.size = rn.val := (decodeAll_at hdecLvl).1.trans hrnVal.symm
    have hOldSlot : ∀ s (hsl : s < oldTbl.val.length), (oldTbl.val[s]'hsl).val ≠ 0 →
        0 < (oldTbl.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (oldTbl.val[s]'hsl).val % 2 ^ 32 - 1 < (hb.baseV.levels.toList.map levelHash).length,
          (oldTbl.val[s]'hsl).val / 2 ^ 32 =
            (hb.baseV.levels.toList.map levelHash)[(oldTbl.val[s]'hsl).val % 2 ^ 32 - 1]'hlt := by
      intro s hsl hne
      have hu := (base_image_reads hb.loaded (by rw [sec_LEVEL_TABLE_val]; decide) (by rw [sec_LEVEL_TABLE_val]; decide)).2.2.2.2 oldTbl holdTbl s hsl
      rw [show flat.LEVEL_TABLE.val = LEVEL_TABLE from sec_LEVEL_TABLE_val] at hu
      have hsLt : s < hb.baseDir.countOf LEVEL_TABLE :=
        u64At_lt_countOf (by decide) hu
      obtain ⟨e, he, hokE⟩ := hb.tables.1.1 s hsLt
      rw [hu] at he; cases Option.some.inj he
      obtain ⟨hp, hlt, hdv⟩ := hokE hne
      exact ⟨hp, by simpa using hlt, by simpa using hdv⟩
    obtain ⟨hv0Len, hv0Pre⟩ := hashesFromBaseTableSpec oldTbl rn total v0
      (hb.baseV.levels.toList.map levelHash) hOldSlot (by simp [hbaseLen]) hle hv0
    dsimp only at hcall
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_levels_loop_spec wi si abs input hs hok ⟨rn, total⟩ xmid v0 s1
      htotVal hle hv0Len hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk (hspec lh)
    | inl pair =>
      rcases pair with ⟨x2, lh1⟩
      obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      cases hOk
      obtain ⟨hlhLen, hpre, hsuf, hbody⟩ := hspec
      refine ⟨by rw [hlhLen, htotVal], fun i hi u hc => ?_, fun d0 c0 hx0 => ?_⟩
      · by_cases hlt : i < rn.val
        · rw [hpre i hlt hi (by rw [hv0Len, ← hlhLen]; exact hi)]
          have hiV : i < hb.baseV.levels.size := by omega
          rw [hv0Pre i (by simp [hiV]) (by rw [hv0Len, ← hlhLen]; exact hi)]
          have hp := hb.prefixLevels i hiV
          rw [hc, Option.map_some] at hp
          simp only [List.getElem_map, Array.getElem_toList, Option.some.inj hp]
        · exact hsuf i hi u (Nat.le_of_not_lt hlt) hc
      · obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
        obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
        refine ⟨d1, c1, rn.val, ws, hx1,
          ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
          by rw [← htotVal]; exact hle, by rw [hwl, htotVal],
          fun b dir _ hrecs i u hge hi hc =>
            hdec b dir (fun j hj1 hj2 => hrecs j hj1 (htotVal ▸ hj2)) i u hge (htotVal ▸ hi) hc⟩
        · rw [hother1 j (by rw [← show flat.LEVELS.val = LEVELS from sec_LEVELS_val]; exact hj), hsec0 j, ite_eq_right hj]
        · rw [show flat.LEVELS.val = LEVELS from sec_LEVELS_val, hsec1, ← show flat.LEVELS.val = LEVELS from sec_LEVELS_val, hsec0, ite_eq_left rfl]

theorem writeNamesExtendingSpec : WriteNamesExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 tn nh dh hs hok ⟨hb⟩ htn hcall
  unfold snapshot.encode.write_names at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    obtain ⟨oldNT, holdNT, hs0⟩ := bind_eq_ok hs0
    obtain ⟨v0, hv0, hs0⟩ := bind_eq_ok hs0
    obtain ⟨oldDT, holdDT, hs0⟩ := bind_eq_ok hs0
    obtain ⟨v1, hv1, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    have hrnVal : rn.val = hb.baseDir.countOf NAMES := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_NAMES_val]; decide) (by rw [sec_NAMES_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval
      rwa [show flat.NAMES.val = NAMES from sec_NAMES_val] at hval
    have hle : rn.val ≤ tn.val := by rw [hrnVal, htn]; exact hb.namesLe
    obtain ⟨dR, hdR, hdecK, hdecD, _⟩ := decodeProjection_rows hb.decoded
    obtain ⟨_, _, _, hldBase, _⟩ := hb.loaded
    have hdEq : dR = hb.baseDir := loadDirectory_det hdR hldBase
    subst hdEq
    have hbaseKLen : hb.baseV.keys.size = rn.val := (decodeAll_at hdecK).1.trans hrnVal.symm
    have hbaseDLen : hb.baseV.display.size = rn.val := (decodeAll_at hdecD).1.trans hrnVal.symm
    have hOldK : ∀ s (hsl : s < oldNT.val.length), (oldNT.val[s]'hsl).val ≠ 0 →
        0 < (oldNT.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (oldNT.val[s]'hsl).val % 2 ^ 32 - 1 < (hb.baseV.keys.toList.map keyHash).length,
          (oldNT.val[s]'hsl).val / 2 ^ 32 =
            (hb.baseV.keys.toList.map keyHash)[(oldNT.val[s]'hsl).val % 2 ^ 32 - 1]'hlt := by
      intro s hsl hne
      have hu := (base_image_reads hb.loaded (by rw [sec_NAME_TABLE_val]; decide) (by rw [sec_NAME_TABLE_val]; decide)).2.2.2.2 oldNT holdNT s hsl
      rw [show flat.NAME_TABLE.val = NAME_TABLE from sec_NAME_TABLE_val] at hu
      have hsLt : s < hb.baseDir.countOf NAME_TABLE :=
        u64At_lt_countOf (by decide) hu
      obtain ⟨e, he, hokE⟩ := hb.tables.2.1.1 s hsLt
      rw [hu] at he; cases Option.some.inj he
      obtain ⟨hp, hlt, hdv⟩ := hokE hne
      exact ⟨hp, by simpa using hlt, by simpa using hdv⟩
    have hOldD : ∀ s (hsl : s < oldDT.val.length), (oldDT.val[s]'hsl).val ≠ 0 →
        0 < (oldDT.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (oldDT.val[s]'hsl).val % 2 ^ 32 - 1 < (hb.baseV.display.toList.map strHash).length,
          (oldDT.val[s]'hsl).val / 2 ^ 32 =
            (hb.baseV.display.toList.map strHash)[(oldDT.val[s]'hsl).val % 2 ^ 32 - 1]'hlt := by
      intro s hsl hne
      have hu := (base_image_reads hb.loaded (by rw [sec_DISPLAY_TABLE_val]; decide) (by rw [sec_DISPLAY_TABLE_val]; decide)).2.2.2.2 oldDT holdDT s hsl
      rw [show flat.DISPLAY_TABLE.val = DISPLAY_TABLE from sec_DISPLAY_TABLE_val] at hu
      have hsLt : s < hb.baseDir.countOf DISPLAY_TABLE :=
        u64At_lt_countOf (by decide) hu
      obtain ⟨e, he, hokE⟩ := hb.tables.2.2.1.1 s hsLt
      rw [hu] at he; cases Option.some.inj he
      obtain ⟨hp, hlt, hdv⟩ := hokE hne
      exact ⟨hp, by simpa using hlt, by simpa using hdv⟩
    obtain ⟨hv0Len, hv0Pre⟩ := hashesFromBaseTableSpec oldNT rn tn v0
      (hb.baseV.keys.toList.map keyHash) hOldK (by simp [hbaseKLen]) hle hv0
    obtain ⟨hv1Len, hv1Pre⟩ := hashesFromBaseTableSpec oldDT rn tn v1
      (hb.baseV.display.toList.map strHash) hOldD (by simp [hbaseDLen]) hle hv1
    dsimp only at hcall
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_names_loop_spec wi si abs input hs hok ⟨rn, tn⟩ xmid p0 v0 v1 s1
      htn hle hv0Len hv1Len hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk (hspec (nh, dh))
    | inl quad =>
      rcases quad with ⟨x2, p2, nh2, dh2⟩
      obtain ⟨hOk, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
      cases hOk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
      obtain ⟨hext, hnhLen, hdhLen, hpreN, hpreD, hsufN, hsufD, hbody⟩ := hspec
      refine ⟨hext, hnhLen, hdhLen, fun i hi k kv hc hkv => ?_, fun i hi s ds hc hds => ?_, fun d0 c0 hx0 => ?_⟩
      · by_cases hlt : i < rn.val
        · rw [hpreN i hlt hi (by rw [hv0Len, ← hnhLen]; exact hi)]
          have hiV : i < hb.baseV.keys.size := by omega
          rw [hv0Pre i (by simp [hiV]) (by rw [hv0Len, ← hnhLen]; exact hi)]
          have hp := hb.prefixKeys i hiV
          rw [hc, Option.bind_some, hkv] at hp
          simp only [List.getElem_map, Array.getElem_toList, Option.some.inj hp]
        · exact hsufN i hi k kv (Nat.le_of_not_lt hlt) hc hkv
      · by_cases hlt : i < rn.val
        · rw [hpreD i hlt hi (by rw [hv1Len, ← hdhLen]; exact hi)]
          have hiV : i < hb.baseV.display.size := by omega
          rw [hv1Pre i (by simp [hiV]) (by rw [hv1Len, ← hdhLen]; exact hi)]
          have hp := hb.prefixDisplay i hiV
          rw [hc, Option.bind_some, hds] at hp
          simp only [List.getElem_map, Array.getElem_toList, Option.some.inj hp]
        · exact hsufD i hi s ds (Nat.le_of_not_lt hlt) hc hds
      · obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
        obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
        refine ⟨d1, c1, rn.val, ws, hx1,
          ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
          hle, hwl, fun b dir Wd Bd hpr hpin _ hrecs => hdec b dir Wd Bd hpr hpin hrecs⟩
        · rw [hother1 j (by rw [← show flat.NAMES.val = NAMES from sec_NAMES_val]; exact hj), hsec0 j, ite_eq_right hj]
        · rw [show flat.NAMES.val = NAMES from sec_NAMES_val, hsec1, ← show flat.NAMES.val = NAMES from sec_NAMES_val, hsec0, ite_eq_left rfl]

/-- A base section the writer copied: its bytes and record count, read through the base directory. -/
theorem base_section_of {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20) {sb : Slice U8}
    {rn : Usize} (hsb : flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb)
    (hrn : flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok rn) :
    sectionBytes (bytesOf all) d sec.val = some (bytesN sb.val) ∧ rn.val = d.countOf sec.val ∧
      sb.val.length = d.countOf sec.val * widths.getD (sec.val - 1) 0 := by
  obtain ⟨⟨sb', hsb', hS⟩, ⟨rn', hrn', hrnv⟩, -⟩ := base_image_reads hl h1 h20
  rw [hsb] at hsb'; cases Result.ok_injective hsb'
  rw [hrn] at hrn'; cases Result.ok_injective hrn'
  refine ⟨hS, hrnv, ?_⟩
  have hSv := (sectionBytes_eq hS).1
  have hlen : (bytesN sb.val).length = sb.val.length := by simp [bytesN]
  rw [← hlen, hSv]
  simp [Directory.lo, Directory.hi, Directory.rangeOf]

private theorem flatDecode_length {α : Type} {width : Usize} {word : Array U8 width → α}
    {bs : List U8} {ws : Slice α} (h : KernelModel.FlatCast.decode word bs = some ws) :
    ws.val.length = bs.length / width.val := by
  unfold KernelModel.FlatCast.decode at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    unfold KernelModel.FlatCast.bounded at h
    split at h
    · cases Option.some.inj h
      have := (mapM_some_forall₂ hl).length_eq
      simpa using this.symm
    · cases h

/-- The `u32` words of a base section are a quarter of its bytes. -/
theorem base_u32s_length {img : alloc.sync.Arc flat.Image} {sec : Usize} {sb : Slice U8} {ws : Slice U32}
    (hsb : flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb)
    (hws : flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) :
    4 * ws.val.length = sb.val.length := by
  rw [u32s_eq, hsb, Std.bind_ok] at hws
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32] at hws
  split at hws
  · rename_i xs hx
    cases Result.ok_injective hws
    have hal := flatDecode_aligned hx
    have hlen := flatDecode_length hx
    have h4 : (4#usize : Usize).val = 4 := by scalar_tac
    rw [h4] at hal hlen; omega
  · simp at hws

section suffix2
variable {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}

/-- Records past a prefix of `n` records read back from the appended words. -/
theorem record_sec_suffix (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 20) {P : List U8} {ws : List U32} {width n N k : Nat}
    (hsec : secs.getD (id - 1) List.nil = P ++ leBytes32 ws)
    (hdiv : (P ++ leBytes32 ws).length % widths.getD (id - 1) 0 = 0)
    (hP : P.length = 4 * k) (hk : k = width * n) (hhi : width * N ≤ (P.length + 4 * ws.length) / 4)
    (hwl : ws.length = width * (N - n)) {i : Nat} (hni : n ≤ i) (hi : i < N) :
    record (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id width i =
      some (wordsN ((ws.drop (width * (i - n))).take width)) := by
  have hsuf : ∀ j (hj : j < ws.length),
      u32At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id (width * n + j) =
        some (ws[j]'hj).val := fun j hj => by
    rw [← hk]; exact u32At_sec_suffix h20 hmax h1 hid hsec hP hdiv hj
  refine record_of_suffix hsuf ?_ hwl hni hi
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec,
    Nat.add_sub_cancel_left, List.length_append, leBytes32_length]
  exact hhi

end suffix2

/-! ### 3. Assembly of `ExtendingWriterDecodes` from the section specs -/

-- One proof walks the encoder run over all twenty sections, past the default heartbeats.
set_option maxHeartbeats 1000000 in
/-- `ExtendingWriterDecodes` from the extending section specs, the shared `PackedDecodeRoundTripSpec`
and `StorageTableSpec`, and `base_image_reads`: each section's base bytes decode through the base
directory to the witness's `baseV`, which agrees with the input's arena prefixes
(`ExtendingBaseWitness.prefix*`), and the suffix records decode to the rest. -/
theorem extending_writer_decodes_of_sections
    (hPacked : WritePackedNodesExtendingSpec) (hExtra : WriteExtraExtendingSpec)
    (hLevelArgs : WriteLevelArgsExtendingSpec) (hWideMasks : WriteWideMasksExtendingSpec)
    (hNats : WriteNatsExtendingSpec) (hStrs : WriteStrsExtendingSpec)
    (hDecode : PackedDecodeRoundTripSpec)
    (hLevels : WriteLevelsExtendingSpec) (hNames : WriteNamesExtendingSpec)
    (hDecls : WriteDeclsExtendingSpec) (hTable : StorageTableSpec)
    (hHints : WriteHintsExtendingSpec) :
    ExtendingWriterDecodes := by
  intro hkl hsl W wi si abs input baseImg bootstrap source w0 w val fp boot reg hs hfp hok hbase hnew
    hbody hchk hboot
  obtain ⟨Wt⟩ := hbase
  have hbase : ExtendingBaseOK input baseImg := ⟨Wt⟩
  have hx0 := writer_new hs hnew
  unfold encodeBody at hbody
  obtain ⟨pool0, hp0, hbody⟩ := bind_eq_ok hbody
  simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hp0
  obtain ⟨rW0, hrW0, hp0⟩ := bind_eq_ok hp0
  obtain ⟨nW0, hnW0, hp0⟩ := bind_eq_ok hp0
  obtain ⟨rB0, hrB0, hp0⟩ := bind_eq_ok hp0
  unfold snapshot.encode.Pools.new at hp0
  cases Result.ok_injective hp0
  obtain ⟨⟨r1, x1⟩, h1, hbody⟩ := bind_eq_ok hbody
  cases r1 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok fv =>
  obtain ⟨fnames, fbounds⟩ := fv
  obtain ⟨⟨r2, x2⟩, h2, hbody⟩ := bind_eq_ok hbody
  cases r2 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨⟨r3, x3⟩, h3, hbody⟩ := bind_eq_ok hbody
  cases r3 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨⟨r4, x4⟩, h4, hbody⟩ := bind_eq_ok hbody
  cases r4 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨⟨r5, x5, pool1⟩, h5, hbody⟩ := bind_eq_ok hbody
  cases r5 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨⟨r6, x6, pool2⟩, h6, hbody⟩ := bind_eq_ok hbody
  cases r6 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨⟨r7, x7⟩, h7, hbody⟩ := bind_eq_ok hbody
  cases r7 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok lh =>
  obtain ⟨aNm, haNm, hbody⟩ := bind_eq_ok hbody
  have haNmEq : aNm = input.env.names := by
    unfold env.Environment.impl.names at haNm; exact (Result.ok_injective haNm).symm
  subst haNmEq
  obtain ⟨tn, htn, hbody⟩ := bind_eq_ok hbody
  have htnVal : tn.val = arenaLen input.env.names := by
    unfold verified_arena.Arena.len storage.Base.impl.len at htn
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at htn
    cases Result.ok_injective htn
    have hbd := hok.namesBound
    unfold arenaLen at hbd ⊢
    rw [Usize.wrapping_add_val_eq]
    have hlt : input.env.names.base.len.val + input.env.names.tail.val.length < 2 ^ UScalarTy.Usize.numBits := by
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega
    have htl : (alloc.vec.Vec.len input.env.names.tail).val = input.env.names.tail.val.length := rfl
    rw [htl, UScalar.size_def, Nat.mod_eq_of_lt hlt]
  obtain ⟨⟨r8, x8, pool3⟩, h8, hbody⟩ := bind_eq_ok hbody
  cases r8 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok hashes =>
  obtain ⟨nh, dh⟩ := hashes
  obtain ⟨⟨r9, x9, pool4⟩, h9, hbody⟩ := bind_eq_ok hbody
  cases r9 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok idx =>
  obtain ⟨sW, hsW, hbody⟩ := bind_eq_ok hbody
  simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hsW
  obtain ⟨sbW, hsbW, hsW⟩ := bind_eq_ok hsW
  obtain ⟨⟨rW, xW⟩, hWput, hsW⟩ := bind_eq_ok hsW
  cases rW with
  | Err e => cases Result.ok_injective hsW; exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  cases Result.ok_injective hsW
  obtain ⟨⟨r10, x10⟩, h10, hbody⟩ := bind_eq_ok hbody
  cases r10 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨sB, hsB, hbody⟩ := bind_eq_ok hbody
  simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hsB
  obtain ⟨sbB, hsbB, hsB⟩ := bind_eq_ok hsB
  obtain ⟨⟨rB, xB⟩, hBput, hsB⟩ := bind_eq_ok hsB
  cases rB with
  | Err e => cases Result.ok_injective hsB; exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  cases Result.ok_injective hsB
  obtain ⟨⟨r11, x11⟩, h11, hbody⟩ := bind_eq_ok hbody
  cases r11 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨s4, hs4, hbody⟩ := bind_eq_ok hbody
  have hs4Eq : s4 = input.t.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
    exact (Result.ok_injective hs4).symm
  subst hs4Eq
  obtain ⟨nlen, hnlen, hbody⟩ := bind_eq_ok hbody
  have hnlenVal : nlen.val = arenaLen input.t.scope.packed := by
    unfold scope_backend.Storage.node_len verified_arena.Arena.len storage.Base.impl.len at hnlen
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hnlen
    cases Result.ok_injective hnlen
    have hbd := hok.packedBound
    unfold arenaLen at hbd ⊢
    rw [Usize.wrapping_add_val_eq]
    have hlt : input.t.scope.packed.base.len.val + input.t.scope.packed.tail.val.length < 2 ^ UScalarTy.Usize.numBits := by
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega
    have htl : (alloc.vec.Vec.len input.t.scope.packed.tail).val = input.t.scope.packed.tail.val.length := rfl
    rw [htl, UScalar.size_def, Nat.mod_eq_of_lt hlt]
  obtain ⟨nodeCount, hnodeCount, hbody⟩ := bind_eq_ok hbody
  obtain ⟨nameCount, hnameCount, hbody⟩ := bind_eq_ok hbody
  have hnodeCountVal : nodeCount.val = arenaLen input.t.scope.packed := by
    rw [← hnlenVal]; exact narrow_val hnodeCount
  have hnameCountVal : nameCount.val = arenaLen input.env.names := by
    rw [← htnVal]; exact narrow_val hnameCount
  obtain ⟨oSum, hoSum, hbody⟩ := bind_eq_ok hbody
  obtain ⟨kSum, hkSum, hbody⟩ := bind_eq_ok hbody
  obtain ⟨oTot, hoTot, hbody⟩ := bind_eq_ok hbody
  obtain ⟨totalKeys, htotalKeys, hbody⟩ := bind_eq_ok hbody
  have htotVal : totalKeys.val = hintKeys nodeCount.val nameCount.val := by
    have hs1 : kSum.val = nodeCount.val + nameCount.val := by
      unfold core.option.Option.expect at hkSum
      cases oSum with
      | none => simp at hkSum
      | some v =>
        cases Result.ok_injective hkSum
        have h := Result.ok_injective hoSum
        have hsp := core.num.checked_add_UScalar_bv_spec nodeCount nameCount
        rw [show core.num.checked_add_UScalar nodeCount nameCount = some kSum from h] at hsp
        exact hsp.2.1
    unfold core.option.Option.expect at htotalKeys
    cases oTot with
    | none => simp at htotalKeys
    | some v =>
      cases Result.ok_injective htotalKeys
      have h := Result.ok_injective hoTot
      have hsp := core.num.checked_add_UScalar_bv_spec kSum 1#u32
      rw [show core.num.checked_add_UScalar kSum 1#u32 = some totalKeys from h] at hsp
      have h1v : (1#u32 : U32).val = 1 := by scalar_tac
      simp [hintKeys, hsp.2.1, hs1, h1v]
  obtain ⟨s5, hs5, hbody⟩ := bind_eq_ok hbody
  simp only [lift, Std.bind_ok] at hs5
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    cases Result.ok_injective hs5
    exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  cases Result.ok_injective hs5
  obtain ⟨ltbl, hltbl, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r13, x13⟩, h13, hbody⟩ := bind_eq_ok hbody
  cases r13 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨ntbl, hntbl, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r14, x14⟩, h14, hbody⟩ := bind_eq_ok hbody
  cases r14 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨dtbl, hdtbl, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r15, x15⟩, h15, hbody⟩ := bind_eq_ok hbody
  cases r15 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r16, x16⟩, h16, hbody⟩ := bind_eq_ok hbody
  cases r16 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r17, x17⟩, h17, hbody⟩ := bind_eq_ok hbody
  cases r17 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r18, x18⟩, h18, hbody⟩ := bind_eq_ok hbody
  cases r18 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨_, -, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨r19, x19⟩, h19, hfin⟩ := bind_eq_ok hbody
  cases r19 with
  | Err e => exact absurd (Result.ok_injective hfin) (by simp)
  | Ok _ =>
  -- Section specs
  obtain ⟨d1, c1, n1, packedWs, hx1, hBA1, hn1, hpl, hpRaw, ⟨fnPairs, hfnLen, hfnGet, hfnPerm⟩,
    ⟨fbPairs, hfbLen, hfbGet, hfbOK, hfbMem⟩⟩ :=
    hPacked wi si abs input baseImg val x1 fnames fbounds hs hok hbase h1 _ _ hx0
  obtain ⟨d2, c2, n2, extraWs, hx2, hBA2, hn2, hel, heGet⟩ :=
    hExtra wi si abs input baseImg x1 x2 hs hok hbase h2 _ _ hx1
  obtain ⟨d3, c3, n3, laWs, hx3, hBA3, hn3, hlal, hlaGet⟩ :=
    hLevelArgs wi si abs input baseImg x2 x3 hs hok hbase h3 _ _ hx2
  obtain ⟨d4, c4, n4, wmWs, hx4, hBA4, hn4, hwml, hwmGet⟩ :=
    hWideMasks wi si abs input baseImg x3 x4 hs hok hbase h4 _ _ hx3
  obtain ⟨hpe5, hNatsW⟩ := hNats wi si abs input baseImg x4 x5 _ pool1 hs hok hbase h5
  obtain ⟨d5, c5, n5, natWs, hx5, hBA5, hn5, hnatl, hnatDec⟩ := hNatsW _ _ hx4
  obtain ⟨hpe6, hStrsW⟩ := hStrs wi si abs input baseImg x5 x6 pool1 pool2 hs hok hbase h6
  obtain ⟨d6, c6, n6, strWs, hx6, hBA6, hn6, hstrl, hstrDec⟩ := hStrsW _ _ hx5
  obtain ⟨hlhLen, hlhHash, hLevelsW⟩ := hLevels wi si abs input baseImg x6 x7 lh hs hok hbase h7
  obtain ⟨d7, c7, n7, lvlWs, hx7, hBA7, hn7, hlvll, hlvlDec⟩ := hLevelsW _ _ hx6
  obtain ⟨hpe8, hnhLen, hdhLen, hnhHash, hdhHash, hNamesW⟩ :=
    hNames wi si abs input baseImg x7 x8 pool2 pool3 tn nh dh hs hok hbase htnVal h8
  obtain ⟨d8, c8, n8, nmWs, hx8, hBA8, hn8, hnml, hnmDec⟩ := hNamesW _ _ hx7
  obtain ⟨hpe9, hDeclsW⟩ := hDecls wi si abs input baseImg x8 x9 pool3 pool4 tn idx hsl hs hok hbase htnVal h9
  obtain ⟨d9, c9, es, recs, hx9, -, hv9, hs9, hasc, hesMem, habsent, hrl, hl8, hidxA, hdeclDec⟩ := hDeclsW _ _ hx8
  obtain ⟨dW, cW, hxW, -, -, hvW⟩ := put_view hs hx9 hWput
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hxW h10
  obtain ⟨dB, cB, hxB, -, -, hvB⟩ := put_view hs hx10 hBput
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hxB h11
  obtain ⟨d12, c12, hintWs, htblWs, hx12, _, hv12, hs12a, hs12b, hhintEven, hhtblLen, hHintsPost⟩ :=
    hHints wi si abs input baseImg x11 x12 nodeCount nameCount totalKeys hkl hs hok hbase hnodeCountVal
      hnameCountVal htotVal h12 _ _ hx11
  obtain ⟨d13, c13, hx13, hv13⟩ := u64s_view hs hx12 h13
  obtain ⟨d14, c14, hx14, hv14⟩ := u64s_view hs hx13 h14
  obtain ⟨d15, c15, hx15, hv15⟩ := u64s_view hs hx14 h15
  obtain ⟨d16, c16, hx16, -, -, hv16⟩ := u32s_view hs hx15 h16
  obtain ⟨d17, c17, hx17, -, -, hv17⟩ := u32s_view hs hx16 h17
  obtain ⟨d18, c18, hx18, -, -, hv18⟩ := u32s_view hs hx17 h18
  obtain ⟨dF, cF, hxF, -, -, hv19⟩ := put_view hs hx18 h19
  -- Finished stream and directory
  obtain ⟨hw, h20, hint, hm⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hchk' := hchk (u64of input.count.val) (closedSecs dF cF) h20 hb
  rw [hcv] at hchk'
  obtain ⟨-, hloadFalse⟩ := writer_stream_loads hs hxF hfp hfin hchk'
  set B := bytesOfL (abs w).bytes
  set dir := streamDir input.count.val (closedSecs dF cF)
  have hload : loadDirectory (formatOfWith boot source fp) B = .ok dir := by
    rw [loadDirectory_formatOfWith boot source fp B]; exact hloadFalse
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [streamOf_length _ _ _ _ h20]; exact hm.trans hiu
  have hdd : streamDir (u64of input.count.val).val (closedSecs dF cF) = dir := by rw [hcv]
  have hBdef : B = bytesOfL (abs w).bytes := rfl
  have hdcount : dir.count = input.count.val := rfl
  clear_value B dir
  -- Base sections appended by the first eight writers
  obtain ⟨sb1, rn1, hsb1, hrn1, hrn1v, -, hv1, hs1⟩ := hBA1
  simp only [sec_PACKED_NODES_val, Nat.reduceSub] at hv1 hs1
  obtain ⟨sb2, rn2, hsb2, hrn2, hrn2v, -, hv2, hs2⟩ := hBA2
  simp only [sec_EXTRA_val, Nat.reduceSub] at hv2 hs2
  obtain ⟨sb3, rn3, hsb3, hrn3, hrn3v, -, hv3, hs3⟩ := hBA3
  simp only [sec_LEVEL_ARGS_val, Nat.reduceSub] at hv3 hs3
  obtain ⟨sb4, rn4, hsb4, hrn4, hrn4v, -, hv4, hs4⟩ := hBA4
  simp only [sec_WIDE_MASKS_val, Nat.reduceSub] at hv4 hs4
  obtain ⟨sb5, rn5, hsb5, hrn5, hrn5v, -, hv5, hs5⟩ := hBA5
  simp only [sec_NATS_val, Nat.reduceSub] at hv5 hs5
  obtain ⟨sb6, rn6, hsb6, hrn6, hrn6v, -, hv6, hs6⟩ := hBA6
  simp only [sec_STRS_val, Nat.reduceSub] at hv6 hs6
  obtain ⟨sb7, rn7, hsb7, hrn7, hrn7v, -, hv7, hs7⟩ := hBA7
  simp only [sec_LEVELS_val, Nat.reduceSub] at hv7 hs7
  obtain ⟨sb8, rn8, hsb8, hrn8, hrn8v, -, hv8, hs8⟩ := hBA8
  simp only [sec_NAMES_val, Nat.reduceSub] at hv8 hs8
  have hempty8 : ∀ j, 8 ≤ j → secView d8 c8 j = List.nil := by
    intro j hj
    rw [hv8 j (by omega), hv7 j (by omega), hv6 j (by omega), hv5 j (by omega),
      hv4 j (by omega), hv3 j (by omega), hv2 j (by omega), hv1 j (by omega), secView_nil]
  have hd9 : ∀ j, 9 ≤ j → secView d9 c9 j = List.nil := by
    intro j hj
    rw [hv9 j (by simp [DECLS]; omega)]; exact hempty8 j (by omega)
  have hsec : ∀ j, j < 20 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  -- Exact bytes of every section 0..19 in `closedSecs dF cF`
  have hv_all : ∀ j,
      secView dF cF j =
        if j = 19 then secView d18 c18 19 ++ bootstrap.val
        else if j = 18 then secView d17 c17 18 ++ leBytes32 fbounds.val
        else if j = 17 then secView d16 c16 17 ++ leBytes32 fnames.val
        else if j = 16 then secView d15 c15 16 ++ leBytes32 idx.val
        else if j = 15 then secView d14 c14 15 ++ leBytes64 dtbl.val
        else if j = 14 then secView d13 c13 14 ++ leBytes64 ntbl.val
        else if j = 13 then secView d12 c12 13 ++ leBytes64 ltbl.val
        else secView d12 c12 j := by
    intro j
    by_cases h19 : j = 19
    · subst h19; simp only [hv19 19, sec_BOOTSTRAP_val, ↓reduceIte]
    rw [hv19 j, sec_BOOTSTRAP_val, ite_eq_right h19, ite_eq_right h19]
    by_cases h18 : j = 18
    · subst h18; simp only [hv18 18, sec_FREE_BOUNDS_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv18 j, sec_FREE_BOUNDS_val, ite_eq_right h18, ite_eq_right h18]
    by_cases h17 : j = 17
    · subst h17; simp only [hv17 17, sec_FREE_NAMES_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv17 j, sec_FREE_NAMES_val, ite_eq_right h17, ite_eq_right h17]
    by_cases h16 : j = 16
    · subst h16; simp only [hv16 16, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv16 j, sec_DECL_INDEX_val, ite_eq_right h16, ite_eq_right h16]
    by_cases h15 : j = 15
    · subst h15; simp only [hv15 15, sec_DISPLAY_TABLE_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv15 j, sec_DISPLAY_TABLE_val, ite_eq_right h15, ite_eq_right h15]
    by_cases h14 : j = 14
    · subst h14; simp only [hv14 14, sec_NAME_TABLE_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv14 j, sec_NAME_TABLE_val, ite_eq_right h14, ite_eq_right h14]
    by_cases h13 : j = 13
    · subst h13; simp only [hv13 13, sec_LEVEL_TABLE_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv13 j, sec_LEVEL_TABLE_val, ite_eq_right h13, ite_eq_right h13]
  have hv_lo : ∀ j, j < 11 → secView d12 c12 j =
      if j = 10 then sbB.val ++ pool4.bytes.val
      else if j = 9 then sbW.val ++ leBytes32 pool4.words.val
      else secView d9 c9 j := by
    intro j hj
    rw [hv12 j (by simp [HINTS]; omega) (by simp [HINT_TABLE]; omega), hv11 j, hvB j, hv10 j, hvW j]
    simp only [sec_BYTES_val, sec_WORDS_val, alloc.vec.Vec.deref, Slice.from_val]
    by_cases h10 : j = 10
    · subst h10; simp [hd9 10 (by omega)]
    by_cases h9 : j = 9
    · subst h9; simp [hd9 9 (by omega)]
    simp [h10, h9]
  have hsec_empty_up_to_12 : ∀ j, 13 ≤ j → secView d12 c12 j = List.nil := by
    intro j hj
    rw [hv12 j (by simp [HINTS]; omega) (by simp [HINT_TABLE]; omega), hv11 j, hvB j, hv10 j, hvW j]
    simp only [sec_BYTES_val, sec_WORDS_val, show j ≠ 11 - 1 by omega, show j ≠ 10 - 1 by omega, ↓reduceIte]
    exact hd9 j (by omega)
  have hF8 : ∀ j, j < 8 → (closedSecs dF cF).getD j List.nil = secView d8 c8 j := by
    intro j hj
    rw [hsec j (by omega), hv_all j]
    simp only [show j ≠ 19 by omega, show j ≠ 18 by omega, show j ≠ 17 by omega, show j ≠ 16 by omega,
      show j ≠ 15 by omega, show j ≠ 14 by omega, show j ≠ 13 by omega, ↓reduceIte]
    rw [hv_lo j (by omega)]
    simp only [show j ≠ 10 by omega, show j ≠ 9 by omega, ↓reduceIte]
    exact hv9 j (by simp [DECLS]; omega)
  have hsec0 : (closedSecs dF cF).getD (PACKED_NODES - 1) List.nil = sb1.val ++ leBytes32 packedWs := by
    rw [show PACKED_NODES - 1 = 0 from rfl, hF8 0 (by decide), hv8 0 (by decide), hv7 0 (by decide), hv6 0 (by decide), hv5 0 (by decide), hv4 0 (by decide), hv3 0 (by decide), hv2 0 (by decide), hs1,  secView_nil,
      List.nil_append]
  have hsec1 : (closedSecs dF cF).getD (EXTRA - 1) List.nil = sb2.val ++ leBytes32 extraWs := by
    rw [show EXTRA - 1 = 1 from rfl, hF8 1 (by decide), hv8 1 (by decide), hv7 1 (by decide), hv6 1 (by decide), hv5 1 (by decide), hv4 1 (by decide), hv3 1 (by decide), hs2, hv1 1 (by decide), secView_nil,
      List.nil_append]
  have hsec2 : (closedSecs dF cF).getD (LEVEL_ARGS - 1) List.nil = sb3.val ++ leBytes32 laWs := by
    rw [show LEVEL_ARGS - 1 = 2 from rfl, hF8 2 (by decide), hv8 2 (by decide), hv7 2 (by decide), hv6 2 (by decide), hv5 2 (by decide), hv4 2 (by decide), hs3, hv2 2 (by decide), hv1 2 (by decide), secView_nil,
      List.nil_append]
  have hsec3 : (closedSecs dF cF).getD (WIDE_MASKS - 1) List.nil = sb4.val ++ leBytes64 wmWs := by
    rw [show WIDE_MASKS - 1 = 3 from rfl, hF8 3 (by decide), hv8 3 (by decide), hv7 3 (by decide), hv6 3 (by decide), hv5 3 (by decide), hs4, hv3 3 (by decide), hv2 3 (by decide), hv1 3 (by decide), secView_nil,
      List.nil_append]
  have hsec4 : (closedSecs dF cF).getD (NATS - 1) List.nil = sb5.val ++ leBytes32 natWs := by
    rw [show NATS - 1 = 4 from rfl, hF8 4 (by decide), hv8 4 (by decide), hv7 4 (by decide), hv6 4 (by decide), hs5, hv4 4 (by decide), hv3 4 (by decide), hv2 4 (by decide), hv1 4 (by decide), secView_nil,
      List.nil_append]
  have hsec5 : (closedSecs dF cF).getD (STRS - 1) List.nil = sb6.val ++ leBytes32 strWs := by
    rw [show STRS - 1 = 5 from rfl, hF8 5 (by decide), hv8 5 (by decide), hv7 5 (by decide), hs6, hv5 5 (by decide), hv4 5 (by decide), hv3 5 (by decide), hv2 5 (by decide), hv1 5 (by decide), secView_nil,
      List.nil_append]
  have hsec6 : (closedSecs dF cF).getD (LEVELS - 1) List.nil = sb7.val ++ leBytes32 lvlWs := by
    rw [show LEVELS - 1 = 6 from rfl, hF8 6 (by decide), hv8 6 (by decide), hs7, hv6 6 (by decide), hv5 6 (by decide), hv4 6 (by decide), hv3 6 (by decide), hv2 6 (by decide), hv1 6 (by decide), secView_nil,
      List.nil_append]
  have hsec7 : (closedSecs dF cF).getD (NAMES - 1) List.nil = sb8.val ++ leBytes32 nmWs := by
    rw [show NAMES - 1 = 7 from rfl, hF8 7 (by decide),  hs8, hv7 7 (by decide), hv6 7 (by decide), hv5 7 (by decide), hv4 7 (by decide), hv3 7 (by decide), hv2 7 (by decide), hv1 7 (by decide), secView_nil,
      List.nil_append]
  have hsec8 : (closedSecs dF cF).getD (DECLS - 1) List.nil = leBytes32 recs.flatten := by
    rw [show DECLS - 1 = 8 from rfl, hsec 8 (by decide), hv_all 8]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 8 (by decide)]
    rw [show (8 : Nat) = DECLS - 1 from rfl, hs9, show DECLS - 1 = 8 from rfl, hempty8 8 (by omega),
      List.nil_append]
  have hsec9 : (closedSecs dF cF).getD (WORDS - 1) List.nil = sbW.val ++ leBytes32 pool4.words.val := by
    rw [show WORDS - 1 = 9 from rfl, hsec 9 (by decide), hv_all 9]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 9 (by decide)]
  have hsec10 : (closedSecs dF cF).getD (BYTES - 1) List.nil = sbB.val ++ pool4.bytes.val := by
    rw [show BYTES - 1 = 10 from rfl, hsec 10 (by decide), hv_all 10]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 10 (by decide)]
  have hsec11 : (closedSecs dF cF).getD (HINTS - 1) List.nil = leBytes32 hintWs := by
    rw [show HINTS - 1 = 11 from rfl, hsec 11 (by decide), hv_all 11]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (11 : Nat) = HINTS - 1 from rfl, hs12a, hv11 _, hvB _, hv10 _, hvW _]
    simp only [HINTS, sec_BYTES_val, sec_WORDS_val, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte, hd9 11 (by omega), List.nil_append]
  have hsec12 : (closedSecs dF cF).getD (HINT_TABLE - 1) List.nil = leBytes32 htblWs := by
    rw [show HINT_TABLE - 1 = 12 from rfl, hsec 12 (by decide), hv_all 12]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (12 : Nat) = HINT_TABLE - 1 from rfl, hs12b, hv11 _, hvB _, hv10 _, hvW _]
    simp only [HINT_TABLE, sec_BYTES_val, sec_WORDS_val, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte, hd9 12 (by omega), List.nil_append]
  have hsec13 : (closedSecs dF cF).getD (LEVEL_TABLE - 1) List.nil = leBytes64 ltbl.val := by
    rw [show LEVEL_TABLE - 1 = 13 from rfl, hsec 13 (by decide), hv_all 13]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hsec_empty_up_to_12 13 (by omega), List.nil_append]
  have hsec14 : (closedSecs dF cF).getD (NAME_TABLE - 1) List.nil = leBytes64 ntbl.val := by
    rw [show NAME_TABLE - 1 = 14 from rfl, hsec 14 (by decide), hv_all 14]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv13 14, sec_LEVEL_TABLE_val,
      hsec_empty_up_to_12 14 (by omega), List.nil_append]
  have hsec15 : (closedSecs dF cF).getD (DISPLAY_TABLE - 1) List.nil = leBytes64 dtbl.val := by
    rw [show DISPLAY_TABLE - 1 = 15 from rfl, hsec 15 (by decide), hv_all 15]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv14 15, sec_NAME_TABLE_val, hv13 15,
      sec_LEVEL_TABLE_val, hsec_empty_up_to_12 15 (by omega), List.nil_append]
  have hsec16 : (closedSecs dF cF).getD (DECL_INDEX - 1) List.nil = leBytes32 idx.val := by
    rw [show DECL_INDEX - 1 = 16 from rfl, hsec 16 (by decide), hv_all 16]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv15 16, sec_DISPLAY_TABLE_val, hv14 16,
      sec_NAME_TABLE_val, hv13 16, sec_LEVEL_TABLE_val, hsec_empty_up_to_12 16 (by omega), List.nil_append]
  have hsec17 : (closedSecs dF cF).getD (FREE_NAMES - 1) List.nil = leBytes32 fnames.val := by
    rw [show FREE_NAMES - 1 = 17 from rfl, hsec 17 (by decide), hv_all 17]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv16 17, sec_DECL_INDEX_val, hv15 17,
      sec_DISPLAY_TABLE_val, hv14 17, sec_NAME_TABLE_val, hv13 17, sec_LEVEL_TABLE_val,
      hsec_empty_up_to_12 17 (by omega), List.nil_append]
  have hsec18 : (closedSecs dF cF).getD (FREE_BOUNDS - 1) List.nil = leBytes32 fbounds.val := by
    rw [show FREE_BOUNDS - 1 = 18 from rfl, hsec 18 (by decide), hv_all 18]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv17 18, sec_FREE_NAMES_val, hv16 18,
      sec_DECL_INDEX_val, hv15 18, sec_DISPLAY_TABLE_val, hv14 18, sec_NAME_TABLE_val,
      hv13 18, sec_LEVEL_TABLE_val, hsec_empty_up_to_12 18 (by omega), List.nil_append]
  have hsec19 : (closedSecs dF cF).getD (BOOTSTRAP - 1) List.nil = bootstrap.val := by
    rw [show BOOTSTRAP - 1 = 19 from rfl, hsec 19 (by decide), hv_all 19]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv18 19, sec_FREE_BOUNDS_val, hv17 19, sec_FREE_NAMES_val,
      hv16 19, sec_DECL_INDEX_val, hv15 19, sec_DISPLAY_TABLE_val, hv14 19, sec_NAME_TABLE_val,
      hv13 19, sec_LEVEL_TABLE_val, hsec_empty_up_to_12 19 (by omega), List.nil_append]
  -- Base sections, read through the base directory
  obtain ⟨hbS1, hbn1, hsb1l⟩ := base_section_of Wt.loaded (sec := flat.PACKED_NODES)
    (by rw [sec_PACKED_NODES_val]) (by rw [sec_PACKED_NODES_val]; decide) hsb1 hrn1
  rw [sec_PACKED_NODES_val] at hbS1 hbn1 hsb1l
  rw [hrn1v] at hbn1
  have hdiv1 : ((closedSecs dF cF).getD (PACKED_NODES - 1) List.nil).length % widths.getD (PACKED_NODES - 1) 0 = 0 := by
    rw [hsec0, List.length_append, hsb1l, leBytes32_length, hpl]; simp [PACKED_NODES, widths]; omega
  have hnS1 : sectionBytes B dir PACKED_NODES = some (bytesN sb1.val ++ bytesN (leBytes32 packedWs)) := by
    have h := sectionBytes_sec (id := PACKED_NODES) h20 hmax (by decide) (by decide) hdiv1
    rw [hsec0] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcPacked : dir.countOf PACKED_NODES = arenaLen input.t.scope.packed := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec0, List.length_append, hsb1l,
      leBytes32_length, hpl, ← hbn1]
    simp [PACKED_NODES, widths]; omega
  obtain ⟨hbS2, hbn2, hsb2l⟩ := base_section_of Wt.loaded (sec := flat.EXTRA)
    (by rw [sec_EXTRA_val]; decide) (by rw [sec_EXTRA_val]; decide) hsb2 hrn2
  rw [sec_EXTRA_val] at hbS2 hbn2 hsb2l
  rw [hrn2v] at hbn2
  have hdiv2 : ((closedSecs dF cF).getD (EXTRA - 1) List.nil).length % widths.getD (EXTRA - 1) 0 = 0 := by
    rw [hsec1, List.length_append, hsb2l, leBytes32_length, hel]; simp [EXTRA, widths]; omega
  have hnS2 : sectionBytes B dir EXTRA = some (bytesN sb2.val ++ bytesN (leBytes32 extraWs)) := by
    have h := sectionBytes_sec (id := EXTRA) h20 hmax (by decide) (by decide) hdiv2
    rw [hsec1] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcExtra : dir.countOf EXTRA = arenaLen input.t.scope.extra := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec1, List.length_append, hsb2l,
      leBytes32_length, hel, ← hbn2]
    simp [EXTRA, widths]; omega
  obtain ⟨hbS3, hbn3, hsb3l⟩ := base_section_of Wt.loaded (sec := flat.LEVEL_ARGS)
    (by rw [sec_LEVEL_ARGS_val]; decide) (by rw [sec_LEVEL_ARGS_val]; decide) hsb3 hrn3
  rw [sec_LEVEL_ARGS_val] at hbS3 hbn3 hsb3l
  rw [hrn3v] at hbn3
  have hdiv3 : ((closedSecs dF cF).getD (LEVEL_ARGS - 1) List.nil).length % widths.getD (LEVEL_ARGS - 1) 0 = 0 := by
    rw [hsec2, List.length_append, hsb3l, leBytes32_length, hlal]; simp [LEVEL_ARGS, widths]
  have hnS3 : sectionBytes B dir LEVEL_ARGS = some (bytesN sb3.val ++ bytesN (leBytes32 laWs)) := by
    have h := sectionBytes_sec (id := LEVEL_ARGS) h20 hmax (by decide) (by decide) hdiv3
    rw [hsec2] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcLA : dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec2, List.length_append, hsb3l,
      leBytes32_length, hlal, ← hbn3]
    simp [LEVEL_ARGS, widths]; omega
  obtain ⟨hbS4, hbn4, hsb4l⟩ := base_section_of Wt.loaded (sec := flat.WIDE_MASKS)
    (by rw [sec_WIDE_MASKS_val]; decide) (by rw [sec_WIDE_MASKS_val]; decide) hsb4 hrn4
  rw [sec_WIDE_MASKS_val] at hbS4 hbn4 hsb4l
  rw [hrn4v] at hbn4
  have hdiv4 : ((closedSecs dF cF).getD (WIDE_MASKS - 1) List.nil).length % widths.getD (WIDE_MASKS - 1) 0 = 0 := by
    rw [hsec3, List.length_append, hsb4l, leBytes64_length, hwml]; simp [WIDE_MASKS, widths]
  have hnS4 : sectionBytes B dir WIDE_MASKS = some (bytesN sb4.val ++ bytesN (leBytes64 wmWs)) := by
    have h := sectionBytes_sec (id := WIDE_MASKS) h20 hmax (by decide) (by decide) hdiv4
    rw [hsec3] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcWM : dir.countOf WIDE_MASKS = arenaLen input.t.scope.wide_masks := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec3, List.length_append, hsb4l,
      leBytes64_length, hwml, ← hbn4]
    simp [WIDE_MASKS, widths]; omega
  obtain ⟨hbS5, hbn5, hsb5l⟩ := base_section_of Wt.loaded (sec := flat.NATS)
    (by rw [sec_NATS_val]; decide) (by rw [sec_NATS_val]; decide) hsb5 hrn5
  rw [sec_NATS_val] at hbS5 hbn5 hsb5l
  rw [hrn5v] at hbn5
  have hdiv5 : ((closedSecs dF cF).getD (NATS - 1) List.nil).length % widths.getD (NATS - 1) 0 = 0 := by
    rw [hsec4, List.length_append, hsb5l, leBytes32_length, hnatl]; simp [NATS, widths]; omega
  have hnS5 : sectionBytes B dir NATS = some (bytesN sb5.val ++ bytesN (leBytes32 natWs)) := by
    have h := sectionBytes_sec (id := NATS) h20 hmax (by decide) (by decide) hdiv5
    rw [hsec4] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcNats : dir.countOf NATS = arenaLen input.t.scope.nats := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec4, List.length_append, hsb5l,
      leBytes32_length, hnatl, ← hbn5]
    simp [NATS, widths]; omega
  obtain ⟨hbS6, hbn6, hsb6l⟩ := base_section_of Wt.loaded (sec := flat.STRS)
    (by rw [sec_STRS_val]; decide) (by rw [sec_STRS_val]; decide) hsb6 hrn6
  rw [sec_STRS_val] at hbS6 hbn6 hsb6l
  rw [hrn6v] at hbn6
  have hdiv6 : ((closedSecs dF cF).getD (STRS - 1) List.nil).length % widths.getD (STRS - 1) 0 = 0 := by
    rw [hsec5, List.length_append, hsb6l, leBytes32_length, hstrl]; simp [STRS, widths]; omega
  have hnS6 : sectionBytes B dir STRS = some (bytesN sb6.val ++ bytesN (leBytes32 strWs)) := by
    have h := sectionBytes_sec (id := STRS) h20 hmax (by decide) (by decide) hdiv6
    rw [hsec5] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcStrs : dir.countOf STRS = arenaLen input.t.scope.strs := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec5, List.length_append, hsb6l,
      leBytes32_length, hstrl, ← hbn6]
    simp [STRS, widths]; omega
  obtain ⟨hbS7, hbn7, hsb7l⟩ := base_section_of Wt.loaded (sec := flat.LEVELS)
    (by rw [sec_LEVELS_val]; decide) (by rw [sec_LEVELS_val]; decide) hsb7 hrn7
  rw [sec_LEVELS_val] at hbS7 hbn7 hsb7l
  rw [hrn7v] at hbn7
  have hdiv7 : ((closedSecs dF cF).getD (LEVELS - 1) List.nil).length % widths.getD (LEVELS - 1) 0 = 0 := by
    rw [hsec6, List.length_append, hsb7l, leBytes32_length, hlvll]; simp [LEVELS, widths]; omega
  have hnS7 : sectionBytes B dir LEVELS = some (bytesN sb7.val ++ bytesN (leBytes32 lvlWs)) := by
    have h := sectionBytes_sec (id := LEVELS) h20 hmax (by decide) (by decide) hdiv7
    rw [hsec6] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcLevels : dir.countOf LEVELS = arenaLen input.t.u.levels := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec6, List.length_append, hsb7l,
      leBytes32_length, hlvll, ← hbn7]
    simp [LEVELS, widths]; omega
  obtain ⟨hbS8, hbn8, hsb8l⟩ := base_section_of Wt.loaded (sec := flat.NAMES)
    (by rw [sec_NAMES_val]; decide) (by rw [sec_NAMES_val]; decide) hsb8 hrn8
  rw [sec_NAMES_val] at hbS8 hbn8 hsb8l
  rw [hrn8v] at hbn8
  have hdiv8 : ((closedSecs dF cF).getD (NAMES - 1) List.nil).length % widths.getD (NAMES - 1) 0 = 0 := by
    rw [hsec7, List.length_append, hsb8l, leBytes32_length, hnml]; simp [NAMES, widths]; omega
  have hnS8 : sectionBytes B dir NAMES = some (bytesN sb8.val ++ bytesN (leBytes32 nmWs)) := by
    have h := sectionBytes_sec (id := NAMES) h20 hmax (by decide) (by decide) hdiv8
    rw [hsec7] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hcNames : dir.countOf NAMES = tn.val := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec7, List.length_append, hsb8l,
      leBytes32_length, hnml, ← hbn8]
    simp [NAMES, widths]; omega
  have hcHints : dir.countOf HINTS = hintWs.length / 2 := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec11, leBytes32_length]
    simp [HINTS, widths]; omega
  have hcHtbl : dir.countOf HINT_TABLE = htblWs.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec12, leBytes32_length]
    simp [HINT_TABLE, widths]
  have hcLtbl : dir.countOf LEVEL_TABLE = ltbl.val.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec13, leBytes64_length]
    simp [LEVEL_TABLE, widths]
  have hcNtbl : dir.countOf NAME_TABLE = ntbl.val.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec14, leBytes64_length]
    simp [NAME_TABLE, widths]
  have hcDtbl : dir.countOf DISPLAY_TABLE = dtbl.val.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec15, leBytes64_length]
    simp [DISPLAY_TABLE, widths]
  have hcFNames : dir.countOf FREE_NAMES = fnPairs.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec17, leBytes32_length, hfnLen]
    simp [FREE_NAMES, widths]; omega
  have hcFBounds : dir.countOf FREE_BOUNDS = fbPairs.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec18, leBytes32_length, hfbLen]
    simp [FREE_BOUNDS, widths]; omega
  -- The base projection, read through the base directory
  obtain ⟨mappedB, fB, hobsB, hdB, himgB⟩ := Wt.loaded
  obtain ⟨dV, hdV, hVkeys, hVdisp, hVlv⟩ := decodeProjection_rows Wt.decoded
  cases loadDirectory_det hdV hdB
  obtain ⟨hbLvSize, hbLv⟩ := decodeAll_at hVlv
  obtain ⟨hbKSize, hbK⟩ := decodeAll_at hVkeys
  obtain ⟨hbDSize, hbD⟩ := decodeAll_at hVdisp
  -- Appended records of the eight base-prefixed sections
  have hpackRec : ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
      (rw : Array U32 4#usize),
      arenaCell input.t.scope.packed i = some p →
      scope_backend.PackedNode.to_raw_words p = Result.ok rw →
      record B dir PACKED_NODES 4 i = some (wordsN rw.val) := by
    intro i hi p rw hp hrw
    by_cases hni : i < n1
    · exact record_prefix hbS1 hnS1 (Wt.prefixPacked i (by simp only [PACKED_NODES]; omega) p rw hp hrw)
    · obtain ⟨rw', hrw', hdrop⟩ := hpRaw i p (by omega) hi hp
      rw [hrw] at hrw'; cases Result.ok_injective hrw'
      rw [← hdrop, hBdef, hb, ← hdd]
      exact record_sec_suffix h20 hmax (by decide) (by decide) hsec0 (by rw [← hsec0]; exact hdiv1)
        (k := 4 * n1) (by rw [hsb1l, ← hbn1]; simp [widths]; omega) rfl
        (by rw [hsb1l, ← hbn1, hpl]; simp [widths]; omega) hpl (by omega) hi
  have hextraRec : ∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
      arenaCell input.t.scope.extra i = some pair →
      record B dir EXTRA 2 i = some (wordsN pair.val) := by
    intro i hi pair hp
    by_cases hni : i < n2
    · exact record_prefix hbS2 hnS2 (Wt.prefixExtra i (by simp only [EXTRA]; omega) pair hp)
    · rw [← heGet i pair (by omega) hi hp, hBdef, hb, ← hdd]
      exact record_sec_suffix h20 hmax (by decide) (by decide) hsec1 (by rw [← hsec1]; exact hdiv2)
        (k := 2 * n2) (by rw [hsb2l, ← hbn2]; simp [widths]; omega) rfl
        (by rw [hsb2l, ← hbn2, hel]; simp [widths]; omega) hel (by omega) hi
  have hlaRead : ∀ i (hi : i < arenaLen input.t.scope.level_args) (w : U32),
      arenaCell input.t.scope.level_args i = some w → u32At B dir LEVEL_ARGS i = some w.val := by
    intro i hi w hw
    by_cases hni : i < n3
    · have e := Wt.prefixLevelArgs i (by simp only [LEVEL_ARGS]; omega) w hw
      unfold u32At at e ⊢
      rw [wordAt_prefix hbS3 hnS3 (by simp only [bytesN, List.length_map]; rw [hsb3l, ← hbn3]; simp [widths]; omega)]
      exact e
    · have hj : i - n3 < laWs.length := by omega
      have e := u32At_sec_suffix h20 hmax (id := LEVEL_ARGS) (by decide) (by decide) hsec2 (k := n3)
        (by rw [hsb3l, ← hbn3]; simp [widths]; omega) (by rw [← hsec2]; exact hdiv3) hj
      rw [Nat.add_sub_cancel' (by omega : n3 ≤ i), hlaGet i hj w (by omega) hw] at e
      rw [hBdef, hb, ← hdd]; exact e
  have hwmRead : ∀ i (hi : i < arenaLen input.t.scope.wide_masks) (w : U64),
      arenaCell input.t.scope.wide_masks i = some w → u64At B dir WIDE_MASKS i = some w.val := by
    intro i hi w hw
    by_cases hni : i < n4
    · have e := Wt.prefixWideMasks i (by simp only [WIDE_MASKS]; omega) w hw
      unfold u64At at e ⊢
      rw [wordAt_prefix hbS4 hnS4 (by simp only [bytesN, List.length_map]; rw [hsb4l, ← hbn4]; simp [widths]; omega)]
      exact e
    · have hj : i - n4 < wmWs.length := by omega
      have e := u64At_sec_suffix h20 hmax (id := WIDE_MASKS) (by decide) (by decide) hsec3 (k := n4)
        (by rw [hsb4l, ← hbn4]; simp [widths]; omega) (by rw [← hsec3]; exact hdiv4) hj
      rw [Nat.add_sub_cancel' (by omega : n4 ≤ i), hwmGet i hj w (by omega) hw] at e
      rw [hBdef, hb, ← hdd]; exact e
  -- Pools: the base's WORDS and BYTES followed by the appended pool
  obtain ⟨hbSW, hbnW, hsbWl⟩ := base_section_of Wt.loaded (sec := flat.WORDS)
    (by rw [sec_WORDS_val]; decide) (by rw [sec_WORDS_val]; decide) hsbW hrW0
  obtain ⟨hbSB, hbnB, hsbBl⟩ := base_section_of Wt.loaded (sec := flat.BYTES)
    (by rw [sec_BYTES_val]; decide) (by rw [sec_BYTES_val]; decide) hsbB hrB0
  rw [sec_WORDS_val] at hbSW hbnW hsbWl
  rw [sec_BYTES_val] at hbSB hbnB hsbBl
  obtain ⟨-, -, hW3, hW4, -⟩ := base_image_reads Wt.loaded (sec := flat.WORDS)
    (by rw [sec_WORDS_val]; decide) (by rw [sec_WORDS_val]; decide)
  obtain ⟨wsW, hwsW⟩ := hW3 (by rw [sec_WORDS_val]; decide)
  have hwsWl := base_u32s_length hsbW hwsW
  have hwsWr := hW4 wsW hwsW
  rw [sec_WORDS_val] at hwsWr
  have hdivW : ((closedSecs dF cF).getD (WORDS - 1) List.nil).length % widths.getD (WORDS - 1) 0 = 0 := by
    rw [hsec9, List.length_append, ← hwsWl, leBytes32_length]; simp [WORDS, widths]
  have hnSW : sectionBytes B dir WORDS = some (bytesN sbW.val ++ bytesN (leBytes32 pool4.words.val)) := by
    have h := sectionBytes_sec (id := WORDS) h20 hmax (by decide) (by decide) hdivW
    rw [hsec9] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hdivBy : ((closedSecs dF cF).getD (BYTES - 1) List.nil).length % widths.getD (BYTES - 1) 0 = 0 := by
    simp [BYTES, widths, Nat.mod_one]
  have hnSB : sectionBytes B dir BYTES = some (bytesN sbB.val ++ bytesN pool4.bytes.val) := by
    have h := sectionBytes_sec (id := BYTES) h20 hmax (by decide) (by decide) hdivBy
    rw [hsec10] at h
    rw [hBdef, hb, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hreads : PoolReads B dir (wordsN wsW.val ++ wordsN pool4.words.val)
      (bytesN sbB.val ++ bytesN pool4.bytes.val) := by
    refine poolReads_of_sections (fun j hj => ?_) ?_ hnSB
    · by_cases hjw : j < wsW.val.length
      · have e := hwsWr j hjw
        rw [List.getElem_append_left (by simp [wordsN]; exact hjw)]
        simp only [wordsN, List.getElem_map]
        unfold u32At at e ⊢
        rw [wordAt_prefix hbSW hnSW (by simp only [bytesN, List.length_map]; omega)]
        exact e
      · have hj2 : j - wsW.val.length < pool4.words.val.length := by
          simp [wordsN] at hj; omega
        have e := u32At_sec_suffix h20 hmax (id := WORDS) (by decide) (by decide) hsec9
          (k := wsW.val.length) (by omega) (by rw [← hsec9]; exact hdivW) hj2
        rw [Nat.add_sub_cancel' (by omega)] at e
        rw [List.getElem_append_right (by simp [wordsN]; omega)]
        simp only [wordsN, List.getElem_map, List.length_map]
        rw [hBdef, hb, ← hdd]; exact e
    · have hlen := congrArg List.length (sectionBytes_eq hnSW).1
      simp only [List.length_append, List.length_map, List.length_range, bytesN, leBytes32_length] at hlen
      simp only [List.length_append, wordsN, List.length_map]; omega
  have hpe := ((hpe5.trans hpe6).trans hpe8).trans hpe9
  have hcB0 : (UScalar.cast UScalarTy.U64 rB0).val = rB0.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    exact lt_of_lt_of_le rB0.hBounds (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]))
  have hin4 : PoolIn (wordsN wsW.val ++ wordsN pool4.words.val)
      (bytesN sbB.val ++ bytesN pool4.bytes.val) pool4 := by
    have hwb : pool4.words_base.val = (wordsN wsW.val).length := by
      rw [hpe.1, narrow_val hnW0, hbnW]
      simp only [wordsN, List.length_map]
      simp [widths] at hsbWl; omega
    have hbb : pool4.bytes_base.val = (bytesN sbB.val).length := by
      rw [hpe.2.1]
      show (UScalar.cast UScalarTy.U64 rB0).val = _
      rw [hcB0, hbnB]
      simp only [bytesN, List.length_map]
      simp [widths] at hsbBl; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwb, List.drop_left]
    · rw [hbb, List.drop_left]
    · rw [hwb]; simp
    · rw [hbb]; simp
  have hin3 := hin4.of_ext hpe9
  have hin2 := hin3.of_ext hpe8
  have hin1 := hin2.of_ext hpe6
  have hbpp : BasePoolsPrefix baseImg (wordsN wsW.val ++ wordsN pool4.words.val)
      (bytesN sbB.val ++ bytesN pool4.bytes.val) :=
    ⟨wsW, sbB, hwsW, hsbB, List.prefix_append _ _, List.prefix_append _ _⟩
  have hxB : SectionExtends (bytesOf Wt.all) Wt.baseDir B dir BYTES := ⟨_, _, hbSB, hnSB⟩
  -- Decode NATS, STRS, LEVELS and NAMES: base records through the base image, the rest appended
  have hdecNat : ∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
      arenaCell input.t.scope.nats i = some n → decodeNat B dir i = some n.val := by
    intro i hi nv hnv
    by_cases hni : i < n5
    · exact decodeNat_ext ⟨_, _, hbS5, hnS5⟩ hxB
        (Wt.prefixNats i (by simp only [NATS]; omega) nv hnv)
    · refine hnatDec B dir _ _ hreads hin1 hcNats (fun i hni hi => ?_) i nv (by omega) hi hnv
      rw [hBdef, hb, ← hdd]
      exact record_sec_suffix h20 hmax (by decide) (by decide) hsec4 (by rw [← hsec4]; exact hdiv5)
        (k := 3 * n5) (by rw [hsb5l, ← hbn5]; simp [widths]; omega) rfl
        (by rw [hsb5l, ← hbn5, hnatl]; simp [widths]; omega) hnatl hni hi
  have hdecStr : ∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
      arenaCell input.t.scope.strs i = some s → decodeStr B dir i = some s := by
    intro i hi sv hsv
    by_cases hni : i < n6
    · exact decodeStr_ext ⟨_, _, hbS6, hnS6⟩ hxB
        (Wt.prefixStrs i (by simp only [STRS]; omega) sv hsv)
    · refine hstrDec B dir _ _ hreads hin2 hcStrs (fun i hni hi => ?_) i sv (by omega) hi hsv
      rw [hBdef, hb, ← hdd]
      exact record_sec_suffix h20 hmax (by decide) (by decide) hsec5 (by rw [← hsec5]; exact hdiv6)
        (k := 3 * n6) (by rw [hsb6l, ← hbn6]; simp [widths]; omega) rfl
        (by rw [hsb6l, ← hbn6, hstrl]; simp [widths]; omega) hstrl hni hi
  have hdecLvl : ∀ i (_ : i < arenaLen input.t.u.levels) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u → decodeLevel B dir i = some (levelView u) := by
    intro i hi u hu
    by_cases hni : i < n7
    · have hiV : i < Wt.baseV.levels.size := by rw [hbLvSize]; simp only [LEVELS]; omega
      have hp := Wt.prefixLevels i hiV
      rw [hu] at hp
      have hv : levelView u = Wt.baseV.levels[i] := by simpa using hp
      rw [hv]
      exact decodeLevel_ext ⟨_, _, hbS7, hnS7⟩ (hbLv i hiV)
    · refine hlvlDec B dir hcLevels (fun i hni hi => ?_) i u (by omega) hi hu
      rw [hBdef, hb, ← hdd]
      exact record_sec_suffix h20 hmax (by decide) (by decide) hsec6 (by rw [← hsec6]; exact hdiv7)
        (k := 3 * n7) (by rw [hsb7l, ← hbn7]; simp [widths]; omega) rfl
        (by rw [hsb7l, ← hbn7, hlvll]; simp [widths]; omega) hlvll hni hi
  obtain ⟨hdecNameS, hdecDispS⟩ := hnmDec B dir _ _ hreads hin3 hcNames (fun i hni hi => by
    rw [hBdef, hb, ← hdd]
    exact record_sec_suffix h20 hmax (by decide) (by decide) hsec7 (by rw [← hsec7]; exact hdiv8)
      (k := 8 * n8) (by rw [hsb8l, ← hbn8]; simp [widths]; omega) rfl
      (by rw [hsb8l, ← hbn8, hnml]; simp [widths]; omega) hnml hni hi)
  have hdecName : ∀ i (_ : i < tn.val) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv → decodeName B dir i = some kv := by
    intro i hi k kv hk hkv
    by_cases hni : i < n8
    · have hiV : i < Wt.baseV.keys.size := by rw [hbKSize]; simp only [NAMES]; omega
      have hp := Wt.prefixKeys i hiV
      rw [hk] at hp
      simp only [Option.bind_some, hkv, Option.some.injEq] at hp
      rw [hp]
      exact decodeName_ext ⟨_, _, hbS8, hnS8⟩ hxB (hbK i hiV)
    · exact hdecNameS i k kv (by omega) hi hk hkv
  have hdecDisp : ∀ i (_ : i < tn.val) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds → decodeDisplay B dir i = some ds := by
    intro i hi s ds hs hds
    by_cases hni : i < n8
    · have hiV : i < Wt.baseV.display.size := by rw [hbDSize]; simp only [NAMES]; omega
      have hp := Wt.prefixDisplay i hiV
      rw [hs] at hp
      simp only [Option.bind_some, hds, Option.some.injEq] at hp
      rw [hp]
      exact decodeDisplay_ext ⟨_, _, hbS8, hnS8⟩ hxB (hbD i hiV)
    · exact hdecDispS i s ds (by omega) hi hs hds
  have hu32Hints : ∀ j (hj : j < hintWs.length), u32At B dir HINTS j = some (hintWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec11
      (by rw [leBytes32_length]; simp [HINTS, widths]; omega) hj
  have hu32Htbl : ∀ j (hj : j < htblWs.length), u32At B dir HINT_TABLE j = some (htblWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec12
      (by rw [leBytes32_length]; simp [HINT_TABLE, widths]) hj
  have hu64Ltbl : ∀ j (hj : j < ltbl.val.length), u64At B dir LEVEL_TABLE j = some (ltbl.val[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u64At_sec h20 hmax (by decide) (by decide) hsec13
      (by rw [leBytes64_length]; simp [LEVEL_TABLE, widths]) hj
  have hu64Ntbl : ∀ j (hj : j < ntbl.val.length), u64At B dir NAME_TABLE j = some (ntbl.val[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u64At_sec h20 hmax (by decide) (by decide) hsec14
      (by rw [leBytes64_length]; simp [NAME_TABLE, widths]) hj
  have hu64Dtbl : ∀ j (hj : j < dtbl.val.length), u64At B dir DISPLAY_TABLE j = some (dtbl.val[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u64At_sec h20 hmax (by decide) (by decide) hsec15
      (by rw [leBytes64_length]; simp [DISPLAY_TABLE, widths]) hj
  have hu32FNames : ∀ j (hj : j < fnames.val.length), u32At B dir FREE_NAMES j = some (fnames.val[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec17
      (by rw [leBytes32_length, hfnLen]; simp [FREE_NAMES, widths]; omega) hj
  have hu32FBounds : ∀ j (hj : j < fbounds.val.length), u32At B dir FREE_BOUNDS j = some (fbounds.val[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec18
      (by rw [leBytes32_length, hfbLen]; simp [FREE_BOUNDS, widths]; omega) hj
  -- Decode the NATS and STRS arrays, FREE_BOUNDS and FREE_NAMES
  have hdecAllNats : ∃ natsArr, decodeAll (decodeNat B dir) (dir.countOf NATS) = some natsArr := by
    have hall : ∀ i (hi : i < arenaLen input.t.scope.nats), ∃ v, decodeNat B dir i = some v := by
      intro i hi
      obtain ⟨n, hn⟩ := arena_cells_of_uncached hok.natsUncached hi
      exact ⟨n.val, hdecNat i hi n hn⟩
    let xs : List Nat := (List.range (arenaLen input.t.scope.nats)).attach.map fun ⟨i, hi⟩ =>
      (hall i (List.mem_range.mp hi)).choose
    refine ⟨xs.toArray, ?_⟩
    rw [hcNats]
    have hxlen : xs.length = arenaLen input.t.scope.nats := by simp [xs]
    rw [← hxlen]
    apply decodeAll_of_fn
    intro i hi
    have hi' : i < arenaLen input.t.scope.nats := by omega
    have hget : xs[i]'hi = (hall i hi').choose := attach_map_getElem _ i hi'
    rw [hget]; exact (hall i hi').choose_spec
  have hdecAllStrs : ∃ strsArr, decodeAll (decodeStr B dir) (dir.countOf STRS) = some strsArr := by
    have hall : ∀ i (hi : i < arenaLen input.t.scope.strs), ∃ v, decodeStr B dir i = some v := by
      intro i hi
      obtain ⟨s, hs⟩ := arena_cells_of_uncached hok.strsUncached hi
      exact ⟨s, hdecStr i hi s hs⟩
    let xs : List String := (List.range (arenaLen input.t.scope.strs)).attach.map fun ⟨i, hi⟩ =>
      (hall i (List.mem_range.mp hi)).choose
    refine ⟨xs.toArray, ?_⟩
    rw [hcStrs]
    have hxlen : xs.length = arenaLen input.t.scope.strs := by simp [xs]
    rw [← hxlen]
    apply decodeAll_of_fn
    intro i hi
    have hi' : i < arenaLen input.t.scope.strs := by omega
    have hget : xs[i]'hi = (hall i hi').choose := attach_map_getElem _ i hi'
    rw [hget]; exact (hall i hi').choose_spec
  have hfbPairsDec : freeBoundPairs B dir = some fbPairs := by
    unfold freeBoundPairs
    rw [hcFBounds]
    apply mapM_range_of_fn
    intro k hk
    rw [hu32FBounds (2 * k) (by omega), hu32FBounds (2 * k + 1) (by omega)]
    obtain ⟨h1, h2⟩ := hfbGet k hk (by omega) (by omega)
    simp [h1, h2]
  have hfnPairsDec : freeNamePairs B dir = some fnPairs := by
    unfold freeNamePairs
    rw [hcFNames]
    apply mapM_range_of_fn
    intro k hk
    rw [hu32FNames (2 * k) (by omega), hu32FNames (2 * k + 1) (by omega)]
    obtain ⟨h1, h2⟩ := hfnGet k hk (by omega) (by omega)
    simp [h1, h2]
  -- LEVELS
  have hlvlsExist : ∀ i (hi : i < arenaLen input.t.u.levels),
      ∃ u, arenaCell input.t.u.levels i = some u :=
    fun i hi => arena_cells_of_uncached hok.levelsUncached hi
  let lvlList : List (LevelView Nat) :=
    (List.range (arenaLen input.t.u.levels)).attach.map fun ⟨i, hi⟩ =>
      levelView (hlvlsExist i (List.mem_range.mp hi)).choose
  have hlvlLen : lvlList.length = arenaLen input.t.u.levels := by simp [lvlList]
  have hdecAllLvls : decodeAll (decodeLevel B dir) (dir.countOf LEVELS) = some lvlList.toArray := by
    rw [hcLevels, ← hlvlLen]
    apply decodeAll_of_fn
    intro i hi
    have hi' : i < arenaLen input.t.u.levels := by omega
    have hget : lvlList[i]'hi = levelView (hlvlsExist i hi').choose := attach_map_getElem _ i hi'
    rw [hget]; exact hdecLvl i hi' _ (hlvlsExist i hi').choose_spec
  have hlvlsRows : (arenaList input.t.u.levels).map (·.map levelView) = lvlList.toArray.toList.map some := by
    refine List.ext_getElem (by simp [arenaList, hlvlLen]) fun i hi₁ hi₂ => ?_
    have hi' : i < arenaLen input.t.u.levels := by simp [arenaList] at hi₁; exact hi₁
    simp only [arenaList, List.getElem_map, List.getElem_range]
    have hcell := (hlvlsExist i hi').choose_spec
    have hget : lvlList[i]'(by omega) = levelView (hlvlsExist i hi').choose := attach_map_getElem _ i hi'
    rw [hcell, hget]; rfl
  -- NAMES (keys and display)
  have hkeysExist : ∀ i (hi : i < tn.val),
      ∃ k kv, arenaCell input.env.name_keys i = some k ∧ keyView k = some kv := by
    intro i hi
    have hi' : i < arenaLen input.env.name_keys := by rw [← hok.namesLenEq, ← htnVal]; exact hi
    obtain ⟨k, hk⟩ := arena_cells_of_uncached hok.nameKeysUncached hi'
    obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp (hok.utf8.2 i k hk)
    exact ⟨k, kv, hk, hkv⟩
  have hdispExist : ∀ i (hi : i < tn.val),
      ∃ s ds, arenaCell input.env.names i = some s ∧ displayView s = some ds := by
    intro i hi
    have hi' : i < arenaLen input.env.names := by rw [← htnVal]; exact hi
    obtain ⟨s, hs⟩ := arena_cells_of_uncached hok.namesUncached hi'
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp (hok.utf8.1 i s hs)
    exact ⟨s, ds, hs, hds⟩
  let keyList : List (KeyView Nat) :=
    (List.range tn.val).attach.map fun ⟨i, hi⟩ => (hkeysExist i (List.mem_range.mp hi)).choose_spec.choose
  let dispList : List String :=
    (List.range tn.val).attach.map fun ⟨i, hi⟩ => (hdispExist i (List.mem_range.mp hi)).choose_spec.choose
  have hkeyLen : keyList.length = tn.val := by simp [keyList]
  have hdispLen : dispList.length = tn.val := by simp [dispList]
  have hdecAllKeys : decodeAll (decodeName B dir) (dir.countOf NAMES) = some keyList.toArray := by
    rw [hcNames, ← hkeyLen]
    apply decodeAll_of_fn
    intro i hi
    have hi' : i < tn.val := by omega
    have hget : keyList[i]'hi = (hkeysExist i hi').choose_spec.choose := attach_map_getElem _ i hi'
    rw [hget]
    obtain ⟨hc, hkv⟩ := (hkeysExist i hi').choose_spec.choose_spec
    exact hdecName i hi' _ _ hc hkv
  have hdecAllDisp : decodeAll (decodeDisplay B dir) (dir.countOf NAMES) = some dispList.toArray := by
    rw [hcNames, ← hdispLen]
    apply decodeAll_of_fn
    intro i hi
    have hi' : i < tn.val := by omega
    have hget : dispList[i]'hi = (hdispExist i hi').choose_spec.choose := attach_map_getElem _ i hi'
    rw [hget]
    obtain ⟨hc, hds⟩ := (hdispExist i hi').choose_spec.choose_spec
    exact hdecDisp i hi' _ _ hc hds
  have hkeysRows : (arenaList input.env.name_keys).map (·.bind keyView) = keyList.toArray.toList.map some := by
    refine List.ext_getElem (by simp [arenaList, hkeyLen, htnVal, hok.namesLenEq]) fun i hi₁ hi₂ => ?_
    have hi' : i < tn.val := by simp [arenaList] at hi₁; rw [htnVal, hok.namesLenEq]; exact hi₁
    simp only [arenaList, List.getElem_map, List.getElem_range]
    obtain ⟨hc, hkv⟩ := (hkeysExist i hi').choose_spec.choose_spec
    have hget : keyList[i]'(by omega) = (hkeysExist i hi').choose_spec.choose := attach_map_getElem _ i hi'
    rw [hc, hget]; exact hkv
  have hdispRows : (arenaList input.env.names).map (·.bind displayView) = dispList.toArray.toList.map some := by
    refine List.ext_getElem (by simp [arenaList, hdispLen, htnVal]) fun i hi₁ hi₂ => ?_
    have hi' : i < tn.val := by simp [arenaList] at hi₁; omega
    simp only [arenaList, List.getElem_map, List.getElem_range]
    obtain ⟨hc, hds⟩ := (hdispExist i hi').choose_spec.choose_spec
    have hget : dispList[i]'(by omega) = (hdispExist i hi').choose_spec.choose := attach_map_getElem _ i hi'
    rw [hc, hget]; exact hds
  -- Decode DECLS
  have hflen := flatten_length8 recs hl8
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrecD : ∀ i (hi : i < recs.length), record B dir DECLS 8 i = some (wordsN recs[i]) := by
    intro i hi; unfold record; simp only [hBdef, hb]
    rw [← hdd, u32Slice_sec h20 hmax (by decide) (by decide) hsec8 hdivD (by rw [hflen]; omega),
      Nat.mul_comm, flatten_record recs hl8 i hi]
  have hcDr : dir.countOf DECLS = recs.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec8, leBytes32_length, hflen]
    simp [DECLS, widths]; omega
  have hcD : dir.countOf DECLS = es.length := hcDr.trans hrl
  have hdecodeD : ∀ i (hi : i < es.length), ∃ row, decodeDecl B dir i = some ((es[i]'hi).1.val, row) ∧
      declK row = some (es[i]'hi).2 := hdeclDec B dir _ _ hreads hin4 hbpp hcDr hrecD
  have hesKey : ∀ i (hi : i < es.length), (es[i]'hi).2.«name» = (es[i]'hi).1 := fun i hi =>
    hok.writerInput.keyName _ _ ((hesMem _ _).mp (List.getElem_mem hi))
  let declPairs : List (Nat × RowView Nat) :=
    (List.range es.length).attach.map fun ⟨i, hi⟩ => ((es[i]'(List.mem_range.mp hi)).1.val, (hdecodeD i (List.mem_range.mp hi)).choose)
  have hdpLen : declPairs.length = es.length := by simp [declPairs]
  have hdecAllDecls : decodeAll (decodeDecl B dir) (dir.countOf DECLS) = some declPairs.toArray := by
    rw [hcD, ← hdpLen]
    apply decodeAll_of_fn
    intro i hi
    have hi' : i < es.length := by omega
    have hget : declPairs[i]'hi = ((es[i]'hi').1.val, (hdecodeD i hi').choose) := attach_map_getElem _ i hi'
    rw [hget]; exact (hdecodeD i hi').choose_spec.1
  let declArr : Array (RowView Nat) := declPairs.toArray.map (·.2)
  have hdeclSize : declArr.size = es.length := by simp [declArr, hdpLen]
  have hdeclK : ∀ i (hi : i < es.length),
      declK (declArr[i]'(by omega)) = some es[i].2 ∧
      (declArr[i]'(by omega)).name = es[i].1.val := by
    intro i hi
    have hget : declArr[i]'(by omega) = (hdecodeD i hi).choose := by simp only [declArr, Array.getElem_map, List.getElem_toArray]; exact congrArg Prod.snd (attach_map_getElem _ i hi)
    rw [hget]
    have hk := (hdecodeD i hi).choose_spec.2
    refine ⟨hk, ?_⟩
    have hv := declK_some hk
    have := congrArg (fun r : RowView Nat => r.name) hv
    have h1 : (hdecodeD i hi).choose.name = (es[i]'hi).2.«name».val := by simpa [declV] using this.symm
    rw [h1, hesKey i hi]
  -- Decode PACKED_NODES and Metadata via PackedDecodeRoundTripSpec
  obtain ⟨nodesArr, metaArr, hdecNodes, hdecMeta, hnodesRows, hmetaAgree⟩ :=
    hDecode input B dir keyList.toArray dispList.toArray lvlList.toArray declArr input.count.val reg
      fbPairs hok hcPacked hcExtra hcLA hcWM hcNats hcStrs hpackRec hextraRec hlaRead hwmRead
      hdecNat hdecStr hfbPairsDec hfbOK hfbMem hlvlsRows
  -- Assemble the projection V and WriterRowsWith
  let V : ImageProjection := ⟨keyList.toArray, dispList.toArray, lvlList.toArray, nodesArr,
    metaArr, declArr, input.count.val, reg⟩
  have hVk : V.keys = keyList.toArray := rfl
  have hVd : V.display = dispList.toArray := rfl
  have hVl : V.levels = lvlList.toArray := rfl
  have hVn : V.nodes = nodesArr := rfl
  have hVdc : V.decls = declArr := rfl
  -- Decls pairwise ascending and lookup matching (from FreshProof)
  have hasc' : (es.map fun e => e.1.val).Pairwise (· < ·) := List.pairwise_map.mpr hasc
  have hdeclsAsc : V.decls.toList.Pairwise (fun r s => r.name < s.name) := by
    have hmap : V.decls.toList.map (fun r => r.name) = es.map (fun e => e.1.val) := by
      refine List.ext_getElem (by simp [hVdc, hdeclSize]) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, Array.getElem_toList]
      exact (hdeclK i (by simp [hVdc, hdeclSize] at hi₁; exact hi₁)).2
    exact List.pairwise_map.mp (hmap.symm ▸ hasc')
  have hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) :=
    fun k => ⟨fun d hd => (hesMem k d).mp hd, habsent k⟩
  have hdeclEq : ∀ k : U32, observe (lookupDeclInMap input.env.decls k) =
      match V.decls.find? (·.name = k.val) with
      | some row => match declK row with | some d => .present d | none => .nonreturn
      | none => .absent := by
    intro k
    cases hfd : V.decls.find? (·.name = k.val) with
    | none =>
      have hnot : ∀ d, (k, d) ∉ es := by
        intro d hd
        obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd
        have hnone := Array.find?_eq_none.mp hfd (V.decls[j]'(by simp [hVdc, hdeclSize]; exact hj))
          (Array.getElem_mem _)
        have hn := (hdeclK j hj).2
        rw [hjd] at hn
        simp [hVdc, hn] at hnone
      rw [(hlook k).2 hnot]; rfl
    | some row =>
      have hmem := Array.mem_of_find?_eq_some hfd
      have hnm : row.name = k.val := by simpa using Array.find?_some hfd
      obtain ⟨j, hj, hrow⟩ := Array.mem_iff_getElem.mp hmem
      subst hrow
      have hje : j < es.length := by simp [hVdc, hdeclSize] at hj; exact hj
      obtain ⟨hdk, hdn⟩ := hdeclK j hje
      have hkeq' : es[j].1 = k := UScalar.eq_of_val_eq (hdn.symm.trans hnm)
      have hlook' := (hlook k).1 es[j].2 (by rw [← hkeq']; exact List.getElem_mem hje)
      have hdk' : declK V.decls[j] = some es[j].2 := hdk
      rw [hlook']; simp only [hdk']; try rfl
  have hrows : WriterRowsWith input reg V.rows :=
    ⟨hkeysRows, hdispRows, hlvlsRows, hnodesRows, hdeclEq, rfl, rfl⟩
  -- Bootstrap section decode + RegistryOwnership/RegistryLevelsClosed
  have hbootSec : sectionBytes B dir BOOTSTRAP = some (u8ListToUInt8 bootstrap.val) := by
    simp only [hBdef, hb]; rw [← hdd, ← bytesN_eq_u8ListToUInt8]
    have hdivB : ((closedSecs dF cF).getD (BOOTSTRAP - 1) List.nil).length % widths.getD (BOOTSTRAP - 1) 0 = 0 := by
      rw [show widths.getD (BOOTSTRAP - 1) 0 = 1 by decide]; exact Nat.mod_one _
    have hsb := sectionBytes_sec h20 hmax (by decide) (by decide) hdivB
    rw [hsec19] at hsb; exact hsb
  have hbootDec : (if boot then (decodeRegistry (u8ListToUInt8 bootstrap.val) (dir.countOf DECLS) (dir.countOf NAMES)).map some
      else if u8ListToUInt8 bootstrap.val = [] then some none else none) = some reg ∧
      ∀ R, reg = some R → RegistryOwnership V R ∧ RegistryLevelsClosed V R := by
    cases boot with
    | false =>
      cases reg with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, hboot, u8ListToUInt8, List.map_nil]
        exact ⟨trivial, fun R h => by cases h⟩
      | some R => exact absurd hboot id
    | true =>
      cases reg with
      | none => exact absurd hboot id
      | some R =>
        obtain ⟨hdecR, hownR, hlvR⟩ := hboot dir V hload hrows hdeclsAsc (hcD.trans hdeclSize.symm)
          (hcNames.trans (by simp [hVd, hdispLen]))
          (fun row hrow => by
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hrow
            have hje : j < es.length := by simp [hVdc, hdeclSize] at hj; exact hj
            rw [(hdeclK j hje).2]; exact es[j].1.hBounds)
          (fun row hrow => by
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hrow
            have hje : j < es.length := by simp [hVdc, hdeclSize] at hj; exact hj
            exact Option.isSome_iff_exists.mpr ⟨_, (hdeclK j hje).1⟩)
        simp only [↓reduceIte, hdecR, Option.map_some]
        exact ⟨trivial, fun R' hR => by cases Option.some.inj hR; exact ⟨hownR, hlvR⟩⟩
  -- Assemble decodeProjection = some V
  have hdecProj : decodeProjection (formatOfWith boot source fp) B = some V := by
    obtain ⟨natsArr, hnatsArr⟩ := hdecAllNats
    obtain ⟨strsArr, hstrsArr⟩ := hdecAllStrs
    have hfbs : (formatOfWith boot source fp).bootstrap = boot := rfl
    have hreg := hbootDec.1
    rw [hcPacked] at hdecNodes hdecMeta
    unfold decodeProjection
    rw [hload]
    simp only [Except.toOption, hdecAllKeys, hdecAllDisp, hdecAllLvls, hnatsArr, hstrsArr,
      hfbPairsDec, hcPacked, hfbOK, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hdecNodes, hdecMeta, hdecAllDecls, hbootSec, hfbs, Option.bind_eq_bind, Option.bind_some, hdcount]
    cases boot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hreg ⊢
      split at hreg
      · rename_i he
        cases Option.some.inj hreg
        simp only [he, ↓reduceIte]; rfl
      · cases hreg
    | true =>
      simp only [↓reduceIte] at hreg ⊢
      obtain ⟨R, hR, hRe⟩ := Option.map_eq_some_iff.mp hreg
      subst hRe
      simp only [hR, Option.map_some, Option.bind_some]; rfl
  -- Hash tables (TableSlotsOK -> BaseHashTableOK + hashLookup)
  have hltSlots : TableSlotsOK (ltbl.val.map (·.val)) (lh.val.map (·.val)) :=
    by have h := hTable (alloc.vec.Vec.deref lh) ltbl hltbl; rwa [vec_deref_val] at h
  have hntSlots : TableSlotsOK (ntbl.val.map (·.val)) (nh.val.map (·.val)) :=
    by have h := hTable (alloc.vec.Vec.deref nh) ntbl hntbl; rwa [vec_deref_val] at h
  have hdtSlots : TableSlotsOK (dtbl.val.map (·.val)) (dh.val.map (·.val)) :=
    by have h := hTable (alloc.vec.Vec.deref dh) dtbl hdtbl; rwa [vec_deref_val] at h
  have hltHash : ∀ i (hi : i < V.levels.size),
      (lh.val.map (·.val))[i]'(by simp [hVl, hlvlLen, hlhLen] at hi ⊢; exact hi) = levelHash V.levels[i] := by
    intro i hi
    have hi' : i < arenaLen input.t.u.levels := by simp [hVl, hlvlLen] at hi; exact hi
    have hget : V.levels[i] = levelView (hlvlsExist i hi').choose := by simp only [hVl, List.getElem_toArray]; exact attach_map_getElem _ i hi'
    rw [hget, List.getElem_map]
    exact hlhHash i (by omega) _ (hlvlsExist i hi').choose_spec
  have hntHash : ∀ i (hi : i < V.keys.size),
      (nh.val.map (·.val))[i]'(by simp [hVk, hkeyLen, hnhLen] at hi ⊢; exact hi) = keyHash V.keys[i] := by
    intro i hi
    have hi' : i < tn.val := by simp [hVk, hkeyLen] at hi; exact hi
    have hget : V.keys[i] = (hkeysExist i hi').choose_spec.choose := by simp only [hVk, List.getElem_toArray]; exact attach_map_getElem _ i hi'
    rw [hget, List.getElem_map]
    obtain ⟨hc, hkv⟩ := (hkeysExist i hi').choose_spec.choose_spec
    exact hnhHash i (by omega) _ _ hc hkv
  have hdtHash : ∀ i (hi : i < V.display.size),
      (dh.val.map (·.val))[i]'(by simp [hVd, hdispLen, hdhLen] at hi ⊢; exact hi) = strHash V.display[i] := by
    intro i hi
    have hi' : i < tn.val := by simp [hVd, hdispLen] at hi; exact hi
    have hget : V.display[i] = (hdispExist i hi').choose_spec.choose := by simp only [hVd, List.getElem_toArray]; exact attach_map_getElem _ i hi'
    rw [hget, List.getElem_map]
    obtain ⟨hc, hds⟩ := (hdispExist i hi').choose_spec.choose_spec
    exact hdhHash i (by omega) _ _ hc hds
  have hbaseL : BaseHashTableOK B dir LEVEL_TABLE V.levels levelHash :=
    baseHashTableOK_of_slots hltSlots (by rw [hcLtbl]; simp)
      (fun s hs => by rw [List.getElem_map]; exact hu64Ltbl s (by simpa using hs))
      (by simp [hVl, hlvlLen, hlhLen]) hltHash
  have hbaseN : BaseHashTableOK B dir NAME_TABLE V.keys keyHash :=
    baseHashTableOK_of_slots hntSlots (by rw [hcNtbl]; simp)
      (fun s hs => by rw [List.getElem_map]; exact hu64Ntbl s (by simpa using hs))
      (by simp [hVk, hkeyLen, hnhLen]) hntHash
  have hbaseD : BaseHashTableOK B dir DISPLAY_TABLE V.display strHash :=
    baseHashTableOK_of_slots hdtSlots (by rw [hcDtbl]; simp)
      (fun s hs => by rw [List.getElem_map]; exact hu64Dtbl s (by simpa using hs))
      (by simp [hVd, hdispLen, hdhLen]) hdtHash
  have hlookL : ∀ u, lookupLevel B dir u = firstIndex V.levels (· = u) := by
    intro u; unfold lookupLevel
    rw [hcLevels, show arenaLen input.t.u.levels = V.levels.size by simp [hVl, hlvlLen]]
    exact hashLookup_of_slots hltSlots (by rw [hcLtbl]; simp)
      (fun s hs => by rw [List.getElem_map]; exact hu64Ltbl s (by simpa using hs))
      (fun i hi => by
        have hi' : i < arenaLen input.t.u.levels := by simp [hVl, hlvlLen] at hi; exact hi
        have hget : V.levels[i] = levelView (hlvlsExist i hi').choose := by simp only [hVl, List.getElem_toArray]; exact attach_map_getElem _ i hi'
        rw [hget]; exact hdecLvl i hi' _ (hlvlsExist i hi').choose_spec)
      (by simp [hVl, hlvlLen, hlhLen]) hltHash u
  have hlookN : ∀ k, lookupName B dir k = firstIndex V.keys (· = k) := by
    intro k; unfold lookupName
    rw [hcNames, show tn.val = V.keys.size by simp [hVk, hkeyLen]]
    exact hashLookup_of_slots hntSlots (by rw [hcNtbl]; simp)
      (fun s hs => by rw [List.getElem_map]; exact hu64Ntbl s (by simpa using hs))
      (fun i hi => by
        have hi' : i < tn.val := by simp [hVk, hkeyLen] at hi; exact hi
        have hget : V.keys[i] = (hkeysExist i hi').choose_spec.choose := by simp only [hVk, List.getElem_toArray]; exact attach_map_getElem _ i hi'
        rw [hget]
        obtain ⟨hc, hkv⟩ := (hkeysExist i hi').choose_spec.choose_spec
        exact hdecName i hi' _ _ hc hkv)
      (by simp [hVk, hkeyLen, hnhLen]) hntHash k
  have hlookD : ∀ s, lookupDisplay B dir s = firstIndex V.display (· = s) := by
    intro s; unfold lookupDisplay
    rw [hcNames, show tn.val = V.display.size by simp [hVd, hdispLen]]
    exact hashLookup_of_slots hdtSlots (by rw [hcDtbl]; simp)
      (fun j hj => by rw [List.getElem_map]; exact hu64Dtbl j (by simpa using hj))
      (fun i hi => by
        have hi' : i < tn.val := by simp [hVd, hdispLen] at hi; exact hi
        have hget : V.display[i] = (hdispExist i hi').choose_spec.choose := by simp only [hVd, List.getElem_toArray]; exact attach_map_getElem _ i hi'
        rw [hget]
        obtain ⟨hc, hds⟩ := (hdispExist i hi').choose_spec.choose_spec
        exact hdecDisp i hi' _ _ hc hds)
      (by simp [hVd, hdispLen, hdhLen]) hdtHash s
  -- Hints postcondition
  have hHn : dir.countOf PACKED_NODES = nodeCount.val := hcPacked.trans hnodeCountVal.symm
  have hHm : dir.countOf NAMES = nameCount.val := hcNames.trans (htnVal.trans hnameCountVal.symm)
  have hHr : (termList input.t.scope).map (·.bind nodeView) = V.nodes.toList.map some := by
    rw [hVn]; exact hnodesRows
  have hHk : V.keys.size = nameCount.val := by
    rw [hVk, List.size_toArray, hkeyLen, htnVal, hnameCountVal]
  have hHP := hHintsPost B dir V hHn hHm hcHints hcHtbl
  have hHP2 := hHP hu32Hints
  have hHP3 := hHP2 hu32Htbl
  obtain ⟨hbaseH, hhintIds⟩ := hHP3 hHr hHk
  -- DECL_INDEX checks (reusing FreshProof)
  have hidxlen : idx.val.length = tn.val := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, List.length_replicate]
  have hdivI : (leBytes32 idx.val).length % widths.getD (DECL_INDEX - 1) 0 = 0 := by
    rw [leBytes32_length]; simp [DECL_INDEX, widths]
  have hcI : dir.countOf DECL_INDEX = tn.val := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec16, leBytes32_length, hidxlen]
    simp [DECL_INDEX, widths]
  have hkeys' : ∀ e ∈ es, e.1.val < tn.val := fun e he => by
    rw [htnVal]; exact hok.declNames e.1 e.2 ((hesMem _ _).mp he)
  have hndE : (es.map (·.1.val)).Nodup := hasc'.imp Nat.ne_of_lt
  have hdeclBound : ∀ row ∈ V.decls, row.name < dir.countOf DECL_INDEX := by
    intro row hrow
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hrow
    have hje : j < es.length := by simp [hVdc, hdeclSize] at hj; exact hj
    rw [hcI, (hdeclK j hje).2]
    exact hkeys' es[j] (List.getElem_mem hje)
  have hdeclIdx : ∀ k < dir.countOf DECL_INDEX, u32At B dir DECL_INDEX k = some (declIndexWord V.decls k) := by
    intro k hk
    have hkt : k < tn.val := by omega
    have hkI : k < idx.val.length := by omega
    have hu : u32At B dir DECL_INDEX k = some (idx.val[k]'hkI).val := by
      have h := u32At_sec h20 hmax (id := DECL_INDEX) (by decide) (by decide) hsec16 hdivI (j := k) hkI
      rw [hdd] at h
      rw [hBdef, hb]; exact h
    rw [hu]; congr 1
    have e1 : (wordsN idx.val)[k]? = some (idx.val[k]'hkI).val := by
      simp [wordsN, List.getElem?_eq_getElem (show k < idx.val.length by omega)]
    rw [hidxA, idxAfter_get es _ 0 hndE (fun e he => by
      simp only [List.length_replicate]; exact hkeys' e he) k] at e1
    have hfi : es.findIdx? (fun e => decide (e.1.val = k)) = V.decls.findIdx? (·.name = k) := by
      have hfeq : V.decls.findIdx? (·.name = k) = V.decls.toList.findIdx? (fun r => decide (r.name = k)) := by cases V.decls; simp
      rw [hfeq]
      have hlenE : es.length = V.decls.toList.length := by simp [hVdc, hdeclSize]
      have hdeclKV : ∀ n (hn : n < es.length),
          (V.decls[n]'(by simp [hVdc, hdeclSize]; exact hn)).name = es[n].1.val :=
        fun n hn => (hdeclK n hn).2
      suffices ∀ (n : Nat), n ≤ es.length →
          (es.take n).findIdx? (fun e => decide (e.1.val = k)) =
          (V.decls.toList.take n).findIdx? (fun r => decide (r.name = k)) by
        have h := this es.length (Nat.le_refl _)
        rw [List.take_length, hlenE, List.take_length] at h
        exact h
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
          List.findIdx?_append, List.findIdx?_append, ih (by omega)]
        congr 1
        simp only [List.findIdx?_cons, List.findIdx?_nil, List.length_take, Array.getElem_toList,
          hdeclKV n (by omega)]
        try rw [← hlenE]
    unfold declIndexWord
    rw [← hfi]
    cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
    | some j => rw [hf] at e1; simpa using e1.symm
    | none => rw [hf] at e1; simp [hkt] at e1; exact e1
  -- FREE_NAMES and key Nodup
  have hkeysNodup : V.keys.toList.Nodup := by
    apply nodup_of_inj_get
    intro i j hi hj heq
    have hi' : i < tn.val := by simp [hVk, hkeyLen] at hi; exact hi
    have hj' : j < tn.val := by simp [hVk, hkeyLen] at hj; exact hj
    obtain ⟨hci, hkvi⟩ := (hkeysExist i hi').choose_spec.choose_spec
    obtain ⟨hcj, hkvj⟩ := (hkeysExist j hj').choose_spec.choose_spec
    have hgi : V.keys.toList[i]'hi = (hkeysExist i hi').choose_spec.choose := by simp only [hVk, List.toList_toArray]; exact attach_map_getElem _ i hi'
    have hgj : V.keys.toList[j]'hj = (hkeysExist j hj').choose_spec.choose := by simp only [hVk, List.toList_toArray]; exact attach_map_getElem _ j hj'
    rw [hgi, hgj] at heq
    have hkeq := keyView_injective hkvi (heq ▸ hkvj)
    exact hok.nameKeysNodup i j _ (by rw [← hok.namesLenEq, ← htnVal]; exact hi')
      (by rw [← hok.namesLenEq, ← htnVal]; exact hj') hci (hkeq ▸ hcj)
  have hfreeSpecEq : freeSpec V.nodes =
      (List.range (arenaLen input.t.scope.packed)).filterMap fun i =>
        match termCell input.t.scope i with
        | some (.Free v) => some (v.val, i)
        | _ => none := by
    have hnSize : V.nodes.size = arenaLen input.t.scope.packed := by
      have := congrArg List.length hnodesRows
      simp [termList] at this; exact this.symm
    unfold freeSpec
    rw [hnSize]
    refine List.filterMap_congr fun i hi => ?_
    have hi' : i < arenaLen input.t.scope.packed := List.mem_range.mp hi
    have hget := congrArg (fun l => l[i]?) hnodesRows
    simp only [termList, List.getElem?_map, List.getElem?_range hi', Option.map_some,
      Array.getElem?_toList] at hget
    rw [Array.getElem?_eq_getElem (by have := hnSize; rw [hVn] at this; omega), Option.map_some] at hget
    rw [Array.getElem?_eq_getElem (show i < V.nodes.size by omega)]
    cases htc : termCell input.t.scope i with
    | none => rw [htc] at hget; simp at hget
    | some nd =>
      rw [htc] at hget
      have hiN : i < nodesArr.size := by have := hnSize; rw [hVn] at this; omega
      have hnv : nodeView nd = some (nodesArr[i]'hiN) := by simpa using hget
      have hVi : V.nodes[i]'(by omega) = nodesArr[i]'hiN := rfl
      rw [hVi]
      cases nd <;> simp only [nodeView, Option.some.injEq] at hnv <;> rw [← hnv]
  have hfreePairwise : (freeSpec V.nodes).Pairwise (fun p q => p.1 ≠ q.1) := by
    rw [hfreeSpecEq]
    have hpw : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < arenaLen input.t.scope.packed) →
        (l.filterMap fun i =>
          match termCell input.t.scope i with
          | some (.Free v) => some (v.val, i)
          | _ => none).Pairwise (fun p q => p.1 ≠ q.1) := by
      intro l hl hlt
      induction l with
      | nil => exact List.Pairwise.nil
      | cons i rest ih =>
        rw [List.nodup_cons] at hl
        simp only [List.filterMap_cons]
        cases htc : termCell input.t.scope i with
        | none => exact ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
        | some nd =>
          cases nd with
          | Free v =>
            refine List.pairwise_cons.mpr ⟨?_, ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))⟩
            intro q hq heq
            obtain ⟨j, hj, hqj⟩ := List.mem_filterMap.mp hq
            cases htcj : termCell input.t.scope j with
            | none => rw [htcj] at hqj; cases hqj
            | some nd' =>
              cases nd' with
              | Free v' =>
                rw [htcj] at hqj; cases Option.some.inj hqj
                simp only at heq
                have hv : v = v' := UScalar.eq_of_val_eq heq
                have hij := hok.freeUnique i j v (hlt i (List.mem_cons_self ..))
                  (hlt j (List.mem_cons_of_mem _ hj)) htc (hv ▸ htcj)
                exact hl.1 (hij ▸ hj)
              | _ => rw [htcj] at hqj; cases hqj
          | _ => exact ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
    exact hpw _ List.nodup_range (fun _ hi => List.mem_range.mp hi)
  -- Final assembly
  refine ⟨dir, V, hload, hdecProj, ?_, ⟨hbaseL, hbaseN, hbaseD, hbaseH⟩, hrows,
    ⟨hcPacked, hcExtra, hcLA, hcWM, hcNats, hcStrs, hcLevels, hcNames.trans htnVal,
     hpackRec, hextraRec, hlaRead, hwmRead, hdecNat, hdecStr, hbootSec⟩⟩
  refine ⟨⟨dir, hload, hkeysNodup, hlookN, hlookD, hlookL, hdeclsAsc, hdeclBound, hdeclIdx,
    hhintIds, hfreePairwise, fnPairs, hfnPairsDec, hfreeSpecEq ▸ hfnPerm⟩, hmetaAgree, hbootDec.2⟩

end Layered.Check
