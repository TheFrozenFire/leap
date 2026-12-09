import Layered.Check.DirChecks
import Layered.Check.WriterDecodes
import Layered.Check.WriterExtendingSections

/-!
# The directory checks of either branch's stream

`encode_dir_checks_any` proves `EncodeDirChecksAny`: the stream `encodeReply` writes, over any
bootstrap slice and either the fresh or the extending branch, passes the loader's checks on its
directory. The fresh branch is `encode_dir_checks_fresh`; the bootstrap slice only fills its own
section, which the checks do not constrain.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Image

namespace Layered.Check

variable {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W} {abs : W → FileSink}

/-- The fresh branch of `encodeBody`, over any bootstrap slice, writes a stream passing the
directory checks. -/
theorem encode_dir_checks_fresh {input : parse.Input} {bootstrap : Slice U8} {source : U64 × U64}
    {w0 w : W} {val : flat.writer.Writer W} {fp : U64}
    (hs : SinkFollows wi si abs) (hfp : _root_.flat.fingerprint = Result.ok fp) (hst : WriterStoreOK input)
    (hbW : arenaLen input.t.scope.wide_masks < 2 ^ 31 - 1)
    (hr0 : flat.writer.Writer.new wi si w0 = Result.ok (.Ok val))
    (h : encodeBody wi si input bootstrap source val none = Result.ok (.Ok w)) :
    ∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes) := by
  intro c secs h20' hbytes
  have hok := hst.writerInput
  have hbP := hst.packedBound
  have hbE := hst.extraBound
  have hbA := hst.levelArgsBound
  have hbNat := hst.natsBound
  have hbStr := hst.strsBound
  have hbL := hst.levelsBound
  have hbS := hst.namesBound
  have hL0 := hst.levelsPos
  have hS0 := hst.namesPos
  have hx0 := writer_new hs hr0
  unfold encodeBody at h
  obtain ⟨pool0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, x1⟩, h1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok fv =>
  try simp only at h
  obtain ⟨fnames, fbounds⟩ := fv
  try simp only at h
  obtain ⟨⟨r2, x2⟩, h2, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u2 =>
  try simp only at h
  obtain ⟨⟨r3, x3⟩, h3, h⟩ := bind_eq_ok h
  cases r3 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u3 =>
  try simp only at h
  obtain ⟨⟨r4, x4⟩, h4, h⟩ := bind_eq_ok h
  cases r4 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u4 =>
  try simp only at h
  obtain ⟨⟨r5, x5, pool1⟩, h5, h⟩ := bind_eq_ok h
  cases r5 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u5 =>
  try simp only at h
  obtain ⟨⟨r6, x6, pool2⟩, h6, h⟩ := bind_eq_ok h
  cases r6 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u6 =>
  try simp only at h
  obtain ⟨⟨r7, x7⟩, h7, h⟩ := bind_eq_ok h
  cases r7 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok lh =>
  try simp only at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨tn, htn, h⟩ := bind_eq_ok h
  obtain ⟨⟨r8, x8, pool3⟩, h8, h⟩ := bind_eq_ok h
  cases r8 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok hashes =>
  try simp only at h
  obtain ⟨nh, dh⟩ := hashes
  try simp only at h
  obtain ⟨⟨r9, x9, pool4⟩, h9, h⟩ := bind_eq_ok h
  cases r9 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok idx =>
  try simp only at h
  simp only [Std.bind_ok] at h
  obtain ⟨⟨r10, x10⟩, h10, h⟩ := bind_eq_ok h
  cases r10 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u10 =>
  try simp only at h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases Result.ok_injective hs2
  try simp only at h
  obtain ⟨⟨r11, x11⟩, h11, h⟩ := bind_eq_ok h
  cases r11 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u11 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨ni, hni, h⟩ := bind_eq_ok h
  obtain ⟨ndc, hndc, h⟩ := bind_eq_ok h
  obtain ⟨nc, hnc, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  obtain ⟨tk, htk, h⟩ := bind_eq_ok h
  obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    try simp only at hs5
    cases Result.ok_injective hs5
    try simp only at h
    exact absurd (Result.ok_injective h) (by simp)
  | Ok u12 =>
  try simp only at hs5
  cases Result.ok_injective hs5
  try simp only at h
  obtain ⟨lt, hlt, h⟩ := bind_eq_ok h
  obtain ⟨⟨r13, x13⟩, h13, h⟩ := bind_eq_ok h
  cases r13 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u13 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nt, hnt, h⟩ := bind_eq_ok h
  obtain ⟨⟨r14, x14⟩, h14, h⟩ := bind_eq_ok h
  cases r14 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u14 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨dt, hdt, h⟩ := bind_eq_ok h
  obtain ⟨⟨r15, x15⟩, h15, h⟩ := bind_eq_ok h
  cases r15 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u15 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r16, x16⟩, h16, h⟩ := bind_eq_ok h
  cases r16 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u16 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r17, x17⟩, h17, h⟩ := bind_eq_ok h
  cases r17 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u17 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r18, x18⟩, h18, h⟩ := bind_eq_ok h
  cases r18 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u18 =>
  try simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r19, x19⟩, h19, h⟩ := bind_eq_ok h
  cases r19 with
  | Err e => (try simp only at h); exact absurd (Result.ok_injective h) (by simp)
  | Ok u19 =>
  try simp only at h
  have hfin := h

  clear h
  -- the arena lengths and the narrowed counts
  simp only [env.Environment.impl.names] at ha
  cases Result.ok_injective ha
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  have htnv := Leap.Refinement.Terms.arena_len_of_bounded hbS htn
  have hncv := narrow_val hnc
  have hndcv := narrow_val hndc
  obtain ⟨hi1v, hi1b⟩ := checked_add_expect ho hi1
  obtain ⟨htkv, htkb⟩ := checked_add_expect ho1 htk
  have h1v : (1#u32 : U32).val = 1 := rfl
  have hu32v : U32.max = 2 ^ 32 - 1 := by first | simp [U32.max, U32.numBits] | scalar_tac | decide
  have hu32 : U32.max ≤ Usize.max := by
    simp only [U32.max, Usize.max, U32.numBits, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  -- the declaration visit
  obtain ⟨v, idx0, hv, hidx0, hloop⟩ := decls_fresh h9
  obtain ⟨hasc, -, -⟩ := sorted_sources_agrees input.env.decls v hok.flat hv
  have hkeys0 := decls_loop0_keys _ _ _ _ _ _ hloop
  simp only [hidx0, List.length_replicate] at hkeys0
  have htn32 : tn.val < 2 ^ 32 := by rw [← hncv]; exact nc.bv.isLt
  have hvlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys0 e he)
  simp only [List.length_map] at hvlen
  -- the writer's views, section by section
  obtain ⟨st, nN, d1, c1, fa, fb, hst, hnN, hx1, ho1, hl1, hfa, hfb, hfaN, hfbN⟩ :=
    write_packed_nodes_fresh_count hs hx0 h1
  obtain ⟨nE, d2, c2, hnE, hx2, ho2, hl2⟩ := write_extra_fresh_count hs hx1 h2
  obtain ⟨nA, d3, c3, hnA, hx3, ho3, hl3⟩ := write_level_args_fresh_count hs hx2 h3
  obtain ⟨nW, d4, c4, hnW, hx4, ho4, hl4⟩ := write_wide_masks_fresh_count hs hx3 h4
  obtain ⟨nNat, d5, c5, hnNat, hx5, ho5, hl5⟩ := write_nats_fresh_count hs hx4 h5
  obtain ⟨nStr, d6, c6, hnStr, hx6, ho6, hl6⟩ := write_strs_fresh_count hs hx5 h6
  obtain ⟨nL, d7, c7, hnL, hx7, ho7, hl7, hv5l⟩ := write_levels_fresh_count hs hx6 h7
  obtain ⟨d8, c8, hx8, ho8, hl8, hnh, hdh⟩ := write_names_fresh_count hs hx7 h8
  have hwr := decls_loop0_writes hs _ _ _ _ _ _ hloop
  simp only at hwr
  obtain ⟨es, recs, hS, hF, -, hidxA, -, d9, c9, hx9, -, hv9⟩ :=
    hwr d8 c8 hx8 (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega)
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hx9 h10
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hx10 h11
  obtain ⟨d12, c12, ws, ve, hx12, ho12, hl12, he12, hws⟩ := hints_fresh_count hs hx11 h12
  obtain ⟨d13, c13, hx13, hv13⟩ := u64s_view hs hx12 h13
  obtain ⟨d14, c14, hx14, hv14⟩ := u64s_view hs hx13 h14
  obtain ⟨d15, c15, hx15, hv15⟩ := u64s_view hs hx14 h15
  obtain ⟨d16, c16, hx16, -, -, hv16⟩ := u32s_view hs hx15 h16
  obtain ⟨d17, c17, hx17, -, -, hv17⟩ := u32s_view hs hx16 h17
  obtain ⟨d18, c18, hx18, -, -, hv18⟩ := u32s_view hs hx17 h18
  obtain ⟨dF, cF, hxF, -, -, hvF⟩ := put_view hs hx18 h19
  simp only [sec_PACKED_NODES_val, sec_EXTRA_val, sec_LEVEL_ARGS_val, sec_WIDE_MASKS_val, sec_NATS_val,
    sec_STRS_val, sec_LEVELS_val, sec_NAMES_val, sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_HINTS_val,
    sec_HINT_TABLE_val, sec_LEVEL_TABLE_val, sec_NAME_TABLE_val, sec_DISPLAY_TABLE_val, sec_DECL_INDEX_val,
    sec_FREE_NAMES_val, sec_FREE_BOUNDS_val, sec_BOOTSTRAP_val,
    Nat.add_one_sub_one, secView_nil, List.length_nil, Nat.zero_add]
    at ho1 hl1 ho2 hl2 ho3 hl3 ho4 hl4 ho5 hl5 ho6 hl6 ho7 hl7 ho8 hl8 hv9 hv10 hv11 ho12 hl12 he12 hv13 hv14
      hv15 hv16 hv17 hv18 hvF
  -- the stream and its directory
  obtain ⟨hw, h20, -, hm⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [streamOf_length _ _ _ _ h20]; exact hm.trans hiu
  have hdir : streamDir c.val secs = streamDir input.count.val (closedSecs dF cF) := by
    rw [streamDir_of_stream h20 h20' hmax (hbytes.symm.trans hb), hcv]
  rw [hdir, hb]
  have hsec : ∀ j, j < 20 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  have hcnt : ∀ id, 1 ≤ id → id ≤ 20 → (streamDir input.count.val (closedSecs dF cF)).countOf id =
      (secView dF cF (id - 1)).length / widths.getD (id - 1) 0 := by
    intro id h1 h2
    rw [streamDir_count _ _ _ h1 h2, hsec _ (by omega)]
  -- the declaration index and records
  rw [show ((0#usize : Usize).val) = 0 from rfl] at hidxA
  have hidxlen : idx.val.length = tn.val := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, hidx0, List.length_replicate]
  have hrl := hF.length_eq
  have hesl : es.length = v.val.length := (List.forall₂_iff_get.mp hS).1
  have hl8r : ∀ r ∈ recs, r.length = 8 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ((List.forall₂_iff_get.mp hF).2 i hi (by omega)).1
  have hflen := flatten_length8 recs hl8r
  -- the arena lengths
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hst
  cases Result.ok_injective hst
  simp only [scope_backend.Storage.node_len, scope_backend.Storage.extra_len, scope_backend.Storage.level_args_len,
    scope_backend.Storage.wide_masks_len, scope_backend.Storage.nats_len, scope_backend.Storage.strs_len]
    at hnN hnE hnA hnW hnNat hnStr hni
  have hnNv := Leap.Refinement.Terms.arena_len_of_bounded hbP hnN
  have hnEv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnE
  have hnAv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnA
  have hnWv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnW
  have hnNatv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnNat
  have hnStrv := Leap.Refinement.Terms.arena_len_of_bounded (by omega) hnStr
  have hnLv := Leap.Refinement.Terms.arena_len_of_bounded hbL hnL
  rw [hnN] at hni
  have eni := Result.ok_injective hni
  subst eni
  have hcapL := table_capacity hlt
  have hcapN := table_capacity hnt
  have hcapD := table_capacity hdt
  have hbndL := table_length_bound hlt
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hcapL hcapN hcapD hbndL
  -- the directory's counts
  have cP : (streamDir input.count.val (closedSecs dF cF)).countOf 1 = nN.val := by
    rw [hcnt 1 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, hl1, widths]
  have cE : (streamDir input.count.val (closedSecs dF cF)).countOf 2 = nE.val := by
    rw [hcnt 2 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, hl2, ho1, widths]
  have cA : (streamDir input.count.val (closedSecs dF cF)).countOf 3 = nA.val := by
    rw [hcnt 3 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, hl3, ho2, ho1, widths]
  have cW : (streamDir input.count.val (closedSecs dF cF)).countOf 4 = nW.val := by
    rw [hcnt 4 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, hl4, ho3, ho2, ho1, widths]
  have cNat : (streamDir input.count.val (closedSecs dF cF)).countOf 5 = nNat.val := by
    rw [hcnt 5 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, hl5, ho4, ho3, ho2, ho1, widths]
  have cStr : (streamDir input.count.val (closedSecs dF cF)).countOf 6 = nStr.val := by
    rw [hcnt 6 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, hl6, ho5, ho4, ho3, ho2, ho1, widths]
  have cL : (streamDir input.count.val (closedSecs dF cF)).countOf 7 = nL.val := by
    rw [hcnt 7 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, hl7, ho6, ho5, ho4, ho3, ho2, ho1, widths]
  have cS : (streamDir input.count.val (closedSecs dF cF)).countOf 8 = tn.val := by
    rw [hcnt 8 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, hl8, ho7, ho6, ho5, ho4, ho3, ho2, ho1, widths]
  have cD : (streamDir input.count.val (closedSecs dF cF)).countOf 9 = 4 * recs.flatten.length / 32 := by
    rw [hcnt 9 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, widths]
  have cH : (streamDir input.count.val (closedSecs dF cF)).countOf 12 = ve.val := by
    rw [hcnt 12 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, hl12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1, widths]
  have cHT : (streamDir input.count.val (closedSecs dF cF)).countOf 13 = ws.length + 1 := by
    rw [hcnt 13 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, he12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, widths]
  have cLT : (streamDir input.count.val (closedSecs dF cF)).countOf 14 = lt.val.length := by
    rw [hcnt 14 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes64_length, alloc.vec.Vec.deref, Slice.from_val, widths]
  have cNT : (streamDir input.count.val (closedSecs dF cF)).countOf 15 = nt.val.length := by
    rw [hcnt 15 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes64_length, alloc.vec.Vec.deref, Slice.from_val, widths]
  have cDT : (streamDir input.count.val (closedSecs dF cF)).countOf 16 = dt.val.length := by
    rw [hcnt 16 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes64_length, alloc.vec.Vec.deref, Slice.from_val, widths]
  have cDI : (streamDir input.count.val (closedSecs dF cF)).countOf 17 = tn.val := by
    rw [hcnt 17 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, alloc.vec.Vec.deref, Slice.from_val, widths, hidxlen]
  have cFB : (streamDir input.count.val (closedSecs dF cF)).countOf 19 = fb := by
    rw [hcnt 19 (by decide) (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, ho12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1,
      leBytes32_length, alloc.vec.Vec.deref, Slice.from_val, widths, hfb]
    omega
  -- the hint table's last word
  have hHT : (closedSecs dF cF).getD (13 - 1) List.nil = leBytes32 (ws ++ [ve]) := by
    rw [hsec 12 (by decide)]
    simp [hvF, hv18, hv17, hv16, hv15, hv14, hv13, he12, hv11, hv10, hv9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1]
  have hHTd : (leBytes32 (ws ++ [ve])).length % widths.getD (13 - 1) 0 = 0 := by
    simp [leBytes32_length, widths]
  have hu := u32At_sec h20 hmax (id := 13) (by decide) (by decide) hHT hHTd (j := ws.length) (by simp)
  rw [hcv] at hu
  have hhi := streamDir_hi input.count.val (closedSecs dF cF) 13 (by decide) (by decide) (by rw [hHT]; exact hHTd)
  have hlo := streamDir_lo input.count.val (closedSecs dF cF) 13 (by decide) (by decide)
  rw [hHT, leBytes32_length] at hhi
  simp only [List.length_append, List.length_singleton] at hhi
  unfold u32At wordAt at hu
  split at hu
  case isFalse => exact absurd hu (by simp)
  simp only [List.getElem_concat_length] at hu
  refine ⟨countsOK_of nN.val nE.val nA.val nW.val nNat.val nStr.val fb tn.val recs.length nL.val
    cP cE (by rw [hnEv]; omega) cA (by rw [hnAv]; exact hbA) cW (by rw [hnWv]; exact hbW)
    cNat (by rw [hnNatv]; omega) cStr (by rw [hnStrv]; omega)
    cFB hfbN cDI cS cL (by rw [hnLv]; exact hL0) (by rw [← hv5l]; exact hbndL)
    (by rw [htnv]; exact hS0) (by rw [cD, hflen]; omega) (by rw [hrl, hesl]; exact hvlen) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [HINT_TABLE, PACKED_NODES, NAMES, hintKeys, cHT, cP, cS]
    omega
  · have e : ((streamDir input.count.val (closedSecs dF cF)).rangeOf HINT_TABLE).2 - 4 =
        (streamDir input.count.val (closedSecs dF cF)).lo 13 + 4 * ws.length := by
      simp only [Directory.hi, Directory.lo] at hhi hlo
      simp only [HINT_TABLE, Directory.lo]
      rw [hhi, hlo]
      omega
    rw [e, show HINTS = 12 from rfl, cH]
    exact hu
  · rw [show LEVEL_TABLE = 14 from rfl, show LEVELS = 7 from rfl, cLT, cL, ← hv5l]; exact hcapL
  · rw [show NAME_TABLE = 15 from rfl, show NAMES = 8 from rfl, cNT, cS, ← hnh]; exact hcapN
  · rw [show DISPLAY_TABLE = 16 from rfl, show NAMES = 8 from rfl, cDT, cS, ← hdh]; exact hcapD


/-! ### Extending sections -/

/-- The bytes `Image::section_bytes` returns of a loaded base image: `count × width` of them. -/
theorem base_section_len {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {id : Usize} (h1 : 1 ≤ id.val) (h20 : id.val ≤ sectionCount) {s : Slice U8}
    (h : flat.Image.section_bytes img id = Result.ok s) :
    s.val.length = d.countOf id.val * widths.getD (id.val - 1) 0 := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hsp := section_bytes_spec mapped all hobs hd himg id h1 h20
  rw [h, WP.spec_ok] at hsp
  have hle := rangeOf_le hd h1 h20
  rw [bytesOf_size] at hle
  rw [hsp]
  simp only [Directory.lo, Directory.hi, Directory.rangeOf, List.getD_eq_getElem?_getD] at hle ⊢
  simp [List.slice]; omega

/-- `Image::records` of a loaded base image: the section's record count. -/
theorem base_records {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {id : Usize} (h1 : 1 ≤ id.val) (h20 : id.val ≤ sectionCount) {n : Usize}
    (h : flat.Image.records img id = Result.ok n) : n.val = d.countOf id.val := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hsp := records_spec mapped all hobs hd himg id h1 h20
  rw [h, WP.spec_ok] at hsp
  exact hsp

/-- `write_extra` extending a loaded base image: the base section, then eight bytes per record
past it, so eight bytes per record in all. -/
theorem write_extra_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.scope.extra ≤ Usize.max) (hle : d.countOf EXTRA ≤ arenaLen inp.t.scope.extra)
    {out out' : flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_extra wi si out inp (some img) = Result.ok (.Ok (), out')) :
    ∃ n done' cur', scope_backend.Storage.extra_len inp.t.scope = Result.ok n ∧
      WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.EXTRA.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.EXTRA.val - 1)).length =
        (secView done cur (flat.EXTRA.val - 1)).length + 8 * n.val := by
  unfold snapshot.encode.write_extra at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hst
  obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
  obtain ⟨⟨r, out1⟩, hput, hst⟩ := bind_eq_ok hst
  cases r with
  | Err e =>
    cases Result.ok_injective hst
    simp only at h
    cases Result.ok_injective h
  | Ok u =>
    obtain ⟨start, hstart, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    simp only at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    rcases s2 with out2 | p
    · cases Result.ok_injective h
      cases u
      have hslen := base_section_len hl (by rw [sec_EXTRA_val] <;> decide) (by rw [sec_EXTRA_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_EXTRA_val] <;> decide) (by rw [sec_EXTRA_val] <;> decide) hstart
      rw [sec_EXTRA_val] at hslen hst0
      unfold scope_backend.Storage.extra_len at hn
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := write_extra_loop_count hs _ _ _ _ _ hx1 hs2
      refine ⟨n, d2, c2, hn, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      have hw : widths.getD (2 - 1) 0 = 8 := by decide
      have hle' : d.countOf 2 ≤ arenaLen inp.t.scope.extra := hle
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen, hw]
      dsimp only
      omega
    · cases Result.ok_injective h
      exact absurd rfl (write_extra_loop_frame hs _ _ _ hs2)

/-- `write_level_args` extending a loaded base image: the base section, then 4 bytes per record past
it, so 4 bytes per record in all. -/
theorem write_level_args_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.scope.level_args ≤ Usize.max) (hle : d.countOf LEVEL_ARGS ≤ arenaLen inp.t.scope.level_args)
    {out out' : flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_level_args wi si out inp (some img) = Result.ok (.Ok (), out')) :
    ∃ n done' cur', scope_backend.Storage.level_args_len inp.t.scope = Result.ok n ∧
      WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.LEVEL_ARGS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.LEVEL_ARGS.val - 1)).length =
        (secView done cur (flat.LEVEL_ARGS.val - 1)).length + 4 * n.val := by
  unfold snapshot.encode.write_level_args at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hst
  obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
  obtain ⟨⟨r, out1⟩, hput, hst⟩ := bind_eq_ok hst
  cases r with
  | Err e =>
    cases Result.ok_injective hst
    simp only at h
    cases Result.ok_injective h
  | Ok u =>
    obtain ⟨start, hstart, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    simp only at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    rcases s2 with out2 | p
    · cases Result.ok_injective h
      cases u
      have hslen := base_section_len hl (by rw [sec_LEVEL_ARGS_val] <;> decide) (by rw [sec_LEVEL_ARGS_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_LEVEL_ARGS_val] <;> decide) (by rw [sec_LEVEL_ARGS_val] <;> decide) hstart
      rw [sec_LEVEL_ARGS_val] at hslen hst0
      unfold scope_backend.Storage.level_args_len at hn
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := write_level_args_loop_count hs _ _ _ _ _ hx1 hs2
      refine ⟨n, d2, c2, hn, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      have hw : widths.getD (3 - 1) 0 = 4 := by decide
      have hle' : d.countOf 3 ≤ arenaLen inp.t.scope.level_args := hle
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen, hw]
      dsimp only
      omega
    · cases Result.ok_injective h
      exact absurd rfl (write_level_args_loop_frame hs _ _ _ hs2)

/-- `write_wide_masks` extending a loaded base image: the base section, then 8 bytes per record past
it, so 8 bytes per record in all. -/
theorem write_wide_masks_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.scope.wide_masks ≤ Usize.max) (hle : d.countOf WIDE_MASKS ≤ arenaLen inp.t.scope.wide_masks)
    {out out' : flat.writer.Writer W} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_wide_masks wi si out inp (some img) = Result.ok (.Ok (), out')) :
    ∃ n done' cur', scope_backend.Storage.wide_masks_len inp.t.scope = Result.ok n ∧
      WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.WIDE_MASKS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.WIDE_MASKS.val - 1)).length =
        (secView done cur (flat.WIDE_MASKS.val - 1)).length + 8 * n.val := by
  unfold snapshot.encode.write_wide_masks at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hst
  obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
  obtain ⟨⟨r, out1⟩, hput, hst⟩ := bind_eq_ok hst
  cases r with
  | Err e =>
    cases Result.ok_injective hst
    simp only at h
    cases Result.ok_injective h
  | Ok u =>
    obtain ⟨start, hstart, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    simp only at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    rcases s2 with out2 | p
    · cases Result.ok_injective h
      cases u
      have hslen := base_section_len hl (by rw [sec_WIDE_MASKS_val] <;> decide) (by rw [sec_WIDE_MASKS_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_WIDE_MASKS_val] <;> decide) (by rw [sec_WIDE_MASKS_val] <;> decide) hstart
      rw [sec_WIDE_MASKS_val] at hslen hst0
      unfold scope_backend.Storage.wide_masks_len at hn
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := write_wide_masks_loop_count hs _ _ _ _ _ hx1 hs2
      refine ⟨n, d2, c2, hn, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      have hw : widths.getD (4 - 1) 0 = 8 := by decide
      have hle' : d.countOf 4 ≤ arenaLen inp.t.scope.wide_masks := hle
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen, hw]
      dsimp only
      omega
    · cases Result.ok_injective h
      exact absurd rfl (write_wide_masks_loop_frame hs _ _ _ hs2)

/-- `write_nats` extending a loaded base image: the base section, then 12 bytes per record past
it, so 12 bytes per record in all. -/
theorem write_nats_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.scope.nats ≤ Usize.max) (hle : d.countOf NATS ≤ arenaLen inp.t.scope.nats)
    {out out' : flat.writer.Writer W} {pool pool' : snapshot.encode.Pools} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_nats wi si out inp (some img) pool = Result.ok (.Ok (), out', pool')) :
    ∃ n done' cur', scope_backend.Storage.nats_len inp.t.scope = Result.ok n ∧
      WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.NATS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.NATS.val - 1)).length =
        (secView done cur (flat.NATS.val - 1)).length + 12 * n.val := by
  unfold snapshot.encode.write_nats at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hst
  obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
  obtain ⟨⟨r, out1⟩, hput, hst⟩ := bind_eq_ok hst
  cases r with
  | Err e =>
    cases Result.ok_injective hst
    simp only at h
    cases Result.ok_injective h
  | Ok u =>
    obtain ⟨start, hstart, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    simp only at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    rcases s2 with ⟨out2, pool2⟩ | p
    · cases Result.ok_injective h
      cases u
      have hslen := base_section_len hl (by rw [sec_NATS_val] <;> decide) (by rw [sec_NATS_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_NATS_val] <;> decide) (by rw [sec_NATS_val] <;> decide) hstart
      rw [sec_NATS_val] at hslen hst0
      unfold scope_backend.Storage.nats_len at hn
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := write_nats_loop_count hs _ _ _ _ _ _ _ hx1 hs2
      refine ⟨n, d2, c2, hn, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      have hw : widths.getD (5 - 1) 0 = 12 := by decide
      have hle' : d.countOf 5 ≤ arenaLen inp.t.scope.nats := hle
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen, hw]
      dsimp only
      omega
    · cases Result.ok_injective h
      exact absurd rfl (write_nats_loop_frame hs _ _ _ _ hs2)

/-- `write_strs` extending a loaded base image: the base section, then 12 bytes per record past
it, so 12 bytes per record in all. -/
theorem write_strs_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.scope.strs ≤ Usize.max) (hle : d.countOf STRS ≤ arenaLen inp.t.scope.strs)
    {out out' : flat.writer.Writer W} {pool pool' : snapshot.encode.Pools} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_strs wi si out inp (some img) pool = Result.ok (.Ok (), out', pool')) :
    ∃ n done' cur', scope_backend.Storage.strs_len inp.t.scope = Result.ok n ∧
      WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.STRS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.STRS.val - 1)).length =
        (secView done cur (flat.STRS.val - 1)).length + 12 * n.val := by
  unfold snapshot.encode.write_strs at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hst
  obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
  obtain ⟨⟨r, out1⟩, hput, hst⟩ := bind_eq_ok hst
  cases r with
  | Err e =>
    cases Result.ok_injective hst
    simp only at h
    cases Result.ok_injective h
  | Ok u =>
    obtain ⟨start, hstart, hst⟩ := bind_eq_ok hst
    cases Result.ok_injective hst
    simp only at h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    rcases s2 with ⟨out2, pool2⟩ | p
    · cases Result.ok_injective h
      cases u
      have hslen := base_section_len hl (by rw [sec_STRS_val] <;> decide) (by rw [sec_STRS_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_STRS_val] <;> decide) (by rw [sec_STRS_val] <;> decide) hstart
      rw [sec_STRS_val] at hslen hst0
      unfold scope_backend.Storage.strs_len at hn
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, ho2, hn2⟩ := write_strs_loop_count hs _ _ _ _ _ _ _ hx1 hs2
      refine ⟨n, d2, c2, hn, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_⟩
      have hw : widths.getD (6 - 1) 0 = 12 := by decide
      have hle' : d.countOf 6 ≤ arenaLen inp.t.scope.strs := hle
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen, hw]
      dsimp only
      omega
    · cases Result.ok_injective h
      exact absurd rfl (write_strs_loop_frame hs _ _ _ _ hs2)

/-- The words `Image::u32s` returns of a loaded base image: `count × width / 4` of them. -/
theorem base_u32s_len {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {id : Usize} (h1 : 1 ≤ id.val) (h20 : id.val ≤ sectionCount)
    (hw4 : widths.getD (id.val - 1) 0 % 4 = 0) {ws : Slice U32}
    (h : flat.Image.u32s img id = Result.ok ws) :
    ws.val.length = d.countOf id.val * widths.getD (id.val - 1) 0 / 4 := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hsp := u32s_spec mapped all hobs hd himg id h1 h20 (section_aligned d id.val hw4)
  rw [h, WP.spec_ok] at hsp
  rw [hsp.1]
  simp only [Directory.lo, Directory.hi, Directory.rangeOf, Nat.add_sub_cancel_left]

/-- The base directory of a loaded image passes the loader's checks. -/
theorem base_dirChecks {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) : DirChecks d (bytesOf all) := by
  obtain ⟨-, f, -, hd, -⟩ := hl
  exact dirChecks_of_loadDirectory hd

/-- `write_packed_nodes`' first loop, re-deriving the base's canonical free names, returns its input
unchanged. -/
theorem write_packed_nodes_loop0_input {inp : parse.Input} {out : flat.writer.Writer W}
    {img : alloc.sync.Arc flat.Image} {fb : alloc.vec.Vec U32} {sl : Slice U32} {im : flat.Image}
    {i1 i2 i3 : Usize} :
    ∀ (iter : core.slice.iter.ChunksExact U32) (fn : alloc.vec.Vec U32)
      (r : parse.Input × alloc.vec.Vec U32),
      snapshot.encode.write_packed_nodes_loop0 iter out inp img fn fb sl im i1 i2 i3 = Result.ok r →
      r.1 = inp := by
  partial_induct snapshot.encode.write_packed_nodes_loop0
  intro f ih iter fn r h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some pair =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨fn1, -, h⟩ := bind_eq_ok h
      exact ih _ _ _ h
    · exact ih _ _ _ h

/-- `write_packed_nodes` extending a loaded base image: the base nodes, then sixteen bytes per node
past them, so sixteen bytes per node in all; the free bounds are the base's and at most one pair per
node past them, so at most one pair per node. -/
theorem write_packed_nodes_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.scope.packed ≤ Usize.max)
    (hle : d.countOf PACKED_NODES ≤ arenaLen inp.t.scope.packed)
    {out out' : flat.writer.Writer W} {free : alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_packed_nodes wi si out inp (some img) = Result.ok (.Ok free, out')) :
    ∃ st n done' cur' b, term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t = Result.ok st ∧
      scope_backend.Storage.node_len st = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.PACKED_NODES.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.PACKED_NODES.val - 1)).length =
        (secView done cur (flat.PACKED_NODES.val - 1)).length + 16 * n.val ∧
      free.2.val.length = 2 * b ∧ b ≤ n.val := by
  have hFB : d.countOf FREE_BOUNDS ≤ d.countOf PACKED_NODES := by
    have hc := (base_dirChecks hl).1
    unfold countsOK at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  unfold snapshot.encode.write_packed_nodes at h
  obtain ⟨st0, hA, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hA
  obtain ⟨s1, hs1, hB⟩ := bind_eq_ok hA
  obtain ⟨⟨r, out1⟩, hput, hC⟩ := bind_eq_ok hB
  cases r with
  | Err e =>
    cases Result.ok_injective hC
    simp only at h
    cases Result.ok_injective h
  | Ok u =>
    simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hC
    obtain ⟨s2, -, hD⟩ := bind_eq_ok hC
    obtain ⟨iter, -, hE⟩ := bind_eq_ok hD
    obtain ⟨⟨inp1, fn⟩, hl0, hF⟩ := bind_eq_ok hE
    have hinp : inp1 = inp := write_packed_nodes_loop0_input _ _ _ hl0
    obtain ⟨s3, hs3, hG⟩ := bind_eq_ok hF
    obtain ⟨fb0, hfb0, hH⟩ := bind_eq_ok hG
    obtain ⟨start, hstart, hI⟩ := bind_eq_ok hH
    cases Result.ok_injective hI
    rw [hinp] at h
    simp only at h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    rcases s4 with ⟨out2, fn2, fb2⟩ | p
    · cases Result.ok_injective h
      cases u
      have hslen := base_section_len hl (by rw [sec_PACKED_NODES_val] <;> decide)
        (by rw [sec_PACKED_NODES_val] <;> decide) hs1
      have hst0' := base_records hl (by rw [sec_PACKED_NODES_val] <;> decide)
        (by rw [sec_PACKED_NODES_val] <;> decide) hstart
      have hs3l := base_u32s_len hl (by rw [sec_FREE_BOUNDS_val] <;> decide)
        (by rw [sec_FREE_BOUNDS_val] <;> decide) (by rw [sec_FREE_BOUNDS_val] <;> decide) hs3
      rw [sec_PACKED_NODES_val] at hslen hst0'
      rw [sec_FREE_BOUNDS_val] at hs3l
      have hfb0v : fb0.val.length = s3.val.length := by
        rw [Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hfb0]
        simp [alloc.vec.Vec.new]
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hst
      cases Result.ok_injective hst
      unfold scope_backend.Storage.node_len at hn
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, a2, b2, hx2, ho2, hn2, -, hk2, -, hb2⟩ :=
        write_packed_nodes_loop1_count hs _ _ _ _ _ _ _ _ _ hx1 hs4
      dsimp only at hn2 hb2
      have hw1 : widths.getD (1 - 1) 0 = 16 := by decide
      have hw19 : widths.getD (19 - 1) 0 = 8 := by decide
      rw [hw1] at hslen
      rw [hw19] at hs3l
      have hle' : d.countOf 1 ≤ arenaLen inp.t.scope.packed := hle
      have hFB' : d.countOf 19 ≤ d.countOf 1 := hFB
      refine ⟨_, n, d2, c2, d.countOf 19 + b2, rfl, hn, hx2,
        fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_, ?_, ?_⟩
      · rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen]; omega
      · rw [hk2, hfb0v, hs3l]; omega
      · omega
    · cases Result.ok_injective h
      obtain ⟨e, he⟩ := write_packed_nodes_loop1_frame hs _ _ _ _ _ hs4
      cases he

/-- `hashes_from_base_table`'s loop only overwrites hash slots. -/
theorem hashes_from_base_table_loop_len {base_len : Usize} :
    ∀ (iter : core.slice.iter.Iter U64) (hashes : alloc.vec.Vec U32) (seen_bits : alloc.vec.Vec U64)
      (seen : Usize) (r : alloc.vec.Vec U32 × Usize),
      snapshot.encode.hashes_from_base_table_loop iter base_len hashes seen_bits seen = Result.ok r →
      r.1.val.length = hashes.val.length := by
  partial_induct snapshot.encode.hashes_from_base_table_loop
  intro f ih iter hashes seen_bits seen r h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some entry =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · simp only [lift, Std.bind_ok] at h
      iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, bk⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, bk1⟩, hix, h⟩ := bind_eq_ok h
      obtain ⟨-, hback⟩ := vec_index_mut_spec hix
      rw [ih _ _ _ _ _ h, hback, List.length_set]
    · exact ih _ _ _ _ _ h

/-- `hashes_from_base_table` returns one hash per record of the extended table. -/
theorem hashes_from_base_table_len {old : Slice U64} {base_len total : Usize} {v : alloc.vec.Vec U32}
    (h : snapshot.encode.hashes_from_base_table old base_len total = Result.ok v) :
    v.val.length = total.val := by
  unfold snapshot.encode.hashes_from_base_table at h
  obtain ⟨hashes, hh, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨h1, seen⟩, hl, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 total rfl
    rw [hh, WP.spec_ok] at hsp
    rw [hashes_from_base_table_loop_len _ _ _ _ _ hl, hsp.1, List.length_replicate]
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact absurd h (by simp)

/-- `write_levels` extending a loaded base image: twelve bytes per level in all, and one hash per
level. -/
theorem write_levels_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    (hb : arenaLen inp.t.u.levels ≤ Usize.max) (hle : d.countOf LEVELS ≤ arenaLen inp.t.u.levels)
    {out out' : flat.writer.Writer W} {v : alloc.vec.Vec U32} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_levels wi si out inp (some img) = Result.ok (.Ok v, out')) :
    ∃ n done' cur', verified_arena.Arena.len inp.t.u.levels = Result.ok n ∧ WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.LEVELS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.LEVELS.val - 1)).length =
        (secView done cur (flat.LEVELS.val - 1)).length + 12 * n.val ∧
      v.val.length = n.val := by
  unfold snapshot.encode.write_levels at h
  obtain ⟨n, hn, hA⟩ := bind_eq_ok h
  obtain ⟨st, hB, hC⟩ := bind_eq_ok hA
  simp only [lift, Std.bind_ok] at hB
  obtain ⟨s1, hs1, hD⟩ := bind_eq_ok hB
  obtain ⟨⟨r, out1⟩, hput, hE⟩ := bind_eq_ok hD
  cases r with
  | Err e =>
    cases Result.ok_injective hE
    simp only at hC
    cases Result.ok_injective hC
  | Ok u =>
    simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hE
    obtain ⟨start, hstart, hF⟩ := bind_eq_ok hE
    obtain ⟨tbl, -, hG⟩ := bind_eq_ok hF
    obtain ⟨lh, hlh, hH⟩ := bind_eq_ok hG
    cases Result.ok_injective hH
    simp only at hC
    obtain ⟨s2, hs2, hI⟩ := bind_eq_ok hC
    rcases s2 with ⟨out2, lh2⟩ | p
    · cases Result.ok_injective hI
      cases u
      have hslen := base_section_len hl (by rw [sec_LEVELS_val] <;> decide)
        (by rw [sec_LEVELS_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_LEVELS_val] <;> decide)
        (by rw [sec_LEVELS_val] <;> decide) hstart
      rw [sec_LEVELS_val] at hslen hst0
      have hnv := Leap.Refinement.Terms.arena_len_of_bounded hb hn
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, hl2, ho2, hn2⟩ := write_levels_loop_count hs _ _ _ _ _ _ _ hx1 hs2
      dsimp only at hn2
      have hw : widths.getD (7 - 1) 0 = 12 := by decide
      have hle' : d.countOf 7 ≤ arenaLen inp.t.u.levels := hle
      refine ⟨n, d2, c2, hn, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_, ?_⟩
      · rw [hn2, hv1, ite_eq_left rfl, List.length_append, hslen, hw]; omega
      · rw [hl2, hashes_from_base_table_len hlh]
    · cases Result.ok_injective hI
      obtain ⟨e, he⟩ := write_levels_loop_frame hs _ _ _ _ hs2
      cases he

/-- `write_names` extending a loaded base image: thirty-two bytes per name in all, and one name
hash and one display hash per name. -/
theorem write_names_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} {all : Slice U8} {d : Directory} (hl : Loaded all d img)
    {pool pool' : snapshot.encode.Pools} {tn : Usize} (hle : d.countOf NAMES ≤ tn.val)
    {out out' : flat.writer.Writer W} {nh dh : alloc.vec.Vec U32} {done : List (List U8)} {cur : List U8}
    (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_names wi si out inp (some img) pool tn =
      Result.ok (.Ok (nh, dh), out', pool')) :
    ∃ done' cur', WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.NAMES.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.NAMES.val - 1)).length =
        (secView done cur (flat.NAMES.val - 1)).length + 32 * tn.val ∧
      nh.val.length = tn.val ∧ dh.val.length = tn.val := by
  unfold snapshot.encode.write_names at h
  obtain ⟨st, hB, hC⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at hB
  obtain ⟨s1, hs1, hD⟩ := bind_eq_ok hB
  obtain ⟨⟨r, out1⟩, hput, hE⟩ := bind_eq_ok hD
  cases r with
  | Err e =>
    cases Result.ok_injective hE
    simp only at hC
    cases Result.ok_injective hC
  | Ok u =>
    simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hE
    obtain ⟨start, hstart, hF⟩ := bind_eq_ok hE
    obtain ⟨t1, -, hG⟩ := bind_eq_ok hF
    obtain ⟨v, hv, hH⟩ := bind_eq_ok hG
    obtain ⟨t2, -, hI⟩ := bind_eq_ok hH
    obtain ⟨v1, hv1, hJ⟩ := bind_eq_ok hI
    cases Result.ok_injective hJ
    simp only at hC
    obtain ⟨s2, hs2, hK⟩ := bind_eq_ok hC
    rcases s2 with ⟨out2, pool2, nh2, dh2⟩ | p
    · cases Result.ok_injective hK
      cases u
      have hslen := base_section_len hl (by rw [sec_NAMES_val] <;> decide)
        (by rw [sec_NAMES_val] <;> decide) hs1
      have hst0 := base_records hl (by rw [sec_NAMES_val] <;> decide)
        (by rw [sec_NAMES_val] <;> decide) hstart
      rw [sec_NAMES_val] at hslen hst0
      obtain ⟨d1, c1, hx1, -, -, hv1'⟩ := put_view hs hx hput
      obtain ⟨d2, c2, hx2, hl1, hl2, ho2, hn2⟩ := write_names_loop_count hs _ _ _ _ _ _ _ _ _ _ _ hx1 hs2
      dsimp only at hn2
      have hw : widths.getD (8 - 1) 0 = 32 := by decide
      have hle' : d.countOf 8 ≤ tn.val := hle
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1' j, ite_eq_right hj], ?_, ?_, ?_⟩
      · rw [hn2, hv1', ite_eq_left rfl, List.length_append, hslen, hw]; omega
      · rw [hl1, hashes_from_base_table_len hv]
      · rw [hl2, hashes_from_base_table_len hv1]
    · cases Result.ok_injective hK
      obtain ⟨e, he⟩ := write_names_loop_frame hs _ _ _ _ _ _ hs2
      cases he

/-! ### Extending hints -/

theorem cast_u32_of_lt {n : Usize} (h : n.val < 2 ^ 32) : (UScalar.cast .U32 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem checked_add_expect_val {a b z : U32} {m : Str}
    (h : core.option.Option.expect (U32.checked_add a b) m = Result.ok z) : z.val = a.val + b.val := by
  have hadd := U32.checked_add_bv_spec a b
  cases hca : U32.checked_add a b with
  | none => rw [hca] at h; simp [core.option.Option.expect] at h
  | some z' =>
    rw [hca] at h hadd
    simp [core.option.Option.expect] at h
    subst h
    exact hadd.2.1

/-- `write_hint_bucket`'s loop over a bucket with no old pairs: eight bytes per remaining entry to
`HINTS`, and the counter advanced by the bucket's size. -/
theorem hint_bucket_loop0_count (hs : SinkFollows wi si abs) {new : Slice (U32 × U64 × U32)}
    {inp : parse.Input} {written : U32} (hlen : new.val.length < 2 ^ 32) :
    ∀ (out : flat.writer.Writer W) (iter : core.slice.iter.Iter (U32 × U64 × U32)) (w' : U32) out'
      (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      snapshot.encode.write_hint_bucket_loop0 wi si new out inp written iter = Result.ok (.Ok w', out') →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ flat.HINTS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (flat.HINTS.val - 1)).length =
          (secView done cur (flat.HINTS.val - 1)).length + 8 * (sliceRest iter).length ∧
        w'.val = written.val + new.val.length := by
  partial_induct snapshot.encode.write_hint_bucket_loop0
  intro f ih out iter w' out' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnx
  simp only [uncurry_apply_pair] at h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    simp only [lift, Std.bind_ok] at hs0
    obtain ⟨i2, hi2, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    simp only at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    refine ⟨done, cur, hx, fun _ _ => rfl, by rw [hnil]; simp, ?_⟩
    rw [checked_add_expect_val hi2, cast_u32_of_lt (by simpa [Slice.len] using hlen)]
    simp [Slice.len]
  | some t =>
    have hcons : sliceRest iter = t :: sliceRest iter1 := by
      rw [hrest]
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys => rw [hr] at ho; simp at ho; subst ho; rfl
    obtain ⟨k, hash, id⟩ := t
    simp only [uncurry_apply_pair, lift, Std.bind_ok] at hs0
    obtain ⟨⟨r, out1⟩, hw, hs0⟩ := bind_eq_ok hs0
    simp only [uncurry_apply_pair] at hs0
    cases r with
    | Err e =>
      simp only at hs0
      cases Result.ok_injective hs0
      simp only at h
      cases Result.ok_injective h
    | Ok u =>
      simp only at hs0
      cases Result.ok_injective hs0
      simp only [uncurry_apply_pair] at h
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2, hw2⟩ := ih _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_, hw2⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length, hcons, List.length_cons]
      simp [Array.to_slice, Array.make]
      omega

/-- `write_hint_bucket`'s tail loop over the new entries left after the old pairs: eight bytes per
entry from `nj` on, and the counter advanced by one per entry. -/
theorem hint_bucket_tail_count (hs : SinkFollows wi si abs) {new : Slice (U32 × U64 × U32)}
    {inp : parse.Input} {old_pairs oi : Usize} :
    ∀ (k : Nat) (out : flat.writer.Writer W) (written : U32) (nj : Usize) (w' : U32) out'
      (done : List (List U8)) (cur : List U8), new.val.length - nj.val = k → WriterAt abs out done cur →
      snapshot.encode.write_hint_bucket_loop1_loop0 wi si new out inp written old_pairs oi nj =
        Result.ok (.inr (out', w')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ flat.HINTS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (flat.HINTS.val - 1)).length =
          (secView done cur (flat.HINTS.val - 1)).length + 8 * (w'.val - written.val) ∧
        written.val ≤ w'.val
  | 0, out, written, nj, w', out', done, cur, hk, hx, h => by
    unfold snapshot.encode.write_hint_bucket_loop1_loop0 at h
    have hn : ¬ nj < Slice.len new := by
      intro hlt
      have : nj.val < new.val.length := by simpa [Slice.len] using hlt
      omega
    simp only [hn, ↓reduceIte] at h
    have hh := Result.ok_injective h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨done, cur, hx, fun _ _ => rfl, by simp, le_refl _⟩
  | k + 1, out, written, nj, w', out', done, cur, hk, hx, h => by
    unfold snapshot.encode.write_hint_bucket_loop1_loop0 at h
    have hlt : nj < Slice.len new := by
      have : nj.val < new.val.length := by omega
      simpa [Slice.len] using this
    simp only [hlt, ↓reduceIte, lift, Std.bind_ok] at h
    obtain ⟨⟨_, hash, _⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _, nid⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => simp only at h; cases Result.ok_injective h
    | Ok u =>
      simp only at h
      obtain ⟨written1, hw1, h⟩ := bind_eq_ok h
      have hw1v := checked_add_expect_val hw1
      have hnj : (Usize.wrapping_add nj 1#usize).val = nj.val + 1 :=
        Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
          have hl : new.val.length ≤ Usize.max := new.property
          have h1 : (1#usize : Usize).val = 1 := rfl
          omega)
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      obtain ⟨d2, c2, hx2, ho2, hn2, hle2⟩ :=
        hint_bucket_tail_count hs k _ _ _ _ _ _ _ (by rw [hnj]; omega) hx1 h
      have h1v : (1#u32 : U32).val = 1 := rfl
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, hv1 j, ite_eq_right hj], ?_, by omega⟩
      rw [hn2, hv1, ite_eq_left rfl, List.length_append, leBytes32_length]
      simp [Array.to_slice, Array.make]
      omega

theorem slice_drop_index {T : Type} {sl s1 : Slice T} {start : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) sl
      { start := start } = Result.ok s1) : s1.val = sl.val.drop start.val := by
  unfold core.slice.index.Slice.index at h
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp [Slice.drop]
  · simp at h

/-- One step of the merge of old pairs and new entries: a pair to `HINTS` and the counter
advanced by one, with the old index staying within the old pairs. -/
theorem hint_merge_step (hs : SinkFollows wi si abs) {old : Slice U32} {new : Slice (U32 × U64 × U32)}
    {inp : parse.Input} {old_pairs oi nj : Usize} {written : U32} {out : flat.writer.Writer W}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    {s : _root_.Sum Unit (_root_.Sum (flat.writer.Writer W × parse.Input × U32 × Usize × Usize × Usize)
      ((core.result.Result U32 core.io.error.Error) × flat.writer.Writer W))}
    (hs0 : (if oi < old_pairs then
        if nj < Slice.len new then do
          let i1 ← lift (Std.Usize.wrapping_mul oi 2#usize)
          let old_low ← Slice.index_usize old i1
          let i2 ← lift (Std.Usize.wrapping_mul oi 2#usize)
          let i3 ← lift (Std.Usize.wrapping_add i2 1#usize)
          let old_id ← Slice.index_usize old i3
          let (_, new_hash, _) ← Slice.index_usize new nj
          let (_, _, new_id) ← Slice.index_usize new nj
          let new_low ← lift (UScalar.cast .U32 new_hash)
          let o ← lift (core.cmp.impls.OrdU32.cmp old_low new_low)
          let take_old ←
            match o with
            | Ordering.lt => Result.ok true
            | Ordering.eq =>
              do
              let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
              let n ← scope_backend.Storage.unpack_uncached s1 old_id
              let old_hash ← verified_node_eq.fingerprint n
              Pair.Insts.CoreCmpPartialOrdPair.le core.cmp.PartialOrdU64
                (core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse core.cmp.PartialOrdU32)
                (old_hash, old_id) (new_hash, new_id)
            | Ordering.gt => Result.ok false
          let s1 : _root_.Sum _ ((core.result.Result U32 core.io.error.Error) × _) ←
            if take_old then
              do
              let s2 ← lift (Array.to_slice (Array.make 2#usize ([old_low, old_id] : List U32)))
              let (r, out1) ← flat.writer.Writer.u32s wi si out flat.HINTS s2
              match r with
              | core.result.Result.Ok _ =>
                let oi1 ← lift (Std.Usize.wrapping_add oi 1#usize)
                Result.ok (Sum.inl (out1, oi1, nj))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))
            else
              do
              let s2 ← lift (Array.to_slice (Array.make 2#usize ([new_low, new_id] : List U32)))
              let (r, out1) ← flat.writer.Writer.u32s wi si out flat.HINTS s2
              match r with
              | core.result.Result.Ok _ =>
                let nj1 ← lift (Std.Usize.wrapping_add nj 1#usize)
                Result.ok (Sum.inl (out1, oi, nj1))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))
          let s2 ←
            match s1 with
            | Sum.inl t =>
              do
              let (out1, oi1, nj1) := t
              let o1 ← lift (U32.checked_add written 1#u32)
              let written1 ← core.option.Option.expect o1 (toStr "hint index exhausted")
              Result.ok (Sum.inr (out1, inp, written1, old_pairs, oi1, nj1))
            | Sum.inr p => Result.ok (Sum.inl p)
          match s2 with
          | Sum.inl p => Result.ok (Sum.inr (Sum.inr p))
          | Sum.inr t => Result.ok (Sum.inr (Sum.inl t))
        else Result.ok (Sum.inl ())
      else Result.ok (Sum.inl ())) = Result.ok s)
    {t : flat.writer.Writer W × parse.Input × U32 × Usize × Usize × Usize}
    (ht : s = .inr (.inl t)) :
    oi.val < old_pairs.val ∧ ∃ done' cur', WriterAt abs t.1 done' cur' ∧
      (∀ j, j ≠ flat.HINTS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.HINTS.val - 1)).length = (secView done cur (flat.HINTS.val - 1)).length + 8 ∧
      t.2.1 = inp ∧ t.2.2.1.val = written.val + 1 ∧ t.2.2.2.1 = old_pairs ∧
      t.2.2.2.2.1.val ≤ old_pairs.val := by
  subst ht
  split at hs0
  · rename_i hoi
    have hoi' : oi.val < old_pairs.val := hoi
    split at hs0
    · simp only [lift, Std.bind_ok, uncurry_apply_pair] at hs0
      iterate 2 obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0
      obtain ⟨⟨_, _, _⟩, -, hs0⟩ := bind_eq_ok hs0
      simp only [uncurry_apply_pair] at hs0
      obtain ⟨⟨_, _, _⟩, -, hs0⟩ := bind_eq_ok hs0
      simp only [uncurry_apply_pair] at hs0
      obtain ⟨take, -, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s2, hs2, hs0⟩ := bind_eq_ok hs0
      have hwrite : ∃ out1 oi1 nj1, s1 = .inl (out1, oi1, nj1) ∧ oi1.val ≤ old_pairs.val ∧
          ∃ done' cur', WriterAt abs out1 done' cur' ∧
            (∀ j, j ≠ flat.HINTS.val - 1 → secView done' cur' j = secView done cur j) ∧
            (secView done' cur' (flat.HINTS.val - 1)).length =
              (secView done cur (flat.HINTS.val - 1)).length + 8 := by
        cases s1 with
        | inr p =>
          simp only at hs2
          cases Result.ok_injective hs2
          simp only at hs0
          cases Result.ok_injective hs0
        | inl t1 =>
          obtain ⟨out1, oi1, nj1⟩ := t1
          refine ⟨out1, oi1, nj1, rfl, ?_⟩
          split at hs1
          · obtain ⟨⟨r, o1⟩, hw, hs1⟩ := bind_eq_ok hs1
            simp only [uncurry_apply_pair] at hs1
            cases r with
            | Err e => simp only at hs1; cases Result.ok_injective hs1
            | Ok u =>
              simp only at hs1
              have hh := Sum.inl.inj (Result.ok_injective hs1)
              simp only [Prod.mk.injEq] at hh
              obtain ⟨rfl, rfl, rfl⟩ := hh
              cases u
              obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
              have hw1 : (Usize.wrapping_add oi 1#usize).val = oi.val + 1 :=
                Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
                  have : old_pairs.val ≤ Usize.max := by scalar_tac
                  have h1 : (1#usize : Usize).val = 1 := rfl
                  omega)
              refine ⟨by rw [hw1]; omega, d1, c1, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
              rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length]
              simp [Array.to_slice, Array.make]
          · obtain ⟨⟨r, o1⟩, hw, hs1⟩ := bind_eq_ok hs1
            simp only [uncurry_apply_pair] at hs1
            cases r with
            | Err e => simp only at hs1; cases Result.ok_injective hs1
            | Ok u =>
              simp only at hs1
              have hh := Sum.inl.inj (Result.ok_injective hs1)
              simp only [Prod.mk.injEq] at hh
              obtain ⟨rfl, rfl, rfl⟩ := hh
              cases u
              obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
              refine ⟨by omega, d1, c1, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
              rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length]
              simp [Array.to_slice, Array.make]
      obtain ⟨out1, oi1, nj1, rfl, hoi1, d1, c1, hx1, ho1, hl1⟩ := hwrite
      simp only [uncurry_apply_pair, lift, Std.bind_ok] at hs2
      obtain ⟨w1, hw1, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      simp only at hs0
      have hh := (Sum.inl.inj (Sum.inr.inj (Result.ok_injective hs0))).symm
      subst hh
      refine ⟨hoi', d1, c1, hx1, ho1, hl1, rfl, ?_, rfl, hoi1⟩
      rw [checked_add_expect_val hw1]; rfl
    · cases Result.ok_injective hs0
  · cases Result.ok_injective hs0

theorem hint_merge_step_err {old : Slice U32} {new : Slice (U32 × U64 × U32)}
    {inp : parse.Input} {old_pairs oi nj : Usize} {written : U32} {out : flat.writer.Writer W}
    {s : _root_.Sum Unit (_root_.Sum (flat.writer.Writer W × parse.Input × U32 × Usize × Usize × Usize)
      ((core.result.Result U32 core.io.error.Error) × flat.writer.Writer W))}
    (hs0 : (if oi < old_pairs then
        if nj < Slice.len new then do
          let i1 ← lift (Std.Usize.wrapping_mul oi 2#usize)
          let old_low ← Slice.index_usize old i1
          let i2 ← lift (Std.Usize.wrapping_mul oi 2#usize)
          let i3 ← lift (Std.Usize.wrapping_add i2 1#usize)
          let old_id ← Slice.index_usize old i3
          let (_, new_hash, _) ← Slice.index_usize new nj
          let (_, _, new_id) ← Slice.index_usize new nj
          let new_low ← lift (UScalar.cast .U32 new_hash)
          let o ← lift (core.cmp.impls.OrdU32.cmp old_low new_low)
          let take_old ←
            match o with
            | Ordering.lt => Result.ok true
            | Ordering.eq =>
              do
              let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
              let n ← scope_backend.Storage.unpack_uncached s1 old_id
              let old_hash ← verified_node_eq.fingerprint n
              Pair.Insts.CoreCmpPartialOrdPair.le core.cmp.PartialOrdU64
                (core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse core.cmp.PartialOrdU32)
                (old_hash, old_id) (new_hash, new_id)
            | Ordering.gt => Result.ok false
          let s1 : _root_.Sum _ ((core.result.Result U32 core.io.error.Error) × _) ←
            if take_old then
              do
              let s2 ← lift (Array.to_slice (Array.make 2#usize ([old_low, old_id] : List U32)))
              let (r, out1) ← flat.writer.Writer.u32s wi si out flat.HINTS s2
              match r with
              | core.result.Result.Ok _ =>
                let oi1 ← lift (Std.Usize.wrapping_add oi 1#usize)
                Result.ok (Sum.inl (out1, oi1, nj))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))
            else
              do
              let s2 ← lift (Array.to_slice (Array.make 2#usize ([new_low, new_id] : List U32)))
              let (r, out1) ← flat.writer.Writer.u32s wi si out flat.HINTS s2
              match r with
              | core.result.Result.Ok _ =>
                let nj1 ← lift (Std.Usize.wrapping_add nj 1#usize)
                Result.ok (Sum.inl (out1, oi, nj1))
              | core.result.Result.Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))
          let s2 ←
            match s1 with
            | Sum.inl t =>
              do
              let (out1, oi1, nj1) := t
              let o1 ← lift (U32.checked_add written 1#u32)
              let written1 ← core.option.Option.expect o1 (toStr "hint index exhausted")
              Result.ok (Sum.inr (out1, inp, written1, old_pairs, oi1, nj1))
            | Sum.inr p => Result.ok (Sum.inl p)
          match s2 with
          | Sum.inl p => Result.ok (Sum.inr (Sum.inr p))
          | Sum.inr t => Result.ok (Sum.inr (Sum.inl t))
        else Result.ok (Sum.inl ())
      else Result.ok (Sum.inl ())) = Result.ok s)
    {p : (core.result.Result U32 core.io.error.Error) × flat.writer.Writer W}
    (hp : s = .inr (.inr p)) : ∃ e, p.1 = .Err e := by
  subst hp
  split at hs0
  · split at hs0
    · simp only [lift, Std.bind_ok, uncurry_apply_pair] at hs0
      iterate 2 obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0
      obtain ⟨⟨_, _, _⟩, -, hs0⟩ := bind_eq_ok hs0
      simp only [uncurry_apply_pair] at hs0
      obtain ⟨⟨_, _, _⟩, -, hs0⟩ := bind_eq_ok hs0
      simp only [uncurry_apply_pair] at hs0
      obtain ⟨take, -, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s2, hs2, hs0⟩ := bind_eq_ok hs0
      cases s2 with
      | inr t => simp only at hs0; cases Result.ok_injective hs0
      | inl q =>
        simp only at hs0
        cases Result.ok_injective hs0
        cases s1 with
        | inl t1 =>
          simp only [uncurry_apply_pair, lift, Std.bind_ok] at hs2
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
        | inr p1 =>
          simp only at hs2
          cases Result.ok_injective hs2
          split at hs1 <;>
          · obtain ⟨⟨r, o1⟩, -, hs1⟩ := bind_eq_ok hs1
            simp only [uncurry_apply_pair] at hs1
            cases r with
            | Err e => simp only at hs1; cases Result.ok_injective hs1; exact ⟨e, rfl⟩
            | Ok u => simp only at hs1; cases Result.ok_injective hs1
    · cases Result.ok_injective hs0
  · cases Result.ok_injective hs0

theorem hint_loop1_loop0_inl {new : Slice (U32 × U64 × U32)} {inp : parse.Input} {old_pairs oi : Usize} :
    ∀ (k : Nat) (out : flat.writer.Writer W) (written : U32) (nj : Usize)
      (p : (core.result.Result U32 core.io.error.Error) × flat.writer.Writer W),
      new.val.length - nj.val = k →
      snapshot.encode.write_hint_bucket_loop1_loop0 wi si new out inp written old_pairs oi nj =
        Result.ok (.inl p) → ∃ e, p.1 = .Err e
  | 0, out, written, nj, p, hk, h => by
    unfold snapshot.encode.write_hint_bucket_loop1_loop0 at h
    have hn : ¬ nj < Slice.len new := by
      intro hlt
      have : nj.val < new.val.length := by simpa [Slice.len] using hlt
      omega
    simp only [hn, ↓reduceIte] at h
    cases Result.ok_injective h
  | k + 1, out, written, nj, p, hk, h => by
    unfold snapshot.encode.write_hint_bucket_loop1_loop0 at h
    have hlt : nj < Slice.len new := by
      have : nj.val < new.val.length := by omega
      simpa [Slice.len] using this
    simp only [hlt, ↓reduceIte, lift, Std.bind_ok] at h
    obtain ⟨⟨_, hash, _⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _, nid⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨r, out1⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => simp only at h; cases Result.ok_injective h; exact ⟨e, rfl⟩
    | Ok u =>
      simp only at h
      obtain ⟨written1, -, h⟩ := bind_eq_ok h
      have hnj : (Usize.wrapping_add nj 1#usize).val = nj.val + 1 :=
        Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
          have hl : new.val.length ≤ Usize.max := new.property
          have h1 : (1#usize : Usize).val = 1 := rfl
          omega)
      exact hint_loop1_loop0_inl k _ _ _ _ (by rw [hnj]; omega) h

theorem usize_wmul2 {x : Usize} (h : 2 * x.val ≤ Usize.max) :
    (Usize.wrapping_mul x 2#usize).val = 2 * x.val := by
  rw [Usize.wrapping_mul_val_eq]
  have h2 : (2#usize : Usize).val = 2 := rfl
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  rw [h2, hm, Nat.mod_eq_of_lt (by omega)]
  omega

theorem usize_wsub {x y : Usize} (h : y.val ≤ x.val) : (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : x.val ≤ Usize.max := by scalar_tac
  have hn : y.val ≤ Usize.max := by scalar_tac
  rw [show x.val + (UScalar.size .Usize - y.val) = (x.val - y.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `write_hint_bucket`'s merge of old pairs with new entries: eight bytes per counted hint to
`HINTS`. -/
theorem hint_bucket_merge_count (hs : SinkFollows wi si abs) {old : Slice U32}
    {new : Slice (U32 × U64 × U32)} {inp : parse.Input} {old_pairs : Usize}
    (hold : old.val.length = 2 * old_pairs.val) (hop : old_pairs.val < 2 ^ 32) :
    ∀ (out : flat.writer.Writer W) (written : U32) (oi nj : Usize) (w' : U32) out'
      (done : List (List U8)) (cur : List U8), oi.val ≤ old_pairs.val → WriterAt abs out done cur →
      snapshot.encode.write_hint_bucket_loop1 wi si old new out inp written old_pairs oi nj =
        Result.ok (.inr (w', out')) →
      ∃ done' cur', WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ flat.HINTS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (flat.HINTS.val - 1)).length =
          (secView done cur (flat.HINTS.val - 1)).length + 8 * (w'.val - written.val) ∧
        written.val ≤ w'.val := by
  partial_induct snapshot.encode.write_hint_bucket_loop1
  intro f ih out written oi nj w' out' done cur hoi hx h
  obtain ⟨s, hs0, h1⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  cases s with
  | inr s2 =>
    cases s2 with
    | inl t =>
      simp only at hs1
      cases Result.ok_injective hs1
      obtain ⟨-, d1, c1, hx1, ho1, hl1, hi, hw1, hop1, hoi1⟩ := hint_merge_step hs hx hs0 rfl
      obtain ⟨w, i, i1, i2, i3, i4⟩ := t
      simp only at hi hw1 hop1 hoi1 hx1
      subst hi hop1
      simp only [uncurry_apply_pair] at h2
      obtain ⟨d2, c2, hx2, ho2, hl2, hle2⟩ := ih _ _ _ _ _ _ _ _ hoi1 hx1 h2
      refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, ho1 j hj], ?_, by omega⟩
      rw [hl2, hl1]
      omega
    | inr p =>
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h2
      cases Result.ok_injective h2
  | inl _ =>
    simp only at hs1
    obtain ⟨s2, hs2, hs3⟩ := bind_eq_ok hs1
    have hrest : ∀ out1 written1, s2 = .inl (out1, written1) →
        ∃ d1 c1, WriterAt abs out1 d1 c1 ∧
          (∀ j, j ≠ flat.HINTS.val - 1 → secView d1 c1 j = secView done cur j) ∧
          (secView d1 c1 (flat.HINTS.val - 1)).length =
            (secView done cur (flat.HINTS.val - 1)).length + 8 * (written1.val - written.val) ∧
          written.val ≤ written1.val := by
      intro out1 written1 he
      subst he
      split at hs2
      · rename_i hlt
        simp only [lift, Std.bind_ok] at hs2
        obtain ⟨s3, hs3', hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨r, o1⟩, hw, hs2⟩ := bind_eq_ok hs2
        simp only [uncurry_apply_pair] at hs2
        cases r with
        | Err e => simp only at hs2; cases Result.ok_injective hs2
        | Ok u =>
          simp only [lift, Std.bind_ok] at hs2
          obtain ⟨wr1, hwr1, hs2⟩ := bind_eq_ok hs2
          have hh := Sum.inl.inj (Result.ok_injective hs2)
          simp only [Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          cases u
          have hob : old.val.length ≤ Usize.max := old.property
          have hm := usize_wmul2 (x := oi) (by omega)
          have hsl := slice_drop_index hs3'
          rw [hm] at hsl
          have hsub := usize_wsub (x := old_pairs) (y := oi) hoi
          have hc : (UScalar.cast .U32 (Usize.wrapping_sub old_pairs oi)).val = old_pairs.val - oi.val := by
            rw [cast_u32_of_lt (by rw [hsub]; omega), hsub]
          have hwv := checked_add_expect_val hwr1
          rw [hc] at hwv
          obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
          refine ⟨d1, c1, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, by omega⟩
          rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, hsl, List.length_drop, hold, hwv]
          omega
      · have hh := Sum.inl.inj (Result.ok_injective hs2)
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact ⟨done, cur, hx, fun _ _ => rfl, by simp, le_refl _⟩
    cases s2 with
    | inr p =>
      simp only at hs3
      cases Result.ok_injective hs3
      simp only at h2
      cases Result.ok_injective h2
    | inl q =>
      obtain ⟨out1, written1⟩ := q
      obtain ⟨d1, c1, hx1, ho1, hl1, hle1⟩ := hrest out1 written1 rfl
      simp only [uncurry_apply_pair] at hs3
      obtain ⟨s4, hs4, hs5⟩ := bind_eq_ok hs3
      cases s4 with
      | inl p1 =>
        simp only at hs5
        cases Result.ok_injective hs5
        simp only at h2
        cases Result.ok_injective h2
      | inr p1 =>
        obtain ⟨out2, written2⟩ := p1
        simp only [uncurry_apply_pair] at hs5
        cases Result.ok_injective hs5
        simp only at h2
        have hh := Sum.inr.inj (Result.ok_injective h2)
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        obtain ⟨d2, c2, hx2, ho2, hl2, hle2⟩ := hint_bucket_tail_count hs _ _ _ _ _ _ _ _ rfl hx1 hs4
        refine ⟨d2, c2, hx2, fun j hj => by rw [ho2 j hj, ho1 j hj], ?_, by omega⟩
        rw [hl2, hl1]
        omega

/-- `write_hint_bucket`'s merge loop returns early only with an I/O error. -/
theorem hint_bucket_merge_inl (hs : SinkFollows wi si abs) {old : Slice U32}
    {new : Slice (U32 × U64 × U32)} {inp : parse.Input} {old_pairs : Usize} :
    ∀ (out : flat.writer.Writer W) (written : U32) (oi nj : Usize) (done : List (List U8)) (cur : List U8)
      (p : (core.result.Result U32 core.io.error.Error) × flat.writer.Writer W),
      oi.val ≤ old_pairs.val → WriterAt abs out done cur →
      snapshot.encode.write_hint_bucket_loop1 wi si old new out inp written old_pairs oi nj =
        Result.ok (.inl p) → ∃ e, p.1 = .Err e := by
  partial_induct snapshot.encode.write_hint_bucket_loop1
  intro f ih out written oi nj done cur p hoi hx h
  obtain ⟨s, hs0, h1⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  cases s with
  | inr s2 =>
    cases s2 with
    | inl t =>
      simp only at hs1
      cases Result.ok_injective hs1
      obtain ⟨-, d1, c1, hx1, -, -, hi, -, hop1, hoi1⟩ := hint_merge_step hs hx hs0 rfl
      obtain ⟨w, i, i1, i2, i3, i4⟩ := t
      simp only at hi hop1 hoi1 hx1
      subst hi hop1
      simp only [uncurry_apply_pair] at h2
      exact ih _ _ _ _ _ _ _ hoi1 hx1 h2
    | inr q =>
      have hq := hint_merge_step_err hs0 rfl
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h2
      cases Result.ok_injective h2
      exact hq
  | inl _ =>
    simp only at hs1
    obtain ⟨s2, hs2, hs3⟩ := bind_eq_ok hs1
    cases s2 with
    | inr q =>
      have hq : ∃ e, q.1 = .Err e := by
        split at hs2
        · simp only [lift, Std.bind_ok] at hs2
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨r, o1⟩, -, hs2⟩ := bind_eq_ok hs2
          simp only [uncurry_apply_pair] at hs2
          cases r with
          | Err e => simp only at hs2; cases Result.ok_injective hs2; exact ⟨e, rfl⟩
          | Ok u =>
            simp only [lift, Std.bind_ok] at hs2
            obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
        · cases Result.ok_injective hs2
      simp only at hs3
      cases Result.ok_injective hs3
      simp only at h2
      cases Result.ok_injective h2
      exact hq
    | inl q =>
      obtain ⟨out1, written1⟩ := q
      simp only [uncurry_apply_pair] at hs3
      obtain ⟨s4, hs4, hs5⟩ := bind_eq_ok hs3
      cases s4 with
      | inl p1 =>
        have hq := hint_loop1_loop0_inl _ _ _ _ _ rfl hs4
        simp only at hs5
        cases Result.ok_injective hs5
        simp only at h2
        cases Result.ok_injective h2
        exact hq
      | inr p1 =>
        obtain ⟨out2, written2⟩ := p1
        simp only [uncurry_apply_pair] at hs5
        cases Result.ok_injective hs5
        simp only at h2
        cases Result.ok_injective h2

theorem usize_half {x z : Usize} (h : x / 2#usize = Result.ok z) : z.val = x.val / 2 := by
  have hsp := Usize.div_spec x (y := 2#usize) (by decide)
  rw [h, WP.spec_ok] at hsp
  exact hsp

/-- `write_hint_bucket`: eight bytes per counted hint to `HINTS`, whichever of the old pairs and new
entries the bucket has. -/
theorem hint_bucket_count (hs : SinkFollows wi si abs) {inp : parse.Input} {old : Slice U32}
    {new : Slice (U32 × U64 × U32)} {written w' : U32} {out out' : flat.writer.Writer W}
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (hold : old.val.length % 2 = 0) (hop : old.val.length / 2 < 2 ^ 32)
    (hnew : new.val.length < 2 ^ 32)
    (h : snapshot.encode.write_hint_bucket wi si out inp old new written = Result.ok (.Ok w', out')) :
    ∃ done' cur', WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.HINTS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.HINTS.val - 1)).length =
        (secView done cur (flat.HINTS.val - 1)).length + 8 * (w'.val - written.val) ∧
      written.val ≤ w'.val := by
  have hol : old.length = old.val.length := rfl
  unfold snapshot.encode.write_hint_bucket at h
  simp only [core.slice.Slice.is_empty, Std.bind_ok] at h
  by_cases hne : new.val.length = 0
  · simp only [Slice.length, hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hoe : old.val.length = 0
    · simp only [Slice.length, hoe, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨done, cur, hx, fun _ _ => rfl, by simp, le_refl _⟩
    · simp only [Slice.length, hoe, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨r, o1⟩, hw, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Err e => simp only at h; cases Result.ok_injective h
      | Ok u =>
        simp only [lift, Std.bind_ok] at h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨wr, hwr, h⟩ := bind_eq_ok h
        have hh := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        cases u
        have hi1v := usize_half hi1
        rw [Slice.len_val] at hi1v
        have hwv := checked_add_expect_val hwr
        rw [cast_u32_of_lt (by rw [hi1v]; exact hop), hi1v] at hwv
        obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
        refine ⟨d1, c1, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, by omega⟩
        rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, hwv]
        omega
  · simp only [Slice.length, hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hoe : old.val.length = 0
    · simp only [Slice.length, hoe, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨iter, hit, h⟩ := bind_eq_ok h
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
      cases Result.ok_injective hit
      obtain ⟨d1, c1, hx1, ho1, hl1, hw1⟩ := hint_bucket_loop0_count hs hnew _ _ _ _ _ _ hx h
      refine ⟨d1, c1, hx1, ho1, ?_, by omega⟩
      rw [hl1, hw1]
      simp [sliceRest]
    · simp only [Slice.length, hoe, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨op, hop', h⟩ := bind_eq_ok h
      have hopv := usize_half hop'
      rw [Slice.len_val] at hopv
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      cases s2 with
      | inl p =>
        obtain ⟨e, he⟩ := hint_bucket_merge_inl hs _ _ _ _ _ _ _ (by simp) hx hs2
        simp only at h
        cases Result.ok_injective h
        simp at he
      | inr p =>
        obtain ⟨w2, out2⟩ := p
        simp only [uncurry_apply_pair] at h
        have hh := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact hint_bucket_merge_count hs (by omega) (by omega) _ _ _ _ _ _ _ _ (by simp) hx hs2

/-! ### The extending hint writer -/

theorem hint_table_ext_loop_count (hs : SinkFollows wi si abs) {wi1 : Kernel.core.io.write.Write W}
    {si1 : Kernel.core.io.seek.Seek W} :
    ∀ (back : Kernel.snapshot.encode.write_hints_extending.closure_1 W → Usize) (out : Kernel.flat.writer.Writer W)
      (bl : Kernel.snapshot.encode.write_hints_extending.closure_1 W) (buf : alloc.vec.Vec U32) (offset : U32)
      (iter : core.ops.range.Range U32) (val : U32) out' x (done : List (List U8)) (cur : List U8),
      WriterAt abs out done cur →
      Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop wi si wi1 si1 back out bl buf
        offset iter = Result.ok (.Ok val, out', x) →
      ∃ done' cur' ws, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ Kernel.flat.HINT_TABLE.val - 1 → secView done' cur' j = secView done cur j) ∧
        secView done' cur' (Kernel.flat.HINT_TABLE.val - 1) =
          secView done cur (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 (buf.val ++ ws ++ [val]) ∧
        ws.length = iter.end.val - iter.start.val := by
  partial_induct Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop
  intro f ih back out bl buf offset iter val out' x done cur hx h
  simp only at h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨hlt, hge⟩ := Leap.Refinement.Models.range_next_u32_spec hnx
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    have hle : iter.end.val ≤ iter.start.val := by
      by_contra hc; exact absurd (hlt (by omega)).1 (by simp)
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok u =>
      simp only at h
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
      obtain ⟨rfl, rfl, -⟩ := hh
      cases u
      obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
      refine ⟨d1, c1, [], hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, by simp; omega⟩
      rw [hv1, ite_eq_left rfl]
      simp [alloc.vec.Vec.deref, Slice.from_val, Leap.Refinement.Models.vec_push_val hb1]
    | Err e =>
      simp only at h
      exact absurd (Result.ok_injective h) (by simp)
  | some nk =>
    have hlt' : iter.start.val < iter.end.val := by
      by_contra hc; exact absurd (hge (by omega)).1 (by simp)
    obtain ⟨-, hst, hen⟩ := hlt hlt'
    obtain ⟨buf1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have h1 : (∃ out1 buf2 d1 c1, s1 = Sum.inl (out1, buf2, iter1) ∧ WriterAt abs out1 d1 c1 ∧
        (∀ j, j ≠ Kernel.flat.HINT_TABLE.val - 1 → secView d1 c1 j = secView done cur j) ∧
        secView d1 c1 (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf2.val =
          secView done cur (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf1.val) ∨
        (∃ e rest, s1 = Sum.inr (.Err e, rest)) := by
      split at hs1
      · obtain ⟨⟨r, out1⟩, hw, hs1⟩ := bind_eq_ok hs1
        simp only [uncurry_apply_pair] at hs1
        cases r with
        | Ok u =>
          simp only at hs1
          obtain ⟨buf2, hb2, hs1⟩ := bind_eq_ok hs1
          cases u
          obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
          simp only [alloc.vec.Vec.clear] at hb2
          cases Result.ok_injective hb2
          refine Or.inl ⟨out1, _, d1, c1, (Result.ok_injective hs1).symm, hx1,
            fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
          rw [hv1, ite_eq_left rfl]
          simp [alloc.vec.Vec.deref, Slice.from_val, leBytes32]
        | Err e =>
          simp only at hs1
          exact Or.inr ⟨_, _, (Result.ok_injective hs1).symm⟩
      · exact Or.inl ⟨out, _, done, cur, (Result.ok_injective hs1).symm, hx, fun _ _ => rfl, rfl⟩
    rcases h1 with ⟨out1, buf2, d1, c1, rfl, hx1, ho1, hv1⟩ | ⟨e, rest, rfl⟩
    · simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨offset1, -, h⟩ := bind_eq_ok h
      obtain ⟨d2, c2, ws, hx2, ho2, hv2, hl2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, offset :: ws, hx2, fun j hj => by rw [ho2 j hj, ho1 j hj], ?_, ?_⟩
      · have key := hv1
        rw [Leap.Refinement.Models.vec_push_val hb1] at key
        rw [hv2]
        calc _ = (secView d1 c1 (Kernel.flat.HINT_TABLE.val - 1) ++ leBytes32 buf2.val) ++ leBytes32 (ws ++ [val]) := by
              simp [leBytes32_append, List.append_assoc]
          _ = _ := by rw [key]; simp [leBytes32]
      · rw [List.length_cons, hl2, hst, hen]; omega
    · simp only at h
      exact absurd (Result.ok_injective h) (by simp)

private theorem slice_index_range_val' {α : Type} {order s : Slice α} {start end_ : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      order { start := start, «end» := end_ } = Result.ok s) :
    start.val ≤ end_.val ∧ end_.val ≤ order.val.length ∧
      s.val = (order.val.drop start.val).take (end_.val - start.val) := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    refine ⟨hle.1, hle.2, ?_⟩
    simp [List.slice, List.take_drop]
  · simp at h

theorem cast_usize_of_u32 (a : U32) : (UScalar.cast .Usize a).val = a.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le a.hBounds (Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))

/-- The extending hint writer's loop over keys: eight bytes per counted hint to `HINTS`, and at the
end the hint table of one offset per key and the final count. -/
theorem hints_ext_loop1_count (hs : SinkFollows wi si abs) {img : flat.Image} {nc nn tk on onm : U32}
    {odir ohints : Slice U32} {entries : alloc.vec.Vec (U32 × U64 × U32)} {i1 i2 i3 i4 : Usize}
    (hent : entries.val.length < 2 ^ 32) :
    ∀ (iter : core.ops.range.Range U32) (out : flat.writer.Writer W) (inp : parse.Input) (written : U32)
      (ni : Usize) out' (done : List (List U8)) (cur : List U8), WriterAt abs out done cur →
      snapshot.encode.write_hints_extending_loop1 wi si iter out inp img nc nn tk on onm odir ohints
        entries written ni i1 i2 i3 i4 = Result.ok (.Ok (), out') →
      ∃ done' cur' ws val, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ flat.HINTS.val - 1 → j ≠ flat.HINT_TABLE.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (flat.HINTS.val - 1)).length =
          (secView done cur (flat.HINTS.val - 1)).length + 8 * (val.val - written.val) ∧
        secView done' cur' (flat.HINT_TABLE.val - 1) =
          secView done cur (flat.HINT_TABLE.val - 1) ++ leBytes32 (ws ++ [val]) ∧
        ws.length = tk.val ∧ written.val ≤ val.val := by
  partial_induct snapshot.encode.write_hints_extending_loop1
  intro f ih iter out inp written ni out' done cur hx h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    split at h
    · obtain ⟨⟨r, out2, c⟩, hst, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok v =>
        obtain ⟨c0, c1, c2, c3, c4, dni, c6⟩ := c
        change (if dni = entries.len then (if v = written then Result.ok (core.result.Result.Ok (), out2)
          else _) else _) = _ at h
        have key : v = written ∧ out' = out2 := by
          by_cases hd : dni = entries.len
          · by_cases hv : v = written
            · simp only [hd, hv, ↓reduceIte] at h
              exact ⟨hv, (congrArg Prod.snd (Result.ok_injective h)).symm⟩
            · simp only [hd, hv, ↓reduceIte] at h
              obtain ⟨_, -, h⟩ := bind_eq_ok h; exact absurd h (by simp)
          · simp only [hd, ↓reduceIte] at h
            obtain ⟨_, -, h⟩ := bind_eq_ok h; exact absurd h (by simp)
        obtain ⟨rfl, rfl⟩ := key
        unfold snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1 at hst
        simp only at hst
        obtain ⟨⟨r', o', back'⟩, hl, hst⟩ := bind_eq_ok hst
        have hh2 := Result.ok_injective hst
        simp only [Prod.mk.injEq] at hh2
        obtain ⟨rfl, rfl, -⟩ := hh2
        obtain ⟨d2, c2', ws, hx2, ho2, hv2, hlw⟩ := hint_table_ext_loop_count hs _ _ _ _ _ _ _ _ _ _ _ hx hl
        refine ⟨d2, c2', ws, v, hx2, fun j _ h2 => ho2 j h2, ?_, ?_, ?_, le_refl _⟩
        · rw [ho2 _ (by simp [sec_HINTS_val, sec_HINT_TABLE_val])]; simp
        · rw [hv2]; simp [alloc.vec.Vec.with_capacity]
        · rw [hlw]; simp
      | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨_, -, h⟩ := bind_eq_ok h; exact absurd h (by simp)
  | some nk =>
    simp only at h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨ob, hob, h⟩ := bind_eq_ok h
    have hobB : ob.val.length % 2 = 0 ∧ ob.val.length / 2 < 2 ^ 32 := by
      cases o1 with
      | none =>
        cases Result.ok_injective hob
        simp [Array.to_slice, Std.Array.empty]
      | some ok1 =>
        simp only [lift, Std.bind_ok] at hob
        obtain ⟨x6, -, hob⟩ := bind_eq_ok hob
        obtain ⟨x9, -, hob⟩ := bind_eq_ok hob
        obtain ⟨hle, hlen2, hsv⟩ := slice_index_range_val' hob
        rw [hsv]
        have hlo := cast_usize_of_u32 x6
        have hhi := cast_usize_of_u32 x9
        have hx9 := x9.hBounds
        have hm1 := Usize.wrapping_mul_val_eq (UScalar.cast .Usize x6) 2#usize
        have hm2 := Usize.wrapping_mul_val_eq (UScalar.cast .Usize x9) 2#usize
        simp only [List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega)]
        have h2v : (2#usize : Usize).val = 2 := rfl
        rw [h2v, hlo] at hm1
        rw [h2v, hhi] at hm2
        have hS : UScalar.size .Usize = 2 * 2 ^ (UScalarTy.Usize.numBits - 1) := by
          rw [UScalar.size_def, ← Nat.pow_succ']
          congr 1
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
        have hev : ∀ x, (x * 2 % UScalar.size .Usize) % 2 = 0 := by
          intro x; rw [hS, Nat.mod_mul_right_mod]; omega
        have e1 := hev x6.val
        have e2 := hev x9.val
        have hb2 : x9.val * 2 % UScalar.size .Usize ≤ x9.val * 2 := Nat.mod_le _ _
        rw [← hm1] at e1; rw [← hm2] at e2 hb2
        have hx9' : x9.val < 2 ^ 32 := by simpa using hx9
        constructor <;> omega
    obtain ⟨⟨i5, niE⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hsl, h⟩ := bind_eq_ok h
    have hsB : s.val.length < 2 ^ 32 := by
      simp only [alloc.vec.Vec.index] at hsl
      obtain ⟨-, -, hsv⟩ := slice_index_range_val' hsl
      rw [hsv]; simp only [List.length_take, List.length_drop]
      have : (alloc.vec.Vec.slice entries).val.length = entries.val.length := by
        first | rfl | simp [alloc.vec.Vec.slice]
      omega
    obtain ⟨⟨r, out1⟩, hb, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok val =>
      simp only at h
      obtain ⟨d1, c1, hx1, ho1, hn1, hle1⟩ := hint_bucket_count hs hx hobB.1 hobB.2 hsB hb
      obtain ⟨d2, c2, ws, valF, hx2, ho2, hn2, hv2, hlw, hle2⟩ := ih _ _ _ _ _ _ _ _ hx1 h
      refine ⟨d2, c2, ws, valF, hx2, fun j h1 h2 => by rw [ho2 j h1 h2, ho1 j h1], ?_, ?_, hlw, by omega⟩
      · rw [hn2, hn1]; omega
      · rw [hv2, ho1 _ (by simp [sec_HINTS_val, sec_HINT_TABLE_val])]
    | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)

/-! ### The extending declaration writer -/

theorem decodeProjection_decls {f : ImageFormat} {b : ByteArray} {V : ImageProjection}
    (h : decodeProjection f b = some V) :
    ∃ d decls, loadDirectory f b = .ok d ∧
      decodeAll (decodeDecl b d) (d.countOf DECLS) = some decls ∧ V.decls = decls.map (·.2) := by
  unfold decodeProjection at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  have hld : loadDirectory f b = .ok d := by
    unfold Except.toOption at hd
    split at hd
    · rename_i d' hl; cases hd; exact hl
    · cases hd
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨decls, hdecls, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  have hV : V.decls = decls.map (·.2) := by
    split at h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h; rfl
    · split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj h; rfl
      · simp at h
  exact ⟨d, decls, hld, hdecls, hV⟩

theorem decodeDecl_name {b : ByteArray} {d : Directory} {i n : Nat} {row : Leap.SessionTheory.RowView Nat}
    (h : decodeDecl b d i = some (n, row)) :
    row.name = n ∧ ∃ r, record b d DECLS 8 i = some r ∧ r[0]? = some n := by
  unfold decodeDecl at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tag, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : identityPrefix tag > p.length
  · simp only [hc, ↓reduceIte, Option.bind_none] at h; cases h
  simp only [hc, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fl, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hf : fl / 4 ≠ 0
  · exact absurd h (by simp [hf])
  simp only [hf, ↓reduceIte] at h
  obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  exact ⟨rfl, r, hr, hnm⟩

theorem record_head {b : ByteArray} {d : Directory} {id w i : Nat} {r : List Nat}
    (h : record b d id w i = some r) (hw : 0 < w) : r[0]? = u32At b d id (i * w) := by
  unfold record u32Slice at h
  split at h
  · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [List.range_succ_eq_map, List.mapM_cons] at h
    simp only [Option.bind_eq_bind] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simpa using ha.symm
  · cases h

/-- The base image's declaration records carry strictly ascending names below the base's name
count, read off the first word of each record. -/
theorem base_decl_names {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (Wt : ExtendingBaseWitness input baseImg) {ws : Slice U32}
    (hws : flat.Image.u32s (alloc.sync.Arc.deref baseImg) flat.DECLS = Result.ok ws) :
    ∃ names : List Nat, names.length = Wt.baseDir.countOf DECLS ∧ names.Pairwise (· < ·) ∧
      (∀ n ∈ names, n < Wt.baseDir.countOf NAMES) ∧
      ∀ i (hi : i < names.length) (h8 : 8 * i < ws.val.length), (ws.val[8 * i]'h8).val = names[i] := by
  have hL := Wt.loaded
  obtain ⟨mapped, f, hobs, hdB, himg⟩ := hL
  obtain ⟨dV, decls, hdV, hdecls, hVd⟩ := decodeProjection_decls Wt.decoded
  cases loadDirectory_det hdV hdB
  obtain ⟨hsize, hget⟩ := decodeAll_at hdecls
  obtain ⟨dI, hdI, -, -, -, -, hasc, hbnd, -⟩ := Wt.derived.1
  cases loadDirectory_det hdI hdB
  have hcounts := (dirChecks_of_loadDirectory hdB).1
  simp only [countsOK, decide_eq_true_eq, Bool.and_eq_true] at hcounts
  obtain ⟨-, -, -, -, -, -, hdi, -⟩ := hcounts
  obtain ⟨-, -, -, hW4, -⟩ := base_image_reads Wt.loaded (sec := flat.DECLS)
    (by rw [sec_DECLS_val] <;> decide) (by rw [sec_DECLS_val] <;> decide)
  have hwr := hW4 ws hws
  rw [sec_DECLS_val] at hwr
  refine ⟨Wt.baseV.decls.toList.map (·.name), by simp [hVd, hsize], List.pairwise_map.mpr hasc,
    fun n hn => ?_, fun i hi h8 => ?_⟩
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hn
    have := hbnd row (Array.mem_toList_iff.mp hrow)
    simp only [DECL_INDEX, NAMES] at this hdi ⊢
    omega
  · have hi' : i < decls.size := by simp [hVd] at hi; exact hi
    have hd := hget i hi'
    rw [show decls[i] = (decls[i].1, decls[i].2) from rfl] at hd
    obtain ⟨hrn, r, hr, hr0⟩ := decodeDecl_name hd
    have e1 := record_head hr (by decide)
    have e2 : u32At (bytesOf Wt.all) Wt.baseDir DECLS (8 * i) = some (ws.val[8 * i]'h8).val := hwr (8 * i) h8
    rw [hr0, Nat.mul_comm, e2] at e1
    have hni : (Wt.baseV.decls.toList.map (·.name))[i] = decls[i].2.name := by
      simp [hVd]
    rw [hni, hrn]
    exact (Option.some.inj e1).symm

private theorem slice_index_usize_some {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i x' hx
    cases Result.ok_injective h
    simpa using hx

private theorem usize_mul8 {x : Usize} (h : 8 * x.val ≤ Usize.max) :
    (Usize.wrapping_mul x 8#usize).val = 8 * x.val := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  have hsz : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  rw [Usize.wrapping_mul_val_eq, h8, Nat.mod_eq_of_lt (by rw [hsz]; omega), Nat.mul_comm]

/-- The skip loop over overridden or removed base records stops at a base record whose name is not
a local key, or past the base. -/
theorem decls_skip_spec {out : flat.writer.Writer W} {i : parse.Input} {img : alloc.sync.Arc flat.Image}
    {pool : snapshot.encode.Pools} {tn written : Usize} {di : alloc.vec.Vec U32} {bd : Slice U32}
    {bc : Usize} {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)} {li i1 i2 : Usize} {i3 : flat.Image}
    (hioor : IsOverriddenOrRemovedSpec) (hbd : 8 * bc.val ≤ bd.val.length) :
    ∀ (bi : Usize) (r : parse.Input × Usize),
      snapshot.encode.write_decls_loop1_loop0 out i img pool tn written di bd bc decls loc bi li i1 i2 i3 =
        Result.ok r →
      r.1 = i ∧ bi.val ≤ r.2.val ∧
        (r.2.val < bc.val → ∃ x : U32, bd.val[8 * r.2.val]? = some x ∧
          ¬ ∃ v, decls.«local».contents.lookup x = some v) := by
  partial_induct snapshot.encode.write_decls_loop1_loop0
  intro f ih bi r h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · rename_i hlt
    have hlt' : bi.val < bc.val := by simpa using hlt
    simp only [lift, Std.bind_ok] at hs
    obtain ⟨x, hx, hs⟩ := bind_eq_ok hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    have hm := usize_mul8 (x := bi) (by have := bd.property; omega)
    have hxv := slice_index_usize_some hx
    rw [hm] at hxv
    split at hs
    · cases Result.ok_injective hs
      simp only at h
      obtain ⟨h1, h2, h3⟩ := ih _ _ h
      have hadd : (Usize.wrapping_add bi 1#usize).val = bi.val + 1 :=
        Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
          have := bd.property; have h1v : (1#usize : Usize).val = 1 := rfl; omega)
      exact ⟨h1, by omega, h3⟩
    · rename_i hbf
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      refine ⟨rfl, le_refl _, fun _ => ⟨x, hxv, fun hv => hbf ?_⟩⟩
      exact (hioor _ _ _ hb).mpr (Or.inl hv)
  · rename_i hge
    cases Result.ok_injective hs
    simp only at h
    cases Result.ok_injective h
    refine ⟨rfl, le_refl _, fun hlt => absurd (by simpa using hlt) hge⟩

/-- The merge of kept base records and local entries writes 32 bytes per record to `DECLS`, at most
`tn` records in all: the written names strictly ascend below `tn`. -/
theorem decls_merge_count (hs : SinkFollows wi si abs) {img : alloc.sync.Arc flat.Image} {tn : Usize}
    {bd : Slice U32} {bc : Usize} {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)} {i1 i2 : Usize} {i3 : flat.Image}
    (hioor : IsOverriddenOrRemovedSpec) {B : List Nat} (hBl : B.length = bc.val)
    (hBa : B.Pairwise (· < ·)) (hbd : 8 * bc.val ≤ bd.val.length)
    (hBw : ∀ j (hj : j < B.length) (h8 : 8 * j < bd.val.length), (bd.val[8 * j]'h8).val = B[j])
    (hLa : loc.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hLm : ∀ k d, (k, d) ∈ loc.val ↔ decls.«local».contents.lookup k = some d) :
    ∀ (out : flat.writer.Writer W) (i : parse.Input) (pool : snapshot.encode.Pools) (written : Usize)
      (di : alloc.vec.Vec U32) (bi li : Usize) out' pool' di' (done : List (List U8)) (cur : List U8),
      WriterAt abs out done cur → di.val.length = tn.val →
      (written.val = 0 ∨ ∃ last, written.val ≤ last + 1 ∧ last < tn.val ∧
        (∀ j (hj : j < B.length), bi.val ≤ j → last < B[j]) ∧
        (∀ k (hk : k < loc.val.length), li.val ≤ k → last < (loc.val[k]).1.val)) →
      snapshot.encode.write_decls_loop1 wi si out i img pool tn written di bd bc decls loc bi li i1 i2 i3 =
        Result.ok (.inr (out', pool', di')) →
      ∃ done' cur' R, WriterAt abs out' done' cur' ∧
        (∀ j, j ≠ flat.DECLS.val - 1 → secView done' cur' j = secView done cur j) ∧
        (secView done' cur' (flat.DECLS.val - 1)).length =
          (secView done cur (flat.DECLS.val - 1)).length + 32 * R ∧
        written.val + R ≤ tn.val ∧ di'.val.length = tn.val := by
  partial_induct snapshot.encode.write_decls_loop1
  intro f ih out i pool written di bi li out' pool' di' done cur hx hdi hinv h
  simp only at h
  have hfin : written.val ≤ tn.val := by
    rcases hinv with h0 | ⟨last, h1, h2, -, -⟩ <;> omega
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  cases s with
  | inr t =>
    have ht : t = (out, pool, di) := by
      split at hs0
      · cases Result.ok_injective hs0
      · split at hs0
        · cases Result.ok_injective hs0
        · exact (Sum.inr.inj (Result.ok_injective hs0)).symm
    subst ht
    simp only at h
    have hh := Sum.inr.inj (Result.ok_injective h)
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, -, rfl⟩ := hh
    exact ⟨done, cur, 0, hx, fun _ _ => rfl, by simp, by omega, hdi⟩
  | inl u =>
    simp only at h
    obtain ⟨⟨i4, bi1⟩, hskip, h⟩ := bind_eq_ok h
    obtain ⟨-, hbi, hnot⟩ := decls_skip_spec hioor hbd _ _ hskip
    simp only at hbi hnot
    simp only [uncurry_apply_pair] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, hrec⟩ := bind_eq_ok h
    cases s3 with
    | inr t => simp only at hrec; cases Result.ok_injective hrec
    | inl t =>
    obtain ⟨o1, p1, w1, dd1, b2, l1⟩ := t
    simp only at hrec
    have hs2' : s2 = Sum.inr (o1, p1, w1, dd1, b2, l1) := by
      cases s2 with
      | inl t => simp only at hs3; cases Result.ok_injective hs3
      | inr t => simp only at hs3; exact congrArg Sum.inr (Sum.inl.inj (Result.ok_injective hs3))
    subst hs2'
    have hlast : ∀ (n : Nat), (written.val = 0 ∨ ∃ last, written.val ≤ last + 1 ∧ last < n) →
        ∀ last', (written.val = 0 ∨ ∃ last, written.val ≤ last + 1 ∧ last < last') → written.val ≤ last' := by
      intro n _ last' hl'; rcases hl' with h0 | ⟨l, h1, h2⟩ <;> omega
    have step : ∃ d1 c1 R1, WriterAt abs o1 d1 c1 ∧
        (∀ j, j ≠ flat.DECLS.val - 1 → secView d1 c1 j = secView done cur j) ∧
        (secView d1 c1 (flat.DECLS.val - 1)).length = (secView done cur (flat.DECLS.val - 1)).length + 32 * R1 ∧
        w1.val = written.val + R1 ∧ dd1.val.length = tn.val ∧
        (w1.val = 0 ∨ ∃ last, w1.val ≤ last + 1 ∧ last < tn.val ∧
          (∀ j (hj : j < B.length), b2.val ≤ j → last < B[j]) ∧
          (∀ k (hk : k < loc.val.length), l1.val ≤ k → last < (loc.val[k]).1.val)) := by
      have hlen8 : ∀ (x : Usize), x.val < bc.val → 8 * x.val + 8 ≤ bd.val.length := fun x hx => by omega
      have hwalk : (s1 = Sum.inl () → bc.val ≤ bi1.val ∨ (li.val < loc.val.length ∧
            ∃ x : U32, bd.val[8 * bi1.val]? = some x ∧ ∃ p, loc.val[li.val]? = some p ∧ ¬ x < p.1)) ∧
          (∀ out1 pool1 written1 di1 bi2 li2, s1 = Sum.inr (Sum.inr (out1, pool1, written1, di1, bi2, li2)) →
            bi1.val < bc.val ∧ pool1 = pool ∧ li2 = li ∧ written1 = Usize.wrapping_add written 1#usize ∧
            bi2 = Usize.wrapping_add bi1 1#usize ∧ di1.val.length = di.val.length ∧
            (∃ x : U32, bd.val[8 * bi1.val]? = some x ∧ x.val < di.val.length ∧
              (loc.val.length ≤ li.val ∨ ∃ p, loc.val[li.val]? = some p ∧ x < p.1)) ∧
            ∀ d0 c0, WriterAt abs out d0 c0 → ∃ d1 c1, WriterAt abs out1 d1 c1 ∧
              (∀ j, j ≠ flat.DECLS.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
              (secView d1 c1 (flat.DECLS.val - 1)).length = (secView d0 c0 (flat.DECLS.val - 1)).length + 32) := by
        split at hs1
        · rename_i hbc
          have hbc' : bi1.val < bc.val := by simpa using hbc
          have hm8 := usize_mul8 (x := bi1) (by have := bd.property; omega)
          obtain ⟨c, hc, hs1⟩ := bind_eq_ok hs1
          cases c with
          | inr u =>
            simp only at hs1
            cases Result.ok_injective hs1
            refine ⟨fun _ => Or.inr ?_, fun _ _ _ _ _ _ hh => (by cases hh)⟩
            split at hc
            · cases Result.ok_injective hc
            · rename_i hne
              simp only [lift, Std.bind_ok] at hc
              obtain ⟨x, hx, hc⟩ := bind_eq_ok hc
              obtain ⟨⟨p0, p1'⟩, hp, hc⟩ := bind_eq_ok hc
              simp only [uncurry_apply_pair] at hc
              split at hc
              · cases Result.ok_injective hc
              · rename_i hnlt
                have hxv := slice_index_usize_some hx
                rw [hm8] at hxv
                have hpv : loc.val[li.val]? = some (p0, p1') := by
                  simp only [alloc.vec.Vec.index] at hp
                  exact slice_index_usize_some hp
                have hli : li.val < loc.val.length := by
                  by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hpv; cases hpv
                exact ⟨hli, x, hxv, (p0, p1'), hpv, hnlt⟩
          | inl u =>
            simp only [lift, Std.bind_ok] at hs1
            obtain ⟨rec, hrec, hs1⟩ := bind_eq_ok hs1
            obtain ⟨i9, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨i10, hi10, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨_, back⟩, hmut, hs1⟩ := bind_eq_ok hs1
            simp only [uncurry_apply_pair] at hs1
            obtain ⟨⟨r, outw⟩, hw, hs1⟩ := bind_eq_ok hs1
            simp only [uncurry_apply_pair] at hs1
            cases r with
            | Err e =>
              simp only at hs1
              cases Result.ok_injective hs1
              exact ⟨fun hh => (by cases hh), fun _ _ _ _ _ _ hh => (by cases hh)⟩
            | Ok uu =>
              cases Result.ok_injective hs1
              refine ⟨fun hh => (by cases hh), fun out1 pool1 written1 di1 bi2 li2 hh => ?_⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hh
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hh
              have hadd8 : (Usize.wrapping_add (Usize.wrapping_mul bi1 8#usize) 8#usize).val = 8 * bi1.val + 8 := by
                have hbp := bd.property
                have h8 : (8#usize : Usize).val = 8 := rfl
                have hbl : 8 * bi1.val + 8 ≤ bd.val.length := hlen8 bi1 hbc'
                rw [Leap.Refinement.Models.usize_wrapping_add_val (Usize.wrapping_mul bi1 8#usize) 8#usize
                  (by rw [hm8, h8]; omega), hm8, h8]
              obtain ⟨hle, hlen, hrv⟩ := slice_index_range_val' hrec
              simp only [hadd8, hm8] at hle hlen hrv
              have hrl : rec.val.length = 8 := by rw [hrv]; simp; omega
              have hi10v := slice_index_usize_some hi10
              have hx0 : bd.val[8 * bi1.val]? = some i10 := by
                rw [hrv] at hi10v; simpa using hi10v
              obtain ⟨hlt, hback⟩ := vec_index_mut_spec hmut
              rw [cast_usize_of_u32] at hlt
              refine ⟨hbc', rfl, rfl, rfl, rfl, by simp [hback], ⟨i10, hx0, hlt, ?_⟩, ?_⟩
              · split at hc
                · rename_i heq
                  left
                  have h' := congrArg (fun x : Usize => x.val) heq
                  simp [alloc.vec.Vec.len] at h'
                  omega
                · rename_i hne
                  simp only [lift, Std.bind_ok] at hc
                  obtain ⟨x, hx, hc⟩ := bind_eq_ok hc
                  obtain ⟨⟨p0, p1'⟩, hp, hc⟩ := bind_eq_ok hc
                  simp only [uncurry_apply_pair] at hc
                  split at hc
                  · rename_i hlt'
                    have hxv := slice_index_usize_some hx
                    rw [hm8, hx0] at hxv
                    cases Option.some.inj hxv
                    have hpv : loc.val[li.val]? = some (p0, p1') := by
                      simp only [alloc.vec.Vec.index] at hp
                      exact slice_index_usize_some hp
                    exact Or.inr ⟨(p0, p1'), hpv, hlt'⟩
                  · cases Result.ok_injective hc
              · intro d0 c0 hx0'
                obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx0' hw
                refine ⟨d1, c1, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_⟩
                rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length, hrl]
        · rename_i hge
          cases Result.ok_injective hs1
          exact ⟨fun _ => Or.inl (by simp at hge; omega), fun _ _ _ _ _ _ hh => (by cases hh)⟩
      have hBget : ∀ (x : U32), bd.val[8 * bi1.val]? = some x → bi1.val < bc.val →
          ∃ hj : bi1.val < B.length, x.val = B[bi1.val] := by
        intro x hx hlt
        have h8 : 8 * bi1.val < bd.val.length := by omega
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_eq_getElem h8] at hx
        rw [← Option.some.inj hx]
        exact hBw _ _ h8
      have hBasc : ∀ j₁ j₂ (h₁ : j₁ < B.length) (h₂ : j₂ < B.length), j₁ < j₂ → B[j₁] < B[j₂] :=
        fun j₁ j₂ h₁ h₂ hlt => List.pairwise_iff_getElem.mp hBa j₁ j₂ h₁ h₂ hlt
      have hLasc : ∀ k₁ k₂ (h₁ : k₁ < loc.val.length) (h₂ : k₂ < loc.val.length), k₁ < k₂ →
          (loc.val[k₁]).1.val < (loc.val[k₂]).1.val :=
        fun k₁ k₂ h₁ h₂ hlt => List.pairwise_iff_getElem.mp hLa k₁ k₂ h₁ h₂ hlt
      have hwb : ∀ last, (written.val = 0 ∨ ∃ l, written.val ≤ l + 1 ∧ l < tn.val ∧
          (∀ j (hj : j < B.length), bi.val ≤ j → l < B[j]) ∧
          (∀ k (hk : k < loc.val.length), li.val ≤ k → l < (loc.val[k]).1.val)) →
          ((∀ l, (∀ j (hj : j < B.length), bi.val ≤ j → l < B[j]) →
            (∀ k (hk : k < loc.val.length), li.val ≤ k → l < (loc.val[k]).1.val) → l < last)) →
          written.val ≤ last := by
        intro last hi hl
        rcases hi with h0 | ⟨l, h1, -, h3, h4⟩
        · omega
        · have := hl l h3 h4; omega
      rcases s1 with u1 | (⟨e, o, pp⟩ | ⟨out1, pool1, written1, di1, bi2, li2⟩)
      · have hcond := hwalk.1 rfl
        simp only at hs2
        split at hs2
        · rename_i hltl
          have hli : li.val < loc.val.length := by simpa [alloc.vec.Vec.len] using hltl
          simp only [lift, Std.bind_ok, uncurry_apply_pair] at hs2
          obtain ⟨⟨nm, dcl⟩, hidx, hs2⟩ := bind_eq_ok hs2
          simp only [uncurry_apply_pair] at hs2
          obtain ⟨⟨rec, pool1'⟩, -, hs2⟩ := bind_eq_ok hs2
          simp only [uncurry_apply_pair] at hs2
          obtain ⟨i6, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨_, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
          simp only [uncurry_apply_pair] at hs2
          obtain ⟨⟨r, outw⟩, hw, hs2⟩ := bind_eq_ok hs2
          simp only [uncurry_apply_pair] at hs2
          cases r with
          | Err e => simp only at hs2; cases Result.ok_injective hs2
          | Ok uu =>
            simp only [lift, Std.bind_ok] at hs2
            have hh := Sum.inr.inj (Result.ok_injective hs2)
            simp only [Prod.mk.injEq] at hh
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hh
            have hpv : loc.val[li.val]? = some (nm, dcl) := by
              simp only [alloc.vec.Vec.index] at hidx
              exact slice_index_usize_some hidx
            have hnm : nm = (loc.val[li.val]'hli).1 := by
              rw [List.getElem?_eq_getElem hli] at hpv; rw [Option.some.inj hpv]
            obtain ⟨hlt7, hback⟩ := vec_index_mut_spec hmut
            rw [cast_usize_of_u32] at hlt7
            have hwle : written.val ≤ nm.val := hwb nm.val hinv (fun l _ h4 => by rw [hnm]; exact h4 _ hli (le_refl _))
            have hw1 : (Usize.wrapping_add written 1#usize).val = written.val + 1 :=
              Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
                have h1 : (1#usize : Usize).val = 1 := rfl
                have := hwle; have := hlt7; have := hdi; scalar_tac)
            have hl1 : (Usize.wrapping_add li 1#usize).val = li.val + 1 :=
              Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
                have := loc.property; have h1 : (1#usize : Usize).val = 1 := rfl; omega)
            obtain ⟨d1, c1, hx1, -, -, hv1⟩ := u32s_view hs hx hw
            refine ⟨d1, c1, 1, hx1, fun j hj => by rw [hv1 j, ite_eq_right hj], ?_, hw1, ?_, Or.inr ⟨nm.val, ?_, ?_, ?_, ?_⟩⟩
            · rw [hv1, ite_eq_left rfl, List.length_append, leBytes32_length]
              simp [Array.to_slice]
            · simp [hback, hdi]
            · omega
            · omega
            · intro j hj hle
              rcases hcond with hge | ⟨-, x, hx, p, hp, hnlt⟩
              · omega
              · obtain ⟨hjb, hxB⟩ := hBget x hx (by omega)
                rw [hpv] at hp
                cases Option.some.inj hp
                have hne : x ≠ nm := by
                  intro hxe
                  obtain ⟨y, hy, hny⟩ := hnot (by omega)
                  rw [hx] at hy; cases Option.some.inj hy
                  exact hny ⟨dcl, (hLm _ _).mp (by rw [hxe]; exact List.mem_of_getElem? hpv)⟩
                have hne' : x.val ≠ nm.val := fun h => hne (UScalar.eq_of_val_eq h)
                have hxle : nm.val ≤ x.val := by
                  have := hnlt; simp only at this; exact Nat.le_of_not_lt this
                rcases Nat.lt_or_eq_of_le hle with hlt | heq
                · have := hBasc _ _ hjb hj hlt; omega
                · subst heq; omega
            · intro k hk hle
              rw [hnm]
              exact hLasc _ _ hli hk (by omega)
        · have hh := Sum.inr.inj (Result.ok_injective hs2)
          simp only [Prod.mk.injEq] at hh
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hh
          refine ⟨done, cur, 0, hx, fun _ _ => rfl, by simp, by simp, hdi, ?_⟩
          rcases hinv with h0 | ⟨l, h1, h2, h3, h4⟩
          · exact Or.inl h0
          · exact Or.inr ⟨l, h1, h2, fun j hj hle => h3 j hj (by omega), h4⟩
      · simp only at hs2; cases Result.ok_injective hs2
      · obtain ⟨hbc, hpe, hle2, hwe, hbe, hdl, ⟨x, hxb, hxlt, hxl⟩, hwr⟩ := hwalk.2 _ _ _ _ _ _ rfl
        simp only at hs2
        have hh := Sum.inr.inj (Result.ok_injective hs2)
        simp only [Prod.mk.injEq] at hh
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hh
        subst o1 p1 w1 dd1 b2 l1
        subst pool1 li2 written1 bi2
        obtain ⟨hjb, hxB⟩ := hBget x hxb hbc
        have hwle : written.val ≤ x.val := hwb x.val hinv (fun l h3 _ => by rw [hxB]; exact h3 _ hjb hbi)
        have hw1 : (Usize.wrapping_add written 1#usize).val = written.val + 1 :=
          Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
            have h1 : (1#usize : Usize).val = 1 := rfl
            have := hwle; have := hxlt; have := hdi; scalar_tac)
        have hb1 : (Usize.wrapping_add bi1 1#usize).val = bi1.val + 1 :=
          Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
            have := bd.property; have h1 : (1#usize : Usize).val = 1 := rfl; omega)
        obtain ⟨d1, c1, hx1, ho1, hl1⟩ := hwr done cur hx
        refine ⟨d1, c1, 1, hx1, ho1, by rw [hl1], hw1, by rw [hdl, hdi], Or.inr ⟨x.val, ?_, ?_, ?_, ?_⟩⟩
        · omega
        · omega
        · intro j hj hle
          rw [hxB]; exact hBasc _ _ hjb hj (by omega)
        · intro k hk hle
          rcases hxl with hge | ⟨p, hp, hxp⟩
          · omega
          · have hli : li.val < loc.val.length := by
              by_contra hc; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
            rw [List.getElem?_eq_getElem hli] at hp
            cases Option.some.inj hp
            have hxp' : x.val < (loc.val[li.val]'hli).1.val := hxp
            rcases Nat.lt_or_eq_of_le hle with hlt | heq
            · have := hLasc _ _ hli hk hlt; omega
            · subst heq; exact hxp'
    obtain ⟨d1, c1, R1, hx1, ho1, hl1, hw1, hdd1, hinv1⟩ := step
    obtain ⟨d2, c2, R2, hx2, ho2, hl2, hw2, hdd2⟩ :=
      ih _ _ _ _ _ _ _ _ _ _ _ _ hx1 hdd1 hinv1 hrec
    refine ⟨d2, c2, R1 + R2, hx2, fun j hj => (ho2 j hj).trans (ho1 j hj), ?_, by omega, hdd2⟩
    rw [hl2, hl1]; ring

/-- The merge loop's early results are I/O errors. -/
theorem decls_loop1_inl {img : alloc.sync.Arc flat.Image} {tn : Usize} {bd : Slice U32} {bc : Usize}
    {decls : storage.Map U32 (alloc.sync.Arc env.Decl)} {loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)}
    {i1 i2 : Usize} {i3 : flat.Image} :
    ∀ (out : flat.writer.Writer W) (i : parse.Input) (pool : snapshot.encode.Pools) (written : Usize)
      (di : alloc.vec.Vec U32) (bi li : Usize) t,
      snapshot.encode.write_decls_loop1 wi si out i img pool tn written di bd bc decls loc bi li i1 i2 i3 =
        Result.ok (.inl t) → ∃ e, t.1 = .Err e := by
  partial_induct snapshot.encode.write_decls_loop1
  intro f ih out i pool written di bi li t h
  simp only at h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  cases s with
  | inr t' => simp only at h; cases Result.ok_injective h
  | inl _ =>
    simp only at h
    obtain ⟨⟨i4, bi1⟩, -, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, hrec⟩ := bind_eq_ok h
    cases s3 with
    | inl t' =>
      obtain ⟨o1, p1, w1, dd1, b2, l1⟩ := t'
      simp only at hrec
      exact ih _ _ _ _ _ _ _ _ hrec
    | inr t' =>
      simp only at hrec
      cases Result.ok_injective hrec
      cases s2 with
      | inr _ => simp only at hs3; cases Result.ok_injective hs3
      | inl t'' =>
        simp only at hs3
        cases Result.ok_injective hs3
        rcases s1 with u1 | (e1 | e2)
        · simp only at hs2
          split at hs2
          · simp only [lift, Std.bind_ok] at hs2
            obtain ⟨⟨nm, dcl⟩, -, hs2⟩ := bind_eq_ok hs2
            simp only [uncurry_apply_pair] at hs2
            obtain ⟨⟨rec, pool1'⟩, -, hs2⟩ := bind_eq_ok hs2
            simp only [uncurry_apply_pair] at hs2
            obtain ⟨i6, -, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨_, back⟩, -, hs2⟩ := bind_eq_ok hs2
            simp only [uncurry_apply_pair] at hs2
            obtain ⟨⟨r, outw⟩, -, hs2⟩ := bind_eq_ok hs2
            simp only [uncurry_apply_pair] at hs2
            cases r with
            | Err e => simp only at hs2; cases Result.ok_injective hs2; exact ⟨e, rfl⟩
            | Ok _ => simp only [lift, Std.bind_ok] at hs2; cases Result.ok_injective hs2
          · cases Result.ok_injective hs2
        · simp only at hs2
          cases Result.ok_injective hs2
          split at hs1
          · obtain ⟨c, -, hs1⟩ := bind_eq_ok hs1
            cases c with
            | inr _ => simp only at hs1; cases Result.ok_injective hs1
            | inl _ =>
              simp only [lift, Std.bind_ok] at hs1
              obtain ⟨rec, -, hs1⟩ := bind_eq_ok hs1
              obtain ⟨i9, -, hs1⟩ := bind_eq_ok hs1
              obtain ⟨i10, -, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨_, back⟩, -, hs1⟩ := bind_eq_ok hs1
              simp only [uncurry_apply_pair] at hs1
              obtain ⟨⟨r, outw⟩, -, hs1⟩ := bind_eq_ok hs1
              simp only [uncurry_apply_pair] at hs1
              cases r with
              | Err e => simp only at hs1; cases Result.ok_injective hs1; exact ⟨e, rfl⟩
              | Ok _ => cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
        · simp only at hs2
          cases Result.ok_injective hs2

/-- The extending `write_decls`: 32 bytes per record to `DECLS`, at most `tn` records, and a
declaration index of `tn` slots. -/
theorem write_decls_ext_count (hs : SinkFollows wi si abs) {inp : parse.Input}
    {img : alloc.sync.Arc flat.Image} (Wt : ExtendingBaseWitness inp img) (hsort : SortUnstableByLaw)
    (hsle : SortedLocalEntriesSpec) (hioor : IsOverriddenOrRemovedSpec)
    {pool pool' : snapshot.encode.Pools} {tn : Usize} {idx : alloc.vec.Vec U32}
    {out out' : flat.writer.Writer W} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs out done cur)
    (h : snapshot.encode.write_decls wi si out inp (some img) pool tn = Result.ok (.Ok idx, out', pool')) :
    ∃ done' cur' R, WriterAt abs out' done' cur' ∧
      (∀ j, j ≠ flat.DECLS.val - 1 → secView done' cur' j = secView done cur j) ∧
      (secView done' cur' (flat.DECLS.val - 1)).length = (secView done cur (flat.DECLS.val - 1)).length + 32 * R ∧
      R ≤ tn.val ∧ idx.val.length = tn.val := by
  unfold snapshot.encode.write_decls at h
  obtain ⟨di, hdi, h⟩ := bind_eq_ok h
  have hdil : di.val.length = tn.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hdi, WP.spec_ok] at hsp
    rw [hsp.1]; simp
  simp only [lift, Std.bind_ok] at h
  obtain ⟨bd, hbd, h⟩ := bind_eq_ok h
  obtain ⟨bc, hbc, h⟩ := bind_eq_ok h
  obtain ⟨decls, hdecls, h⟩ := bind_eq_ok h
  obtain ⟨loc, hloc, h⟩ := bind_eq_ok h
  obtain ⟨s, hs', h⟩ := bind_eq_ok h
  obtain ⟨⟨sb, hsb, -⟩, -, -, -, -⟩ := base_image_reads Wt.loaded (sec := flat.DECLS)
    (by rw [sec_DECLS_val] <;> decide) (by rw [sec_DECLS_val] <;> decide)
  obtain ⟨-, hbcv, hsbl⟩ := base_section_of Wt.loaded (sec := flat.DECLS)
    (by rw [sec_DECLS_val] <;> decide) (by rw [sec_DECLS_val] <;> decide) hsb hbc
  have hbdl := base_u32s_length hsb hbd
  rw [sec_DECLS_val] at hbcv hsbl
  have hbd8 : 8 * bc.val ≤ bd.val.length := by
    simp [widths] at hsbl; omega
  obtain ⟨B, hBl, hBa, -, hBw⟩ := base_decl_names Wt hbd
  have hBl' : B.length = bc.val := by rw [hBl, hbcv]; rfl
  obtain ⟨hLa, hLm⟩ := hsle _ _ hsort hloc
  cases s with
  | inl t =>
    obtain ⟨e, he⟩ := decls_loop1_inl _ _ _ _ _ _ _ _ hs'
    simp only at h
    have := congrArg Prod.fst (Result.ok_injective h)
    rw [he] at this; cases this
  | inr t =>
    obtain ⟨out1, pool1, di1⟩ := t
    simp only at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    obtain ⟨d', c', R, hx', ho', hl', hR, hdl'⟩ :=
      decls_merge_count hs hioor hBl' hBa hbd8 (fun j hj h8 => hBw j hj h8) hLa hLm
        _ _ _ _ _ _ _ _ _ _ _ _ hx hdil (Or.inl rfl) hs'
    exact ⟨d', c', R, hx', ho', hl', by simpa using hR, hdl'⟩

/-! ### The gathered hint entries -/

/-- `x` is `n` `previous` steps from `h` in the hint chains of `s`. -/
inductive PrevPath (s : scope_backend.Storage) (h : U32) : Nat → U32 → Prop where
  | zero : PrevPath s h 0 h
  | succ {n y x} : PrevPath s h n y → hintGet s.hints.previous y = Result.ok (some x) → PrevPath s h (n + 1) x

/-- Two paths from heads meeting at a node start at the same head and have the same length. -/
theorem PrevPath.unique {s : scope_backend.Storage} (hc : HintChainsOK s) {h₁ h₂ : U32} {k₁ k₂ : U32}
    (hh₁ : hintGet s.hints.heads k₁ = Result.ok (some h₁)) (hh₂ : hintGet s.hints.heads k₂ = Result.ok (some h₂)) :
    ∀ {n m : Nat} {y : U32}, PrevPath s h₁ n y → PrevPath s h₂ m y → h₁ = h₂ ∧ n = m := by
  intro n
  induction n with
  | zero =>
    intro m y p₁ p₂
    cases p₁
    cases p₂ with
    | zero => exact ⟨rfl, rfl⟩
    | succ _ hz => exact absurd hz (hc.headNotPrev _ _ _ hh₁)
  | succ n ih =>
    intro m y p₁ p₂
    cases p₁ with
    | succ q₁ hz₁ =>
      cases p₂ with
      | zero => exact absurd hz₁ (hc.headNotPrev _ _ _ hh₂)
      | succ q₂ hz₂ =>
        have he := hc.prevInj _ _ _ hz₁ hz₂
        subst he
        obtain ⟨rfl, rfl⟩ := ih q₁ q₂
        exact ⟨rfl, rfl⟩

/-- Nodes on a chain lie at or below its head. -/
theorem PrevPath.le {s : scope_backend.Storage} (hc : HintChainsOK s) {h : U32} :
    ∀ {n : Nat} {y : U32}, PrevPath s h n y → y.val ≤ h.val := by
  intro n y p
  induction p with
  | zero => exact le_refl _
  | succ _ hz ih => have := hc.prevDown _ _ hz; omega

/-- Walking a chain from the node `n` steps below a head appends one entry per node, the `k`-th at
`n + k` steps. -/
theorem hints_chain_loop {i : parse.Input} {nc nn : U32} {hd : U32} :
    ∀ (next : Option U32) (ne ne' : alloc.vec.Vec (U32 × U64 × U32)) (n : Nat),
      snapshot.encode.write_hints_extending_loop0_loop0 next i nc nn ne = Result.ok ne' →
      (∀ x, next = some x → PrevPath i.t.scope hd n x) →
      ∃ added : List (U32 × U64 × U32), ne'.val = ne.val ++ added ∧
        ∀ k (hk : k < added.length), PrevPath i.t.scope hd (n + k) (added[k]).2.2 := by
  partial_induct snapshot.encode.write_hints_extending_loop0_loop0
  intro f ih next ne ne' n h hp
  cases next with
  | none =>
    simp only at h
    cases Result.ok_injective h
    exact ⟨[], by simp, fun k hk => by simp at hk⟩
  | some id =>
    simp only at h
    obtain ⟨s, hs, g1⟩ := bind_eq_ok h
    have hsE : s = i.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
      exact (Result.ok_injective hs).symm
    obtain ⟨node, -, g2⟩ := bind_eq_ok g1
    obtain ⟨o, -, g3⟩ := bind_eq_ok g2
    obtain ⟨key, -, g4⟩ := bind_eq_ok g3
    obtain ⟨fp, -, g5⟩ := bind_eq_ok g4
    obtain ⟨ne1, hne1, g6⟩ := bind_eq_ok g5
    obtain ⟨s1, hs1, g7⟩ := bind_eq_ok g6
    have hs1E : s1 = i.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
      exact (Result.ok_injective hs1).symm
    obtain ⟨o1, ho1, g8⟩ := bind_eq_ok g7
    obtain ⟨nx, hn1, g9⟩ := bind_eq_ok g8
    have hn1E : nx = o1 := by
      unfold core.option.OptionShared0T.copied at hn1
      cases o1 <;> simp at hn1 <;> first | exact hn1.symm | (cases hn1; rfl)
    rw [hs1E] at ho1
    rw [hn1E] at g9
    have hpid := hp id rfl
    obtain ⟨added, hadd, hpath⟩ := ih _ _ _ (n + 1) g9 (fun x hx => by
      subst hx; exact PrevPath.succ hpid ho1)
    refine ⟨(key, fp, id) :: added, ?_, fun k hk => ?_⟩
    · rw [hadd, Leap.Refinement.Models.vec_push_val hne1]; simp
    · cases k with
      | zero => simpa using hpid
      | succ k =>
        have := hpath k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- The extending branch of `encodeBody`, over any bootstrap slice, writes a stream passing the
directory checks. The hint counts fit in `u32` because `write_hints_extending` refuses to return
past them (`checked_add … expect("hint index exhausted")`). -/
theorem encode_dir_checks_extending {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    {bootstrap : Slice U8} {source : U64 × U64} {w0 w : W} {val : flat.writer.Writer W} {fp : U64}
    (hs : SinkFollows wi si abs) (hfp : _root_.flat.fingerprint = Result.ok fp) (hst : WriterStoreOK input)
    (hbW : arenaLen input.t.scope.wide_masks < 2 ^ 31 - 1)
    (hbase : ExtendingBaseOK input baseImg) (hsort : SortUnstableByLaw) (hsortKey : SortUnstableByKeyLaw)
    (hsle : SortedLocalEntriesSpec) (hioor : IsOverriddenOrRemovedSpec)
    (hr0 : flat.writer.Writer.new wi si w0 = Result.ok (.Ok val))
    (h : encodeBody wi si input bootstrap source val (some baseImg) = Result.ok (.Ok w)) :
    ∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes) := by
  sorry

theorem encode_dir_checks_any (hsortKey : SortUnstableByKeyLaw) (hsle : SortedLocalEntriesSpec)
    (hioor : IsOverriddenOrRemovedSpec) :
    EncodeDirChecksAny := by
  sorry

end Layered.Check
