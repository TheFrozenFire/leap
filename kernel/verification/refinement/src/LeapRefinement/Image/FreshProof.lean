module

public import LeapRefinement.Image.FreshSpine
public import LeapRefinement.Image.VisitAgree

/-!
# The fresh branch of the encoder writes a stream whose catalogue is its input's

`fresh_writer` proves `FreshWriter`: the stream the fresh branch of `encode` writes loads, and its
mapped declaration lookup is the input's at every key.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint Leap.EndStatement

theorem sec_NODES_val : Kernel.flat.NODES.val = 1 := by unfold Kernel.flat.NODES; rfl
theorem sec_NODES_ESC_val : Kernel.flat.NODES_ESC.val = 2 := by unfold Kernel.flat.NODES_ESC; rfl
theorem sec_META_val : Kernel.flat.META.val = 3 := by unfold Kernel.flat.META; rfl
theorem sec_META_ESC_val : Kernel.flat.META_ESC.val = 4 := by unfold Kernel.flat.META_ESC; rfl
theorem sec_LEVELS_val : Kernel.flat.LEVELS.val = 5 := by unfold Kernel.flat.LEVELS; rfl
theorem sec_NAMES_val : Kernel.flat.NAMES.val = 6 := by unfold Kernel.flat.NAMES; rfl
theorem sec_DECLS_val : Kernel.flat.DECLS.val = 7 := by unfold Kernel.flat.DECLS; rfl
theorem sec_WORDS_val : Kernel.flat.WORDS.val = 8 := by unfold Kernel.flat.WORDS; rfl
theorem sec_BYTES_val : Kernel.flat.BYTES.val = 9 := by unfold Kernel.flat.BYTES; rfl
theorem sec_HINTS_val : Kernel.flat.HINTS.val = 10 := by unfold Kernel.flat.HINTS; rfl
theorem sec_HINT_TABLE_val : Kernel.flat.HINT_TABLE.val = 11 := by unfold Kernel.flat.HINT_TABLE; rfl
theorem sec_LEVEL_TABLE_val : Kernel.flat.LEVEL_TABLE.val = 12 := by unfold Kernel.flat.LEVEL_TABLE; rfl
theorem sec_NAME_TABLE_val : Kernel.flat.NAME_TABLE.val = 13 := by unfold Kernel.flat.NAME_TABLE; rfl
theorem sec_DISPLAY_TABLE_val : Kernel.flat.DISPLAY_TABLE.val = 14 := by unfold Kernel.flat.DISPLAY_TABLE; rfl
theorem sec_DECL_INDEX_val : Kernel.flat.DECL_INDEX.val = 15 := by unfold Kernel.flat.DECL_INDEX; rfl
theorem sec_FREE_NAMES_val : Kernel.flat.FREE_NAMES.val = 16 := by unfold Kernel.flat.FREE_NAMES; rfl
theorem sec_BOOTSTRAP_val : Kernel.flat.BOOTSTRAP.val = 17 := by unfold Kernel.flat.BOOTSTRAP; rfl

/-- The index slot of key `k` after the visit: its record number when an entry has key `k`. -/
theorem idxAfter_get {α : Type} : ∀ (es : List (U32 × α)) (l : List Nat) (w : Nat),
    (es.map (·.1.val)).Nodup → (∀ e ∈ es, e.1.val < l.length) → ∀ k,
      (idxAfter l w es)[k]? = match es.findIdx? (fun e => decide (e.1.val = k)) with
        | some j => some (w + j + 1)
        | none => l[k]?
  | [], l, w, _, _, k => by simp [idxAfter]
  | e :: es, l, w, hnd, hlt, k => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := idxAfter_get es (l.set e.1.val (w + 1)) (w + 1) hnd.2
      (fun e' he' => by simp only [List.length_set]; exact hlt e' (by simp [he'])) k
    simp only [idxAfter]
    rw [ih, List.findIdx?_cons]
    by_cases hk : e.1.val = k
    · have hnone : es.findIdx? (fun e => decide (e.1.val = k)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        rw [decide_eq_false_iff_not]
        intro hxk
        exact hnd.1 (hk ▸ hxk ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [hnone]
      simp only [hk, decide_true, ↓reduceIte]
      rw [← hk, List.getElem?_set_self (hlt e (by simp))]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
      | none => simp [List.getElem?_set_ne hk]
      | some j => simp; omega

theorem idxAfter_length {α : Type} : ∀ (es : List (U32 × α)) (l : List Nat) (w : Nat),
    (idxAfter l w es).length = l.length
  | [], _, _ => rfl
  | e :: es, l, w => by simp only [idxAfter]; rw [idxAfter_length]; simp

/-- `Pages::get` of a record of a sequence all of whose records decode. -/
theorem pageGet_of_all {α : Type} {decode : Nat → Option α} {len i : Nat} (hi : i < len)
    (hall : ∀ j, j < len → (decode j).isSome) : pageGet decode len i = decode i := by
  unfold pageGet
  rw [ite_eq_left hi]
  have : (List.range (min len (i / pageSize * pageSize + pageSize) - i / pageSize * pageSize)).all
      (fun k => (decode (i / pageSize * pageSize + k)).isSome) = true := by
    rw [List.all_eq_true]
    intro k hk
    simp only [List.mem_range] at hk
    exact hall _ (by omega)
  simp only [this, ↓reduceIte]

theorem flatten_record {α : Type} : ∀ (recs : List (List α)), (∀ r ∈ recs, r.length = 8) →
    ∀ i (hi : i < recs.length), (recs.flatten.drop (8 * i)).take 8 = recs[i]
  | [], _, i, hi => absurd hi (by simp)
  | r :: rs, h, 0, _ => by
    have hr := h r (by simp)
    simp [← hr]
  | r :: rs, h, i + 1, hi => by
    have hr := h r (by simp)
    have := flatten_record rs (fun x hx => h x (by simp [hx])) i (by simpa using hi)
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [show 8 * (i + 1) = r.length + 8 * i by omega, ← List.drop_drop, List.drop_left]
    exact this

theorem flatten_length8 {α : Type} : ∀ (recs : List (List α)), (∀ r ∈ recs, r.length = 8) →
    recs.flatten.length = 8 * recs.length
  | [], _ => rfl
  | r :: rs, h => by
    have hr := h r (by simp)
    have := flatten_length8 rs (fun x hx => h x (by simp [hx]))
    simp [hr, this]; omega

section spine
variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem secView_nil (j : Nat) : secView List.nil List.nil j = List.nil := by
  simp [secView]

/-- Views a frame keeps: outside `S`, the view after is the view before. -/
theorem frame_step {S : Nat → Prop} {x x' : Kernel.flat.writer.Writer W} (hf : SecFrame abs S x x')
    {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧ ∀ j, ¬ S j → secView done' cur' j = secView done cur j := by
  obtain ⟨d, c, h1, -, h2⟩ := hf done cur hx
  exact ⟨d, c, h1, h2⟩

/-- `FreshWriter` holds, conditional on the sink premise `SinkFollows` and the two host reading
premises `UncachedReadLaw` and `DeclVisitLaw`, with the input invariants (`WriterInputOK`,
`ArenaFamilies`, the size and directory checks) as hypotheses whose producers are separate. -/
theorem fresh_writer : FreshWriter := by
  intro W wi si abs input source w0 w fp hs hlaw hvl hfp hok hfam hbase h hsz hchk
  unfold Kernel.snapshot.encode.encode at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok x0 =>
  have hx0 := writer_new hs hr0
  simp only at h
  obtain ⟨bimg, hb, h⟩ := bind_eq_ok h
  rw [hbase] at hb
  cases Result.ok_injective hb
  simp only at h
  obtain ⟨pool0, hp0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, x1, pool1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r1 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok v1 =>
  simp only at h
  obtain ⟨⟨r2, x3⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r2 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u2 =>
  simp only at h
  obtain ⟨⟨r3, x4⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r3 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok v5 =>
  simp only at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨tn, htn, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, x6, pool2⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r4 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok nd =>
  simp only at h
  obtain ⟨⟨r5, x8, pool3⟩, h5, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r5 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok idx =>
  simp only [Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨⟨r6, out1⟩, h6, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r6 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u6 =>
  simp only at h
  obtain ⟨⟨r7, out3⟩, h7, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r7 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u7 =>
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nc, hnc, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
  obtain ⟨⟨r8, out4⟩, h8, hs5⟩ := bind_eq_ok hs5
  simp only [uncurry_apply_pair] at hs5
  cases r8 with
  | Err e => simp only at hs5; cases Result.ok_injective hs5; simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u8 =>
  simp only at hs5
  cases Result.ok_injective hs5
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r9, out5⟩, h9, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r9 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u9 =>
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r10, out6⟩, h10, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r10 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u10 =>
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r11, out7⟩, h11, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r11 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u11 =>
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r12, out8⟩, h12, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r12 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u12 =>
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r13, out9⟩, h13, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r13 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u13 =>
  simp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r14, out10⟩, h14, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases r14 with
  | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
  | Ok u14 =>
  simp only at h
  have hfin := h
  clear h
  -- the declaration visit
  obtain ⟨D, dec, image, len, hprov, hrows⟩ : ∃ (D : Type)
      (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
      (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize),
      MapProvAt dec image len input.env.decls ∧ DeclRowsLookup dec image input.env.decls := by
    rcases hok.flat with hn | ⟨D, dec, image, len, hp, hr⟩
    · exact ⟨Unit, ⟨fun _ _ => Result.fail .panic, fun _ => Result.fail .panic⟩, hfam.nodeImage, 0#usize,
        (fun fa hfa => by rw [hn] at hfa; cases hfa), (fun fa hfa => by rw [hn] at hfa; cases hfa)⟩
    · exact ⟨D, dec, image, len, hp, hr⟩
  obtain ⟨flat, loc, idx0, cf, hfl, hloc, hidx0, hfold, hpool3, hx8e, hidxe⟩ := decls_fresh hvl hprov h5
  obtain ⟨hasc, hlook⟩ := visit_agrees dec image input.env.decls flat loc hrows hfl hloc
  have hkeys := visitFold_keys _ _ cf hfold
  simp only [hidx0, List.length_replicate] at hkeys
  have htn32 : tn.val < 2 ^ 32 := by rw [← narrow_val hnc]; exact nc.bv.isLt
  have hlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys e he)
  simp only [List.length_map] at hlen
  -- the writer's views, section by section
  obtain ⟨hf1, hpe1⟩ := nodes_frame hs hlaw hfam.nodes h1
  obtain ⟨d1, c1, hx1, hv1⟩ := frame_step hf1 hx0
  obtain ⟨d2, c2, hx2, hv2⟩ := frame_step (meta_frame hs h2) hx1
  obtain ⟨d3, c3, hx3, hv3⟩ := frame_step (levels_frame hs h3) hx2
  obtain ⟨hf4, hpe2⟩ := names_frame hs hlaw hfam.keys hfam.names h4
  obtain ⟨d4, c4, hx4, hv4⟩ := frame_step hf4 hx3
  obtain ⟨recs, hF, hext3, -, hidxA, -, d5, c5, hx5, -, hv5⟩ :=
    visitFold_writes hs _ (pool2, 0#usize, idx0, x6) d4 c4 cf hx4
      (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega) hfold
  subst hx8e hidxe hpool3
  obtain ⟨d6, c6, hx6, -, -, hv6⟩ := u32s_view hs hx5 h6
  obtain ⟨d7, c7, hx7, -, -, hv7⟩ := put_view hs hx6 h7
  obtain ⟨d8, c8, hx8, hv8⟩ := frame_step (hints_frame hs h8) hx7
  obtain ⟨d9, c9, hx9, hv9⟩ := frame_step (u64s_frame hs h9) hx8
  obtain ⟨d10, c10, hx10, hv10⟩ := frame_step (u64s_frame hs h10) hx9
  obtain ⟨d11, c11, hx11, hv11⟩ := frame_step (u64s_frame hs h11) hx10
  obtain ⟨d12, c12, hx12, -, -, hv12⟩ := u32s_view hs hx11 h12
  obtain ⟨d13, c13, hx13, hv13⟩ := frame_step (u32s_frame hs h13) hx12
  obtain ⟨dF, cF, hxF, hvF⟩ := frame_step (put_frame hs h14) hx13
  have v6 : secView dF cF 6 = leBytes32 recs.flatten := by
    rw [hvF 6 (by simp [sec_BOOTSTRAP_val]), hv13 6 (by simp [sec_FREE_NAMES_val]), hv12 6, hv11 6 (by simp [sec_DISPLAY_TABLE_val]), hv10 6 (by simp [sec_NAME_TABLE_val]), hv9 6 (by simp [sec_LEVEL_TABLE_val]), hv8 6 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv7 6, hv6 6, hv5 6, hv4 6 (by simp [sec_NAMES_val]), hv3 6 (by simp [sec_LEVELS_val]), hv2 6 (by simp [sec_META_val, sec_META_ESC_val]), hv1 6 (by simp [sec_NODES_val, sec_NODES_ESC_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val]
  have v7 : secView dF cF 7 = leBytes32 cf.1.words.val := by
    rw [hvF 7 (by simp [sec_BOOTSTRAP_val]), hv13 7 (by simp [sec_FREE_NAMES_val]), hv12 7, hv11 7 (by simp [sec_DISPLAY_TABLE_val]), hv10 7 (by simp [sec_NAME_TABLE_val]), hv9 7 (by simp [sec_LEVEL_TABLE_val]), hv8 7 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv7 7, hv6 7, hv5 7, hv4 7 (by simp [sec_NAMES_val]), hv3 7 (by simp [sec_LEVELS_val]), hv2 7 (by simp [sec_META_val, sec_META_ESC_val]), hv1 7 (by simp [sec_NODES_val, sec_NODES_ESC_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v8 : secView dF cF 8 = cf.1.bytes.val := by
    rw [hvF 8 (by simp [sec_BOOTSTRAP_val]), hv13 8 (by simp [sec_FREE_NAMES_val]), hv12 8, hv11 8 (by simp [sec_DISPLAY_TABLE_val]), hv10 8 (by simp [sec_NAME_TABLE_val]), hv9 8 (by simp [sec_LEVEL_TABLE_val]), hv8 8 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv7 8, hv6 8, hv5 8, hv4 8 (by simp [sec_NAMES_val]), hv3 8 (by simp [sec_LEVELS_val]), hv2 8 (by simp [sec_META_val, sec_META_ESC_val]), hv1 8 (by simp [sec_NODES_val, sec_NODES_ESC_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  have v14 : secView dF cF 14 = leBytes32 cf.2.2.1.val := by
    rw [hvF 14 (by simp [sec_BOOTSTRAP_val]), hv13 14 (by simp [sec_FREE_NAMES_val]), hv12 14, hv11 14 (by simp [sec_DISPLAY_TABLE_val]), hv10 14 (by simp [sec_NAME_TABLE_val]), hv9 14 (by simp [sec_LEVEL_TABLE_val]), hv8 14 (by simp [sec_HINTS_val, sec_HINT_TABLE_val]), hv7 14, hv6 14, hv5 14, hv4 14 (by simp [sec_NAMES_val]), hv3 14 (by simp [sec_LEVELS_val]), hv2 14 (by simp [sec_META_val, sec_META_ESC_val]), hv1 14 (by simp [sec_NODES_val, sec_NODES_ESC_val]), secView_nil]
    simp [sec_DECLS_val, sec_WORDS_val, sec_BYTES_val, sec_DECL_INDEX_val, alloc.vec.Vec.deref, Slice.from_val]
  -- the stream and its directory
  obtain ⟨hw, h17, -⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hchk' := hchk (u64of input.count.val) (closedSecs dF cF) h17 hb
  rw [hcv] at hchk'
  obtain ⟨-, hload⟩ := writer_stream_loads hs hxF hfp hfin hsz hchk'
  refine ⟨_, hload, ?_⟩
  -- the catalogue at every key
  rw [hb]
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [← hb]; exact hsz.trans hiu
  have hsec : ∀ j, j < 17 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  have hs6 : (closedSecs dF cF).getD (DECLS - 1) List.nil = leBytes32 recs.flatten := by
    rw [show DECLS - 1 = 6 from rfl, hsec 6 (by decide), v6]
  have hs7 : (closedSecs dF cF).getD (WORDS - 1) List.nil = leBytes32 cf.1.words.val := by
    rw [show WORDS - 1 = 7 from rfl, hsec 7 (by decide), v7]
  have hs8 : (closedSecs dF cF).getD (BYTES - 1) List.nil = cf.1.bytes.val := by
    rw [show BYTES - 1 = 8 from rfl, hsec 8 (by decide), v8]
  have hs14 : (closedSecs dF cF).getD (DECL_INDEX - 1) List.nil = leBytes32 cf.2.2.1.val := by
    rw [show DECL_INDEX - 1 = 14 from rfl, hsec 14 (by decide), v14]
  have hdd : streamDir (u64of input.count.val).val (closedSecs dF cF) = streamDir input.count.val (closedSecs dF cF) := by
    rw [hcv]
  have hrl : recs.length = ((flat ++ loc).mergeSort fun a b => decide (a.1.val ≤ b.1.val)).length :=
    hF.length_eq
  have hall : ∀ i (hi : i < recs.length), (recs[i]).length = 8 ∧
      RecReads cf.1 ((flat ++ loc).mergeSort fun a b => decide (a.1.val ≤ b.1.val))[i].1
        ((flat ++ loc).mergeSort fun a b => decide (a.1.val ≤ b.1.val))[i].2 recs[i] := by
    intro i hi
    exact (List.forall₂_iff_get.mp hF).2 i hi (by omega)
  have hl8 : ∀ r ∈ recs, r.length = 8 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hall i hi).1
  have hflen := flatten_length8 recs hl8
  set es := ((flat ++ loc).mergeSort fun a b => decide (a.1.val ≤ b.1.val)) with hes
  -- the pool sits in the stream's pools at base zero
  have hb0 : cf.1.words_base.val = 0 ∧ cf.1.bytes_base.val = 0 := by
    unfold Kernel.snapshot.encode.Pools.new at hp0
    cases Result.ok_injective hp0
    have e := (hpe1.trans hpe2).trans hext3
    exact ⟨by rw [e.1]; rfl, by rw [e.2.1]; rfl⟩
  have hreads : PoolReads (bytesOfL (streamOf fp source (u64of input.count.val) (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) (wordsN cf.1.words.val) (bytesN cf.1.bytes.val) := by
    rw [← hdd]; exact stream_poolReads h17 hmax hs7 hs8
  have hin : PoolIn (wordsN cf.1.words.val) (bytesN cf.1.bytes.val) cf.1 :=
    ⟨by rw [hb0.1]; simp, by rw [hb0.2]; simp, by rw [hb0.1]; exact Nat.zero_le _, by rw [hb0.2]; exact Nat.zero_le _⟩
  -- the declaration records
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrec : ∀ i (hi : i < recs.length), record (bytesOfL (streamOf fp source (u64of input.count.val)
      (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) DECLS 8 i =
      some (wordsN recs[i]) := by
    intro i hi
    unfold record
    rw [← hdd, u32Slice_sec h17 hmax (by decide) (by decide) hs6 hdivD (by rw [hflen]; omega), Nat.mul_comm,
      flatten_record recs hl8 i hi]
  have hdecode : ∀ i (hi : i < es.length), ∃ row, decodeDecl (bytesOfL (streamOf fp source
      (u64of input.count.val) (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) i =
      some (es[i].1.val, row) ∧ declK row = some { es[i].2 with «name» := es[i].1 } :=
    fun i hi => (hall i (by omega)).2 _ _ _ _ i hreads hin (hrec i (by omega))
  -- the directory's counts
  have hcD : (streamDir input.count.val (closedSecs dF cF)).countOf DECLS = es.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hs6, leBytes32_length, hflen, ← hrl]
    simp [DECLS, widths]; omega
  simp only at hidxA
  rw [show ((0#usize : Usize).val) = 0 from rfl] at hidxA
  have hidxlen : cf.2.2.1.val.length = tn.val := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, hidx0, List.length_replicate]
  have hdivI : (leBytes32 cf.2.2.1.val).length % widths.getD (DECL_INDEX - 1) 0 = 0 := by
    rw [leBytes32_length]; simp [DECL_INDEX, widths]
  have hcI : (streamDir input.count.val (closedSecs dF cF)).countOf DECL_INDEX = tn.val := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hs14, leBytes32_length, hidxlen]
    simp [DECL_INDEX, widths]
  have hslot : ∀ k (hk : k < tn.val), u32At (bytesOfL (streamOf fp source (u64of input.count.val) (closedSecs dF cF))) (streamDir input.count.val (closedSecs dF cF)) DECL_INDEX k = some (cf.2.2.1.val[k]'(by omega)).val :=
    fun k hk => by rw [← hdd]; exact u32At_sec h17 hmax (by decide) (by decide) hs14 hdivI (by omega)
  have hnd : (es.map (·.1.val)).Nodup := hasc.imp Nat.ne_of_lt
  have hslotv : ∀ k (hk : k < tn.val), (cf.2.2.1.val[k]'(by omega)).val =
      match es.findIdx? (fun e => decide (e.1.val = k)) with
      | some j => 0 + j + 1
      | none => 0 := by
    intro k hk
    have e1 : (wordsN cf.2.2.1.val)[k]? = some (cf.2.2.1.val[k]'(by omega)).val := by
      simp [wordsN, List.getElem?_eq_getElem (show k < cf.2.2.1.val.length by omega)]
    rw [hidxA, idxAfter_get es _ 0 hnd (fun e he => by
      simp only [wordsN, hidx0, List.length_map, List.length_replicate]; exact hkeys e he) k] at e1
    cases hf : es.findIdx? (fun e => decide (e.1.val = k)) with
    | some j => rw [hf] at e1; simpa using e1.symm
    | none =>
      rw [hf] at e1
      simp [wordsN, hidx0, hk] at e1
      change _ = 0
      exact e1
  -- the mapped lookup at every key
  refine ⟨trivial, fun k => ?_⟩
  change observe _ = mappedBase _ _ k
  unfold mappedBase baseDecl
  rw [hcI]
  by_cases hk : k.val < tn.val
  · rw [ite_eq_left hk, hslot k.val hk, hslotv k.val hk]
    cases hf : es.findIdx? (fun e => decide (e.1.val = k.val)) with
    | none =>
      simp only
      have hn : ∀ d, (k, d) ∉ es := by
        intro d hd
        rw [List.findIdx?_eq_none_iff] at hf
        have := hf _ hd
        simp at this
      exact observe_absent.mpr ((hlook k).2 hn)
    | some j =>
      simp only [Nat.zero_add]
      obtain ⟨hj, hjk, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hkj : es[j].1.val = k.val := by simpa using hjk
      rw [hcD, pageGet_of_all hj (fun i hi => by
        obtain ⟨row, hr, -⟩ := hdecode i hi
        rw [hr]; rfl)]
      obtain ⟨row, hr, hdk⟩ := hdecode j hj
      rw [hr]
      simp only [hkj, ↓reduceIte, hdk]
      have hek : es[j].1 = k := UScalar.eq_of_val_eq hkj
      have hlk := (hlook k).1 es[j].2 (by rw [← hek]; exact List.getElem_mem hj)
      have hname := hok.keyName k es[j].2 hlk
      rw [observe_present.mpr hlk, hek]
      congr 1
      cases hd : es[j].2
      simp only [hd] at hname
      simp [hname]
  · rw [ite_eq_right hk]
    have hn : ∀ d, (k, d) ∉ es := fun d hd => hk (hkeys _ hd)
    exact observe_absent.mpr ((hlook k).2 hn)
end spine

end Leap.Image
#print axioms Leap.Image.fresh_writer
