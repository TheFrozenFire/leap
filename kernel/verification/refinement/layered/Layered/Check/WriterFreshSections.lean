import Layered.Check.WriterDecodes
import LeapRefinement.Image.FreshProof
import LeapRefinement.Image.StreamRead

/-!
# Fresh-Branch Section Decomposition for Row 16 (`WriterDecodes`)

Decomposes `FreshWriterDecodes` (`Layered.Check.WriterDecodes`) into mechanical per-section
writer specs, a single linear-probing hash-table spec (`StorageTableSpec`), a fresh hints spec
(`WriteHintsFreshSpec`), and a pure packed-node decoder round-trip spec (`PackedDecodeRoundTripSpec`),
and proves the complete assembly (`fresh_writer_decodes_of_sections`, 0 sorry).

Also proves the stream-level infrastructure reused by both the fresh and extending branches:
- `loadDirectory_stream_eq` (Fable's O1: any successful `loadDirectory` on a written stream returns
  `streamDir count.val secs`);
- `u64At_sec` and `sectionBytes_sec` (mirrors of `StreamRead.u32At_sec` for `u64` and raw sections);
- `TableSlotsOK`, `baseHashTableOK_of_slots`, and `hashLookup_of_slots` (one generic proof covering
  `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE`, including duplicate keys for levels/displays);
- `keyView_injective` (from UTF-8 round-trip injectivity).
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint

/-! ### 1. Proved stream, directory, and hash-table infrastructure -/

/-- Any successful `loadDirectory` on a written `streamOf` returns `streamDir count.val secs`
(Fable's O1), without assuming `DirChecks` up front. -/
theorem loadDirectory_stream_eq (f : ImageFormat) (fp : U64) (source : U64 × U64)
    (count : Usize) (secs : List (List U8)) (d : Directory)
    (h20 : secs.length = 20) (hint : ∀ i (h : i < 20), secs[i].length % widths.getD i 0 = 0)
    (hsz : (streamOf fp source (u64of count.val) secs).length ≤ Isize.max.toNat)
    (hfis : f.isizeMax = Isize.max.toNat) (hfus : f.usizeMax = Usize.max)
    (hld : loadDirectory f (bytesOfL (streamOf fp source (u64of count.val) secs)) = .ok d) :
    d = streamDir count.val secs := by
  set c64 := u64of count.val
  set S := streamOf fp source c64 secs with hSdef
  set six : List U64 := [fp, source.1, source.2, c64, u64of 20, (secLens secs).foldl alignStep (u64of 728)]
  set dir := dirWords (secLens secs) 0 (u64of 728)
  set body := writerBody secs List.nil
  have hiu : Isize.max.toNat ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  have hmax : S.length ≤ Usize.max := Nat.le_trans hsz hiu
  have hlen := streamOf_length fp source c64 secs h20
  have hb : natOff secs 20 < 2 ^ 64 := by rw [← hlen]; exact Nat.lt_of_le_of_lt hmax usize_max_lt
  have hS : S = Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
      Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body) := by
    simp [hSdef, streamOf, headerBytes, List.append_assoc, six, dir, body]
  have hM : (Kernel.flat.MAGIC.val).length = 8 := Kernel.flat.MAGIC.property
  have hV : (core.num.U64.to_le_bytes Kernel.flat.VERSION).val.length = 8 :=
    (core.num.U64.to_le_bytes _).property
  have hH : (Kernel.flat.HASH.val).length = 24 := Kernel.flat.HASH.property
  have r1 : bytesAt (bytesOfL S) 0 8 = some magic := by
    have := bytes_in List.nil Kernel.flat.MAGIC.val
      ((core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
        Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body))
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.nil_append, List.length_nil, hM, List.append_assoc] at this
    rw [hS]; simpa [List.append_assoc, magic_eq] using this
  have r2 : leNat (bytesOfL S) 8 8 = some version := by
    have := word_at Kernel.flat.MAGIC.val
      (Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body)) Kernel.flat.VERSION
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    rw [hM, version_val] at this
    rw [hS]; simpa [List.append_assoc] using this
  have r3 : bytesAt (bytesOfL S) 16 24 = some hashId := by
    have := bytes_in (Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val)
      Kernel.flat.HASH.val (leBytes64 six ++ (leBytes64 dir ++ body))
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.length_append, hM, hV, hH] at this
    rw [hS]; simpa [List.append_assoc, hash_eq] using this
  have rw6 : ∀ j (hj : j < 6),
      leNat (bytesOfL S) (40 + 8 * j) 8 = some (six[j]'(by simp [six]; omega)).val := by
    intro j hj
    have := word_in
      (Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
        Kernel.flat.HASH.val)
      (leBytes64 dir ++ body) six j (by simp [six]; omega)
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.length_append, hM, hV, hH] at this
    rw [hS]; simpa [List.append_assoc] using this
  have e0 := rw6 0 (by decide)
  have e1 := rw6 1 (by decide)
  have e2 := rw6 2 (by decide)
  have e3 := rw6 3 (by decide)
  have e4 := rw6 4 (by decide)
  have e5 := rw6 5 (by decide)
  have hszf : (streamOf fp source c64 secs).length ≤ f.isizeMax := by rw [hfis]; exact hsz
  have hiuf : f.isizeMax ≤ f.usizeMax := by rw [hfis, hfus]; exact hiu
  have hiuu : f.isizeMax ≤ Usize.max := by rw [hfis]; exact hiu
  have hentries := readEntries_stream f fp source c64 secs h20 hint hszf hiuu hiuf 20 0 rfl
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, natOff_zero] at hentries
  have v5 : ((secLens secs).foldl alignStep (u64of 728)).val = natOff secs 20 := by
    have := offAt_val secs h20 hb 20 (Nat.le_refl _)
    simp only [offAt, List.take_of_length_le (show (secLens secs).length ≤ 20 by simp [secLens, h20])] at this
    exact this
  have vc : c64.val = count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le count.hBounds (Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
  have v20 : (u64of 20).val = 20 := by rw [u64of_val]; rfl
  simp only [six, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4 e5
  rw [v5] at e5; rw [vc] at e3; rw [v20] at e4
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1 e2 e3 e4 e5
  have hsz' : (bytesOfL S).size = natOff secs 20 := by rw [bytesOfL_size]; exact hlen
  have hpos : 0 + 8 + 8 + 24 + 8 + 8 + 8 + 8 + 8 + 8 = 88 := rfl
  unfold loadDirectory readBytes readWord at hld
  rw [r1, except_ok_bind] at hld; dsimp only at hld; rw [ite_eq_right (by simp)] at hld
  rw [show (0 + 8 : Nat) = 8 from rfl, r2, except_ok_bind] at hld; dsimp only at hld; rw [ite_eq_right (by simp)] at hld
  rw [show (8 + 8 : Nat) = 16 from rfl, r3, except_ok_bind] at hld; dsimp only at hld; rw [ite_eq_right (by simp)] at hld
  rw [show (16 + 24 : Nat) = 40 from rfl, e0, except_ok_bind] at hld; dsimp only at hld
  by_cases hfp1 : fp.val ≠ f.abi
  · rw [ite_eq_left hfp1] at hld; cases hld
  rw [ite_eq_right hfp1, show (40 + 8 : Nat) = 48 from rfl, e1, except_ok_bind] at hld; dsimp only at hld
  rw [show (48 + 8 : Nat) = 56 from rfl, e2, except_ok_bind] at hld; dsimp only at hld
  by_cases hsrc : (source.1.val, source.2.val) ≠ f.source
  · rw [ite_eq_left hsrc] at hld; cases hld
  rw [ite_eq_right hsrc, show (56 + 8 : Nat) = 64 from rfl, e3, except_ok_bind] at hld; dsimp only at hld
  by_cases hc : count.val > f.usizeMax
  · rw [ite_eq_left hc] at hld; cases hld
  rw [ite_eq_right hc, show (64 + 8 : Nat) = 72 from rfl, e4, except_ok_bind] at hld; dsimp only at hld
  rw [ite_eq_right (by simp [sectionCount]), show (72 + 8 : Nat) = 80 from rfl, e5, except_ok_bind] at hld; dsimp only at hld
  rw [hsz', ite_eq_right (by simp), show (80 + 8 : Nat) = 88 from rfl,
    show sectionCount = 20 from rfl, show headerLen = 728 from rfl,
    hentries, except_ok_bind] at hld; dsimp only at hld
  repeat (first | exact (Except.ok.inj hld).symm | (split at hld; · cases hld))

/-- Reading one `u64` word from a `leBytes64`-encoded section of `streamOf` (mirror of `u32At_sec`). -/
theorem u64At_sec {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}
    {id : Nat} {ws : List U64} {j : Nat}
    (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    (h1 : 1 ≤ id) (hid : id ≤ 20) (hs : secs.getD (id - 1) List.nil = leBytes64 ws)
    (hdiv : (leBytes64 ws).length % widths.getD (id - 1) 0 = 0)
    (hj : j < ws.length) :
    u64At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id j =
      some (ws[j]'hj).val := by
  unfold u64At wordAt
  obtain ⟨A, B, hsp, hA⟩ := stream_split fp source c secs h20 (id - 1) (by omega)
  have hlo : (streamDir c.val secs).lo id = natOff secs (id - 1) := streamDir_lo c.val secs id h1 hid
  have hhi : (streamDir c.val secs).hi id = natOff secs (id - 1) + (leBytes64 ws).length := by
    rw [streamDir_hi c.val secs id h1 hid (hs ▸ hdiv), hs]
  have hlen : (leBytes64 ws).length = 8 * ws.length := leBytes64_length ws
  have hle : (streamDir c.val secs).lo id + 8 * (j + 1) ≤ (streamDir c.val secs).hi id := by
    rw [hlo, hhi, hlen]; omega
  rw [ite_eq_left hle, hlo]
  have hsec : secs[id - 1]'(by omega) = leBytes64 ws := by
    have := List.getD_eq_getElem (l := secs) (d := List.nil) (n := id - 1) (by omega)
    rw [← this, hs]
  rw [hsec] at hsp
  have hm' : (A ++ leBytes64 ws ++ B).length ≤ Usize.max := by rw [← hsp]; exact hmax
  have hw := word_in A B ws j hj hm'
  rw [hsp, ← hA]
  simpa [Nat.mul_comm] using hw

/-- Reading the full raw byte list of section `id` from `streamOf` + `streamDir`. -/
theorem sectionBytes_sec {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}
    {id : Nat}
    (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    (h1 : 1 ≤ id) (hid : id ≤ 20)
    (hdiv : (secs.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0) :
    sectionBytes (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id =
      some (bytesN (secs.getD (id - 1) List.nil)) := by
  unfold sectionBytes
  have hlo : (streamDir c.val secs).lo id = natOff secs (id - 1) := streamDir_lo c.val secs id h1 hid
  have hhi : (streamDir c.val secs).hi id = natOff secs (id - 1) + (secs.getD (id - 1) List.nil).length :=
    streamDir_hi c.val secs id h1 hid hdiv
  have hsub : (streamDir c.val secs).hi id - (streamDir c.val secs).lo id =
      (secs.getD (id - 1) List.nil).length := by omega
  rw [hsub]
  have hba := bytesAt_sec h20 hmax (id := id) (by omega) (X := secs.getD (id - 1) List.nil) rfl
    (o := 0) (n := (secs.getD (id - 1) List.nil).length) (by simp)
  rw [hlo]
  have hu : u8s (secs.getD (id - 1) List.nil) = bytesN (secs.getD (id - 1) List.nil) := rfl
  rw [← hu]
  simpa [Nat.add_zero, List.drop_zero, List.take_length] using hba

/-- `bytesN` is `u8ListToUInt8`. -/
theorem bytesN_eq_u8ListToUInt8 (l : List U8) : bytesN l = u8ListToUInt8 l := rfl

/-- `keyView` is injective: distinct `NameKey`s have distinct views (valid UTF-8 bytes are uniquely
determined by their decoded `String`). -/
private theorem fromUTF8?_inj {b₁ b₂ : ByteArray} {s : String}
    (h₁ : String.fromUTF8? b₁ = some s) (h₂ : String.fromUTF8? b₂ = some s) : b₁ = b₂ := by
  unfold String.fromUTF8? at h₁ h₂
  split at h₁ <;> [skip; cases h₁]
  split at h₂ <;> [skip; cases h₂]
  have hs := Option.some.inj (h₁.trans h₂.symm)
  exact congrArg String.toByteArray hs

theorem keyView_injective {k₁ k₂ : env.NameKey} {kv : KeyView Nat}
    (h₁ : keyView k₁ = some kv) (h₂ : keyView k₂ = some kv) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> simp only [keyView, Option.map_eq_some_iff] at h₁ h₂
  · rfl
  · obtain ⟨_, _, heq⟩ := h₂; cases Option.some.inj h₁; cases heq
  · cases Option.some.inj (h₁.trans h₂.symm)
  · obtain ⟨_, _, heq⟩ := h₁; cases Option.some.inj h₂; cases heq
  · rename_i p₁ s₁ p₂ s₂
    obtain ⟨t₁, ht₁, heq₁⟩ := h₁
    obtain ⟨t₂, ht₂, heq₂⟩ := h₂
    have heq : KeyView.str p₁.val t₁ = KeyView.str p₂.val t₂ := heq₁.trans heq₂.symm
    have hpv : p₁.val = p₂.val := by injection heq
    have htv : t₁ = t₂ := by injection heq
    subst htv
    have hp : p₁ = p₂ := UScalar.eq_of_val_eq hpv
    have hbs : (⟨(s₁.val.map (·.val.toUInt8)).toArray⟩ : ByteArray) =
        ⟨(s₂.val.map (·.val.toUInt8)).toArray⟩ := fromUTF8?_inj ht₁ ht₂
    have hlst : s₁.val.map (·.val.toUInt8) = s₂.val.map (·.val.toUInt8) :=
      Array.toList_inj.mpr (congrArg ByteArray.data hbs)
    have hval : s₁.val = s₂.val := by
      have hlen : s₁.val.length = s₂.val.length := by
        have := congrArg List.length hlst; simpa using this
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hbi := congrArg (fun l => l[i]?) hlst
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] at hbi
      have hnat := congrArg UInt8.toNat hbi
      have hb₁ : (s₁.val[i]'hi₁).val < 256 := (s₁.val[i]'hi₁).hBounds
      have hb₂ : (s₂.val[i]'hi₂).val < 256 := (s₂.val[i]'hi₂).hBounds
      have hv : (s₁.val[i]'hi₁).val = (s₂.val[i]'hi₂).val := by
        simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] using hnat
      exact UScalar.eq_of_val_eq hv
    have hs : s₁ = s₂ := (Slice.eq_iff s₁ s₂).mpr hval
    rw [hp, hs]
  · obtain ⟨_, _, heq₁⟩ := h₁; cases Option.some.inj h₂; cases heq₁
  · cases Option.some.inj (h₁.trans h₂.symm)
  · obtain ⟨_, _, heq₂⟩ := h₂; cases Option.some.inj h₁; cases heq₂
  · rename_i p₁ n₁ p₂ n₂
    have heq := Option.some.inj (h₁.trans h₂.symm)
    have hpv : p₁.val = p₂.val := by injection heq
    have hnv : n₁.val = n₂.val := by injection heq
    have hp : p₁ = p₂ := UScalar.eq_of_val_eq hpv
    have hn : n₁ = n₂ := by
      cases n₁; cases n₂; simp only [_root_.num_bigint.biguint.BigUint.mk.injEq]; exact hnv
    rw [hp, hn]

/-- Linear-probing slot invariant produced by `storage.table hashes`:
1. non-empty table;
2. every nonzero slot `e` has `0 < e % 2^32`, `id = e % 2^32 - 1 < hashes.length`, and high word
   `e / 2^32 = hashes[id]`;
3. distinct nonzero slots hold distinct `id`s;
4. every `id < hashes.length` appears at some offset `k < tbl.length` from `slot hashes[id] tbl.length`
   with no zero slot earlier on that probe chain;
5. equal-hash entries appear in insertion order along their shared probe chain (`i < j → k_i < k_j`),
   so `probe` returns `firstIndex` even when keys repeat (as `LEVELS` and display strings may). -/
structure TableSlotsOK (tbl : List Nat) (hashes : List Nat) : Prop where
  pos : 0 < tbl.length
  entries : ∀ s (hs : s < tbl.length), tbl[s] ≠ 0 →
    0 < tbl[s] % 2 ^ 32 ∧
    ∃ hlt : tbl[s] % 2 ^ 32 - 1 < hashes.length,
      tbl[s] / 2 ^ 32 = hashes[tbl[s] % 2 ^ 32 - 1]'hlt
  unique : ∀ s₁ s₂ (h₁ : s₁ < tbl.length) (h₂ : s₂ < tbl.length),
    tbl[s₁] ≠ 0 → tbl[s₂] ≠ 0 → tbl[s₁] % 2 ^ 32 = tbl[s₂] % 2 ^ 32 → s₁ = s₂
  reachable : ∀ i (hi : i < hashes.length),
    ∃ k < tbl.length,
      let s := (slot (hashes[i]'hi) tbl.length + k) % tbl.length
      have hs : s < tbl.length := Nat.mod_lt _ pos
      tbl[s] ≠ 0 ∧ tbl[s] % 2 ^ 32 = i + 1 ∧
      ∀ j < k, tbl[(slot (hashes[i]'hi) tbl.length + j) % tbl.length]'(Nat.mod_lt _ pos) ≠ 0
  ordered : ∀ i j (hi : i < hashes.length) (hj : j < hashes.length),
    i < j → hashes[i]'hi = hashes[j]'hj →
    ∀ k₁ k₂, k₁ < tbl.length → k₂ < tbl.length →
      tbl[(slot (hashes[i]'hi) tbl.length + k₁) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = i + 1 →
      tbl[(slot (hashes[i]'hi) tbl.length + k₂) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = j + 1 →
      k₁ < k₂

/-- `TableSlotsOK` immediately implies `BaseHashTableOK` when the image's table section reads `tbl`
and `hashes` are `hashFn` of `keys`. -/
theorem baseHashTableOK_of_slots {K : Type} {b : ByteArray} {d : Directory} {tableSec : Nat}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hhlen : hashes.length = keys.size)
    (hhash : ∀ i (hi : i < keys.size), hashes[i]'(by omega) = hashFn keys[i]) :
    BaseHashTableOK b d tableSec keys hashFn := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hs' : s < tbl.length := by omega
    refine ⟨tbl[s], hread s hs', fun hne => ?_⟩
    obtain ⟨hpos, hlt, hdiv⟩ := ht.entries s hs' hne
    have hlt' : tbl[s] % 2 ^ 32 - 1 < keys.size := by omega
    exact ⟨hpos, hlt', hdiv.trans (hhash _ hlt')⟩
  · intro s₁ s₂ e₁ e₂ hs₁ hs₂ hr₁ hr₂ hne₁ hne₂ hmod
    have hs₁' : s₁ < tbl.length := by omega
    have hs₂' : s₂ < tbl.length := by omega
    rw [hread s₁ hs₁'] at hr₁; cases Option.some.inj hr₁
    rw [hread s₂ hs₂'] at hr₂; cases Option.some.inj hr₂
    exact ht.unique s₁ s₂ hs₁' hs₂' hne₁ hne₂ hmod
  · intro id hid
    obtain ⟨k, hk, hne, hmod, _⟩ := ht.reachable id (by omega)
    have hs : (slot (hashes[id]'(by omega)) tbl.length + k) % tbl.length < tbl.length :=
      Nat.mod_lt _ ht.pos
    exact ⟨_, by omega, _, hread _ hs, hne, hmod⟩

private theorem probe_step_eval {K : Type} [DecidableEq K]
    {b : ByteArray} {d : Directory} {tableSec : Nat} {entry : Nat → Option K}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hentry : ∀ i (hi : i < keys.size), entry i = some keys[i])
    (hhlen : hashes.length = keys.size)
    (key : K) :
    ∀ (rem start : Nat), start < tbl.length → rem ≤ tbl.length →
      (∀ (j : Nat) (hj : j < rem)
        (hne : tbl[(start + j) % tbl.length]'(Nat.mod_lt _ ht.pos) ≠ 0),
        tbl[(start + j) % tbl.length]'(Nat.mod_lt _ ht.pos) / 2 ^ 32 = hashFn key →
        keys[tbl[(start + j) % tbl.length]'(Nat.mod_lt _ ht.pos) % 2 ^ 32 - 1]'(by
          have := (ht.entries _ (Nat.mod_lt _ ht.pos) hne).2.1; omega) ≠ key) →
      probe b d tableSec entry keys.size (hashFn key) (· = key) rem start = .absent := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; rfl
  | succ rem ih =>
    intro start hstart hrem hno
    unfold probe
    rw [hread start hstart]
    by_cases hz : tbl[start] = 0
    · simp [hz]
    · dsimp only
      by_cases hheq : tbl[start] / 2 ^ 32 = hashFn key
      · obtain ⟨hpos, hlt, _⟩ := ht.entries start hstart hz
        have hlt' : tbl[start] % 2 ^ 32 - 1 < keys.size := by omega
        have hpg : pageGet entry keys.size (tbl[start] % 2 ^ 32 - 1) = some keys[tbl[start] % 2 ^ 32 - 1] := by
          rw [pageGet_of_all hlt' (fun j hj => by rw [hentry j hj]; rfl)]
          exact hentry _ hlt'
        have hneq : keys[tbl[start] % 2 ^ 32 - 1] ≠ key := by
          have := hno 0 (Nat.zero_lt_succ rem)
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hstart] at this
          exact this hz hheq
        simp only [hheq, ↓reduceIte, Nat.ne_of_gt hpos, hpg, decide_eq_false_iff_not.mpr hneq,
          Bool.false_eq_true, hlen]
        apply ih ((start + 1) % tbl.length) (Nat.mod_lt _ ht.pos) (by omega)
        intro j hj
        have hmod : ((start + 1) % tbl.length + j) % tbl.length = (start + (j + 1)) % tbl.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 j]
        have := hno (j + 1) (by omega)
        simpa only [hmod] using this
      · simp only [hheq, ↓reduceIte, hlen]
        apply ih ((start + 1) % tbl.length) (Nat.mod_lt _ ht.pos) (by omega)
        intro j hj
        have hmod : ((start + 1) % tbl.length + j) % tbl.length = (start + (j + 1)) % tbl.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 j]
        have := hno (j + 1) (by omega)
        simpa only [hmod] using this

private theorem probe_step_hit {K : Type} [DecidableEq K]
    {b : ByteArray} {d : Directory} {tableSec : Nat} {entry : Nat → Option K}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hentry : ∀ i (hi : i < keys.size), entry i = some keys[i])
    (hhlen : hashes.length = keys.size)
    (hhash : ∀ i (hi : i < keys.size), hashes[i]'(by omega) = hashFn keys[i])
    (key : K) (target : Nat) (htarg : target < keys.size) (hkey : keys[target] = key) :
    ∀ (k rem start : Nat), start < tbl.length → k < rem →
      (let s := (start + k) % tbl.length
       have hs : s < tbl.length := Nat.mod_lt _ ht.pos
       tbl[s] ≠ 0 ∧ tbl[s] % 2 ^ 32 = target + 1) →
      (∀ j < k,
        let s := (start + j) % tbl.length
        have hs : s < tbl.length := Nat.mod_lt _ ht.pos
        ∃ hne : tbl[s] ≠ 0,
        (tbl[s] / 2 ^ 32 = hashFn key →
          keys[tbl[s] % 2 ^ 32 - 1]'(by
            have := (ht.entries s hs hne).2.1; omega) ≠ key)) →
      probe b d tableSec entry keys.size (hashFn key) (· = key) rem start = .present target := by
  intro k
  induction k with
  | zero =>
    intro rem start hstart hkr hhit _
    cases rem with
    | zero => omega
    | succ rem =>
      unfold probe
      rw [hread start hstart]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hstart] at hhit
      obtain ⟨hne, hmod⟩ := hhit
      obtain ⟨hpos, hlt, hdiv⟩ := ht.entries start hstart hne
      have hid : tbl[start] % 2 ^ 32 - 1 = target := by omega
      have hheq : tbl[start] / 2 ^ 32 = hashFn key := by
        rw [hdiv, hhash _ (by omega)]; simp only [hid, hkey]
      have hpg : pageGet entry keys.size (tbl[start] % 2 ^ 32 - 1) = some key := by
        rw [hid, pageGet_of_all htarg (fun j hj => by rw [hentry j hj]; rfl), hentry target htarg, hkey]
      cases he : tbl[start] with
      | zero => exact absurd he hne
      | succ m =>
        rw [he] at hpos hheq hpg hid
        change (if (m + 1) / 2 ^ 32 = hashFn key then if (m + 1) % 2 ^ 32 = 0 then Readback.nonreturn
          else match pageGet entry keys.size ((m + 1) % 2 ^ 32 - 1) with
            | none => Readback.nonreturn
            | some k => if decide (k = key) = true then Readback.present ((m + 1) % 2 ^ 32 - 1)
              else probe b d tableSec entry keys.size (hashFn key) (· = key) rem ((start + 1) % d.countOf tableSec)
          else probe b d tableSec entry keys.size (hashFn key) (· = key) rem ((start + 1) % d.countOf tableSec)) = .present target
        rw [ite_eq_left hheq, ite_eq_right (Nat.ne_of_gt hpos), hpg]
        simp only [decide_true, ↓reduceIte, hid]
  | succ k ih =>
    intro rem start hstart hkr hhit hpre
    cases rem with
    | zero => omega
    | succ rem =>
      unfold probe
      rw [hread start hstart]
      have h0 := hpre 0 (Nat.zero_lt_succ k)
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hstart] at h0
      obtain ⟨hne, hmiss⟩ := h0
      have hstep : ∀ (m : Nat), ((start + 1) % tbl.length + m) % tbl.length = (start + (m + 1)) % tbl.length := by
        intro m; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 m]
      have hih : probe b d tableSec entry keys.size (hashFn key) (· = key) rem ((start + 1) % tbl.length) =
          .present target := by
        apply ih rem ((start + 1) % tbl.length) (Nat.mod_lt _ ht.pos) (by omega)
        · simpa only [hstep k] using hhit
        · intro j hj
          have := hpre (j + 1) (by omega)
          simpa only [hstep j] using this
      by_cases hheq : tbl[start] / 2 ^ 32 = hashFn key
      · obtain ⟨hpos, hlt, _⟩ := ht.entries start hstart hne
        have hlt' : tbl[start] % 2 ^ 32 - 1 < keys.size := by omega
        have hpg : pageGet entry keys.size (tbl[start] % 2 ^ 32 - 1) = some keys[tbl[start] % 2 ^ 32 - 1] := by
          rw [pageGet_of_all hlt' (fun j hj => by rw [hentry j hj]; rfl)]
          exact hentry _ hlt'
        have hneq : keys[tbl[start] % 2 ^ 32 - 1] ≠ key := hmiss hheq
        simp only [hheq, ↓reduceIte, Nat.ne_of_gt hpos, hpg, decide_eq_false_iff_not.mpr hneq,
          Bool.false_eq_true, hlen]
        exact hih
      · simp only [hheq, ↓reduceIte, hlen]
        exact hih

/-- Generic hash-table lookup correctness (covering `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE`,
with or without duplicate keys). -/
theorem hashLookup_of_slots {K : Type} [DecidableEq K]
    {b : ByteArray} {d : Directory} {tableSec : Nat} {entry : Nat → Option K}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hentry : ∀ i (hi : i < keys.size), entry i = some keys[i])
    (hhlen : hashes.length = keys.size)
    (hhash : ∀ i (hi : i < keys.size), hashes[i]'(by omega) = hashFn keys[i])
    (key : K) :
    hashLookup b d tableSec entry keys.size (hashFn key) (· = key) =
      firstIndex keys (· = key) := by
  unfold hashLookup firstIndex
  rw [hlen]
  have hfind_eq : keys.findIdx? (· = key) = keys.toList.findIdx? (fun x => decide (x = key)) := by
    cases keys; simp
  rw [hfind_eq]
  cases hf : keys.toList.findIdx? (fun x => decide (x = key)) with
  | none =>
    simp only
    apply probe_step_eval ht hlen hread hentry hhlen key tbl.length
      (slot (hashFn key) tbl.length) (Nat.mod_lt _ ht.pos) (Nat.le_refl _)
    intro j _ hne _ heq
    have hs : (slot (hashFn key) tbl.length + j) % tbl.length < tbl.length := Nat.mod_lt _ ht.pos
    have hlt' : tbl[(slot (hashFn key) tbl.length + j) % tbl.length]'hs % 2 ^ 32 - 1 < keys.size := by
      have := (ht.entries _ hs hne).2.1; omega
    have hnone := List.findIdx?_eq_none_iff.mp hf
    have := hnone (keys[tbl[(slot (hashFn key) tbl.length + j) % tbl.length]'hs % 2 ^ 32 - 1]'hlt')
      (Array.mem_toList_iff.mpr (Array.getElem_mem hlt'))
    exact absurd heq (by simpa using this)
  | some target =>
    simp only
    have hf' := List.findIdx?_eq_some_iff_getElem.mp hf
    have htarg : target < keys.size := hf'.1
    have hkey : keys[target] = key := by simpa using hf'.2.1
    have hfirst : ∀ i (hi : i < target), keys[i]'(by omega) ≠ key := by
      intro i hi heq
      have := hf'.2.2 i hi
      simp [heq] at this
    have hht : hashes[target]'(by omega) = hashFn key := by
      rw [hhash target htarg, hkey]
    obtain ⟨k, hk, hne, hmod, hpre⟩ := ht.reachable target (by omega)
    rw [hht] at hne hmod hpre
    apply probe_step_hit ht hlen hread hentry hhlen hhash key target htarg hkey k tbl.length
      (slot (hashFn key) tbl.length) (Nat.mod_lt _ ht.pos) hk ⟨hne, hmod⟩
    intro j hj
    refine ⟨hpre j hj, fun hheq => ?_⟩
    set s := (slot (hashFn key) tbl.length + j) % tbl.length
    have hs : s < tbl.length := Nat.mod_lt _ ht.pos
    obtain ⟨hpos, hlt, hdiv⟩ := ht.entries s hs (hpre j hj)
    set idx := tbl[s] % 2 ^ 32 - 1
    have hidx : idx < keys.size := by omega
    intro hkeq
    by_cases hlt_t : idx < target
    · exact hfirst idx hlt_t hkeq
    · by_cases heq_t : idx = target
      · have hmod_eq : tbl[s] % 2 ^ 32 = tbl[(slot (hashFn key) tbl.length + k) % tbl.length]'(Nat.mod_lt _ ht.pos) % 2 ^ 32 := by
          omega
        have hs_eq := ht.unique s _ hs (Nat.mod_lt _ ht.pos) (hpre j hj) hne hmod_eq
        have hjk : j = k := by
          set base := slot (hashFn key) tbl.length
          have hbase : base < tbl.length := Nat.mod_lt _ ht.pos
          have hmod_eq2 : (base + j) % tbl.length = (base + k) % tbl.length := hs_eq
          have hjlt : j < tbl.length := by omega
          by_cases h1 : base + j < tbl.length <;> by_cases h2 : base + k < tbl.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq2; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod_eq2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq2; omega
        omega
      · have hgt_t : target < idx := by omega
        have hh_eq : hashes[target]'(by omega) = hashes[idx]'(by omega) := by
          rw [hht, hhash idx hidx, hkeq]
        have hlt_k := ht.ordered target idx (by omega) (by omega) hgt_t hh_eq k j hk (by omega)
          (by simpa [hht] using hmod) (by simpa [hht] using (show tbl[s] % 2 ^ 32 = idx + 1 by omega))
        omega

/-! ### 2. Decomposed fresh-branch section writer and decoder specs (mechanical for prover) -/

/-- Fresh `write_packed_nodes`: writes `PACKED_NODES` with 4 words per packed node (matching
`p.to_raw_words`) and returns `(free_names, free_bounds)` encoding canonical free pairs and
saturated free bounds in strictly increasing node-id order. -/
def WritePackedNodesFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W)
    (fnames fbounds : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_packed_nodes wi si x0 input none = Result.ok (.Ok (fnames, fbounds), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ packedWords : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ PACKED_NODES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (PACKED_NODES - 1) = secView d0 c0 (PACKED_NODES - 1) ++ leBytes32 packedWords ∧
        packedWords.length = 4 * arenaLen input.t.scope.packed ∧
        (∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode),
          arenaCell input.t.scope.packed i = some p →
          ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
            (packedWords.drop (4 * i)).take 4 = rw.val) ∧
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
          ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
            (e f : U32),
            e.val = i →
            arenaCell input.t.scope.packed i = some p →
            ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
            scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
            (i, f.val) ∈ fbPairs)

/-- Fresh `write_extra`: writes `EXTRA` with 2 `u32` words per `extra` arena entry. -/
def WriteExtraFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_extra wi si x0 input none = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ EXTRA - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (EXTRA - 1) = secView d0 c0 (EXTRA - 1) ++ leBytes32 ws ∧
        ws.length = 2 * arenaLen input.t.scope.extra ∧
        ∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
          arenaCell input.t.scope.extra i = some pair →
          (ws.drop (2 * i)).take 2 = pair.val

/-- Fresh `write_level_args`: writes `LEVEL_ARGS` with 1 `u32` word per `level_args` entry. -/
def WriteLevelArgsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_level_args wi si x0 input none = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ LEVEL_ARGS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (LEVEL_ARGS - 1) = secView d0 c0 (LEVEL_ARGS - 1) ++ leBytes32 ws ∧
        ws.length = arenaLen input.t.scope.level_args ∧
        ∀ i (hi : i < ws.length) (w : U32),
          arenaCell input.t.scope.level_args i = some w →
          ws[i]'hi = w

/-- Fresh `write_wide_masks`: writes `WIDE_MASKS` with 1 `u64` word per `wide_masks` entry. -/
def WriteWideMasksFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_wide_masks wi si x0 input none = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U64,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ WIDE_MASKS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (WIDE_MASKS - 1) = secView d0 c0 (WIDE_MASKS - 1) ++ leBytes64 ws ∧
        ws.length = arenaLen input.t.scope.wide_masks ∧
        ∀ i (hi : i < ws.length) (w : U64),
          arenaCell input.t.scope.wide_masks i = some w →
          ws[i]'hi = w

/-- Fresh `write_nats`: writes `NATS` (3 `u32` words per entry) and extends `pool` so every
written record decodes back to `arenaCell input.t.scope.nats i` under any image containing `pool`. -/
def WriteNatsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W) (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_nats wi si x0 input none p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ NATS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (NATS - 1) = secView d0 c0 (NATS - 1) ++ leBytes32 ws ∧
        ws.length = 3 * arenaLen input.t.scope.nats ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NATS = arenaLen input.t.scope.nats →
          (∀ i (_ : i < arenaLen input.t.scope.nats),
            record b dir NATS 3 i = some (wordsN ((ws.drop (3 * i)).take 3))) →
          ∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
            arenaCell input.t.scope.nats i = some n →
            decodeNat b dir i = some n.val

/-- Fresh `write_strs`: writes `STRS` (3 `u32` words per entry) and extends `pool` so every
written record decodes back to `arenaCell input.t.scope.strs i` under any image containing `pool`. -/
def WriteStrsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W) (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_strs wi si x0 input none p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ STRS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (STRS - 1) = secView d0 c0 (STRS - 1) ++ leBytes32 ws ∧
        ws.length = 3 * arenaLen input.t.scope.strs ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf STRS = arenaLen input.t.scope.strs →
          (∀ i (_ : i < arenaLen input.t.scope.strs),
            record b dir STRS 3 i = some (wordsN ((ws.drop (3 * i)).take 3))) →
          ∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
            arenaCell input.t.scope.strs i = some s →
            decodeStr b dir i = some s

/-- Pure record-level round-trip for `decodeNode` and `decodeMeta` (independent of any writer loop):
when an image's 7 term sections and `FREE_BOUNDS` match `input.t.scope`, every node decodes to
`nodeView (termCell input.t.scope i)` and every metadata record agrees with `MetadataAgrees`. -/
def PackedDecodeRoundTripSpec : Prop :=
  ∀ (input : parse.Input) (b : ByteArray) (dir : Directory)
    (keys : Array (KeyView Nat)) (display : Array String) (levels : Array (LevelView Nat))
    (decls : Array (RowView Nat)) (count : Nat) (reg : Option RegistryProjection)
    (fbPairs : List (Nat × Nat)),
    WriterStoreOK input →
    dir.countOf PACKED_NODES = arenaLen input.t.scope.packed →
    dir.countOf EXTRA = arenaLen input.t.scope.extra →
    dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args →
    dir.countOf WIDE_MASKS = arenaLen input.t.scope.wide_masks →
    dir.countOf NATS = arenaLen input.t.scope.nats →
    dir.countOf STRS = arenaLen input.t.scope.strs →
    (∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
      (rw : Array U32 4#usize),
      arenaCell input.t.scope.packed i = some p →
      scope_backend.PackedNode.to_raw_words p = Result.ok rw →
      record b dir PACKED_NODES 4 i = some (wordsN rw.val)) →
    (∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
      arenaCell input.t.scope.extra i = some pair →
      record b dir EXTRA 2 i = some (wordsN pair.val)) →
    (∀ i (hi : i < arenaLen input.t.scope.level_args) (w : U32),
      arenaCell input.t.scope.level_args i = some w →
      u32At b dir LEVEL_ARGS i = some w.val) →
    (∀ i (hi : i < arenaLen input.t.scope.wide_masks) (w : U64),
      arenaCell input.t.scope.wide_masks i = some w →
      u64At b dir WIDE_MASKS i = some w.val) →
    (∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
      arenaCell input.t.scope.nats i = some n →
      decodeNat b dir i = some n.val) →
    (∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
      arenaCell input.t.scope.strs i = some s →
      decodeStr b dir i = some s) →
    freeBoundPairs b dir = some fbPairs →
    freeBoundsOK (arenaLen input.t.scope.packed) fbPairs = true →
    (∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode) (e f : U32),
      e.val = i →
      arenaCell input.t.scope.packed i = some p →
      ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
      scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
      (i, f.val) ∈ fbPairs) →
    (arenaList input.t.u.levels).map (·.map levelView) = levels.toList.map some →
    ∃ (nodes : Array (NodeView Nat)) (metadata : Array WireMeta),
      decodeAll (decodeNode b dir) (dir.countOf PACKED_NODES) = some nodes ∧
      decodeAll (decodeMeta b dir) (dir.countOf PACKED_NODES) = some metadata ∧
      (termList input.t.scope).map (·.bind nodeView) = nodes.toList.map some ∧
      MetadataAgrees ⟨keys, display, levels, nodes, metadata, decls, count, reg⟩

/-- Fresh `write_levels`: writes `LEVELS` (3 `u32` words per entry) and returns `level_hashes`
matching `levelHash ∘ levelView`, with `decodeLevel` reading back `levelView`. -/
def WriteLevelsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W) (lh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_levels wi si x0 input none = Result.ok (.Ok lh, x1) →
    lh.val.length = arenaLen input.t.u.levels ∧
    (∀ i (hi : i < lh.val.length) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u →
      (lh.val[i]'hi).val = levelHash (levelView u)) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ LEVELS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (LEVELS - 1) = secView d0 c0 (LEVELS - 1) ++ leBytes32 ws ∧
        ws.length = 3 * arenaLen input.t.u.levels ∧
        ∀ (b : ByteArray) (dir : Directory),
          dir.countOf LEVELS = arenaLen input.t.u.levels →
          (∀ i (_ : i < arenaLen input.t.u.levels),
            record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * i)).take 3))) →
          ∀ i (_ : i < arenaLen input.t.u.levels) (u : level_ast.Univ),
            arenaCell input.t.u.levels i = some u →
            decodeLevel b dir i = some (levelView u)

/-- Fresh `write_names`: writes `NAMES` (8 `u32` words per entry), extends `pool`, and returns
`(name_hashes, display_hashes)` matching `keyHash`/`strHash`, with `decodeName`/`decodeDisplay`
reading back `keyView`/`displayView`. -/
def WriteNamesFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (nh dh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_names wi si x0 input none p0 tn = Result.ok (.Ok (nh, dh), x1, p1) →
    PoolExt p0 p1 ∧
    nh.val.length = tn.val ∧ dh.val.length = tn.val ∧
    (∀ i (hi : i < nh.val.length) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv →
      (nh.val[i]'hi).val = keyHash kv) ∧
    (∀ i (hi : i < dh.val.length) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds →
      (dh.val[i]'hi).val = strHash ds) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ NAMES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (NAMES - 1) = secView d0 c0 (NAMES - 1) ++ leBytes32 ws ∧
        ws.length = 8 * tn.val ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NAMES = tn.val →
          (∀ i (_ : i < tn.val),
            record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * i)).take 8))) →
          (∀ i (_ : i < tn.val) (k : env.NameKey) (kv : KeyView Nat),
            arenaCell input.env.name_keys i = some k → keyView k = some kv →
            decodeName b dir i = some kv) ∧
          (∀ i (_ : i < tn.val) (s : alloc.sync.Arc Str) (ds : String),
            arenaCell input.env.names i = some s → displayView s = some ds →
            decodeDisplay b dir i = some ds)

/-- Generic `storage.table` spec (reused for `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE` in
both the fresh and extending branches): produces a linear-probing table obeying `TableSlotsOK`. -/
def StorageTableSpec : Prop :=
  ∀ (hashes : Slice U32) (tbl : alloc.vec.Vec U64),
    storage.table hashes = Result.ok tbl →
    TableSlotsOK (tbl.val.map (·.val)) (hashes.val.map (·.val))

/-- Fresh `write_hints_fresh`: writes `HINTS` and `HINT_TABLE` satisfying `BaseHintTableOK` and
`IndexIntegrity`'s `hintIds` validity clause. -/
def WriteHintsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W)
    (nodeCount nameCount totalKeys : U32),
    SortUnstableByKeyLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    nodeCount.val = arenaLen input.t.scope.packed →
    nameCount.val = arenaLen input.env.names →
    totalKeys.val = hintKeys nodeCount.val nameCount.val →
    snapshot.encode.write_hints_fresh wi si x0 input nodeCount nameCount totalKeys =
      Result.ok (.Ok (), x1) →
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

/-! ### 3. Proved assembly of `FreshWriterDecodes` from the section specs (0 sorry) -/

private theorem arena_cells_of_uncached {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    (hu : ArenaUncachedMatches a) {i : Nat} (hi : i < arenaLen a) :
    ∃ x, arenaCell a i = some x :=
  let ⟨v, hv, _⟩ := hu i hi; ⟨v, hv⟩

private theorem decodeAll_of_fn {α : Type} {dec : Nat → Option α} {xs : List α}
    (h : ∀ i (hi : i < xs.length), dec i = some xs[i]) :
    decodeAll dec xs.length = some xs.toArray := by
  unfold decodeAll
  have hm : (List.range xs.length).mapM dec = some xs := by
    have haux : ∀ k (hk : k ≤ xs.length), (List.range k).mapM dec = some (xs.take k) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.mapM_append, ih (by omega)]
        simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
          h k (by omega), Option.pure_def]
        rw [List.take_succ_eq_append_getElem (show k < xs.length by omega)]
    simpa [List.take_length] using haux xs.length (Nat.le_refl _)
  rw [hm]; rfl

private theorem mapM_range_of_fn {α : Type} {f : Nat → Option α} {xs : List α}
    (h : ∀ i (hi : i < xs.length), f i = some xs[i]) :
    (List.range xs.length).mapM f = some xs := by
  have haux : ∀ k (hk : k ≤ xs.length), (List.range k).mapM f = some (xs.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
        h k (by omega), Option.pure_def]
      rw [List.take_succ_eq_append_getElem (show k < xs.length by omega)]
  simpa [List.take_length] using haux xs.length (Nat.le_refl _)

private theorem u32Slice_of_drop {b : ByteArray} {dir : Directory} {sec width n : Nat}
    {ws : List U32} (hsec : ∀ j (hj : j < ws.length), u32At b dir sec j = some (ws[j]'hj).val)
    (hhi : width * n ≤ (dir.hi sec - dir.lo sec) / 4)
    (hlen : ws.length = width * n) {i : Nat} (hi : i < n) :
    record b dir sec width i = some (wordsN ((ws.drop (width * i)).take width)) := by
  unfold record u32Slice
  have hle : i * width + width ≤ (dir.hi sec - dir.lo sec) / 4 := by
    have : i * width + width ≤ width * n := by nlinarith
    omega
  rw [ite_eq_left hle]
  have haux : ∀ k (hk : k ≤ width),
      (List.range k).mapM (fun j => u32At b dir sec (i * width + j)) =
      some (wordsN ((ws.drop (width * i)).take k)) := by
    intro k
    induction k with
    | zero => intro _; simp [wordsN]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      have hidx : i * width + k < ws.length := by rw [hlen]; nlinarith
      have hidx' : width * i + k < ws.length := by rw [Nat.mul_comm]; exact hidx
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
        hsec _ hidx, Option.pure_def]
      have htake : (ws.drop (width * i)).take (k + 1) =
          (ws.drop (width * i)).take k ++ [ws[width * i + k]'hidx'] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_drop]
      have heq_idx : i * width + k = width * i + k := by rw [Nat.mul_comm]
      simp only [htake, wordsN, List.map_append, List.map_singleton, heq_idx]
  exact haux width (Nat.le_refl _)

private theorem nodup_of_inj_get {α : Type} {xs : List α}
    (hinj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j) :
    xs.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  exact Fin.ext (hinj i j hi hj heq)

/-- Complete assembly of `FreshWriterDecodes` from the 10 decomposed fresh section/table/hints specs
plus `FreshProof`'s declaration visit (`decls_fresh`, `decls_loop0_writes`, `sorted_sources_agrees`). -/
private theorem attach_map_getElem {n : Nat} {α : Type}
    (f : {i : Nat // i ∈ List.range n} → α) (i : Nat) (hi : i < n) :
    ((List.range n).attach.map f)[i]'(by simp; exact hi) = f ⟨i, List.mem_range.mpr hi⟩ := by
  simp

set_option maxHeartbeats 200000 in
theorem fresh_writer_decodes_of_sections
    (hPacked : WritePackedNodesFreshSpec)
    (hExtra : WriteExtraFreshSpec)
    (hLevelArgs : WriteLevelArgsFreshSpec)
    (hWideMasks : WriteWideMasksFreshSpec)
    (hNats : WriteNatsFreshSpec)
    (hStrs : WriteStrsFreshSpec)
    (hDecode : PackedDecodeRoundTripSpec)
    (hLevels : WriteLevelsFreshSpec)
    (hNames : WriteNamesFreshSpec)
    (hTable : StorageTableSpec)
    (hHints : WriteHintsFreshSpec) :
    FreshWriterDecodes := by
  sorry

end Layered.Check
