import Layered.Check.WriterDecodes
import LeapRefinement.Image.FreshProof
import LeapRefinement.Image.StreamRead

/-!
# Fresh-Branch Section Decomposition for Row 16 (`WriterDecodes`)

Decomposes `FreshWriterDecodes` (`Layered.Check.WriterDecodes`) into mechanical per-section
writer specs, a single linear-probing hash-table spec (`StorageTableSpec`), a fresh hints spec
(`WriteHintsFreshSpec`), and a pure packed-node decoder round-trip spec (`PackedDecodeRoundTripSpec`),
and proves the complete assembly (`fresh_writer_decodes_of_sections`).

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


theorem writePackedNodesFreshSpec : WritePackedNodesFreshSpec := by
  sorry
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


/-! ### 2a. Shared loop helpers for fresh and extending section writers -/

theorem arena_len_eq {T : Type} {a : verified_arena.Arena T} {n : Usize}
    (hlen : verified_arena.Arena.len a = Result.ok n) (hbd : arenaLen a ≤ Usize.max) :
    n.val = arenaLen a := by
  unfold verified_arena.Arena.len storage.Base.impl.len at hlen
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hlen
  cases Result.ok_injective hlen
  unfold arenaLen at hbd ⊢
  rw [Usize.wrapping_add_val_eq]
  have hlt : a.base.len.val + a.tail.val.length < 2 ^ UScalarTy.Usize.numBits := by
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
      have : 0 < 2 ^ System.Platform.numBits := by positivity
      omega
    omega
  have htl : (alloc.vec.Vec.len a.tail).val = a.tail.val.length := rfl
  rw [htl, UScalar.size_def, Nat.mod_eq_of_lt hlt]

theorem u32_max_le_usize_max : U32.max ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [U32.max, Usize.max, U32.numBits, Usize.numBits, UScalarTy.numBits, h]

theorem arena_uncached_eq {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T}
    (hu : ArenaUncachedMatches a) {iu : Usize} {er : storage.producer.EntryRef T} {v : T}
    (hlt : iu.val < arenaLen a)
    (hg : storage.producer.Arena.get_uncached Leap.EndStatement.ArenaRecord.record a iu = Result.ok er)
    (hr : storage.producer.EntryRef.as_ref er = Result.ok v) :
    arenaCell a iu.val = some v := by
  obtain ⟨v0, hcell, hunc⟩ := hu iu.val hlt
  obtain ⟨er0, hg0, hr0⟩ := hunc iu rfl
  have her : er0 = er := Result.ok_injective (hg0.symm.trans hg)
  subst her
  have hv : v0 = v := Result.ok_injective (hr0.symm.trans hr)
  subst hv
  exact hcell

theorem range_next_usize {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

theorem writer_u32s_view {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x0 x1 : flat.writer.Writer W}
    {sec : Usize} {words : Slice U32} {d0 : List (List U8)} {c0 : List U8}
    (hx : WriterAt abs x0 d0 c0)
    (h : flat.writer.Writer.u32s wi si x0 sec words = Result.ok (.Ok (), x1)) :
    ∃ d1 c1, WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
      (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
      secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ leBytes32 words.val := by
  obtain ⟨hge, -, hx1⟩ := writer_u32s hs hx h
  refine ⟨_, _, hx1, openAt_length_ge, fun j hj => ?_, ?_⟩
  · rw [secView_put hge, ite_eq_right hj]
  · rw [secView_put hge, ite_eq_left rfl]

theorem writer_u64s_view {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x0 x1 : flat.writer.Writer W}
    {sec : Usize} {words : Slice U64} {d0 : List (List U8)} {c0 : List U8}
    (hx : WriterAt abs x0 d0 c0)
    (h : flat.writer.Writer.u64s wi si x0 sec words = Result.ok (.Ok (), x1)) :
    ∃ d1 c1, WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
      (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
      secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ leBytes64 words.val := by
  obtain ⟨hge, -, hx1⟩ := writer_u64s hs hx h
  refine ⟨_, _, hx1, openAt_length_ge, fun j hj => ?_, ?_⟩
  · rw [secView_put hge, ite_eq_right hj]
  · rw [secView_put hge, ite_eq_left rfl]

theorem leBytes32_append (a b : List U32) : leBytes32 (a ++ b) = leBytes32 a ++ leBytes32 b :=
  List.flatMap_append

theorem leBytes64_append (a b : List U64) : leBytes64 (a ++ b) = leBytes64 a ++ leBytes64 b :=
  List.flatMap_append

theorem write_extra_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (res : flat.writer.Writer W ⊕ (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.extra →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_extra_loop wi si iter x0 input = Result.ok res →
      match res with
      | .inr (r, _) => r ≠ .Ok ()
      | .inl x1 =>
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ EXTRA - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (EXTRA - 1) = secView d0 c0 (EXTRA - 1) ++ leBytes32 ws ∧
            ws.length = 2 * (iter.end.val - iter.start.val) ∧
            ∀ i (pair : Array U32 2#usize), iter.start.val ≤ i → i < iter.end.val →
              arenaCell input.t.scope.extra i = some pair →
              (ws.drop (2 * (i - iter.start.val))).take 2 = pair.val := by
  partial_induct snapshot.encode.write_extra_loop
  intro loop ih iter x0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨pair, hpair, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl x1 =>
        intro d0 c0 hx0
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.EXTRA.val = EXTRA from sec_EXTRA_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hih dmid cmid hxmid
        have hpairCell : arenaCell input.t.scope.extra iter.start.val = some pair := by
          unfold scope_backend.Storage.extra_uncached at hpair
          obtain ⟨er, hg, hr⟩ := bind_eq_ok hpair
          exact arena_uncached_eq hok.extraUncached (by omega) hg hr
        have hpLen : pair.val.length = 2 := pair.property
        refine ⟨d1, c1, pair.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
        · rw [List.length_append, hpLen, hlenRest, hst1, hend1]; omega
        · intro i pair' hge hi hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hpairCell] at hcell
            cases Option.some.inj hcell
            simp [hpLen]
          · have hge' : iter1.start.val ≤ i := by omega
            have hi' : i < iter1.end.val := by rw [hend1]; exact hi
            have hsub : 2 * (i - iter.start.val) = 2 + 2 * (i - iter1.start.val) := by omega
            have hdrop2 : (pair.val ++ wsRest).drop 2 = wsRest := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hpLen, Nat.sub_self, List.nil_append, List.drop_zero]
            rw [hsub, ← List.drop_drop, hdrop2]
            exact hcellRest i pair' hge' hi' hcell
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    intro d0 c0 hx0
    refine ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩
    intro i _ h1 h2; omega

theorem writeExtraFreshSpec : WriteExtraFreshSpec := by
  intro W wi si abs input x0 x1 hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_extra at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.extra :=
    arena_len_eq hn (Nat.le_trans hok.extraBound u32_max_le_usize_max)
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_extra_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl x2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hcell⟩ := hspec d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun i hi pair hc => by simpa using hcell i pair (Nat.zero_le _) (hnVal ▸ hi) hc⟩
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


theorem write_level_args_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (res : flat.writer.Writer W ⊕ (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.level_args →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_level_args_loop wi si iter x0 input = Result.ok res →
      match res with
      | .inr (r, _) => r ≠ .Ok ()
      | .inl x1 =>
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ LEVEL_ARGS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (LEVEL_ARGS - 1) = secView d0 c0 (LEVEL_ARGS - 1) ++ leBytes32 ws ∧
            ws.length = iter.end.val - iter.start.val ∧
            ∀ i (hi : i - iter.start.val < ws.length) (w : U32), iter.start.val ≤ i →
              arenaCell input.t.scope.level_args i = some w →
              ws[i - iter.start.val]'hi = w := by
  partial_induct snapshot.encode.write_level_args_loop
  intro loop ih iter x0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨w, hw, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl x1 =>
        intro d0 c0 hx0
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hih dmid cmid hxmid
        have hwCell : arenaCell input.t.scope.level_args iter.start.val = some w := by
          unfold scope_backend.Storage.level_args_uncached at hw
          obtain ⟨er, hg, hr⟩ := bind_eq_ok hw
          exact arena_uncached_eq hok.levelArgsUncached (by omega) hg hr
        refine ⟨d1, c1, w :: wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, show w :: wsRest = [w] ++ wsRest from rfl, leBytes32_append]
          simp [Array.to_slice, Array.make_val]
        · rw [List.length_cons, hlenRest, hst1, hend1]; omega
        · intro i hi w' hge hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hwCell] at hcell
            cases Option.some.inj hcell
            simp
          · have hsub : i - iter.start.val = (i - iter1.start.val) + 1 := by omega
            have hi' : i - iter1.start.val < wsRest.length := by rw [List.length_cons] at hi; omega
            simp only [hsub, List.getElem_cons_succ]
            exact hcellRest i hi' w' (by omega) hcell
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    intro d0 c0 hx0
    refine ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩
    intro i hi; simp at hi

theorem writeLevelArgsFreshSpec : WriteLevelArgsFreshSpec := by
  intro W wi si abs input x0 x1 hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_level_args at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.level_args :=
    arena_len_eq hn (Nat.le_trans (by have := hok.levelArgsBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max)
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_level_args_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl x2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hcell⟩ := hspec d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun i hi w hc => by simpa using hcell i (by simpa using hi) w (Nat.zero_le _) hc⟩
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


theorem write_wide_masks_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (res : flat.writer.Writer W ⊕ (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.wide_masks →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_wide_masks_loop wi si iter x0 input = Result.ok res →
      match res with
      | .inr (r, _) => r ≠ .Ok ()
      | .inl x1 =>
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U64,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ WIDE_MASKS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (WIDE_MASKS - 1) = secView d0 c0 (WIDE_MASKS - 1) ++ leBytes64 ws ∧
            ws.length = iter.end.val - iter.start.val ∧
            ∀ i (hi : i - iter.start.val < ws.length) (w : U64), iter.start.val ≤ i →
              arenaCell input.t.scope.wide_masks i = some w →
              ws[i - iter.start.val]'hi = w := by
  partial_induct snapshot.encode.write_wide_masks_loop
  intro loop ih iter x0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨w, hw, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl x1 =>
        intro d0 c0 hx0
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u64s_view hs hx0 hput
        rw [show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hih dmid cmid hxmid
        have hwCell : arenaCell input.t.scope.wide_masks iter.start.val = some w := by
          unfold scope_backend.Storage.wide_masks_uncached at hw
          obtain ⟨er, hg, hr⟩ := bind_eq_ok hw
          exact arena_uncached_eq hok.wideMasksUncached (by omega) hg hr
        refine ⟨d1, c1, w :: wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, show w :: wsRest = [w] ++ wsRest from rfl, leBytes64_append]
          simp [Array.to_slice, Array.make_val]
        · rw [List.length_cons, hlenRest, hst1, hend1]; omega
        · intro i hi w' hge hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hwCell] at hcell
            cases Option.some.inj hcell
            simp
          · have hsub : i - iter.start.val = (i - iter1.start.val) + 1 := by omega
            have hi' : i - iter1.start.val < wsRest.length := by rw [List.length_cons] at hi; omega
            simp only [hsub, List.getElem_cons_succ]
            exact hcellRest i hi' w' (by omega) hcell
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    intro d0 c0 hx0
    refine ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes64], by simp; omega, ?_⟩
    intro i hi; simp at hi

theorem writeWideMasksFreshSpec : WriteWideMasksFreshSpec := by
  intro W wi si abs input x0 x1 hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_wide_masks at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.wide_masks :=
    arena_len_eq hn (Nat.le_trans (by have := hok.wideMasksBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max)
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_wide_masks_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl x2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hcell⟩ := hspec d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun i hi w hc => by simpa using hcell i (by simpa using hi) w (Nat.zero_le _) hc⟩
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


theorem natOfBytesLE_littleEndianBytes (n : Nat) :
    natOfBytesLE (bytesN (_root_.num_bigint.biguint.BigUint.littleEndianBytes n)) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold _root_.num_bigint.biguint.BigUint.littleEndianBytes
    split
    · rename_i hlt
      simp only [bytesN, List.map_cons, List.map_nil, natOfBytesLE, Nat.mul_zero, Nat.add_zero]
      change (UInt8.ofNat (n % 256)).toNat = n
      rw [UInt8.toNat_ofNat', Nat.mod_mod]
      exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have hdiv : n / 256 < n := Nat.div_lt_self (by omega) (by decide)
      simp only [bytesN, List.map_cons, natOfBytesLE]
      rw [show (List.map (fun b : U8 => UInt8.ofNat b.val)
          (_root_.num_bigint.biguint.BigUint.littleEndianBytes (n / 256))) =
          bytesN (_root_.num_bigint.biguint.BigUint.littleEndianBytes (n / 256)) from rfl,
        ih (n / 256) hdiv]
      change (UInt8.ofNat (n % 256)).toNat + 256 * (n / 256) = n
      rw [UInt8.toNat_ofNat', Nat.mod_mod]
      omega

private theorem decodeNat_of_rec {b : ByteArray} {dir : Directory} {i lo hi len : Nat} {bs : List UInt8}
    (hrec : record b dir NATS 3 i = some [lo, hi, len])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeNat b dir i = some (natOfBytesLE bs) := by
  unfold decodeNat
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [lo, hi, len] 0 = some lo := rfl
  have h1 : idx [lo, hi, len] 1 = some hi := rfl
  have h2 : idx [lo, hi, len] 2 = some len := rfl
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, hpb, Option.bind_some]
  rfl

private theorem decodeStr_of_rec {b : ByteArray} {dir : Directory} {i lo hi len : Nat} {bs : List UInt8}
    (hrec : record b dir STRS 3 i = some [lo, hi, len])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeStr b dir i = utf8 bs := by
  unfold decodeStr
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [lo, hi, len] 0 = some lo := rfl
  have h1 : idx [lo, hi, len] 1 = some hi := rfl
  have h2 : idx [lo, hi, len] 2 = some len := rfl
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, hpb, Option.bind_some]

theorem write_nats_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (p0 : snapshot.encode.Pools)
      (res : (flat.writer.Writer W × snapshot.encode.Pools) ⊕
        (core.result.Result Unit core.io.error.Error × flat.writer.Writer W × snapshot.encode.Pools)),
      iter.end.val = arenaLen input.t.scope.nats →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_nats_loop wi si iter x0 input p0 = Result.ok res →
      match res with
      | .inr (r, _, _) => r ≠ .Ok ()
      | .inl (x1, p1) =>
        PoolExt p0 p1 ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ NATS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (NATS - 1) = secView d0 c0 (NATS - 1) ++ leBytes32 ws ∧
            ws.length = 3 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
              PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir NATS 3 i = some (wordsN ((ws.drop (3 * (i - iter.start.val))).take 3))) →
              ∀ i (nv : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
                iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.t.scope.nats i = some nv →
                decodeNat b dir i = some nv.val := by
  partial_induct snapshot.encode.write_nats_loop
  intro loop ih iter x0 p0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨natRef, hnatRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨a, ha, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨v, hv, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨recArr, pmid⟩, hpool, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid pmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl pair =>
        rcases pair with ⟨x1, p1⟩
        obtain ⟨loW, hiW, nlen, hrecVal, hoff, hnlen, hwb, hbb, hwd, hby⟩ := pools_bytes hpool
        have hpExt1 : PoolExt p0 pmid := ⟨hwb, hbb, by rw [hwd], by rw [hby]; exact List.prefix_append _ _⟩
        obtain ⟨hpExt2, hrest⟩ := hih
        have haCell : arenaCell input.t.scope.nats iter.start.val = some a := by
          unfold scope_backend.Storage.nat_uncached at hnatRef
          exact arena_uncached_eq hok.natsUncached (by omega) hnatRef ha
        have hvBytes : v.val = _root_.num_bigint.biguint.BigUint.littleEndianBytes a.val := by
          unfold _root_.num_bigint.biguint.BigUint.to_bytes_le at hv
          dsimp only at hv
          split at hv
          · cases Result.ok_injective hv
            exact Slice.from_val _ _
          · exact (fail_not_ok hv).elim
        have hrecLen : recArr.val.length = 3 := recArr.property
        refine ⟨hpExt1.trans hpExt2, fun d0 c0 hx0 => ?_⟩
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.NATS.val = NATS from sec_NATS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hrest dmid cmid hxmid
        refine ⟨d1, c1, recArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
        · rw [List.length_append, hrecLen, hlenRest, hst1, hend1]; omega
        · intro b dir Wd Bd hpr hpin hrecs i nv hge hi hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [haCell] at hcell
            cases Option.some.inj hcell
            have hrec0 := hrecs iter.start.val (Nat.le_refl _) hlt
            simp only [Nat.sub_self, Nat.mul_zero, List.drop_zero, hrecVal, List.cons_append,
              List.nil_append, List.take_succ_cons, List.take_zero, wordsN, List.map_cons,
              List.map_nil] at hrec0
            have hpinMid : PoolIn Wd Bd pmid := hpin.of_ext hpExt2
            have hpb := PoolIn.bytes hpr hpinMid loW.val hiW.val p0.bytes.val.length nlen.val
              (by rw [hbb, hoff]) (by rw [hby, List.length_append, hnlen])
            have hslice : (pmid.bytes.val.drop p0.bytes.val.length).take nlen.val = v.val := by
              have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
              rw [hby, List.drop_left, hnlen, hdv]
              exact List.take_length
            rw [hslice, hvBytes] at hpb
            rw [decodeNat_of_rec hrec0 hpb, natOfBytesLE_littleEndianBytes]
          · have hge' : iter1.start.val ≤ i := by omega
            have hi' : i < iter1.end.val := by rw [hend1]; exact hi
            refine hdecRest b dir Wd Bd hpr hpin (fun j hj1 hj2 => ?_) i nv hge' hi' hcell
            have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
            have hsub : 3 * (j - iter.start.val) = 3 + 3 * (j - iter1.start.val) := by omega
            have hdrop3 : (recArr.val ++ wsRest).drop 3 = wsRest := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hrecLen, Nat.sub_self, List.nil_append, List.drop_zero]
            rw [hsub, ← List.drop_drop, hdrop3] at hj0
            exact hj0
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨PoolExt.refl _, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ _ _ _ _ i _ h1 h2; omega

theorem writeNatsFreshSpec : WriteNatsFreshSpec := by
  intro W wi si abs input x0 x1 p0 p1 hs hok hcall
  unfold snapshot.encode.write_nats at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.nats :=
    arena_len_eq hn (Nat.le_trans hok.natsBound u32_max_le_usize_max)
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_nats_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 p0 s1 hnVal (by simp) hloop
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
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun b dir Wd Bd hpr hpin _ hrecs i hi nv hc =>
        hdec b dir Wd Bd hpr hpin (fun j _ hj => by simpa using hrecs j (hnVal ▸ hj))
          i nv (Nat.zero_le _) (hnVal ▸ hi) hc⟩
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


private theorem byteArray_toList_eq' (bs : ByteArray) : bs.toList = bs.data.toList := by
  have h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r hi ih =>
      rw [ih, List.reverse_cons, List.append_assoc]
      congr 1
      have hi' : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
      rw [List.drop_eq_getElem_cons hi']
      simp only [List.singleton_append, List.cons.injEq, and_true, Array.getElem_toList]
      exact getElem!_pos bs.data i hi
    | case2 i r hi =>
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hi), List.append_nil]
  unfold ByteArray.toList
  rw [h 0 List.nil]
  simp

theorem utf8_of_as_bytes {s : String} {bs : Slice U8}
    (h : alloc.string.String.as_bytes s = Result.ok bs) :
    utf8 (bytesN bs.val) = some s := by
  unfold alloc.string.String.as_bytes StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    have hmap : bytesN (s.toByteArray.toList.map (fun b : UInt8 =>
        U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))) =
        s.toByteArray.toList := by
      simp only [bytesN, List.map_map, Function.comp_def]
      have hid : (fun b : UInt8 => UInt8.ofNat (U8.ofNatCore b.toNat
          (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)).val) = id := by
        funext b
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        simp [UInt8.ofNat, U8.ofNatCore]
      rw [hid, List.map_id]
    unfold utf8
    rw [Slice.from_val, hmap]
    have hb : ByteArray.mk s.toByteArray.toList.toArray = s.toByteArray := by
      rw [byteArray_toList_eq']
    rw [hb]
    unfold String.fromUTF8?
    rw [dite_eq_left s.isValidUTF8]
    rfl
  · exact (fail_not_ok h).elim

theorem write_strs_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (p0 : snapshot.encode.Pools)
      (res : (flat.writer.Writer W × snapshot.encode.Pools) ⊕
        (core.result.Result Unit core.io.error.Error × flat.writer.Writer W × snapshot.encode.Pools)),
      iter.end.val = arenaLen input.t.scope.strs →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_strs_loop wi si iter x0 input p0 = Result.ok res →
      match res with
      | .inr (r, _, _) => r ≠ .Ok ()
      | .inl (x1, p1) =>
        PoolExt p0 p1 ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ STRS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (STRS - 1) = secView d0 c0 (STRS - 1) ++ leBytes32 ws ∧
            ws.length = 3 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
              PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir STRS 3 i = some (wordsN ((ws.drop (3 * (i - iter.start.val))).take 3))) →
              ∀ i (sv : alloc.sync.Arc String),
                iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.t.scope.strs i = some sv →
                decodeStr b dir i = some sv := by
  partial_induct snapshot.encode.write_strs_loop
  intro loop ih iter x0 p0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨strRef, hstrRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨a, ha, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨s1, hs1, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨recArr, pmid⟩, hpool, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid pmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl pair =>
        rcases pair with ⟨x1, p1⟩
        obtain ⟨loW, hiW, nlen, hrecVal, hoff, hnlen, hwb, hbb, hwd, hby⟩ := pools_bytes hpool
        have hpExt1 : PoolExt p0 pmid := ⟨hwb, hbb, by rw [hwd], by rw [hby]; exact List.prefix_append _ _⟩
        obtain ⟨hpExt2, hrest⟩ := hih
        have haCell : arenaCell input.t.scope.strs iter.start.val = some a := by
          unfold scope_backend.Storage.str_uncached at hstrRef
          exact arena_uncached_eq hok.strsUncached (by omega) hstrRef ha
        have hrecLen : recArr.val.length = 3 := recArr.property
        refine ⟨hpExt1.trans hpExt2, fun d0 c0 hx0 => ?_⟩
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.STRS.val = STRS from sec_STRS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hrest dmid cmid hxmid
        refine ⟨d1, c1, recArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
        · rw [List.length_append, hrecLen, hlenRest, hst1, hend1]; omega
        · intro b dir Wd Bd hpr hpin hrecs i sv hge hi hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [haCell] at hcell
            cases Option.some.inj hcell
            have hrec0 := hrecs iter.start.val (Nat.le_refl _) hlt
            simp only [Nat.sub_self, Nat.mul_zero, List.drop_zero, hrecVal, List.cons_append,
              List.nil_append, List.take_succ_cons, List.take_zero, wordsN, List.map_cons,
              List.map_nil] at hrec0
            have hpinMid : PoolIn Wd Bd pmid := hpin.of_ext hpExt2
            have hpb := PoolIn.bytes hpr hpinMid loW.val hiW.val p0.bytes.val.length nlen.val
              (by rw [hbb, hoff]) (by rw [hby, List.length_append, hnlen])
            have hslice : (pmid.bytes.val.drop p0.bytes.val.length).take nlen.val = s1.val := by
              rw [hby, List.drop_left, hnlen]
              exact List.take_length
            rw [hslice] at hpb
            rw [decodeStr_of_rec hrec0 hpb]
            simpa [alloc.sync.Arc.deref] using utf8_of_as_bytes hs1
          · have hge' : iter1.start.val ≤ i := by omega
            have hi' : i < iter1.end.val := by rw [hend1]; exact hi
            refine hdecRest b dir Wd Bd hpr hpin (fun j hj1 hj2 => ?_) i sv hge' hi' hcell
            have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
            have hsub : 3 * (j - iter.start.val) = 3 + 3 * (j - iter1.start.val) := by omega
            have hdrop3 : (recArr.val ++ wsRest).drop 3 = wsRest := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hrecLen, Nat.sub_self, List.nil_append, List.drop_zero]
            rw [hsub, ← List.drop_drop, hdrop3] at hj0
            exact hj0
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨PoolExt.refl _, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ _ _ _ _ i _ h1 h2; omega

theorem writeStrsFreshSpec : WriteStrsFreshSpec := by
  intro W wi si abs input x0 x1 p0 p1 hs hok hcall
  unfold snapshot.encode.write_strs at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.strs :=
    arena_len_eq hn (Nat.le_trans hok.strsBound u32_max_le_usize_max)
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_strs_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 p0 s1 hnVal (by simp) hloop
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
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun b dir Wd Bd hpr hpin _ hrecs i hi sv hc =>
        hdec b dir Wd Bd hpr hpin (fun j _ hj => by simpa using hrecs j (hnVal ▸ hj))
          i sv (Nat.zero_le _) (hnVal ▸ hi) hc⟩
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


theorem packedDecodeRoundTripSpec : PackedDecodeRoundTripSpec := by
  sorry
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


theorem storage_mix_image_eq (h w : U64) :
    storage.mix h w = Result.ok ⟨(Leap.Image.mix ⟨h.bv⟩ ⟨w.bv⟩).toBitVec⟩ := by
  unfold storage.mix Leap.Image.mix
  simp only [lift, Std.bind_ok]
  rfl

private theorem words_hash_loop_eq :
    ∀ (iter : core.slice.iter.Iter U32) (h : U64) (out : U64),
      storage.words_hash_loop iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ ((iter.slice.val.drop iter.i).map (·.val))).toBitVec := by
  partial_induct storage.words_hash_loop
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout]
    have hdrop : iter.slice.val.drop iter.i = (iter.slice.val[iter.i]'hlt') :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U32, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (by simpa [Slice.len] using hge))]
    rfl

theorem words_hash_image_eq {s : Slice U32} {res : U32}
    (h : storage.words_hash s = Result.ok res) :
    res.val = Leap.Image.wordsHash (s.val.map (·.val)) := by
  unfold storage.words_hash SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hbv := words_hash_loop_eq _ _ _ hloop
  change hw.bv = (Leap.Image.foldMix ⟨(0#u64 : U64).bv⟩ ((s.val.drop 0).map (·.val))).toBitVec at hbv
  rw [List.drop_zero] at hbv
  unfold Leap.Image.wordsHash Leap.Image.high
  have h0 : (⟨(0#u64 : U64).bv⟩ : UInt64) = 0 := rfl
  rw [h0] at hbv
  have hshr : (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar hw 32#i32)).val =
      (hw.bv.ushiftRight 32).toNat := by
    rw [UScalar.cast_val_eq]
    change (hw.bv.ushiftRight (32 % 64)).toNat % 2 ^ 32 = _
    rw [show hw.bv.ushiftRight (32 % 64) = hw.bv >>> 32 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hlt : hw.bv.toNat < 2 ^ 64 := hw.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)
  rw [hshr, hbv]
  rfl

theorem level_stable_hash_eq {u : level_ast.Univ} {res : U32}
    (h : level_ast.Univ.Insts.Leap_kernelStorageStableHash.stable_hash u = Result.ok res) :
    res.val = levelHash (levelView u) := by
  unfold level_ast.Univ.Insts.Leap_kernelStorageStableHash.stable_hash at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at h
  rw [words_hash_image_eq h]
  cases u <;> unfold term.level_record at ha <;> cases Result.ok_injective ha <;>
    simp [levelView, levelHash, Array.to_slice, Array.make_val, Array.repeat_val]

theorem decodeLevel_of_level_record {b : ByteArray} {dir : Directory} {i : Nat}
    {u : level_ast.Univ} {a : Array U32 3#usize}
    (ha : term.level_record u = Result.ok a)
    (hrec : record b dir LEVELS 3 i = some (wordsN a.val)) :
    decodeLevel b dir i = some (levelView u) := by
  unfold decodeLevel
  simp only [hrec, bind_pure_comp]
  cases u <;> unfold term.level_record at ha <;> cases Result.ok_injective ha <;>
    simp [levelView, wordsN, idx, Array.make_val, Array.repeat_val]

theorem write_levels_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (lh0 : alloc.vec.Vec U32)
      (res : (flat.writer.Writer W × alloc.vec.Vec U32) ⊕
        (core.result.Result (alloc.vec.Vec U32) core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.u.levels →
      iter.start.val ≤ iter.end.val →
      lh0.val.length = iter.end.val →
      snapshot.encode.write_levels_loop wi si iter x0 input lh0 = Result.ok res →
      match res with
      | .inr (r, _) => ∀ v, r ≠ .Ok v
      | .inl (x1, lh1) =>
        lh1.val.length = iter.end.val ∧
        (∀ i (_hi : i < iter.start.val), ∀ h1 h0, lh1.val[i]'h1 = lh0.val[i]'h0) ∧
        (∀ i (hi : i < lh1.val.length) (u : level_ast.Univ), iter.start.val ≤ i →
          arenaCell input.t.u.levels i = some u →
          (lh1.val[i]'hi).val = levelHash (levelView u)) ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ LEVELS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (LEVELS - 1) = secView d0 c0 (LEVELS - 1) ++ leBytes32 ws ∧
            ws.length = 3 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory),
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * (i - iter.start.val))).take 3))) →
              ∀ i (u : level_ast.Univ), iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.t.u.levels i = some u →
                decodeLevel b dir i = some (levelView u) := by
  partial_induct snapshot.encode.write_levels_loop
  intro loop ih iter x0 lh0 res hend hle hlh0 hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨er, hget, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨lv, hlv, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨recArr, hrecArr, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro _ h; cases h
    | Ok _ =>
      obtain ⟨hval, hsh, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨⟨_, back⟩, himut, hcall1⟩ := bind_eq_ok hcall1
      have hback : (back hval).val = lh0.val.set iter.start.val hval := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himut
        unfold alloc.vec.Vec.index_mut_usize at himut
        obtain ⟨_, _, himut⟩ := bind_eq_ok himut
        cases Result.ok_injective himut
        exact alloc.vec.Vec.set_val_eq lh0 iter.start hval
      have hmidLen : (back hval).val.length = iter1.end.val := by
        rw [hback, List.length_set, hlh0, hend1]
      have hih := ih iter1 xmid (back hval) res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hmidLen hcall1
      cases res with
      | inr p => exact hih
      | inl pair =>
        rcases pair with ⟨x1, lh1⟩
        obtain ⟨hlh1Len, hpre, hsuf, hbody⟩ := hih
        have hlvCell : arenaCell input.t.u.levels iter.start.val = some lv :=
          arena_uncached_eq hok.levelsUncached (by omega) hget hlv
        have hrecLen : recArr.val.length = 3 := recArr.property
        refine ⟨by rw [hlh1Len, hend1], ?_, ?_, fun d0 c0 hx0 => ?_⟩
        · intro i hi h1 h0
          have hi' : i < iter1.start.val := by omega
          rw [hpre i hi' h1 (by rw [hmidLen, hend1]; omega)]
          simp only [hback, List.getElem_set_ne (by omega : iter.start.val ≠ i)]
        · intro i hi u hge hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hlvCell] at hcell
            cases Option.some.inj hcell
            have h0 := hpre iter.start.val (by omega) hi (by rw [hback, List.length_set, hlh0]; exact hlt)
            rw [h0]
            simp only [hback, List.getElem_set_self]
            exact level_stable_hash_eq hsh
          · exact hsuf i hi u (by omega) hcell
        · obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
          rw [show flat.LEVELS.val = LEVELS from sec_LEVELS_val] at hother1 hsec1
          obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hbody dmid cmid hxmid
          refine ⟨d1, c1, recArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
            fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
          · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
          · rw [List.length_append, hrecLen, hlenRest, hst1, hend1]; omega
          · intro b dir hrecs i u hge hi hcell
            by_cases heq : i = iter.start.val
            · subst heq
              rw [hlvCell] at hcell
              cases Option.some.inj hcell
              have hrec0 := hrecs iter.start.val (Nat.le_refl _) hlt
              have htake : ((recArr.val ++ wsRest).drop (3 * (iter.start.val - iter.start.val))).take 3 = recArr.val := by
                rw [Nat.sub_self, Nat.mul_zero, List.drop_zero,
                  List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              rw [htake] at hrec0
              exact decodeLevel_of_level_record hrecArr hrec0
            · have hge' : iter1.start.val ≤ i := by omega
              have hi' : i < iter1.end.val := by rw [hend1]; exact hi
              refine hdecRest b dir (fun j hj1 hj2 => ?_) i u hge' hi' hcell
              have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
              have hsub : 3 * (j - iter.start.val) = 3 + 3 * (j - iter1.start.val) := by omega
              have hdrop3 : (recArr.val ++ wsRest).drop 3 = wsRest := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hrecLen, Nat.sub_self, List.nil_append, List.drop_zero]
              rw [hsub, ← List.drop_drop, hdrop3] at hj0
              exact hj0
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨hlh0, fun _ _ _ _ => rfl, fun i hi _ hge _ => by omega, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ i _ h1 h2; omega

theorem writeLevelsFreshSpec : WriteLevelsFreshSpec := by
  intro W wi si abs input x0 x1 lh hs hok hcall
  unfold snapshot.encode.write_levels at hcall
  obtain ⟨total, htotal, hcall⟩ := bind_eq_ok hcall
  have htotVal : total.val = arenaLen input.t.u.levels := arena_len_eq htotal hok.levelsBound
  dsimp only at hcall
  simp only [Aeneas.Std.bind_assoc, Std.bind_ok] at hcall
  obtain ⟨v0, hv0, hcall⟩ := bind_eq_ok hcall
  have hv0Len : v0.val.length = total.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 total rfl
    rw [hv0, WP.spec_ok] at hsp
    exact hsp.2
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_levels_loop_spec wi si abs input hs hok ⟨0#usize, total⟩ x0 v0 s1
    htotVal (by simp) hv0Len hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk (hspec lh)
  | inl pair =>
    rcases pair with ⟨x2, lh1⟩
    obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
    obtain ⟨hlhLen, -, hsuf, hbody⟩ := hspec
    refine ⟨by rw [hlhLen, htotVal], fun i hi u hc => hsuf i hi u (Nat.zero_le _) hc, fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [htotVal] using hwl,
      fun b dir _ hrecs i hi u hc =>
        hdec b dir (fun j _ hj => by simpa using hrecs j (htotVal ▸ hj))
          i u (Nat.zero_le _) (htotVal ▸ hi) hc⟩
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


private theorem utf8_to_bytes_map {s : Str} {ds : String} (h : displayView s = some ds) :
    s.val.map (·.val) = ds.toUTF8.toList.map UInt8.toNat := by
  unfold displayView String.fromUTF8? at h
  split at h
  · rename_i hvalid
    cases Option.some.inj h
    have hto : (String.fromUTF8 { data := (s.val.map (fun b => b.val.toUInt8)).toArray } hvalid).toUTF8 =
        { data := (s.val.map (fun b => b.val.toUInt8)).toArray } := rfl
    rw [hto, byteArray_toList_eq']
    change List.map (fun x => ↑x) s.val = List.map (fun x => x.toNat) (List.map (fun b => b.val.toUInt8) s.val)
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    have hlt : b.val < 256 := b.hBounds
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · cases h

private theorem str_hash_loop_eq :
    ∀ (iter : core.slice.iter.Iter U8) (h out : U64),
      Str.Insts.Leap_kernelStorageStableHash.stable_hash_loop iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ ((iter.slice.val.drop iter.i).map (·.val))).toBitVec := by
  partial_induct Str.Insts.Leap_kernelStorageStableHash.stable_hash_loop
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout]
    have hdrop : iter.slice.val.drop iter.i = (iter.slice.val[iter.i]'hlt') :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U8, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (by simpa [Slice.len] using hge))]
    rfl

private theorem name_key_hash_loop0_eq :
    ∀ (iter : core.slice.iter.Iter U8) (h out : U64),
      env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0 iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ ((iter.slice.val.drop iter.i).map (·.val))).toBitVec := by
  partial_induct env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout]
    have hdrop : iter.slice.val.drop iter.i = (iter.slice.val[iter.i]'hlt') :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U8, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (by simpa [Slice.len] using hge))]
    rfl

private theorem name_key_hash_loop1_eq :
    ∀ (iter : alloc.vec.into_iter.IntoIter U32) (h out : U64),
      env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1 iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ (iter.val.map (·.val))).toBitVec := by
  partial_induct env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [hv]; rfl
  · rename_i w tl hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout, alloc.vec.Vec.from_val, hv, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U32, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]

private theorem biguint_digits_eq_u32Digits (n : Nat) :
    (_root_.num_bigint.biguint.BigUint.digits n).map (·.val) = u32Digits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold _root_.num_bigint.biguint.BigUint.digits u32Digits
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons]
      congr 1
      exact ih (n / 2 ^ 32) (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide))

private theorem u64_high_val (hw : U64) (u : UInt64) (hbv : hw.bv = u.toBitVec) :
    (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar hw 32#i32)).val = Leap.Image.high u := by
  unfold Leap.Image.high
  rw [UScalar.cast_val_eq]
  change (hw.bv.ushiftRight (32 % 64)).toNat % 2 ^ 32 = _
  rw [show hw.bv.ushiftRight (32 % 64) = hw.bv >>> 32 from rfl, hbv]
  have hlt : (u.toBitVec >>> 32).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := u.toBitVec.isLt
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rfl

theorem arc_str_stable_hash_eq {s : alloc.sync.Arc Str} {ds : String} {res : U32}
    (h : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash s = Result.ok res)
    (hd : displayView s = some ds) :
    res.val = strHash ds := by
  unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash
    Str.Insts.Leap_kernelStorageStableHash.stable_hash at h
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  unfold core.str.Str.as_bytes at hsb
  cases Result.ok_injective hsb
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hbv := str_hash_loop_eq _ _ _ hloop
  simp only [List.drop_zero] at hbv
  have h0 : (⟨(0#u64 : U64).bv⟩ : UInt64) = 0 := rfl
  rw [h0, utf8_to_bytes_map hd] at hbv
  exact u64_high_val hw _ hbv

theorem name_key_stable_hash_eq {k : env.NameKey} {kv : KeyView Nat} {res : U32}
    (h : env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash k = Result.ok res)
    (hk : keyView k = some kv) :
    res.val = keyHash kv := by
  unfold env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  cases k with
  | Root =>
    simp only [keyView, Option.some.injEq] at hk
    subst hk
    cases Result.ok_injective hs0
    cases Result.ok_injective h
    rfl
  | Str pre s =>
    simp only [keyView, Option.map_eq_some_iff] at hk
    obtain ⟨ds, hds, rfl⟩ := hk
    dsimp only at hs0
    simp only [lift, Std.bind_ok] at hs0
    obtain ⟨h0, hm, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    rw [storage_mix_image_eq] at hm
    have hh0 := Result.ok_injective hm
    subst hh0
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    unfold core.str.Str.as_bytes at hsb
    cases Result.ok_injective hsb
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
    cases Result.ok_injective hit
    obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hbv := name_key_hash_loop0_eq _ _ _ hloop
    simp only [List.drop_zero] at hbv
    have hcast : (⟨(UScalar.cast .U64 pre).bv⟩ : UInt64) = UInt64.ofNat pre.val := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 pre).val = (UInt64.ofNat pre.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]; simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    have h1 : (⟨(1#u64 : U64).bv⟩ : UInt64) = 1 := rfl
    have hbv0 : ∀ y : UInt64, (⟨U64.bv (y.toBitVec#uscalar)⟩ : UInt64) = y := fun _ => rfl
    have hdv : displayView s = some ds := hds
    rw [hbv0, h1, hcast, utf8_to_bytes_map hdv] at hbv
    exact u64_high_val hw _ hbv
  | Num pre n =>
    simp only [keyView, Option.some.injEq] at hk
    subst hk
    simp only [lift, Std.bind_ok] at hs0
    obtain ⟨h0, hm, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    rw [storage_mix_image_eq] at hm
    have hh0 := Result.ok_injective hm
    subst hh0
    dsimp only at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    unfold alloc.vec.IntoIteratorVec.into_iter at hit
    cases Result.ok_injective hit
    obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
    simp only [lift, Std.bind_ok] at h
    cases Result.ok_injective h
    have hbv := name_key_hash_loop1_eq _ _ _ hloop
    have hdig := (_root_.num_bigint.biguint.BigUint.to_u32_digits_value n v hv).1
    have hcast : (⟨(UScalar.cast .U64 pre).bv⟩ : UInt64) = UInt64.ofNat pre.val := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 pre).val = (UInt64.ofNat pre.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]; simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    have h2 : (⟨(2#u64 : U64).bv⟩ : UInt64) = 2 := rfl
    have hbv0 : ∀ y : UInt64, (⟨U64.bv (y.toBitVec#uscalar)⟩ : UInt64) = y := fun _ => rfl
    rw [hbv0, h2, hcast, hdig, biguint_digits_eq_u32Digits] at hbv
    exact u64_high_val hw _ hbv

private theorem decodeName_of_rec_root {b : ByteArray} {dir : Directory} {i p a b1 c d e f : Nat}
    (hrec : record b dir NAMES 8 i = some [0, p, a, b1, c, d, e, f]) :
    decodeName b dir i = some .root := by
  unfold decodeName
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [0, p, a, b1, c, d, e, f] 0 = some 0 := rfl
  rw [h0, Option.bind_some]
  rfl

private theorem decodeName_of_rec_str {b : ByteArray} {dir : Directory} {i p lo hi len d e f : Nat}
    {bs : List UInt8}
    (hrec : record b dir NAMES 8 i = some [1, p, lo, hi, len, d, e, f])
    (hpb : poolBytes b dir lo hi len = some bs) {ds : String} (hu : utf8 bs = some ds) :
    decodeName b dir i = some (.str p ds) := by
  unfold decodeName
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [1, p, lo, hi, len, d, e, f] 0 = some 1 := rfl
  rw [h0, Option.bind_some]
  change (idx [1, p, lo, hi, len, d, e, f] 1).bind (fun p' =>
    (idx [1, p, lo, hi, len, d, e, f] 2).bind (fun lo' =>
    (idx [1, p, lo, hi, len, d, e, f] 3).bind (fun hi' =>
    (idx [1, p, lo, hi, len, d, e, f] 4).bind (fun len' =>
    (poolBytes b dir lo' hi' len').bind (fun bs' =>
    (utf8 bs').bind (fun s' => some (KeyView.str p' s'))))))) = some (KeyView.str p ds)
  have h1 : idx [1, p, lo, hi, len, d, e, f] 1 = some p := rfl
  have h2 : idx [1, p, lo, hi, len, d, e, f] 2 = some lo := rfl
  have h3 : idx [1, p, lo, hi, len, d, e, f] 3 = some hi := rfl
  have h4 : idx [1, p, lo, hi, len, d, e, f] 4 = some len := rfl
  rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
    hpb, Option.bind_some, hu, Option.bind_some]

private theorem decodeName_of_rec_num {b : ByteArray} {dir : Directory} {i p lo hi len d e f : Nat}
    {bs : List UInt8}
    (hrec : record b dir NAMES 8 i = some [2, p, lo, hi, len, d, e, f])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeName b dir i = some (.num p (natOfBytesLE bs)) := by
  unfold decodeName
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [2, p, lo, hi, len, d, e, f] 0 = some 2 := rfl
  rw [h0, Option.bind_some]
  change (idx [2, p, lo, hi, len, d, e, f] 1).bind (fun p' =>
    (idx [2, p, lo, hi, len, d, e, f] 2).bind (fun lo' =>
    (idx [2, p, lo, hi, len, d, e, f] 3).bind (fun hi' =>
    (idx [2, p, lo, hi, len, d, e, f] 4).bind (fun len' =>
    (poolBytes b dir lo' hi' len').bind (fun bs' =>
    some (KeyView.num p' (natOfBytesLE bs'))))))) = some (KeyView.num p (natOfBytesLE bs))
  have h1 : idx [2, p, lo, hi, len, d, e, f] 1 = some p := rfl
  have h2 : idx [2, p, lo, hi, len, d, e, f] 2 = some lo := rfl
  have h3 : idx [2, p, lo, hi, len, d, e, f] 3 = some hi := rfl
  have h4 : idx [2, p, lo, hi, len, d, e, f] 4 = some len := rfl
  rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
    hpb, Option.bind_some]

private theorem decodeDisplay_of_rec {b : ByteArray} {dir : Directory} {i t p a b1 c lo hi len : Nat}
    {bs : List UInt8}
    (hrec : record b dir NAMES 8 i = some [t, p, a, b1, c, lo, hi, len])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeDisplay b dir i = utf8 bs := by
  unfold decodeDisplay
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h5 : idx [t, p, a, b1, c, lo, hi, len] 5 = some lo := rfl
  have h6 : idx [t, p, a, b1, c, lo, hi, len] 6 = some hi := rfl
  have h7 : idx [t, p, a, b1, c, lo, hi, len] 7 = some len := rfl
  rw [h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, hpb, Option.bind_some]

theorem write_names_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (p0 : snapshot.encode.Pools)
      (nh0 dh0 : alloc.vec.Vec U32)
      (res : (flat.writer.Writer W × snapshot.encode.Pools × alloc.vec.Vec U32 × alloc.vec.Vec U32) ⊕
        (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer W × snapshot.encode.Pools)),
      iter.end.val = arenaLen input.env.names →
      iter.start.val ≤ iter.end.val →
      nh0.val.length = iter.end.val →
      dh0.val.length = iter.end.val →
      snapshot.encode.write_names_loop wi si iter x0 input p0 nh0 dh0 = Result.ok res →
      match res with
      | .inr (r, _, _) => ∀ v, r ≠ .Ok v
      | .inl (x1, p1, nh1, dh1) =>
        PoolExt p0 p1 ∧
        nh1.val.length = iter.end.val ∧ dh1.val.length = iter.end.val ∧
        (∀ i (_hi : i < iter.start.val), ∀ h1 h0, nh1.val[i]'h1 = nh0.val[i]'h0) ∧
        (∀ i (_hi : i < iter.start.val), ∀ h1 h0, dh1.val[i]'h1 = dh0.val[i]'h0) ∧
        (∀ i (hi : i < nh1.val.length) (k : env.NameKey) (kv : KeyView Nat), iter.start.val ≤ i →
          arenaCell input.env.name_keys i = some k → keyView k = some kv →
          (nh1.val[i]'hi).val = keyHash kv) ∧
        (∀ i (hi : i < dh1.val.length) (s : alloc.sync.Arc Str) (ds : String), iter.start.val ≤ i →
          arenaCell input.env.names i = some s → displayView s = some ds →
          (dh1.val[i]'hi).val = strHash ds) ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ NAMES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (NAMES - 1) = secView d0 c0 (NAMES - 1) ++ leBytes32 ws ∧
            ws.length = 8 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
              PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * (i - iter.start.val))).take 8))) →
              (∀ i (k : env.NameKey) (kv : KeyView Nat), iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.env.name_keys i = some k → keyView k = some kv →
                decodeName b dir i = some kv) ∧
              (∀ i (s : alloc.sync.Arc Str) (ds : String), iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.env.names i = some s → displayView s = some ds →
                decodeDisplay b dir i = some ds) := by
  partial_induct snapshot.encode.write_names_loop
  intro loop ih iter x0 p0 nh0 dh0 res hend hle hnh0 hdh0 hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨aKeys, haKeys, hcall1⟩ := bind_eq_ok hcall1
    unfold env.Environment.impl.name_keys at haKeys
    cases Result.ok_injective haKeys
    obtain ⟨keyRef, hkeyRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨aNms, haNms, hcall1⟩ := bind_eq_ok hcall1
    unfold env.Environment.impl.names at haNms
    cases Result.ok_injective haNms
    obtain ⟨dispRef, hdispRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨nk, hnk, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨pComp, tag, pre, comp⟩, hcomp, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨dispArc, hdispArc, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall1
    obtain ⟨dispBytes, hdispBytes, hcall1⟩ := bind_eq_ok hcall1
    unfold core.str.Str.as_bytes at hdispBytes
    cases Result.ok_injective hdispBytes
    obtain ⟨⟨dispArr, pMid⟩, hdispPool, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i1, hi1, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i2, hi2, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i3, hi3, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i4, hi4, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i5, hi5, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i6, hi6, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro _ h; cases h
    | Ok _ =>
      obtain ⟨nk1, hnk1, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨hKeyVal, hKeyHash, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨⟨_, backN⟩, himutN, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨dispArc1, hdispArc1, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨hDispVal, hDispHash, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨⟨_, backD⟩, himutD, hcall1⟩ := bind_eq_ok hcall1
      have hbackN : (backN hKeyVal).val = nh0.val.set iter.start.val hKeyVal := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himutN
        unfold alloc.vec.Vec.index_mut_usize at himutN
        obtain ⟨_, _, himutN⟩ := bind_eq_ok himutN
        cases Result.ok_injective himutN
        exact alloc.vec.Vec.set_val_eq nh0 iter.start hKeyVal
      have hbackD : (backD hDispVal).val = dh0.val.set iter.start.val hDispVal := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himutD
        unfold alloc.vec.Vec.index_mut_usize at himutD
        obtain ⟨_, _, himutD⟩ := bind_eq_ok himutD
        cases Result.ok_injective himutD
        exact alloc.vec.Vec.set_val_eq dh0 iter.start hDispVal
      have hnhMid : (backN hKeyVal).val.length = iter1.end.val := by
        rw [hbackN, List.length_set, hnh0, hend1]
      have hdhMid : (backD hDispVal).val.length = iter1.end.val := by
        rw [hbackD, List.length_set, hdh0, hend1]
      have hih := ih iter1 xmid pMid (backN hKeyVal) (backD hDispVal) res
        (by rw [hend1]; exact hend) (by rw [hend1]; omega) hnhMid hdhMid hcall1
      cases res with
      | inr p => exact hih
      | inl quad =>
        rcases quad with ⟨x1, p1, nh1, dh1⟩
        obtain ⟨hpExtRest, hnh1Len, hdh1Len, hpreN, hpreD, hsufN, hsufD, hbody⟩ := hih
        have hkeyCell : arenaCell input.env.name_keys iter.start.val = some nk :=
          arena_uncached_eq hok.nameKeysUncached (by rw [← hok.namesLenEq]; omega) hkeyRef hnk
        have hdispCell : arenaCell input.env.names iter.start.val = some dispArc :=
          arena_uncached_eq hok.namesUncached (by omega) hdispRef hdispArc
        have hnkEq : nk1 = nk := Result.ok_injective (hnk1.symm.trans hnk)
        subst hnkEq
        have hdispEq : dispArc1 = dispArc := Result.ok_injective (hdispArc1.symm.trans hdispArc)
        subst hdispEq
        obtain ⟨dLo, dHi, dLen, hdArrVal, hdOff, hdLen, hdwb, hdbb, hdwd, hdby⟩ := pools_bytes hdispPool
        have hpExtDisp : PoolExt pComp pMid := ⟨hdwb, hdbb, by rw [hdwd], by rw [hdby]; exact List.prefix_append _ _⟩
        have hcompInfo : PoolExt p0 pComp ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8) (kv : KeyView Nat),
              PoolReads b dir Wd Bd → PoolIn Wd Bd pComp →
              keyView nk1 = some kv →
              record b dir NAMES 8 iter.start.val =
                some [tag.val, pre.val, i1.val, i2.val, i3.val, i4.val, i5.val, i6.val] →
              decodeName b dir iter.start.val = some kv := by
          cases nk1 with
          | Root =>
            cases Result.ok_injective hcomp
            have hi1v : i1 = 0#u32 := by simp [Array.index_usize] at hi1; exact hi1.symm
            have hi2v : i2 = 0#u32 := by simp [Array.index_usize] at hi2; exact hi2.symm
            have hi3v : i3 = 0#u32 := by simp [Array.index_usize] at hi3; exact hi3.symm
            refine ⟨PoolExt.refl _, fun b dir Wd Bd kv _ _ hkv hrec => ?_⟩
            simp only [keyView, Option.some.injEq] at hkv
            subst hkv
            exact decodeName_of_rec_root hrec
          | Str pre1 s1 =>
            simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcomp
            obtain ⟨s2, hs2, hcomp⟩ := bind_eq_ok hcomp
            unfold core.str.Str.as_bytes at hs2
            cases Result.ok_injective hs2
            obtain ⟨⟨a2, p2⟩, hp2, hcomp⟩ := bind_eq_ok hcomp
            cases Result.ok_injective hcomp
            obtain ⟨cLo, cHi, cLen, hcArrVal, hcOff, hcLen, hcwb, hcbb, hcwd, hcby⟩ := pools_bytes hp2
            have hi1v : i1 = cLo := by simp [Array.index_usize, hcArrVal] at hi1; exact hi1.symm
            have hi2v : i2 = cHi := by simp [Array.index_usize, hcArrVal] at hi2; exact hi2.symm
            have hi3v : i3 = cLen := by simp [Array.index_usize, hcArrVal] at hi3; exact hi3.symm
            refine ⟨⟨hcwb, hcbb, by rw [hcwd], by rw [hcby]; exact List.prefix_append _ _⟩,
              fun b dir Wd Bd kv hpr hpinC hkv hrec => ?_⟩
            simp only [keyView, Option.map_eq_some_iff] at hkv
            obtain ⟨ds, hds, rfl⟩ := hkv
            rw [hi1v, hi2v, hi3v] at hrec
            have hpb := PoolIn.bytes hpr hpinC cLo.val cHi.val p0.bytes.val.length cLen.val
              (by rw [hcbb, hcOff]) (by rw [hcby, List.length_append, hcLen])
            have hslice : (pComp.bytes.val.drop p0.bytes.val.length).take cLen.val = s1.val := by
              rw [hcby, List.drop_left, hcLen]; exact List.take_length
            rw [hslice] at hpb
            exact decodeName_of_rec_str hrec hpb hds
          | Num pre1 n1 =>
            obtain ⟨v, hv, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨⟨a2, p2⟩, hp2, hcomp⟩ := bind_eq_ok hcomp
            cases Result.ok_injective hcomp
            obtain ⟨cLo, cHi, cLen, hcArrVal, hcOff, hcLen, hcwb, hcbb, hcwd, hcby⟩ := pools_bytes hp2
            have hi1v : i1 = cLo := by simp [Array.index_usize, hcArrVal] at hi1; exact hi1.symm
            have hi2v : i2 = cHi := by simp [Array.index_usize, hcArrVal] at hi2; exact hi2.symm
            have hi3v : i3 = cLen := by simp [Array.index_usize, hcArrVal] at hi3; exact hi3.symm
            have hvBytes : v.val = _root_.num_bigint.biguint.BigUint.littleEndianBytes n1.val := by
              unfold _root_.num_bigint.biguint.BigUint.to_bytes_le at hv
              dsimp only at hv
              split at hv
              · cases Result.ok_injective hv; exact Slice.from_val _ _
              · exact (fail_not_ok hv).elim
            refine ⟨⟨hcwb, hcbb, by rw [hcwd], by rw [hcby]; exact List.prefix_append _ _⟩,
              fun b dir Wd Bd kv hpr hpinC hkv hrec => ?_⟩
            simp only [keyView, Option.some.injEq] at hkv
            subst hkv
            rw [hi1v, hi2v, hi3v] at hrec
            have hpb := PoolIn.bytes hpr hpinC cLo.val cHi.val p0.bytes.val.length cLen.val
              (by rw [hcbb, hcOff]) (by rw [hcby, List.length_append, hcLen])
            have hslice : (pComp.bytes.val.drop p0.bytes.val.length).take cLen.val = v.val := by
              have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
              rw [hcby, List.drop_left, hcLen, hdv]; exact List.take_length
            rw [hslice, hvBytes] at hpb
            rw [decodeName_of_rec_num hrec hpb, natOfBytesLE_littleEndianBytes]
        obtain ⟨hpExtComp, hdecComp⟩ := hcompInfo
        have hi4v : i4 = dLo := by simp [Array.index_usize, hdArrVal] at hi4; exact hi4.symm
        have hi5v : i5 = dHi := by simp [Array.index_usize, hdArrVal] at hi5; exact hi5.symm
        have hi6v : i6 = dLen := by simp [Array.index_usize, hdArrVal] at hi6; exact hi6.symm
        refine ⟨(hpExtComp.trans hpExtDisp).trans hpExtRest,
          by rw [hnh1Len, hend1], by rw [hdh1Len, hend1], ?_, ?_, ?_, ?_, fun d0 c0 hx0 => ?_⟩
        · intro i hi h1 h0
          rw [hpreN i (by omega) h1 (by rw [hnhMid, hend1]; omega)]
          simp only [hbackN, List.getElem_set_ne (by omega : iter.start.val ≠ i)]
        · intro i hi h1 h0
          rw [hpreD i (by omega) h1 (by rw [hdhMid, hend1]; omega)]
          simp only [hbackD, List.getElem_set_ne (by omega : iter.start.val ≠ i)]
        · intro i hi k kv hge hc hkv
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hkeyCell] at hc; cases Option.some.inj hc
            have h0 := hpreN iter.start.val (by omega) hi (by rw [hbackN, List.length_set, hnh0]; exact hlt)
            rw [h0]; simp only [hbackN, List.getElem_set_self]
            exact name_key_stable_hash_eq hKeyHash hkv
          · exact hsufN i hi k kv (by omega) hc hkv
        · intro i hi s ds hge hc hds
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hdispCell] at hc; cases Option.some.inj hc
            have h0 := hpreD iter.start.val (by omega) hi (by rw [hbackD, List.length_set, hdh0]; exact hlt)
            rw [h0]; simp only [hbackD, List.getElem_set_self]
            exact arc_str_stable_hash_eq hDispHash hds
          · exact hsufD i hi s ds (by omega) hc hds
        · obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
          rw [show flat.NAMES.val = NAMES from sec_NAMES_val] at hother1 hsec1
          obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hbody dmid cmid hxmid
          let w8 : List U32 := [tag, pre, i1, i2, i3, i4, i5, i6]
          have hw8Len : w8.length = 8 := rfl
          refine ⟨d1, c1, w8 ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
            fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
          · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [w8, Array.to_slice, Array.make_val]
          · rw [List.length_append, hw8Len, hlenRest, hst1, hend1]; omega
          · intro b dir Wd Bd hpr hpin hrecs
            have hrecsRest : ∀ j, iter1.start.val ≤ j → j < iter1.end.val →
                record b dir NAMES 8 j = some (wordsN ((wsRest.drop (8 * (j - iter1.start.val))).take 8)) := by
              intro j hj1 hj2
              have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
              have hsub : 8 * (j - iter.start.val) = 8 + 8 * (j - iter1.start.val) := by omega
              have hdrop8 : (w8 ++ wsRest).drop 8 = wsRest := by simp [w8]
              rw [hsub, ← List.drop_drop, hdrop8] at hj0
              exact hj0
            have hrec0 : record b dir NAMES 8 iter.start.val =
                some [tag.val, pre.val, i1.val, i2.val, i3.val, i4.val, i5.val, i6.val] := by
              have h0 := hrecs iter.start.val (Nat.le_refl _) hlt
              simpa [w8, wordsN] using h0
            obtain ⟨hdecNRest, hdecDRest⟩ := hdecRest b dir Wd Bd hpr hpin hrecsRest
            refine ⟨fun i k kv hge hi hc hkv => ?_, fun i s ds hge hi hc hds => ?_⟩
            · by_cases heq : i = iter.start.val
              · subst heq
                rw [hkeyCell] at hc; cases Option.some.inj hc
                exact hdecComp b dir Wd Bd kv hpr (hpin.of_ext (hpExtDisp.trans hpExtRest)) hkv hrec0
              · exact hdecNRest i k kv (by omega) (by rw [hend1]; exact hi) hc hkv
            · by_cases heq : i = iter.start.val
              · subst heq
                rw [hdispCell] at hc; cases Option.some.inj hc
                rw [hi4v, hi5v, hi6v] at hrec0
                have hpinMid : PoolIn Wd Bd pMid := hpin.of_ext hpExtRest
                have hpb := PoolIn.bytes hpr hpinMid dLo.val dHi.val pComp.bytes.val.length dLen.val
                  (by rw [hdbb, hdOff]) (by rw [hdby, List.length_append, hdLen])
                have hslice : (pMid.bytes.val.drop pComp.bytes.val.length).take dLen.val = dispArc1.val := by
                  rw [hdby, List.drop_left, hdLen]; exact List.take_length
                rw [hslice] at hpb
                rw [decodeDisplay_of_rec hrec0 hpb]
                exact hds
              · exact hdecDRest i s ds (by omega) (by rw [hend1]; exact hi) hc hds
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨PoolExt.refl _, hnh0, hdh0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun i hi _ _ hge _ _ => by omega, fun i hi _ _ hge _ _ => by omega, fun d0 c0 hx0 =>
        ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ _ _ _ _
    exact ⟨fun i _ _ h1 h2 => by omega, fun i _ _ h1 h2 => by omega⟩

theorem writeNamesFreshSpec : WriteNamesFreshSpec := by
  intro W wi si abs input x0 x1 p0 p1 tn nh dh hs hok htn hcall
  unfold snapshot.encode.write_names at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v0, hv0, hs0⟩ := bind_eq_ok hs0
  obtain ⟨v1, hv1, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  have hv0Len : v0.val.length = tn.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hv0, WP.spec_ok] at hsp; exact hsp.2
  have hv1Len : v1.val.length = tn.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hv1, WP.spec_ok] at hsp; exact hsp.2
  dsimp only at hcall
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_names_loop_spec wi si abs input hs hok ⟨0#usize, tn⟩ x0 p0 v0 v1 s1
    htn (by simp) hv0Len hv1Len hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk (hspec (nh, dh))
  | inl quad =>
    rcases quad with ⟨x2, p2, nh2, dh2⟩
    obtain ⟨hOk, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
    obtain ⟨hext, hnhLen, hdhLen, -, -, hsufN, hsufD, hbody⟩ := hspec
    refine ⟨hext, hnhLen, hdhLen,
      fun i hi k kv hc hkv => hsufN i hi k kv (Nat.zero_le _) hc hkv,
      fun i hi s ds hc hds => hsufD i hi s ds (Nat.zero_le _) hc hds,
      fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    refine ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa using hwl, fun b dir Wd Bd hpr hpin _ hrecs => ?_⟩
    obtain ⟨hN, hD⟩ := hdec b dir Wd Bd hpr hpin (fun j _ hj => by simpa using hrecs j hj)
    exact ⟨fun i hi k kv hc hkv => hN i k kv (Nat.zero_le _) hi hc hkv,
      fun i hi s ds hc hds => hD i s ds (Nat.zero_le _) hi hc hds⟩
/-- Generic `storage.table` spec (reused for `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE` in
both the fresh and extending branches): produces a linear-probing table obeying `TableSlotsOK`. -/
def StorageTableSpec : Prop :=
  ∀ (hashes : Slice U32) (tbl : alloc.vec.Vec U64),
    storage.table hashes = Result.ok tbl →
    TableSlotsOK (tbl.val.map (·.val)) (hashes.val.map (·.val))


private theorem storage_slot_val {hash : U32} {cap s : Usize}
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo)
    (h : storage.slot hash cap = Result.ok s) :
    s.val = slot hash.val cap.val := by
  unfold storage.slot at h
  simp only [lift, Std.bind_ok] at h
  cases Result.ok_injective h
  obtain ⟨k, hk⟩ := hpow
  have hsub : (Usize.wrapping_sub cap 1#usize).val = cap.val - 1 := by
    rw [Usize.wrapping_sub_val_eq]
    have h1 : (1#usize : Usize).val = 1 := by scalar_tac
    have hlt : cap.val < 2 ^ UScalarTy.Usize.numBits := cap.bv.isLt
    rw [h1, UScalar.size_def]
    have : (cap.val + (2 ^ UScalarTy.Usize.numBits - 1)) % 2 ^ UScalarTy.Usize.numBits = cap.val - 1 := by
      rw [show cap.val + (2 ^ UScalarTy.Usize.numBits - 1) = (cap.val - 1) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact this
  have hi2 : (UScalar.wrapping_shr_IScalar
      (core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64) 32#i32).val =
      hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32 := by
    have hmul : (core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64).val =
        hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 := by
      rw [core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq]
      have hlt32 : hash.val < 2 ^ 32 := hash.bv.isLt
      have hconst : (11400714819323198485#u64 : U64).val = 0x9e3779b97f4a7c15 := by scalar_tac
      rw [hconst, Nat.mod_eq_of_lt (by omega : hash.val < 2 ^ 64)]
    change ((core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64).bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact congrArg (· / 2 ^ 32) hmul
  have hi3 : (UScalar.cast .Usize (UScalar.wrapping_shr_IScalar
      (core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64) 32#i32)).val =
      hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32 := by
    rw [UScalar.cast_val_eq, hi2]
    have h32 : hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := by omega
    have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
    exact Nat.mod_eq_of_lt (by omega)
  change ((UScalar.cast .Usize _).val &&& (Usize.wrapping_sub cap 1#usize).val) = _
  rw [hi3, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem table_probe_loop_unbounded (cap : Usize) (slots : alloc.vec.Vec U64)
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo) (hlen : slots.val.length = cap.val) :
    ∀ (s s1 : Usize), s.val < cap.val →
      storage.table_loop0_loop0 cap slots s = Result.ok s1 →
      ∃ k : Nat, s1.val = (s.val + k) % cap.val ∧
        (slots.val[(s.val + k) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val = 0 ∧
        ∀ j < k, (slots.val[(s.val + j) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val ≠ 0 := by
  partial_induct storage.table_loop0_loop0
  intro loop ih s s1 hs hcall
  dsimp only at hcall
  obtain ⟨v, hv, hcall⟩ := bind_eq_ok hcall
  have hvEq : v = slots.val[s.val]'(by omega) := by
    rw [alloc.vec.Vec.index_slice_index] at hv
    unfold alloc.vec.Vec.index_usize at hv
    exact (Result.ok_injective (by simpa [Slice.index_usize, show s.val < slots.val.length by omega] using hv)).symm
  split at hcall
  · rename_i hne
    have hvne : v.val ≠ 0 := by
      intro hz
      have : v = 0#u64 := UScalar.eq_of_val_eq hz
      simp [this] at hne
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨k, hk⟩ := hpow
    have hsNext : ((Usize.wrapping_add s 1#usize) &&& (Usize.wrapping_sub cap 1#usize)).val =
        (s.val + 1) % cap.val := by
      have hadd : (Usize.wrapping_add s 1#usize).val = s.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have h1 : (1#usize : Usize).val = 1 := by scalar_tac
        have hlt : cap.val < 2 ^ UScalarTy.Usize.numBits := cap.bv.isLt
        rw [h1, UScalar.size_def, Nat.mod_eq_of_lt (by omega)]
      have hsub : (Usize.wrapping_sub cap 1#usize).val = cap.val - 1 := by
        rw [Usize.wrapping_sub_val_eq]
        have h1 : (1#usize : Usize).val = 1 := by scalar_tac
        have hlt : cap.val < 2 ^ UScalarTy.Usize.numBits := cap.bv.isLt
        rw [h1, UScalar.size_def]
        rw [show cap.val + (2 ^ UScalarTy.Usize.numBits - 1) = (cap.val - 1) + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change (Usize.wrapping_add s 1#usize).val &&& (Usize.wrapping_sub cap 1#usize).val = _
      rw [hadd, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨k', hs1, hz, hprev⟩ := ih _ s1 (by rw [hsNext]; exact Nat.mod_lt _ hpos) hcall
    have hmodStep : ((s.val + 1) % cap.val + k') % cap.val = (s.val + (k' + 1)) % cap.val := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k']
    refine ⟨k' + 1, by rw [hs1, hsNext, hmodStep], by simpa only [hsNext, hmodStep] using hz, fun j hj => ?_⟩
    · cases j with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hs]
        rw [← hvEq]; exact hvne
      | succ j' =>
        have hmod : (s.val + (j' + 1)) % cap.val = ((s.val + 1) % cap.val + j') % cap.val := by
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j']
        simpa only [hsNext, hmod] using hprev j' (by omega)
  · rename_i heq
    cases Result.ok_injective hcall
    have hvz : v.val = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      rw [heq]; rfl
    refine ⟨0, by simp [Nat.mod_eq_of_lt hs], ?_, fun j hj => by omega⟩
    simpa [Nat.mod_eq_of_lt hs, ← hvEq] using hvz

private theorem table_probe_loop_spec (cap : Usize) (slots : alloc.vec.Vec U64)
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo) (hlen : slots.val.length = cap.val)
    {s s1 : Usize} (hs : s.val < cap.val)
    (hcall : storage.table_loop0_loop0 cap slots s = Result.ok s1) :
    ∃ k < cap.val, s1.val = (s.val + k) % cap.val ∧
      (slots.val[(s.val + k) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val = 0 ∧
      ∀ j < k, (slots.val[(s.val + j) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val ≠ 0 := by
  obtain ⟨k, hs1, hz, hprev⟩ := table_probe_loop_unbounded cap slots hpos hpow hlen s s1 hs hcall
  by_cases hlt : k < cap.val
  · exact ⟨k, hlt, hs1, hz, hprev⟩
  · exfalso
    have hmodLt : k % cap.val < k := lt_of_lt_of_le (Nat.mod_lt k hpos) (Nat.le_of_not_lt hlt)
    have hne := hprev (k % cap.val) hmodLt
    have heq : (s.val + k % cap.val) % cap.val = (s.val + k) % cap.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [heq] at hne
    exact hne hz

private structure TablePrefixOK (tbl : List Nat) (hashes : List Nat) (n : Nat) : Prop where
  pos : 0 < tbl.length
  entries : ∀ s (hs : s < tbl.length), tbl[s] ≠ 0 →
    0 < tbl[s] % 2 ^ 32 ∧
    ∃ _hlt : tbl[s] % 2 ^ 32 - 1 < n,
      ∃ hltH : tbl[s] % 2 ^ 32 - 1 < hashes.length,
        tbl[s] / 2 ^ 32 = hashes[tbl[s] % 2 ^ 32 - 1]'hltH
  unique : ∀ s₁ s₂ (h₁ : s₁ < tbl.length) (h₂ : s₂ < tbl.length),
    tbl[s₁] ≠ 0 → tbl[s₂] ≠ 0 → tbl[s₁] % 2 ^ 32 = tbl[s₂] % 2 ^ 32 → s₁ = s₂
  reachable : ∀ i (hi : i < n) (hiH : i < hashes.length),
    ∃ k < tbl.length,
      let s := (slot (hashes[i]'hiH) tbl.length + k) % tbl.length
      have hs : s < tbl.length := Nat.mod_lt _ pos
      tbl[s] ≠ 0 ∧ tbl[s] % 2 ^ 32 = i + 1 ∧
      ∀ j < k, tbl[(slot (hashes[i]'hiH) tbl.length + j) % tbl.length]'(Nat.mod_lt _ pos) ≠ 0
  ordered : ∀ i j (_hi : i < n) (_hj : j < n) (hiH : i < hashes.length) (hjH : j < hashes.length),
    i < j → hashes[i]'hiH = hashes[j]'hjH →
    ∀ k₁ k₂, k₁ < tbl.length → k₂ < tbl.length →
      tbl[(slot (hashes[i]'hiH) tbl.length + k₁) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = i + 1 →
      tbl[(slot (hashes[i]'hiH) tbl.length + k₂) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = j + 1 →
      k₁ < k₂

private theorem nat_mul_two_pow_or (k : Nat) : ∀ a b, b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  | succ k ih =>
    intro a b hb
    have h1 : (a * 2 ^ (k + 1)) ||| b = 2 * ((a * 2 ^ k) ||| (b / 2)) + b % 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      have hdiv := Nat.div_add_mod ((a * 2 ^ k * 2) ||| b) 2
      have hq : ((a * 2 ^ k * 2) ||| b) / 2 = (a * 2 ^ k) ||| (b / 2) := by
        rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one,
          Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hr : ((a * 2 ^ k * 2) ||| b) % 2 = b % 2 := by
        have := Nat.or_mod_two_pow (a := a * 2 ^ k * 2) (b := b) (n := 1)
        simpa using this
      rw [hq, hr] at hdiv
      omega
    rw [h1, ih a (b / 2) (by rw [Nat.pow_succ] at hb; omega)]
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hmul : a * 2 ^ k * 2 = 2 * (a * 2 ^ k) := Nat.mul_comm _ 2
    omega

private theorem table_pack_entry (hash id : U32) :
    let e := (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hash) 32#i32) ||| (UScalar.cast .U64 id)
    e.val = hash.val * 2 ^ 32 + id.val := by
  have h1 : (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hash) 32#i32).val = hash.val * 2 ^ 32 := by
    change ((UScalar.cast .U64 hash).bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hlt32 : hash.val < 2 ^ 32 := hash.bv.isLt
    have hc : (UScalar.cast .U64 hash).bv.toNat = hash.val := by
      change (UScalar.cast .U64 hash).val = hash.val
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    rw [hc, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (UScalar.cast .U64 id).val = id.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    have : id.val < 2 ^ 32 := id.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)
  change (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hash) 32#i32).val ||| (UScalar.cast .U64 id).val = _
  rw [h1, h2]
  exact nat_mul_two_pow_or 32 hash.val id.val id.bv.isLt

private theorem add_mod_cancel_left {c s a b : Nat} (ha : a < c) (hb : b < c)
    (h : (s + a) % c = (s + b) % c) : a = b := by
  have h1 : (c - s % c + (s + a)) % c = a := by
    have : c - s % c + (s + a) = (s / c + 1) * c + a := by
      have hdm := Nat.div_add_mod s c
      have hml := Nat.mod_lt s (by omega : 0 < c)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / c) c]
      omega
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
  have h2 : (c - s % c + (s + b)) % c = b := by
    have : c - s % c + (s + b) = (s / c + 1) * c + b := by
      have hdm := Nat.div_add_mod s c
      have hml := Nat.mod_lt s (by omega : 0 < c)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / c) c]
      omega
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [← h1, ← h2, Nat.add_mod, h, ← Nat.add_mod]

private theorem table_loop0_spec (hashes : Slice U32) (cap : Usize)
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (slots out : alloc.vec.Vec U64),
      iter.iter.slice = hashes →
      iter.count.val = iter.iter.i →
      iter.iter.i ≤ hashes.val.length →
      slots.val.length = cap.val →
      TablePrefixOK (slots.val.map (·.val)) (hashes.val.map (·.val)) iter.iter.i →
      storage.table_loop0 iter cap slots = Result.ok out →
      TableSlotsOK (out.val.map (·.val)) (hashes.val.map (·.val)) := by
  partial_induct storage.table_loop0
  intro loop ih iter slots out hslice hcnt hle hlen hpref hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  unfold core.iter.traits.iterator.IteratorSliceIter at hnext0
  dsimp only at hnext0
  unfold core.slice.iter.IteratorSliceIter.next at hnext0
  split at hnext0
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext0)
    obtain ⟨cnt1, hcnt1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.iter.i < hashes.val.length := by rw [← hslice]; simpa [Slice.len] using hlt
    have hcnt1Val : cnt1.val = iter.iter.i + 1 := by
      have hsp := Usize.add_spec (x := iter.count) (y := 1#usize)
      have h1 : (1#usize : Usize).val = 1 := by scalar_tac
      have hltMax : iter.count.val + 1 ≤ Usize.max := by
        have := hashes.property; omega
      have hok := hsp (by omega)
      rw [hcnt1, WP.spec_ok] at hok; omega
    obtain ⟨rTry, hrTry, hcall⟩ := bind_eq_ok hcall
    obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
    have hi1Val : i1.val = iter.iter.i := by
      have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec iter.count
      rw [hrTry, WP.spec_ok] at hsp
      cases rTry with
      | Err _ => simp [core.result.Result.expect] at hi1
      | Ok x =>
        simp only [core.result.Result.expect] at hi1
        cases Result.ok_injective hi1
        by_cases hle32 : iter.count.val ≤ U32.max
        · obtain ⟨x', hx', hxv⟩ := hsp.1 hle32
          cases hx'; exact hxv.trans hcnt
        · exact absurd (hsp.2 (by omega)) (by simp)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨id, hid, hcall⟩ := bind_eq_ok hcall
    have hidVal : id.val = iter.iter.i + 1 := by
      have hsp := U32.checked_add_bv_spec i1 1#u32
      cases ho : U32.checked_add i1 1#u32 with
      | none => rw [ho] at hid; simp [core.option.Option.expect] at hid
      | some v =>
        rw [ho] at hid hsp
        simp only [core.option.Option.expect] at hid
        cases Result.ok_injective hid
        have h1 : (1#u32 : U32).val = 1 := by scalar_tac
        omega
    obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
    have hhashEq : (iter.iter.slice[iter.iter.i]).val = (hashes.val[iter.iter.i]'hlt').val := by
      subst hslice; rfl
    have hs0Val : s0.val = slot (hashes.val[iter.iter.i]'hlt').val cap.val := by
      rw [storage_slot_val hpos hpow hs0, hhashEq]
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨k, hkLt, hs1Val, hs1Zero, hs1Prev⟩ :=
      table_probe_loop_spec cap slots hpos hpow hlen (by rw [hs0Val]; exact Nat.mod_lt _ hpos) hs1
    obtain ⟨⟨_, back⟩, himut, hcall⟩ := bind_eq_ok hcall
    set eVal := (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 iter.iter.slice[iter.iter.i]) 32#i32) |||
      (UScalar.cast .U64 id)
    have hback : (back eVal).val = slots.val.set s1.val eVal := by
      rw [alloc.vec.Vec.index_mut_slice_index] at himut
      unfold alloc.vec.Vec.index_mut_usize at himut
      obtain ⟨_, _, himut⟩ := bind_eq_ok himut
      cases Result.ok_injective himut
      exact alloc.vec.Vec.set_val_eq slots s1 eVal
    have heVal : eVal.val = (hashes.val[iter.iter.i]'hlt').val * 2 ^ 32 + (iter.iter.i + 1) := by
      rw [table_pack_entry, hhashEq, hidVal]
    have hidLt32 : iter.iter.i + 1 < 2 ^ 32 := by rw [← hidVal]; exact id.bv.isLt
    have heMod : eVal.val % 2 ^ 32 = iter.iter.i + 1 := by
      rw [heVal, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidLt32]
    have heDiv : eVal.val / 2 ^ 32 = (hashes.val[iter.iter.i]'hlt').val := by
      rw [heVal, Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hidLt32, Nat.add_zero]
    have heNe : eVal.val ≠ 0 := by omega
    have hlen1 : (back eVal).val.length = cap.val := by rw [hback, List.length_set, hlen]
    have hs1Lt : s1.val < cap.val := by rw [hs1Val]; exact Nat.mod_lt _ hpos
    have hmapSet : (back eVal).val.map (·.val) = (slots.val.map (·.val)).set s1.val eVal.val := by
      rw [hback, List.map_set]
    have hLenS : (slots.val.map (·.val)).length = cap.val := by simp [hlen]
    have hLenSet : ((slots.val.map (·.val)).set s1.val eVal.val).length = cap.val := by
      rw [List.length_set, hLenS]
    have hpref1 : TablePrefixOK ((back eVal).val.map (·.val)) (hashes.val.map (·.val)) (iter.iter.i + 1) := by
      rw [hmapSet]
      refine ⟨by rw [hLenSet]; exact hpos, ?_, ?_, ?_, ?_⟩
      · intro s hs hne
        by_cases hss : s = s1.val
        · subst hss
          simp only [List.getElem_set_self, heMod, heDiv]
          exact ⟨by omega, by omega, by simp [hlt'], by simp⟩
        · have hsOld : s < (slots.val.map (·.val)).length := by rw [List.length_set] at hs; exact hs
          simp only [List.getElem_set_ne (Ne.symm hss)] at hne ⊢
          obtain ⟨hp, hltN, hltH, hdv⟩ := hpref.entries s hsOld hne
          exact ⟨hp, by omega, hltH, hdv⟩
      · intro sA sB hA hB hneA hneB hmod
        have hsA : sA < (slots.val.map (·.val)).length := by rw [List.length_set] at hA; exact hA
        have hsB : sB < (slots.val.map (·.val)).length := by rw [List.length_set] at hB; exact hB
        by_cases hA1 : sA = s1.val <;> by_cases hB1 : sB = s1.val
        · exact hA1.trans hB1.symm
        · subst hA1
          simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hB1), heMod] at hneB hmod
          obtain ⟨hp, hltN, -⟩ := hpref.entries sB hsB hneB
          omega
        · subst hB1
          simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hA1), heMod] at hneA hmod
          obtain ⟨hp, hltN, -⟩ := hpref.entries sA hsA hneA
          omega
        · simp only [List.getElem_set_ne (Ne.symm hA1), List.getElem_set_ne (Ne.symm hB1)] at hneA hneB hmod
          exact hpref.unique sA sB hsA hsB hneA hneB hmod
      · intro i hi hiH
        by_cases heq : i = iter.iter.i
        · subst heq
          refine ⟨k, by rw [hLenSet]; exact hkLt, ?_, ?_, ?_⟩
          · have hIdx : (slot ((hashes.val.map (·.val))[iter.iter.i]'hiH)
                ((slots.val.map (·.val)).set s1.val eVal.val).length + k) %
                ((slots.val.map (·.val)).set s1.val eVal.val).length = s1.val := by
              rw [hLenSet, List.getElem_map, hs1Val, hs0Val]
            simp only [hIdx, List.getElem_set_self]
            exact heNe
          · have hIdx : (slot ((hashes.val.map (·.val))[iter.iter.i]'hiH)
                ((slots.val.map (·.val)).set s1.val eVal.val).length + k) %
                ((slots.val.map (·.val)).set s1.val eVal.val).length = s1.val := by
              rw [hLenSet, List.getElem_map, hs1Val, hs0Val]
            simp only [hIdx, List.getElem_set_self]
            exact heMod
          · intro j hj
            have hIdxEq : (slot ((hashes.val.map (·.val))[iter.iter.i]'hiH)
                ((slots.val.map (·.val)).set s1.val eVal.val).length + j) %
                ((slots.val.map (·.val)).set s1.val eVal.val).length = (s0.val + j) % cap.val := by
              rw [hLenSet, List.getElem_map, hs0Val]
            have hneS1 : (s0.val + j) % cap.val ≠ s1.val := by
              intro hEq
              have hne := hs1Prev j hj
              have hEq' : (s0.val + j) % cap.val = (s0.val + k) % cap.val := hEq.trans hs1Val
              simp only [hEq'] at hne
              exact hne hs1Zero
            have hneS1' : (slot ((hashes.val.map (·.val))[iter.iter.i]'hiH)
                ((slots.val.map (·.val)).set s1.val eVal.val).length + j) %
                ((slots.val.map (·.val)).set s1.val eVal.val).length ≠ s1.val :=
              hIdxEq ▸ hneS1
            rw [List.getElem_set_ne hneS1'.symm]
            simp only [hIdxEq]
            rw [List.getElem_map]
            exact hs1Prev j hj
        · obtain ⟨ki, hkiLt, hkiNe, hkiMod, hkiPrev⟩ := hpref.reachable i (by omega) hiH
          refine ⟨ki, by rw [List.length_set]; exact hkiLt, ?_, ?_, ?_⟩
          · have hneS1 : (slot ((hashes.val.map (·.val))[i]'hiH) (slots.val.map (·.val)).length + ki) %
                (slots.val.map (·.val)).length ≠ s1.val := by
              intro hEq
              have hZeroS : (slots.val.map (·.val))[s1.val]'(by rw [hLenS]; exact hs1Lt) = 0 := by
                simp only [List.getElem_map, hs1Val]; exact hs1Zero
              simp only [hEq] at hkiNe
              exact hkiNe hZeroS
            simp only [List.length_set, List.getElem_set_ne hneS1.symm]
            exact hkiNe
          · have hneS1 : (slot ((hashes.val.map (·.val))[i]'hiH) (slots.val.map (·.val)).length + ki) %
                (slots.val.map (·.val)).length ≠ s1.val := by
              intro hEq
              have hZeroS : (slots.val.map (·.val))[s1.val]'(by rw [hLenS]; exact hs1Lt) = 0 := by
                simp only [List.getElem_map, hs1Val]; exact hs1Zero
              simp only [hEq] at hkiNe
              exact hkiNe hZeroS
            simp only [List.length_set, List.getElem_set_ne hneS1.symm]
            exact hkiMod
          · intro j hj
            have hjNe := hkiPrev j hj
            by_cases hEq : (slot ((hashes.val.map (·.val))[i]'hiH) (slots.val.map (·.val)).length + j) %
                (slots.val.map (·.val)).length = s1.val
            · simp only [List.length_set, hEq, List.getElem_set_self]; exact heNe
            · simp only [List.length_set, List.getElem_set_ne (Ne.symm hEq)]; exact hjNe
      · intro i j hi hj hiH hjH hij hHashEq k₁ k₂ hk₁ hk₂ hm₁ hm₂
        have hk₁C : k₁ < cap.val := hLenSet ▸ hk₁
        have hk₂C : k₂ < cap.val := hLenSet ▸ hk₂
        have hget : ∀ (idx : Nat) (hidx : idx < ((slots.val.map (·.val)).set s1.val eVal.val).length),
            ((slots.val.map (·.val)).set s1.val eVal.val)[idx]'hidx =
              if idx = s1.val then eVal.val
              else (slots.val.map (·.val))[idx]'(by rw [List.length_set] at hidx; exact hidx) := by
          intro idx hidx
          split
          · rename_i heq; subst heq; exact List.getElem_set_self ..
          · rename_i hne; exact List.getElem_set_ne (Ne.symm hne) ..
        by_cases hjCur : j = iter.iter.i
        · subst hjCur
          have hiOld : i < iter.iter.i := by omega
          have hSlotSame : slot ((hashes.val.map (·.val))[i]'hiH) cap.val = s0.val := by
            rw [hHashEq, List.getElem_map, hs0Val]
          have hm₂' : ((slots.val.map (·.val)).set s1.val eVal.val)[(s0.val + k₂) % cap.val]'(by rw [hLenSet]; exact Nat.mod_lt _ hpos) % 2 ^ 32 = iter.iter.i + 1 := by
            have hidxEq : (slot ((hashes.val.map (·.val))[i]'hiH) ((slots.val.map (·.val)).set s1.val eVal.val).length + k₂) %
                ((slots.val.map (·.val)).set s1.val eVal.val).length = (s0.val + k₂) % cap.val := by
              rw [hLenSet, hSlotSame]
            simpa only [hidxEq] using hm₂
          have hk₂S1 : (s0.val + k₂) % cap.val = s1.val := by
            by_contra hne
            rw [hget _ _, ite_eq_right hne] at hm₂'
            have hSlotLt : (s0.val + k₂) % cap.val < (slots.val.map (·.val)).length := by
              rw [hLenS]; exact Nat.mod_lt _ hpos
            have hneZ : (slots.val.map (·.val))[(s0.val + k₂) % cap.val]'hSlotLt ≠ 0 := by
              intro hz; rw [hz] at hm₂'; simp at hm₂'
            obtain ⟨_, hltN, -⟩ := hpref.entries _ hSlotLt hneZ
            omega
          have hk₂Eq : k₂ = k := add_mod_cancel_left hk₂C hkLt (hk₂S1.trans hs1Val)
          have hm₁' : ((slots.val.map (·.val)).set s1.val eVal.val)[(s0.val + k₁) % cap.val]'(by rw [hLenSet]; exact Nat.mod_lt _ hpos) % 2 ^ 32 = i + 1 := by
            have hidxEq : (slot ((hashes.val.map (·.val))[i]'hiH) ((slots.val.map (·.val)).set s1.val eVal.val).length + k₁) %
                ((slots.val.map (·.val)).set s1.val eVal.val).length = (s0.val + k₁) % cap.val := by
              rw [hLenSet, hSlotSame]
            simpa only [hidxEq] using hm₁
          have hk₁NeS1 : (s0.val + k₁) % cap.val ≠ s1.val := by
            intro hEq
            rw [hget _ _, ite_eq_left hEq, heMod] at hm₁'
            omega
          rw [hget _ _, ite_eq_right hk₁NeS1] at hm₁'
          have hs₁Lt : (s0.val + k₁) % cap.val < (slots.val.map (·.val)).length := by
            rw [hLenS]; exact Nat.mod_lt _ hpos
          have hs₁Ne : (slots.val.map (·.val))[(s0.val + k₁) % cap.val]'hs₁Lt ≠ 0 := by
            intro hz; rw [hz] at hm₁'; simp at hm₁'
          obtain ⟨ki, hkiLt, hkiNe, hkiMod, hkiPrev⟩ := hpref.reachable i hiOld hiH
          have hkiSlotEq : (slot ((hashes.val.map (·.val))[i]'hiH) (slots.val.map (·.val)).length + ki) %
              (slots.val.map (·.val)).length = (s0.val + ki) % cap.val := by
            rw [hLenS, hSlotSame]
          have hSlotEq : (s0.val + k₁) % cap.val = (s0.val + ki) % cap.val := by
            rw [← hkiSlotEq]
            exact hpref.unique _ _ hs₁Lt (Nat.mod_lt _ hpref.pos) hs₁Ne hkiNe (hm₁'.trans hkiMod.symm)
          have hk₁Eq : k₁ = ki := add_mod_cancel_left hk₁C (hLenS ▸ hkiLt) hSlotEq
          rw [hk₁Eq, hk₂Eq]
          by_contra hge
          have hleK : k ≤ ki := Nat.le_of_not_lt hge
          have hZeroS : (slots.val.map (·.val))[(s0.val + k) % cap.val]'(by rw [hLenS]; exact Nat.mod_lt _ hpos) = 0 := by
            simp only [List.getElem_map]; exact hs1Zero
          rcases Nat.eq_or_lt_of_le hleK with rfl | hltK
          · simp only [hkiSlotEq] at hkiNe
            exact hkiNe hZeroS
          · have hne := hkiPrev k hltK
            have hkSlotEq : (slot ((hashes.val.map (·.val))[i]'hiH) (slots.val.map (·.val)).length + k) %
                (slots.val.map (·.val)).length = (s0.val + k) % cap.val := by
              rw [hLenS, hSlotSame]
            simp only [hkSlotEq] at hne
            exact hne hZeroS
        · have hjOld : j < iter.iter.i := by omega
          have hiOld : i < iter.iter.i := by omega
          have hk₁NeS1 : (slot ((hashes.val.map (·.val))[i]'hiH) ((slots.val.map (·.val)).set s1.val eVal.val).length + k₁) %
              ((slots.val.map (·.val)).set s1.val eVal.val).length ≠ s1.val := by
            intro hEq
            rw [hget _ _, ite_eq_left hEq, heMod] at hm₁; omega
          have hk₂NeS1 : (slot ((hashes.val.map (·.val))[i]'hiH) ((slots.val.map (·.val)).set s1.val eVal.val).length + k₂) %
              ((slots.val.map (·.val)).set s1.val eVal.val).length ≠ s1.val := by
            intro hEq
            rw [hget _ _, ite_eq_left hEq, heMod] at hm₂; omega
          rw [hget _ _, ite_eq_right hk₁NeS1] at hm₁
          rw [hget _ _, ite_eq_right hk₂NeS1] at hm₂
          exact hpref.ordered i j hiOld hjOld hiH hjH hij hHashEq k₁ k₂
            (by rw [List.length_set] at hk₁; exact hk₁) (by rw [List.length_set] at hk₂; exact hk₂)
            (by simpa only [List.length_set] using hm₁) (by simpa only [List.length_set] using hm₂)
    exact ih { iter := { slice := iter.iter.slice, i := iter.iter.i + 1 }, count := cnt1 }
      (back eVal) out hslice hcnt1Val (by dsimp only; omega) hlen1 hpref1 hcall
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    have hiEq : iter.iter.i = hashes.val.length := by
      have hge' : hashes.val.length ≤ iter.iter.i := by
        rw [← hslice]; exact Nat.le_of_not_lt (by simpa [Slice.len] using hge)
      omega
    refine ⟨hpref.pos, ?_, hpref.unique, ?_, ?_⟩
    · intro s hs hne
      obtain ⟨hp, _, hltH, hdv⟩ := hpref.entries s hs hne
      exact ⟨hp, hltH, hdv⟩
    · intro i hi
      exact hpref.reachable i (by simp [hiEq] at hi ⊢; exact hi) hi
    · intro i j hi hj hij hEq k₁ k₂ hk₁ hk₂ hm₁ hm₂
      exact hpref.ordered i j (by simp [hiEq] at hi ⊢; exact hi)
        (by simp [hiEq] at hj ⊢; exact hj) hi hj hij hEq k₁ k₂ hk₁ hk₂ hm₁ hm₂

theorem storageTableSpec : StorageTableSpec := by
  intro hashes tbl h
  have hcap := table_capacity h
  simp only [capacityOK, decide_eq_true_eq] at hcap
  obtain ⟨hge16, hpow, _⟩ := hcap
  unfold storage.table at h
  have hmul := Usize.checked_mul_bv_spec (Slice.len hashes) 2#usize
  rcases hm : (Slice.len hashes).checked_mul 2#usize with _ | z
  · simp only [lift, Std.bind_ok, hm, core.option.Option.and_then, core.option.Option.expect, ofOption] at h
    obtain ⟨_, hf, _⟩ := bind_eq_ok h
    exact (fail_not_ok hf).elim
  rw [hm] at hmul
  simp only [lift, Std.bind_ok, hm, core.option.Option.and_then,
    core.num.Usize.checked_next_power_of_two.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.num.Usize.checked_next_power_of_two] at h
  split at h
  swap
  · simp only [core.option.Option.expect, ofOption, Std.bind_ok] at h
    obtain ⟨_, hf, _⟩ := bind_eq_ok h
    exact (fail_not_ok hf).elim
  rename_i hp
  simp only [core.option.Option.expect, ofOption, Std.bind_ok] at h
  obtain ⟨slots, hs, h⟩ := bind_eq_ok h
  obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit0
  cases Result.ok_injective hit0
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
  cases Result.ok_injective hiter
  set cap := core.cmp.impls.OrdUsize.max (Usize.ofNatCore z.val.nextPowerOfTwo hp) 16#usize
  have hsp := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 cap rfl
  rw [hs, WP.spec_ok] at hsp
  have hslotsLen : slots.val.length = cap.val := by rw [hsp.1, List.length_replicate]
  have hlenEq : tbl.val.length = cap.val := (table_loop_length cap _ slots tbl h).trans hslotsLen
  have hpos : 0 < cap.val := by omega
  have hpowCap : cap.val.isPowerOfTwo := by rw [← hlenEq]; exact hpow
  have hpref0 : TablePrefixOK (slots.val.map (·.val)) (hashes.val.map (·.val)) 0 := by
    refine ⟨by rw [List.length_map, hslotsLen]; exact hpos, ?_, ?_, fun _ hi => by omega, fun _ _ hi => by omega⟩
    · intro s hs0 hne
      exfalso; apply hne
      simp only [hsp.1, List.map_replicate, List.getElem_replicate]; rfl
    · intro s₁ _ h₁ _ hne
      exfalso; apply hne
      simp only [hsp.1, List.map_replicate, List.getElem_replicate]; rfl
  exact table_loop0_spec hashes cap hpos hpowCap _ slots tbl rfl rfl (Nat.zero_le _) hslotsLen hpref0 h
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


theorem writeHintsFreshSpec : WriteHintsFreshSpec := by
  sorry
/-! ### 3. Proved assembly of `FreshWriterDecodes` from the section specs -/

theorem arena_cells_of_uncached {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T}
    (hu : ArenaUncachedMatches a) {i : Nat} (hi : i < arenaLen a) :
    ∃ x, arenaCell a i = some x :=
  let ⟨v, hv, _⟩ := hu i hi; ⟨v, hv⟩

theorem decodeAll_of_fn {α : Type} {dec : Nat → Option α} {xs : List α}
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

theorem mapM_range_of_fn {α : Type} {f : Nat → Option α} {xs : List α}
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

theorem nodup_of_inj_get {α : Type} {xs : List α}
    (hinj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j) :
    xs.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  exact Fin.ext (hinj i j hi hj heq)

/-- Complete assembly of `FreshWriterDecodes` from the 10 decomposed fresh section/table/hints specs
plus `FreshProof`'s declaration visit (`decls_fresh`, `decls_loop0_writes`, `sorted_sources_agrees`). -/
theorem attach_map_getElem {n : Nat} {α : Type}
    (f : {i : Nat // i ∈ List.range n} → α) (i : Nat) (hi : i < n) :
    ((List.range n).attach.map f)[i]'(by simp; exact hi) = f ⟨i, List.mem_range.mpr hi⟩ := by
  simp

private theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

-- One proof walks the encoder run over all twenty sections, past the default heartbeats.
set_option maxHeartbeats 1000000 in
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
  intro hkl hsl W wi si abs input bootstrap source w0 w val fp boot reg hs hfp hok hnew hbody hchk hboot
  have hx0 := writer_new hs hnew
  unfold encodeBody at hbody
  obtain ⟨pool0, hp0, hbody⟩ := bind_eq_ok hbody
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
  simp only [Std.bind_ok] at hbody
  obtain ⟨⟨r10, x10⟩, h10, hbody⟩ := bind_eq_ok hbody
  cases r10 with
  | Err e => exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  obtain ⟨s2, hs2, hbody⟩ := bind_eq_ok hbody
  cases Result.ok_injective hs2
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
    have hbd := hok.termStoreWF.packed.bounded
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
  -- Apply all 10 fresh section specs + FreshProof's decls visit
  obtain ⟨d1, c1, packedWs, hx1, _, hv1, hs1, hpl, hpRaw, ⟨fnPairs, hfnLen, hfnGet, hfnPerm⟩,
    ⟨fbPairs, hfbLen, hfbGet, hfbOK, hfbMem⟩⟩ := hPacked wi si abs input val x1 fnames fbounds hs hok h1 _ _ hx0
  obtain ⟨d2, c2, extraWs, hx2, _, hv2, hs2, hel, heGet⟩ := hExtra wi si abs input x1 x2 hs hok h2 _ _ hx1
  obtain ⟨d3, c3, laWs, hx3, _, hv3, hs3, hlal, hlaGet⟩ := hLevelArgs wi si abs input x2 x3 hs hok h3 _ _ hx2
  obtain ⟨d4, c4, wmWs, hx4, _, hv4, hs4, hwml, hwmGet⟩ := hWideMasks wi si abs input x3 x4 hs hok h4 _ _ hx3
  obtain ⟨hpe5, hNatsW⟩ := hNats wi si abs input x4 x5 pool0 pool1 hs hok h5
  obtain ⟨d5, c5, natWs, hx5, _, hv5, hs5, hnatl, hnatDec⟩ := hNatsW _ _ hx4
  obtain ⟨hpe6, hStrsW⟩ := hStrs wi si abs input x5 x6 pool1 pool2 hs hok h6
  obtain ⟨d6, c6, strWs, hx6, _, hv6, hs6, hstrl, hstrDec⟩ := hStrsW _ _ hx5
  obtain ⟨hlhLen, hlhHash, hLevelsW⟩ := hLevels wi si abs input x6 x7 lh hs hok h7
  obtain ⟨d7, c7, lvlWs, hx7, _, hv7, hs7, hlvll, hlvlDec⟩ := hLevelsW _ _ hx6
  obtain ⟨hpe8, hnhLen, hdhLen, hnhHash, hdhHash, hNamesW⟩ :=
    hNames wi si abs input x7 x8 pool2 pool3 tn nh dh hs hok htnVal h8
  obtain ⟨d8, c8, nmWs, hx8, _, hv8, hs8, hnml, hnmDec⟩ := hNamesW _ _ hx7
  -- Decls visit (reusing FreshProof)
  obtain ⟨vSrc, idx0, hvSrc, hidx0, hloop⟩ := decls_fresh h9
  obtain ⟨hasc, hres, habs⟩ := sorted_sources_agrees input.env.decls vSrc hok.writerInput.flat hvSrc
  have hkeys0 := decls_loop0_keys _ _ _ _ _ _ hloop
  simp only [hidx0, List.length_replicate] at hkeys0
  have htn32 : tn.val < 2 ^ 32 := by rw [← narrow_val hnameCount]; exact nameCount.bv.isLt
  have hvlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys0 e he)
  simp only [List.length_map] at hvlen
  have hwr := decls_loop0_writes hs _ _ _ _ _ _ hloop
  simp only at hwr
  obtain ⟨es, recs, hS, hF, hext9, hidxA, hkeys, d9, c9, hx9, -, hv9⟩ :=
    hwr d8 c8 hx8 (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega)
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hx9 h10
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hx10 h11
  obtain ⟨d12, c12, hintWs, htblWs, hx12, _, hv12, hs12a, hs12b, hhintEven, hhtblLen, hHintsPost⟩ :=
    hHints wi si abs input x11 x12 nodeCount nameCount totalKeys hkl hs hok hnodeCountVal hnameCountVal
      htotVal h12 _ _ hx11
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
      if j = 10 then secView d10 c10 10 ++ pool4.bytes.val
      else if j = 9 then secView d9 c9 9 ++ leBytes32 pool4.words.val
      else if j = 8 then secView d8 c8 8 ++ leBytes32 recs.flatten
      else secView d8 c8 j := by
    intro j hj
    rw [hv12 j (by simp [HINTS]; omega) (by simp [HINT_TABLE]; omega)]
    by_cases h10 : j = 10
    · subst h10; simp only [hv11 10, sec_BYTES_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv11 j, sec_BYTES_val, ite_eq_right h10, ite_eq_right h10]
    by_cases h9' : j = 9
    · subst h9'; simp only [hv10 9, sec_WORDS_val, alloc.vec.Vec.deref, Slice.from_val, ↓reduceIte]
    rw [hv10 j, sec_WORDS_val, ite_eq_right h9', ite_eq_right h9']
    by_cases h8' : j = 8
    · subst h8'; simp only [hv9 8, sec_DECLS_val, ↓reduceIte]
    rw [hv9 j, sec_DECLS_val, ite_eq_right h8', ite_eq_right h8']
  have hsec_empty_up_to_8 : ∀ j, 8 ≤ j → secView d8 c8 j = List.nil := by
    intro j hj
    rw [hv8 j (by simp [NAMES]; omega), hv7 j (by simp [LEVELS]; omega),
      hv6 j (by simp [STRS]; omega), hv5 j (by simp [NATS]; omega),
      hv4 j (by simp [WIDE_MASKS]; omega), hv3 j (by simp [LEVEL_ARGS]; omega),
      hv2 j (by simp [EXTRA]; omega), hv1 j (by simp [PACKED_NODES]; omega), secView_nil]
  have hsec_empty_up_to_12 : ∀ j, 13 ≤ j → secView d12 c12 j = List.nil := by
    intro j hj
    rw [hv12 j (by simp [HINTS]; omega) (by simp [HINT_TABLE]; omega), hv11 j, hv10 j, hv9 j]
    simp only [sec_BYTES_val, sec_WORDS_val, sec_DECLS_val,
      show j ≠ 10 by omega, show j ≠ 9 by omega, show j ≠ 8 by omega, ↓reduceIte]
    exact hsec_empty_up_to_8 j (by omega)
  have hsec0 : (closedSecs dF cF).getD (PACKED_NODES - 1) List.nil = leBytes32 packedWs := by
    rw [show PACKED_NODES - 1 = 0 from rfl, hsec 0 (by decide), hv_all 0]
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, hv_lo 0 (by decide)]
    rw [hv8 0 (by decide), hv7 0 (by decide), hv6 0 (by decide), hv5 0 (by decide),
      hv4 0 (by decide), hv3 0 (by decide), hv2 0 (by decide)]
    rw [show (0 : Nat) = PACKED_NODES - 1 from rfl, hs1, secView_nil]; rfl
  have hsec1 : (closedSecs dF cF).getD (EXTRA - 1) List.nil = leBytes32 extraWs := by
    rw [show EXTRA - 1 = 1 from rfl, hsec 1 (by decide), hv_all 1]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 1 (by decide)]
    rw [hv8 1 (by decide), hv7 1 (by decide), hv6 1 (by decide), hv5 1 (by decide),
      hv4 1 (by decide), hv3 1 (by decide)]
    rw [show (1 : Nat) = EXTRA - 1 from rfl, hs2, hv1 _ (by decide), secView_nil]; rfl
  have hsec2 : (closedSecs dF cF).getD (LEVEL_ARGS - 1) List.nil = leBytes32 laWs := by
    rw [show LEVEL_ARGS - 1 = 2 from rfl, hsec 2 (by decide), hv_all 2]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 2 (by decide)]
    rw [hv8 2 (by decide), hv7 2 (by decide), hv6 2 (by decide), hv5 2 (by decide),
      hv4 2 (by decide)]
    rw [show (2 : Nat) = LEVEL_ARGS - 1 from rfl, hs3, hv2 _ (by decide), hv1 _ (by decide), secView_nil]; rfl
  have hsec3 : (closedSecs dF cF).getD (WIDE_MASKS - 1) List.nil = leBytes64 wmWs := by
    rw [show WIDE_MASKS - 1 = 3 from rfl, hsec 3 (by decide), hv_all 3]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 3 (by decide)]
    rw [hv8 3 (by decide), hv7 3 (by decide), hv6 3 (by decide), hv5 3 (by decide)]
    rw [show (3 : Nat) = WIDE_MASKS - 1 from rfl, hs4, hv3 _ (by decide), hv2 _ (by decide),
      hv1 _ (by decide), secView_nil]; rfl
  have hsec4 : (closedSecs dF cF).getD (NATS - 1) List.nil = leBytes32 natWs := by
    rw [show NATS - 1 = 4 from rfl, hsec 4 (by decide), hv_all 4]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 4 (by decide)]
    rw [hv8 4 (by decide), hv7 4 (by decide), hv6 4 (by decide)]
    rw [show (4 : Nat) = NATS - 1 from rfl, hs5, hv4 _ (by decide), hv3 _ (by decide),
      hv2 _ (by decide), hv1 _ (by decide), secView_nil]; rfl
  have hsec5 : (closedSecs dF cF).getD (STRS - 1) List.nil = leBytes32 strWs := by
    rw [show STRS - 1 = 5 from rfl, hsec 5 (by decide), hv_all 5]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 5 (by decide)]
    rw [hv8 5 (by decide), hv7 5 (by decide)]
    rw [show (5 : Nat) = STRS - 1 from rfl, hs6, hv5 _ (by decide), hv4 _ (by decide),
      hv3 _ (by decide), hv2 _ (by decide), hv1 _ (by decide), secView_nil]; rfl
  have hsec6 : (closedSecs dF cF).getD (LEVELS - 1) List.nil = leBytes32 lvlWs := by
    rw [show LEVELS - 1 = 6 from rfl, hsec 6 (by decide), hv_all 6]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 6 (by decide)]
    rw [hv8 6 (by decide)]
    rw [show (6 : Nat) = LEVELS - 1 from rfl, hs7, hv6 _ (by decide), hv5 _ (by decide),
      hv4 _ (by decide), hv3 _ (by decide), hv2 _ (by decide), hv1 _ (by decide), secView_nil]; rfl
  have hsec7 : (closedSecs dF cF).getD (NAMES - 1) List.nil = leBytes32 nmWs := by
    rw [show NAMES - 1 = 7 from rfl, hsec 7 (by decide), hv_all 7]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 7 (by decide)]
    rw [show (7 : Nat) = NAMES - 1 from rfl, hs8, hv7 _ (by decide), hv6 _ (by decide),
      hv5 _ (by decide), hv4 _ (by decide), hv3 _ (by decide), hv2 _ (by decide), hv1 _ (by decide), secView_nil]; rfl
  have hsec8 : (closedSecs dF cF).getD (DECLS - 1) List.nil = leBytes32 recs.flatten := by
    rw [show DECLS - 1 = 8 from rfl, hsec 8 (by decide), hv_all 8]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 8 (by decide), hsec_empty_up_to_8 8 (by omega), List.nil_append]
  have hsec9 : (closedSecs dF cF).getD (WORDS - 1) List.nil = leBytes32 pool4.words.val := by
    rw [show WORDS - 1 = 9 from rfl, hsec 9 (by decide), hv_all 9]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv_lo 9 (by decide), hv9 9, sec_DECLS_val,
      hsec_empty_up_to_8 9 (by omega), List.nil_append]
  have hsec10 : (closedSecs dF cF).getD (BYTES - 1) List.nil = pool4.bytes.val := by
    rw [show BYTES - 1 = 10 from rfl, hsec 10 (by decide), hv_all 10]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv_lo 10 (by decide), hv10 10, sec_WORDS_val,
      hv9 10, sec_DECLS_val, hsec_empty_up_to_8 10 (by omega), List.nil_append]
  have hsec11 : (closedSecs dF cF).getD (HINTS - 1) List.nil = leBytes32 hintWs := by
    rw [show HINTS - 1 = 11 from rfl, hsec 11 (by decide), hv_all 11]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (11 : Nat) = HINTS - 1 from rfl, hs12a, hv11 _, hv10 _, hv9 _]
    simp only [HINTS, sec_BYTES_val, sec_WORDS_val, sec_DECLS_val, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte, hsec_empty_up_to_8 11 (by omega), List.nil_append]
  have hsec12 : (closedSecs dF cF).getD (HINT_TABLE - 1) List.nil = leBytes32 htblWs := by
    rw [show HINT_TABLE - 1 = 12 from rfl, hsec 12 (by decide), hv_all 12]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (12 : Nat) = HINT_TABLE - 1 from rfl, hs12b, hv11 _, hv10 _, hv9 _]
    simp only [HINT_TABLE, sec_BYTES_val, sec_WORDS_val, sec_DECLS_val, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte, hsec_empty_up_to_8 12 (by omega), List.nil_append]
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
  -- PoolReads and PoolIn at base 0
  have hreads : PoolReads B dir (wordsN pool4.words.val) (bytesN pool4.bytes.val) := by
    simp only [hBdef, hb]; rw [← hdd]; exact stream_poolReads h20 hmax hsec9 hsec10
  have hb0 : pool4.words_base.val = 0 ∧ pool4.bytes_base.val = 0 := by
    unfold snapshot.encode.Pools.new at hp0
    cases Result.ok_injective hp0
    have e := ((hpe5.trans hpe6).trans hpe8).trans hext9
    exact ⟨by rw [e.1]; rfl, by rw [e.2.1]; rfl⟩
  have hin4 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool4 :=
    ⟨by rw [hb0.1]; simp, by rw [hb0.2]; simp, by rw [hb0.1]; exact Nat.zero_le _, by rw [hb0.2]; exact Nat.zero_le _⟩
  have hin3 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool3 := hin4.of_ext hext9
  have hin2 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool2 := hin3.of_ext hpe8
  have hin1 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool1 := hin2.of_ext hpe6
  -- Directory counts
  have hcPacked : dir.countOf PACKED_NODES = arenaLen input.t.scope.packed := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec0, leBytes32_length, hpl]
    simp [PACKED_NODES, widths]; omega
  have hcExtra : dir.countOf EXTRA = arenaLen input.t.scope.extra := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec1, leBytes32_length, hel]
    simp [EXTRA, widths]; omega
  have hcLA : dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec2, leBytes32_length, hlal]
    simp [LEVEL_ARGS, widths]
  have hcWM : dir.countOf WIDE_MASKS = arenaLen input.t.scope.wide_masks := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec3, leBytes64_length, hwml]
    simp [WIDE_MASKS, widths]
  have hcNats : dir.countOf NATS = arenaLen input.t.scope.nats := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec4, leBytes32_length, hnatl]
    simp [NATS, widths]; omega
  have hcStrs : dir.countOf STRS = arenaLen input.t.scope.strs := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec5, leBytes32_length, hstrl]
    simp [STRS, widths]; omega
  have hcLevels : dir.countOf LEVELS = arenaLen input.t.u.levels := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec6, leBytes32_length, hlvll]
    simp [LEVELS, widths]; omega
  have hcNames : dir.countOf NAMES = tn.val := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec7, leBytes32_length, hnml]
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
  -- Word/record readback helpers for every section
  have hu32Packed : ∀ j (hj : j < packedWs.length), u32At B dir PACKED_NODES j = some (packedWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec0
      (by rw [leBytes32_length, hpl]; simp [PACKED_NODES, widths]; omega) hj
  have hu32Extra : ∀ j (hj : j < extraWs.length), u32At B dir EXTRA j = some (extraWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec1
      (by rw [leBytes32_length, hel]; simp [EXTRA, widths]; omega) hj
  have hu32LA : ∀ j (hj : j < laWs.length), u32At B dir LEVEL_ARGS j = some (laWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec2
      (by rw [leBytes32_length]; simp [LEVEL_ARGS, widths]) hj
  have hu64WM : ∀ j (hj : j < wmWs.length), u64At B dir WIDE_MASKS j = some (wmWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u64At_sec h20 hmax (by decide) (by decide) hsec3
      (by rw [leBytes64_length]; simp [WIDE_MASKS, widths]) hj
  have hu32Nats : ∀ j (hj : j < natWs.length), u32At B dir NATS j = some (natWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec4
      (by rw [leBytes32_length, hnatl]; simp [NATS, widths]; omega) hj
  have hu32Strs : ∀ j (hj : j < strWs.length), u32At B dir STRS j = some (strWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec5
      (by rw [leBytes32_length, hstrl]; simp [STRS, widths]; omega) hj
  have hu32Levels : ∀ j (hj : j < lvlWs.length), u32At B dir LEVELS j = some (lvlWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec6
      (by rw [leBytes32_length, hlvll]; simp [LEVELS, widths]; omega) hj
  have hu32Names : ∀ j (hj : j < nmWs.length), u32At B dir NAMES j = some (nmWs[j]'hj).val := by
    intro j hj; simp only [hBdef, hb]; rw [← hdd]
    exact u32At_sec h20 hmax (by decide) (by decide) hsec7
      (by rw [leBytes32_length, hnml]; simp [NAMES, widths]; omega) hj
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
  -- Decode NATS, STRS, FREE_BOUNDS, FREE_NAMES
  have hdecNat : ∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
      arenaCell input.t.scope.nats i = some n → decodeNat B dir i = some n.val :=
    hnatDec B dir _ _ hreads hin1 hcNats (fun i hi => u32Slice_of_drop hu32Nats (by rw [← hdd, streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) (by rw [hsec4, leBytes32_length, hnatl]; simp [NATS, widths]; omega), hsec4, leBytes32_length, hnatl]; omega) hnatl hi)
  have hdecStr : ∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
      arenaCell input.t.scope.strs i = some s → decodeStr B dir i = some s :=
    hstrDec B dir _ _ hreads hin2 hcStrs (fun i hi => u32Slice_of_drop hu32Strs (by rw [← hdd, streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) (by rw [hsec5, leBytes32_length, hstrl]; simp [STRS, widths]; omega), hsec5, leBytes32_length, hstrl]; omega) hstrl hi)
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
  -- Decode LEVELS
  have hdecLvl : ∀ i (_ : i < arenaLen input.t.u.levels) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u → decodeLevel B dir i = some (levelView u) :=
    hlvlDec B dir hcLevels (fun i hi => u32Slice_of_drop hu32Levels (by rw [← hdd, streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) (by rw [hsec6, leBytes32_length, hlvll]; simp [LEVELS, widths]; omega), hsec6, leBytes32_length, hlvll]; omega) hlvll hi)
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
  -- Decode NAMES (keys and display)
  obtain ⟨hdecName, hdecDisp⟩ := hnmDec B dir _ _ hreads hin3 hcNames
    (fun i hi => u32Slice_of_drop hu32Names (by rw [← hdd, streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) (by rw [hsec7, leBytes32_length, hnml]; simp [NAMES, widths]; omega), hsec7, leBytes32_length, hnml]; omega) hnml hi)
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
  -- Decode DECLS (reusing FreshProof)
  have hrl : recs.length = es.length := hF.length_eq
  have hallD : ∀ i (hi : i < recs.length),
      (recs[i]'hi).length = 8 ∧ RecReads pool4 (es[i]'(hrl ▸ hi)).1 (es[i]'(hrl ▸ hi)).2 (recs[i]'hi) :=
    fun i hi => (List.forall₂_iff_get.mp hF).2 i hi (hrl ▸ hi)
  have hl8 : ∀ r ∈ recs, r.length = 8 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr; exact (hallD i hi).1
  have hflen := flatten_length8 recs hl8
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrecD : ∀ i (hi : i < recs.length), record B dir DECLS 8 i = some (wordsN recs[i]) := by
    intro i hi; unfold record; simp only [hBdef, hb]
    rw [← hdd, u32Slice_sec h20 hmax (by decide) (by decide) hsec8 hdivD (by rw [hflen]; omega),
      Nat.mul_comm, flatten_record recs hl8 i hi]
  have hdecodeD : ∀ i (hi : i < es.length), ∃ row, decodeDecl B dir i = some (es[i].1.val, row) ∧
      declK row = some { es[i].2 with «name» := es[i].1 } :=
    fun i hi => (hallD i (by omega)).2 _ _ _ _ i hreads hin4 (hrecD i (by omega))
  have hcD : dir.countOf DECLS = es.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec8, leBytes32_length, hflen, ← hrl]
    simp [DECLS, widths]; omega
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
      declK (declArr[i]'(by omega)) = some { es[i].2 with «name» := es[i].1 } ∧
      (declArr[i]'(by omega)).name = es[i].1.val := by
    intro i hi
    have hget : declArr[i]'(by omega) = (hdecodeD i hi).choose := by simp only [declArr, Array.getElem_map, List.getElem_toArray]; exact congrArg Prod.snd (attach_map_getElem _ i hi)
    rw [hget]
    have hk := (hdecodeD i hi).choose_spec.2
    refine ⟨hk, ?_⟩
    have hv := declK_some hk
    have := congrArg (fun r : RowView Nat => r.name) hv
    simpa [declV] using this.symm
  -- Decode PACKED_NODES and Metadata via PackedDecodeRoundTripSpec
  have hpackRec : ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
      (rw : Array U32 4#usize),
      arenaCell input.t.scope.packed i = some p →
      scope_backend.PackedNode.to_raw_words p = Result.ok rw →
      record B dir PACKED_NODES 4 i = some (wordsN rw.val) := by
    intro i hi p rw hp hrw
    obtain ⟨rw', hrw', hdrop⟩ := hpRaw i hi p hp
    rw [hrw] at hrw'; cases Result.ok_injective hrw'
    rw [← hdrop]
    exact u32Slice_of_drop hu32Packed (by rw [← hdd, streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) (by rw [hsec0, leBytes32_length, hpl]; simp [PACKED_NODES, widths]; omega), hsec0, leBytes32_length, hpl]; omega) hpl hi
  have hextraRec : ∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
      arenaCell input.t.scope.extra i = some pair →
      record B dir EXTRA 2 i = some (wordsN pair.val) := by
    intro i hi pair hp
    rw [← heGet i hi pair hp]
    exact u32Slice_of_drop hu32Extra (by rw [← hdd, streamDir_lo _ _ _ (by decide) (by decide), streamDir_hi _ _ _ (by decide) (by decide) (by rw [hsec1, leBytes32_length, hel]; simp [EXTRA, widths]; omega), hsec1, leBytes32_length, hel]; omega) hel hi
  obtain ⟨nodesArr, metaArr, hdecNodes, hdecMeta, hnodesRows, hmetaAgree⟩ :=
    hDecode input B dir keyList.toArray dispList.toArray lvlList.toArray declArr input.count.val reg
      fbPairs hok hcPacked hcExtra hcLA hcWM hcNats hcStrs hpackRec hextraRec
      (fun i hi w hw => by rw [← hlaGet i (by omega) w hw]; exact hu32LA i (by omega))
      (fun i hi w hw => by rw [← hwmGet i (by omega) w hw]; exact hu64WM i (by omega))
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
  have hkeq : es.map (·.1) = vSrc.val.map (·.1) := by
    suffices ∀ (l1 : List (U32 × env.Decl)) (l2 : List (U32 × storage.producer.SortedSource)),
        List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead input.env.decls p.1 p.2 e.2) l1 l2 →
          l1.map (·.1) = l2.map (·.1) from this _ _ hS
    intro l1 l2 hl; induction hl with | nil => rfl | cons he _ ih => simp [he.1, ih]
  have hasc' : (es.map fun e => e.1.val).Pairwise (· < ·) := by
    have : es.map (fun e => e.1.val) = vSrc.val.map (fun e => e.1.val) := by
      rw [show (fun e : U32 × env.Decl => e.1.val) = (fun k : U32 => k.val) ∘ Prod.fst from rfl,
        ← List.map_map, hkeq, List.map_map]; rfl
    rw [this]; exact hasc
  have hdeclsAsc : V.decls.toList.Pairwise (fun r s => r.name < s.name) := by
    have hmap : V.decls.toList.map (fun r => r.name) = es.map (fun e => e.1.val) := by
      refine List.ext_getElem (by simp [hVdc, hdeclSize]) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, Array.getElem_toList]
      exact (hdeclK i (by simp [hVdc, hdeclSize] at hi₁; exact hi₁)).2
    have hpw := List.pairwise_map.mp (hmap.symm ▸ hasc')
    exact hpw
  have hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) := by
    intro k
    refine ⟨fun d hd => ?_, fun hn => habs k (fun s hs => ?_)⟩
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hjv : j < vSrc.val.length := hF2.1 ▸ hj
      obtain ⟨hk1, er, a, her, ha, had⟩ := hF2.2 j hj hjv
      obtain ⟨er', d', her', ha', hl⟩ := hres vSrc.val[j] (List.getElem_mem hjv)
      simp only [List.get_eq_getElem] at hk1 her ha had
      rw [hjd] at hk1 had; simp only at hk1 had
      rw [her] at her'; cases Result.ok_injective her'
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hk1, ← had]; exact hl
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hs
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hje : j < es.length := hF2.1.symm ▸ hj
      have hk1 := (hF2.2 j hje hj).1
      simp only [List.get_eq_getElem] at hk1; rw [hjd] at hk1; simp only at hk1
      exact hn es[j].2 (by rw [← hk1]; exact List.getElem_mem hje)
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
      have hdk' : declK V.decls[j] = some { es[j].2 with «name» := es[j].1 } := hdk
      rw [hlook']; simp only [hdk']; rw [hkeq']
      have hnameEq : { es[j].2 with «name» := k } = es[j].2 := by
        have := hok.writerInput.keyName k es[j].2 hlook'
        cases hdd' : es[j].2
        simp only [hdd'] at this ⊢
        congr 1; exact this.symm
      rw [hnameEq]; rfl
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
  replace hidxA : wordsN idx.val = idxAfter (wordsN idx0.val) 0 es := hidxA
  have hidxlen : idx.val.length = tn.val := by
    have := congrArg List.length hidxA
    simp only [wordsN, List.length_map, idxAfter_length] at this
    rw [this, hidx0, List.length_replicate]
  have hdivI : (leBytes32 idx.val).length % widths.getD (DECL_INDEX - 1) 0 = 0 := by
    rw [leBytes32_length]; simp [DECL_INDEX, widths]
  have hcI : dir.countOf DECL_INDEX = tn.val := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec16, leBytes32_length, hidxlen]
    simp [DECL_INDEX, widths]
  have hkeys' : ∀ e ∈ es, e.1.val < tn.val := fun e he => by simpa [hidx0] using hkeys e he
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
      simp only [wordsN, hidx0, List.length_map, List.length_replicate]; exact hkeys' e he) k] at e1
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
    | none => rw [hf] at e1; simp [wordsN, hidx0, hkt] at e1; exact e1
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
     hpackRec, hextraRec,
     fun i hi w hw => by rw [← hlaGet i (by omega) w hw]; exact hu32LA i (by omega),
     fun i hi w hw => by rw [← hwmGet i (by omega) w hw]; exact hu64WM i (by omega),
     hdecNat, hdecStr, hbootSec⟩⟩
  refine ⟨⟨dir, hload, hkeysNodup, hlookN, hlookD, hlookL, hdeclsAsc, hdeclBound, hdeclIdx,
    hhintIds, hfreePairwise, fnPairs, hfnPairsDec, hfreeSpecEq ▸ hfnPerm⟩, hmetaAgree, hbootDec.2⟩

end Layered.Check
