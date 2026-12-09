import Layered.Check.StorageBase
import Layered.Check.EnvTransaction
import Layered.Check.EnvInvariant
import Layered.Check.Iter
import LeapRefinement.Image.WriterHost
import LeapRefinement.Terms.Arena
import LeapRefinement.Image.WriterAgree
import LeapRefinement.Image.WriterSource

/-!
# Reads of a base across sealing and sharing

A base whose chunks tile its sealed range from its prefix (`BaseLayout`) reads, in its chunk range,
the value of the chunk that covers the index (`tileGet`, `get_flat`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Models Leap.Refinement.Terms
open Leap.EndStatement (arenaCell)

namespace Layered.Check

/-- Chunks that tile `[s, e)`: each starts where the previous one ends. -/
def ChunksTile {T : Type} : Nat → List (storage.Chunk T) → Nat → Prop
  | s, [], e => s = e
  | s, c :: cs, e => c.start.val = s ∧ ChunksTile (s + c.values.val.length) cs e

/-- The value at `i` of the chunk covering `i`, if any. -/
def tileGet {T : Type} : List (storage.Chunk T) → Nat → Option T
  | [], _ => none
  | c :: cs, i =>
    if c.start.val ≤ i ∧ i < c.start.val + c.values.val.length then c.values.val[i - c.start.val]?
    else tileGet cs i

/-- The layout a base's reads rely on: its length equations (`BaseLenWF`), and, for a flat part,
the image prefix within the sealed part and chunks tiling the sealed part from the prefix. -/
structure BaseLayout {T : Type} (b : storage.Base T) : Prop where
  len : BaseLenWF b
  tiles : ∀ f, b.flat = some f → f.prefix_len.val ≤ f.sealed_len.val ∧
    ChunksTile f.prefix_len.val f.chunks.val f.sealed_len.val

theorem ChunksTile.le {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)}, ChunksTile s cs e → s ≤ e
  | _, _, [], h => Nat.le_of_eq h
  | _, _, _ :: _, ⟨_, h⟩ => Nat.le_trans (Nat.le_add_right _ _) (ChunksTile.le h)

theorem ChunksTile.start_ge {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)}, ChunksTile s cs e →
    ∀ c ∈ cs, s ≤ c.start.val
  | _, _, [], _, _, hc => absurd hc List.not_mem_nil
  | _, _, d :: _, ⟨hd, h⟩, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_of_eq hd.symm
    · exact Nat.le_trans (Nat.le_add_right _ _) (ChunksTile.start_ge h c hc)

theorem ChunksTile.append {T : Type} : ∀ {s m : Nat} {cs : List (storage.Chunk T)} (c : storage.Chunk T),
    ChunksTile s cs m → c.start.val = m → ChunksTile s (cs ++ [c]) (m + c.values.val.length)
  | _, _, [], c, h, hc => by
    simp only [ChunksTile] at h; subst h
    exact ⟨hc, rfl⟩
  | _, _, _ :: _, c, ⟨hd, h⟩, hc => ⟨hd, ChunksTile.append c h hc⟩

theorem tileGet_append_old {T : Type} : ∀ {s m : Nat} {cs : List (storage.Chunk T)}
    (c : storage.Chunk T) {i : Nat}, ChunksTile s cs m → c.start.val = m → i < m →
      tileGet (cs ++ [c]) i = tileGet cs i
  | _, _, [], c, i, _, hc, hi => by
    simp only [List.nil_append, tileGet]
    rw [ite_eq_right (by omega)]
  | _, _, _ :: _, c, _, ⟨_, h⟩, hc, hi => by
    simp only [List.cons_append, tileGet]
    split
    · rfl
    · exact tileGet_append_old c h hc hi

theorem tileGet_append_new {T : Type} : ∀ {s m : Nat} {cs : List (storage.Chunk T)}
    (c : storage.Chunk T) {i : Nat}, ChunksTile s cs m → c.start.val = m → m ≤ i →
      tileGet (cs ++ [c]) i = c.values.val[i - m]?
  | _, _, [], c, i, h, hc, hi => by
    simp only [ChunksTile] at h; subst h
    simp only [List.nil_append, tileGet, hc]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]
  | _, _, _ :: _, c, _, ⟨_, h⟩, hc, hi => by
    have := ChunksTile.le h
    simp only [List.cons_append, tileGet]
    rw [ite_eq_right (by omega)]
    exact tileGet_append_new c h hc hi

/-- In a tiling of `[s, e)`, an index of the range has a cut: the chunks starting at or before it
are the first `k`, and the `k`-th covers it and gives `tileGet`. -/
theorem ChunksTile.cut {T : Type} : ∀ {s e : Nat} {cs : List (storage.Chunk T)} {i : Nat},
    ChunksTile s cs e → s ≤ i → i < e →
    ∃ k, ∃ hk : 0 < k ∧ k ≤ cs.length,
      (∀ (j : Nat) (hj : j < cs.length), (cs[j].start.val ≤ i ↔ j < k)) ∧
      cs[k - 1].start.val ≤ i ∧ tileGet cs i = cs[k - 1].values.val[i - cs[k - 1].start.val]?
  | _, _, [], _, h, hs, hi => by simp only [ChunksTile] at h; omega
  | s, e, c :: cs, i, ⟨hc, h⟩, hs, hi => by
    by_cases hin : i < s + c.values.val.length
    · refine ⟨1, ⟨by omega, by simp⟩, fun j hj => ?_, by simp [hc, hs], ?_⟩
      · cases j with
        | zero => simp [hc, hs]
        | succ j =>
          have := ChunksTile.start_ge h _ (List.getElem_mem (l := cs) (n := j) (by simpa using hj))
          simp only [List.getElem_cons_succ]
          omega
      · simp only [tileGet, Nat.sub_self, List.getElem_cons_zero]
        rw [ite_eq_left (by omega)]
    · obtain ⟨k, ⟨hk0, hkl⟩, hcut, hle, hget⟩ := ChunksTile.cut h (by omega) hi
      refine ⟨k + 1, ⟨by omega, by simp; omega⟩, fun j hj => ?_, ?_, ?_⟩
      · cases j with
        | zero => simp [hc, hs]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have := hcut j (by simpa using hj)
          omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simpa using hle
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [tileGet]
        rw [ite_eq_right (by omega)]
        simpa using hget

theorem vec_slice_get {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref v) i =
      Result.ok v.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    alloc.vec.Vec.deref
  simp

/-- A flat base of the layout reads its tail past the sealed part, its cache within the prefix,
and its chunks between. -/
theorem get_flat {T : Type} {b : storage.Base T} {f : storage.Flat T} (hl : BaseLayout b)
    (hf : b.flat = some f) (i : Usize) :
    storage.Base.get b i =
      if f.sealed_len.val ≤ i.val then Result.ok f.tail.val[i.val - f.sealed_len.val]?
      else if i.val < f.prefix_len.val then
        (match f.pages with
         | some p => do let t ← _root_.storage.page_cache.Pages.get p i; Result.ok (some t)
         | none => Result.ok none)
      else Result.ok (tileGet f.chunks.val i.val) := by
  have hv : b.values.val = [] := by have := hl.len; simp only [BaseLenWF, hf] at this; exact this.1
  obtain ⟨hpre, htile⟩ := hl.tiles f hf
  unfold storage.Base.get storage.Base.get_packed
  simp only [vec_slice_get, hv, List.getElem?_nil, bind_ok, hf, core.option.Option.is_none,
    Option.isNone_some, Bool.false_eq_true, ↓reduceIte, core.option.Option.as_ref]
  by_cases hs : f.sealed_len.val ≤ i.val
  · have h1 : i ≥ f.sealed_len := by simp only [ge_iff_le, UScalar.le_equiv]; omega
    have hw : (Std.Usize.wrapping_sub i f.sealed_len).val = i.val - f.sealed_len.val :=
      uscalar_wrapping_sub_val i f.sealed_len hs
    simp only [h1, hs, ↓reduceIte, lift, bind_ok, hw]
  · have h1 : ¬ i ≥ f.sealed_len := by simp only [ge_iff_le, UScalar.le_equiv]; omega
    simp only [h1, hs, ↓reduceIte]
    by_cases hp : i.val < f.prefix_len.val
    · have h2 : i < f.prefix_len := by simp only [UScalar.lt_equiv]; omega
      simp only [h2, hp, ↓reduceIte]
      cases f.pages <;> rfl
    · have h2 : ¬ i < f.prefix_len := by simp only [UScalar.lt_equiv]; omega
      simp only [h2, hp, ↓reduceIte]
      obtain ⟨k, ⟨hk0, hkl⟩, hcut, hle, hget⟩ := htile.cut (i := i.val) (by omega) (by omega)
      obtain ⟨r, hr, hrv⟩ := StdModel.partitionPoint_cut
        (storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool T)
        (alloc.vec.Vec.deref f.chunks) i ⟨k, by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega⟩ (· = i) rfl
        (fun p hp' j => by
          subst hp'
          refine ⟨p, ?_, rfl⟩
          simp only [storage.Base.get_packed.closure.Insts.CoreOpsFunctionFnMutTupleShared1ChunkBool.call_mut,
            UScalar.le_equiv]
          have := hcut j.val (by simpa [alloc.vec.Vec.deref, Slice.from_val] using j.isLt)
          simp only [alloc.vec.Vec.deref, Slice.from_val] at this ⊢
          rw [decide_eq_decide.mpr this])
      rw [hr, bind_ok]
      have hsp := Usize.checked_sub_bv_spec r 1#usize
      simp only [lift, bind_ok]
      cases hc : Usize.checked_sub r 1#usize with
      | none =>
        simp only [hc] at hsp
        exfalso
        revert hsp
        simp only [imp_false]
        scalar_tac
      | some m =>
        simp only [hc] at hsp
        have hm : m.val = k - 1 := by
          have := hsp.2.1; have h1 : (1#usize : Usize).val = 1 := rfl
          have hr1 : r.val = k := by simpa using hrv
          omega
        have hml : m.val < f.chunks.val.length := by omega
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (storage.Chunk T)) f.chunks m =
            Result.ok f.chunks.val[k - 1] := by
          simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
          have hget' : f.chunks[m.val]? = some f.chunks.val[k - 1] := by
            change f.chunks.val[m.val]? = _
            simp only [hm]
            exact List.getElem?_eq_getElem _
          rw [hget']
        have hw : (Std.Usize.wrapping_sub i f.chunks.val[k - 1].start).val = i.val - f.chunks.val[k - 1].start.val :=
          uscalar_wrapping_sub_val i _ hle
        simp only [hidx, bind_ok, alloc.sync.Arc.deref, hw, hget]

theorem get_plain {T : Type} {b : storage.Base T} (hf : b.flat = none) (i : Usize) :
    storage.Base.get b i = Result.ok b.values.val[i.val]? := by
  unfold storage.Base.get
  simp only [vec_slice_get, bind_ok]
  cases b.values.val[i.val]? <;> simp [hf, core.option.Option.is_none]

/-- `seal` moves the materialized values, or a flat part's tail, into a chunk at the sealed length:
it keeps the layout and every read, and leaves a flat part with no values and an empty tail whose
cache is the input's. -/
theorem seal_get {T : Type} {b b' : storage.Base T} (hl : BaseLayout b)
    (h : storage.Base.seal b = Result.ok b') :
    BaseLayout b' ∧ b'.values.val = [] ∧
      (∃ f', b'.flat = some f' ∧ f'.tail.val = [] ∧ f'.pages = b.flat.bind (·.pages)) ∧
      ∀ i, storage.Base.get b' i = storage.Base.get b i := by
  have hlen := hl.len
  have hnew : ∀ (U : Type), (alloc.vec.Vec.new U).val = [] := fun _ => rfl
  have hvl : ∀ {U : Type} (v : alloc.vec.Vec U), (alloc.vec.Vec.len v).val = v.val.length :=
    fun v => by simp [alloc.vec.Vec.len]
  unfold storage.Base.seal at h
  cases hf : b.flat with
  | none =>
    simp only [BaseLenWF, hf] at hlen
    simp only [hf, core.option.Option.get_or_insert_with, core.option.Option.unwrap_or_else,
      storage.Base.seal.closure.Insts.CoreOpsFunctionFnOnceTupleFlat.call_once, bind_ok,
      alloc.vec.Vec.is_empty, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      lift, alloc.sync.Arc.new] at h
    by_cases hve : b.values.val = []
    · simp only [hve, List.isEmpty_nil, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      have hl' : BaseLayout (storage.Base.mk b.values b.len
          (some (storage.Flat.mk 0#usize (alloc.vec.Vec.new _) 0#usize (alloc.vec.Vec.new T) none))) :=
        ⟨⟨hve, by simp [hlen, hve, hnew]⟩, fun f hf' => by
          cases hf'; exact ⟨Nat.le_refl _, rfl⟩⟩
      refine ⟨hl', hve, ⟨_, rfl, hnew T, by simp⟩, fun i => ?_⟩
      rw [get_flat hl' rfl, get_plain hf, hve]
      simp [hnew]
    · have hne : b.values.val.isEmpty = false := by simpa using hve
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
      simp only at hv2
      obtain ⟨c2, hc2, hv2⟩ := bind_eq_ok hv2
      cases Result.ok_injective hv2
      simp only [uncurry_apply_pair, hnew, List.isEmpty_nil, ↓reduceIte] at h
      cases Result.ok_injective h
      cases Result.ok_injective h
      have hc2' := vec_push_val hc2
      simp only [hnew, List.nil_append] at hc2'
      have hw : (Std.Usize.wrapping_add 0#usize (alloc.vec.Vec.len b.values)).val = b.values.val.length := by
        rw [usize_wrapping_add_val _ _ (by simp only [hvl]; scalar_tac)]
        simp [hvl]
      have hl' : BaseLayout (storage.Base.mk (alloc.vec.Vec.new T) b.len (some (storage.Flat.mk 0#usize c2
          (Std.Usize.wrapping_add 0#usize (alloc.vec.Vec.len b.values)) (alloc.vec.Vec.new T) none))) := by
        refine ⟨⟨hnew T, by simp only [hw, hnew, hlen]; rfl⟩, fun f hf' => ?_⟩
        cases hf'
        refine ⟨Nat.zero_le _, ?_⟩
        simp only [hc2', ChunksTile, hw]
        exact ⟨trivial, by simp⟩
      refine ⟨hl', hnew T, ⟨_, rfl, hnew T, by simp⟩, fun i => ?_⟩
      rw [get_flat hl' rfl, get_plain hf]
      simp only [hw, hnew]
      by_cases hi : b.values.val.length ≤ i.val
      · simp [hi]
      · simp [hi, tileGet, hc2']
  | some f =>
    simp only [BaseLenWF, hf] at hlen
    obtain ⟨hpre, htile⟩ := hl.tiles f hf
    simp only [hf, core.option.Option.get_or_insert_with, core.option.Option.unwrap_or_else, bind_ok,
      alloc.vec.Vec.is_empty, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      lift, alloc.sync.Arc.new, hlen.1, List.isEmpty_nil, ↓reduceIte, uncurry_apply_pair] at h
    by_cases ht : f.tail.val = []
    · simp only [ht, List.isEmpty_nil, ↓reduceIte] at h
      cases Result.ok_injective h
      have hb : storage.Base.mk b.values b.len (some f) = b := by rw [← hf]
      rw [hb]
      exact ⟨hl, hlen.1, ⟨f, hf, ht, by simp⟩, fun _ => rfl⟩
    · have hne : f.tail.val.isEmpty = false := by simpa using ht
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hc2' := vec_push_val hc2
      have hw : (Std.Usize.wrapping_add f.sealed_len (alloc.vec.Vec.len f.tail)).val =
          f.sealed_len.val + f.tail.val.length := by
        rw [usize_wrapping_add_val _ _ (by simp only [hvl]; scalar_tac)]
        simp [hvl]
      have hl' : BaseLayout (storage.Base.mk b.values b.len (some (storage.Flat.mk f.prefix_len c2
          (Std.Usize.wrapping_add f.sealed_len (alloc.vec.Vec.len f.tail)) (alloc.vec.Vec.new T) f.pages))) := by
        refine ⟨⟨hlen.1, by simp only [hw, hnew, hlen.2]; rfl⟩, fun f' hf' => ?_⟩
        cases hf'
        refine ⟨by simp only [hw]; omega, ?_⟩
        simp only [hc2', hw]
        exact htile.append ⟨f.sealed_len, f.tail⟩ rfl
      refine ⟨hl', hlen.1, ⟨_, rfl, hnew T, by simp⟩, fun i => ?_⟩
      rw [get_flat hl' rfl, get_flat hl hf]
      simp only [hw, hnew, hc2']
      by_cases h1 : f.sealed_len.val + f.tail.val.length ≤ i.val
      · have h2 : f.sealed_len.val ≤ i.val := by omega
        simp only [h1, h2, ↓reduceIte, List.getElem?_nil]
        rw [List.getElem?_eq_none (by omega)]
      · by_cases h2 : f.sealed_len.val ≤ i.val
        · have h3 : ¬ i.val < f.prefix_len.val := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          rw [tileGet_append_new _ htile rfl h2]
        · simp only [h1, h2, ↓reduceIte]
          rw [tileGet_append_old _ htile rfl (by omega)]

/-- A base's image cache, if any, is a handle of some page family whose two rules hold and whose
records end, with a page, within `usize`. -/
def CacheFamily {T : Type} (b : storage.Base T) : Prop :=
  ∀ fl p, b.flat = some fl → fl.pages = some p →
    ∃ (D : Type) (dec : storage.Decoder D T) (image : alloc.sync.Arc flat.Image) (len : Usize),
      Leap.Image.PagesHandle dec image len p ∧ Leap.Image.PagesFamilyReturn dec image len ∧
      Leap.Image.PagesFamilyHostReads dec image len ∧ len.val + 64 ≤ Usize.max

theorem CacheFamily.of_prov {D T : Type} {dec : storage.Decoder D T} {image : alloc.sync.Arc flat.Image}
    {len : Usize} {b : storage.Base T} (hprov : Leap.Image.ProvAt dec image len b)
    (hret : Leap.Image.PagesFamilyReturn dec image len) (hreads : Leap.Image.PagesFamilyHostReads dec image len)
    (hlen : len.val + 64 ≤ Usize.max) : CacheFamily b :=
  fun fl p hf hp => ⟨D, dec, image, len, hprov fl p hf hp, hret, hreads, hlen⟩

theorem CacheFamily.of_none {T : Type} {b : storage.Base T} (hf : b.flat = none) : CacheFamily b :=
  fun _ _ h _ => by simp [hf] at h

/-- A read that returned through one handle of a family returns the same through another. -/
theorem handle_get {D T : Type} {dec : storage.Decoder D T} {image : alloc.sync.Arc flat.Image}
    {len : Usize} {p q : _root_.storage.page_cache.Pages T}
    (hp : Leap.Image.PagesHandle dec image len p) (hq : Leap.Image.PagesHandle dec image len q)
    (hret : Leap.Image.PagesFamilyReturn dec image len) (hreads : Leap.Image.PagesFamilyHostReads dec image len)
    (hlen : len.val + 64 ≤ Usize.max) {i : Usize} {w : T}
    (h : _root_.storage.page_cache.Pages.get p i = Result.ok w) :
    _root_.storage.page_cache.Pages.get q i = Result.ok w := by
  obtain ⟨hi, ⟨vs, hvs⟩, hdec⟩ := hret p hp i w h
  obtain ⟨-, w', hw'⟩ := hreads q hq i hi (by have := Nat.div_mul_le_self i.val 64; omega) vs hvs
  obtain ⟨-, -, hdec'⟩ := hret q hq i w' hw'
  rw [hdec] at hdec'
  cases Result.ok_injective hdec'
  exact hw'

/-- `share` keeps the layout, the chunks and the sealed part, and reads through the handle the
`share` closure gives on the cache: in the family, so every read that returned still returns. -/
theorem share_get {T : Type} {b b' : storage.Base T} (hl : BaseLayout b) (hc : CacheFamily b)
    (h : storage.Base.share b = Result.ok b') :
    BaseLayout b' ∧ CacheFamily b' ∧
      ∀ i v, storage.Base.get b i = Result.ok (some v) → storage.Base.get b' i = Result.ok (some v) := by
  unfold storage.Base.share at h
  simp only [alloc.vec.Vec.is_empty, bind_ok, massert] at h
  obtain ⟨_, ha, h⟩ := bind_eq_ok h
  have hv : b.values.val = [] := by
    split at ha
    · rename_i hv; exact List.isEmpty_iff.mp hv
    · simp at ha
  cases hf : b.flat with
  | none =>
    rw [hf] at h
    simp only [storage.Base.new] at h
    cases Result.ok_injective h
    refine ⟨⟨rfl, (fun _ hf' => by cases hf')⟩, (fun _ _ hf' => by cases hf'), fun i v hg => ?_⟩
    rw [get_plain hf, hv] at hg
    have := Result.ok_injective hg
    simp at this
  | some f =>
    rw [hf] at h
    obtain ⟨_, ht, h⟩ := bind_eq_ok h
    have ht' : f.tail.val = [] := by
      split at ht
      · rename_i hte; exact List.isEmpty_iff.mp hte
      · simp at ht
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.map.default] at hm
    cases Result.ok_injective hm
    obtain ⟨v, hvc, h⟩ := bind_eq_ok h
    have hvv : v.val = f.chunks.val := by
      have := collect_map_slice (g := id) (fun _ x => ⟨(), by
        simp [storage.Base.share.closure.Insts.CoreOpsFunctionFnMutTupleShared0ChunkChunk.call_mut,
          alloc.sync.Arc.clone, lift]⟩) hvc
      simpa [slice_iter_rest hit] using this
    simp only [core.option.Option.as_ref, bind_ok] at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hlen' := hl.len
    simp only [BaseLenWF, hf, ht', List.length_nil, Nat.add_zero] at hlen'
    obtain ⟨hpre, htile⟩ := hl.tiles f hf
    have hl' : BaseLayout (storage.Base.mk (alloc.vec.Vec.new T) b.len (some (storage.Flat.mk f.prefix_len v
        f.sealed_len (alloc.vec.Vec.new T) o1))) :=
      ⟨⟨rfl, by simpa using hlen'.2⟩, fun f' hf' => by cases hf'; exact ⟨hpre, by simpa [hvv] using htile⟩⟩
    have hq : ∀ q, o1 = some q → ∃ p, f.pages = some p ∧
        _root_.storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
          () p = Result.ok q := by
      intro q hq
      cases hp : f.pages with
      | none => rw [hp] at ho1; simp [core.option.Option.map] at ho1; cases ho1; cases hq
      | some p =>
        rw [hp] at ho1
        simp only [core.option.Option.map] at ho1
        obtain ⟨q', hq', ho1⟩ := bind_eq_ok ho1
        cases Result.ok_injective ho1
        cases hq
        exact ⟨p, rfl, hq'⟩
    refine ⟨hl', fun fl q hfl hql => ?_, fun i w hg => ?_⟩
    · cases hfl
      obtain ⟨p, hp, hpq⟩ := hq q hql
      obtain ⟨D, dec, image, len, hh, hret, hreads, hlen⟩ := hc f p hf hp
      exact ⟨D, dec, image, len, Leap.Image.PagesHandle.share hh hpq, hret, hreads, hlen⟩
    · rw [get_flat hl hf] at hg
      rw [get_flat hl' rfl]
      simp only [ht', hvv] at hg ⊢
      split at hg
      · simp at hg
      · rename_i hs
        simp only [hs, ↓reduceIte]
        split at hg
        · rename_i hpi
          simp only [hpi, ↓reduceIte]
          cases hp : f.pages with
          | none => rw [hp] at hg; cases Result.ok_injective hg
          | some p =>
            rw [hp] at hg
            obtain ⟨w', hw', hg⟩ := bind_eq_ok hg
            cases Result.ok_injective hg
            obtain ⟨D, dec, image, len, hpp, hret, hreads, hlen⟩ := hc f p hf hp
            rw [hp] at ho1
            simp only [core.option.Option.map] at ho1
            obtain ⟨q, hq', ho1⟩ := bind_eq_ok ho1
            cases Result.ok_injective ho1
            simp only [handle_get hpp (Leap.Image.PagesHandle.share hpp hq') hret hreads hlen hw', bind_ok]
        · rename_i hpi
          simp only [hpi, ↓reduceIte]
          exact hg

/-- The layout an arena's reads rely on: its base's layout, and the whole arena within `usize`
(`get_with_tail` reads the tail at a wrapped index). -/
structure ArenaLayout {T : Type} (a : verified_arena.Arena T) : Prop where
  base : BaseLayout a.base
  bounded : a.base.len.val + a.tail.val.length ≤ Usize.max

theorem wrapping_sub_lt (x y : Usize) (h : x.val < y.val) :
    (Std.Usize.wrapping_sub x y).val = x.val + (Usize.max + 1 - y.val) := by
  have hsize : UScalar.size .Usize = Usize.max + 1 := by
    rw [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hy : y.val ≤ Usize.max := by scalar_tac
  change (UScalar.wrapping_sub x y).val = _
  rw [UScalar.wrapping_sub_val_eq, hsize, Nat.mod_eq_of_lt (by omega)]

theorem slice_get_val {T : Type} (s : Slice T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = Result.ok s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
  simp

/-- A base read with an empty tail is its read. -/
theorem get_with_tail_nil {T : Type} (b : storage.Base T) (i : Usize) {s : Slice T} (hs : s.val = []) :
    storage.Base.get_with_tail b i s = storage.Base.get b i := by
  unfold storage.Base.get_with_tail storage.Base.get
  simp only [vec_slice_get, bind_ok]
  cases b.values.val[i.val]? with
  | some _ => rfl
  | none =>
    simp only [lift, bind_ok, slice_get_val, hs, List.getElem?_nil]
    cases hf : b.flat with
    | none => simp [storage.Base.get_packed, hf, core.option.Option.is_none, core.option.Option.as_ref]
    | some _ => simp [core.option.Option.is_none]

/-- An arena of the layout reads its base below the base's length and its tail from there. -/
theorem try_get_layout {T : Type} {a : verified_arena.Arena T} (hl : ArenaLayout a) (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i =
      if i.val < a.base.len.val then storage.Base.get a.base i
      else Result.ok a.tail.val[i.val - a.base.len.val]? := by
  have hbl := hl.base.len
  have hbd := hl.bounded
  unfold verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record storage.Base.get_with_tail
  simp only [lift, alloc.sync.Arc.deref, bind_ok, slice_get_val, alloc.vec.Vec.deref, Slice.from_val]
  cases hf : a.base.flat with
  | none =>
    simp only [BaseLenWF, hf] at hbl
    by_cases hi : i.val < a.base.len.val
    · have hx : a.base.values.val[i.val]? = some (a.base.values.val[i.val]'(by omega)) :=
        List.getElem?_eq_getElem _
      rw [get_plain hf, hx]
      simp only [hi, ↓reduceIte]
    · have hx : a.base.values.val[i.val]? = none := List.getElem?_eq_none (by omega)
      simp only [hx, hi, ↓reduceIte]
      have hw : (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val :=
        uscalar_wrapping_sub_val i a.base.len (by omega)
      rw [hw]
      cases a.tail.val[i.val - a.base.len.val]? with
      | some _ => rfl
      | none => simp [storage.Base.get_packed, hf, core.option.Option.as_ref]
  | some f =>
    simp only [BaseLenWF, hf] at hbl
    have hx : a.base.values.val[i.val]? = none := by rw [hbl.1]; rfl
    simp only [hx]
    have hget : storage.Base.get a.base i = storage.Base.get_packed a.base i := by
      unfold storage.Base.get
      simp [vec_slice_get, hbl.1, hf, core.option.Option.is_none]
    by_cases hi : i.val < a.base.len.val
    · simp only [hi, ↓reduceIte]
      have hw : (core.num.Usize.wrapping_sub i a.base.len).val = _ := wrapping_sub_lt i a.base.len hi
      rw [hw, List.getElem?_eq_none (by omega), hget]
    · simp only [hi, ↓reduceIte]
      have hw : (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val :=
        uscalar_wrapping_sub_val i a.base.len (by omega)
      rw [hw]
      cases a.tail.val[i.val - a.base.len.val]? with
      | some _ => rfl
      | none =>
        rw [← hget, get_flat hl.base hf]
        have hs : f.sealed_len.val ≤ i.val := by omega
        simp only [hs, ↓reduceIte]
        rw [List.getElem?_eq_none (by omega)]

/-- `append` of a tail that fits: onto the materialized values of a plain base, onto the flat
tail of a flat one. -/
theorem base_append {T : Type} {b b' : storage.Base T} {tail tail' : alloc.vec.Vec T}
    (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    b'.len.val = b.len.val + tail.val.length ∧ tail'.val = [] ∧
      match b.flat with
      | none => b'.flat = none ∧ b'.values.val = b.values.val ++ tail.val
      | some f => b'.values = b.values ∧
          ∃ t', b'.flat = some { f with tail := t' } ∧ t'.val = f.tail.val ++ tail.val := by
  cases hf : b.flat with
  | none =>
    obtain ⟨hf', hl', hv', ht'⟩ := Leap.Refinement.Terms.storage_base_append_spec hf hbound h
    exact ⟨hl', ht', hf', hv'⟩
  | some f =>
    unfold storage.Base.append at h
    have hlen' := usize_wrapping_add_val b.len (alloc.vec.Vec.len tail) hbound
    simp only [hf, lift, bind_ok, alloc.vec.Vec.is_empty, uncurry_apply_pair] at h
    by_cases he : f.tail.val.isEmpty = true
    · have hnil : f.tail.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h
      obtain ⟨_, _, h3⟩ := bind_eq_ok h
      obtain ⟨_, _, h4⟩ := bind_eq_ok h3
      split at h4
      · simp only [core.mem.swap] at h4
        cases Result.ok_injective h4
        exact ⟨hlen', hnil, rfl, _, rfl, by simp [hnil]⟩
      · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
        cases Result.ok_injective hret
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · cases Result.ok_injective happ
          exact ⟨hlen', rfl, rfl, _, rfl, by simp [hnil]⟩
        · simp at happ
    · have heFalse : f.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h
      cases Result.ok_injective hret
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · cases Result.ok_injective happ
        exact ⟨hlen', rfl, rfl, _, rfl, by simp⟩
      · simp at happ

/-- `append` keeps the layout; the appended base reads the old base below its length, and the
appended values from there. -/
theorem append_get {T : Type} {b b' : storage.Base T} {tail tail' : alloc.vec.Vec T} (hl : BaseLayout b)
    (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    BaseLayout b' ∧ b'.len.val = b.len.val + tail.val.length ∧ tail'.val = [] ∧
      (∀ fl, b'.flat = some fl → ∃ f, b.flat = some f ∧ fl.pages = f.pages) ∧
      ∀ i, storage.Base.get b' i =
        if i.val < b.len.val then storage.Base.get b i else Result.ok tail.val[i.val - b.len.val]? := by
  obtain ⟨hlen', ht', hshape⟩ := base_append hbound h
  have hbl := hl.len
  cases hf : b.flat with
  | none =>
    rw [hf] at hshape
    obtain ⟨hf', hv'⟩ := hshape
    simp only [BaseLenWF, hf] at hbl
    have hl' : BaseLayout b' := ⟨by simp only [BaseLenWF, hf', hv', hlen', hbl, List.length_append],
      (fun _ h' => by simp [hf'] at h')⟩
    refine ⟨hl', hlen', ht', (fun _ h' => by simp [hf'] at h'), fun i => ?_⟩
    rw [get_plain hf', get_plain hf, hv']
    by_cases hi : i.val < b.len.val
    · simp only [hi, ↓reduceIte]
      rw [List.getElem?_append_left (by omega)]
    · simp only [hi, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hbl]
  | some f =>
    rw [hf] at hshape
    obtain ⟨hv', t', hf', ht''⟩ := hshape
    simp only [BaseLenWF, hf] at hbl
    obtain ⟨hpre, htile⟩ := hl.tiles f hf
    have hl' : BaseLayout b' := ⟨by
        unfold BaseLenWF
        rw [hf']
        exact ⟨by rw [hv']; exact hbl.1, by rw [hlen', ht'', List.length_append, hbl.2]; dsimp only; omega⟩,
      (fun f' h' => by rw [hf'] at h'; cases h'; exact ⟨hpre, htile⟩)⟩
    refine ⟨hl', hlen', ht', (fun fl h' => by rw [hf'] at h'; cases h'; exact ⟨f, rfl, rfl⟩), fun i => ?_⟩
    rw [get_flat hl' hf']
    by_cases hi : i.val < b.len.val
    · simp only [hi, ↓reduceIte]
      rw [get_flat hl hf]
      by_cases hs : f.sealed_len.val ≤ i.val
      · simp only [hs, ↓reduceIte, ht'']
        rw [List.getElem?_append_left (by omega)]
      · simp only [hs, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      have hs : f.sealed_len.val ≤ i.val := by omega
      simp only [hs, ↓reduceIte, ht'']
      rw [List.getElem?_append_right (by omega)]
      congr 2
      omega

/-- `arc_exclusive_mut` of a base under the `Arc::get_mut` contract lends the base and writes back
what it is given. -/
theorem arc_exclusive_base {T : Type} (arc : ArcBaseGetMutLaw) {x b : storage.Base T}
    {back : storage.Base T → alloc.sync.Arc (storage.Base T)}
    (h : verified_exclusive.arc_exclusive_mut x = Result.ok (b, back)) : b = x ∧ ∀ y, back y = y := by
  unfold verified_exclusive.arc_exclusive_mut at h
  obtain ⟨⟨o, gback⟩, hgm, h1⟩ := bind_eq_ok h
  rcases arc x o gback hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok h1
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · obtain ⟨⟨t0, expBack⟩, hexp, h2⟩ := bind_eq_ok h1
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases Prod.mk.inj (Result.ok_injective h2) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun y => hback y⟩

/-- A returning `freeze` moves the arena's tail into its base: the base keeps the layout and the
cache, and reads every cell of the arena. -/
theorem freeze_cells {T : Type} {a a' : verified_arena.Arena T} (arc : ArcBaseGetMutLaw) (hl : ArenaLayout a)
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    BaseLayout a'.base ∧
      (∀ fl, a'.base.flat = some fl → ∃ f, a.base.flat = some f ∧ fl.pages = f.pages) ∧
      ∀ i, storage.Base.get a'.base i = verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i := by
  unfold verified_arena.Arena.freeze at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  by_cases he : a.tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    refine ⟨hl.base, fun fl h' => ⟨fl, h', rfl⟩, fun i => ?_⟩
    unfold verified_arena.Arena.try_get
    simp only [lift, alloc.sync.Arc.deref, bind_ok]
    rw [get_with_tail_nil _ _ (by simpa [alloc.vec.Vec.deref] using List.isEmpty_iff.mp he)]
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp at h
    split at h
    · simp at h
    obtain ⟨⟨base0, backEx⟩, hex, h2⟩ := bind_eq_ok h
    obtain ⟨rfl, hback⟩ := arc_exclusive_base arc hex
    obtain ⟨⟨b1, v1⟩, happ, hret⟩ := bind_eq_ok h2
    cases (Prod.mk.inj (Result.ok_injective hret)).2
    obtain ⟨hl1, -, -, hpages, hget⟩ := append_get hl.base hl.bounded happ
    refine ⟨by rw [hback]; exact hl1, fun fl h' => hpages fl (by rwa [hback] at h'), fun i => ?_⟩
    rw [hback, hget, try_get_layout hl]

/-- The base a returning `seal_shared` gives: `freeze`, then the base lent under the `Arc::get_mut`
contract, sealed and shared. It keeps the layout and the cache family, and reads every cell of the
arena. -/
theorem seal_shared_cells {T : Type} {a a' : verified_arena.Arena T} {b1 : storage.Base T}
    (arc : ArcBaseGetMutLaw) (hl : ArenaLayout a) (hc : CacheFamily a.base)
    (h : verified_arena.Arena.seal_shared a = Result.ok (some b1, a')) :
    BaseLayout b1 ∧ CacheFamily b1 ∧
      ∀ i x, verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) →
        storage.Base.get b1 i = Result.ok (some x) := by
  unfold verified_arena.Arena.seal_shared at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨⟨fr, a1⟩, hfr, h⟩ := bind_eq_ok h
  cases fr with
  | false => simp at h
  | true =>
    simp only at h
    obtain ⟨⟨base, backEx⟩, hex, h⟩ := bind_eq_ok h
    obtain ⟨rfl, -⟩ := arc_exclusive_base arc hex
    obtain ⟨base1, hseal, h⟩ := bind_eq_ok h
    obtain ⟨b2, hshare, h⟩ := bind_eq_ok h
    cases (Option.some.inj (Prod.mk.inj (Result.ok_injective h)).1)
    obtain ⟨hl1, hpages1, hget1⟩ := freeze_cells arc hl hfr
    obtain ⟨hl2, -, ⟨f', hf', -, hp'⟩, hget2⟩ := seal_get hl1 hseal
    have hprov2 : CacheFamily base1 := by
      intro fl p hfl hp
      rw [hf'] at hfl
      cases hfl
      rw [hp'] at hp
      cases hf1 : a1.base.flat with
      | none => simp [hf1] at hp
      | some f1 =>
        simp only [hf1, Option.bind_some] at hp
        obtain ⟨f0, hf0, hpp⟩ := hpages1 f1 hf1
        exact hc f0 p hf0 (hpp ▸ hp)
    obtain ⟨hl3, hprov3, hget3⟩ := share_get hl2 hprov2 hshare
    exact ⟨hl3, hprov3, fun i x hx => hget3 i x (by rw [hget2, hget1]; exact hx)⟩

/-- `renew_pages` swaps the cache for the one `renewed` gives, in the family: it keeps the layout
and every returning read. -/
theorem renew_get {T : Type} {b b' : storage.Base T} (hl : BaseLayout b) (hc : CacheFamily b)
    (h : storage.Base.renew_pages b = Result.ok b') :
    BaseLayout b' ∧ CacheFamily b' ∧
      ∀ i v, storage.Base.get b i = Result.ok (some v) → storage.Base.get b' i = Result.ok (some v) := by
  unfold storage.Base.renew_pages at h
  cases hf : b.flat with
  | none =>
    rw [hf] at h
    cases Result.ok_injective h
    exact ⟨hl, hc, fun _ _ hg => hg⟩
  | some f =>
    rw [hf] at h
    cases hp : f.pages with
    | none =>
      simp only [hp] at h
      cases Result.ok_injective h
      exact ⟨hl, hc, fun _ _ hg => hg⟩
    | some p =>
      simp only [hp] at h
      obtain ⟨q, hq, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨D, dec, image, len, hpp, hret, hreads, hlen⟩ := hc f p hf hp
      have hbl := hl.len
      simp only [BaseLenWF, hf] at hbl
      obtain ⟨hpre, htile⟩ := hl.tiles f hf
      have hl' : BaseLayout (storage.Base.mk b.values b.len (some { f with pages := some q })) :=
        ⟨hbl, (fun f' h' => by cases h'; exact ⟨hpre, htile⟩)⟩
      refine ⟨hl', (fun fl p' h' hp' => ?_), fun i v hg => ?_⟩
      · cases h'
        cases hp'
        exact ⟨D, dec, image, len, Leap.Image.PagesHandle.renewed hpp hq, hret, hreads, hlen⟩
      · rw [get_flat hl hf] at hg
        rw [get_flat hl' rfl]
        dsimp only
        split at hg
        · rename_i hs; simp only [hs, ↓reduceIte]; exact hg
        · rename_i hs
          simp only [hs, ↓reduceIte]
          split at hg
          · rename_i hpi
            simp only [hpi, ↓reduceIte]
            rw [hp] at hg
            obtain ⟨w, hw, hg⟩ := bind_eq_ok hg
            cases Result.ok_injective hg
            simp only [handle_get hpp (Leap.Image.PagesHandle.renewed hpp hq) hret hreads hlen hw, bind_ok]
          · rename_i hpi
            simp only [hpi, ↓reduceIte]
            exact hg

/-- An arena built over a base reads the base. -/
theorem from_base_get {T : Type} {b : storage.Base T} {a : verified_arena.Arena T}
    (h : verified_arena.Arena.from_base b = Result.ok a) (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = storage.Base.get b i := by
  unfold verified_arena.Arena.from_base at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  cases Result.ok_injective h
  unfold verified_arena.Arena.try_get
  simp only [lift, alloc.sync.Arc.deref, bind_ok]
  exact get_with_tail_nil _ _ rfl

/-- A cell is a returning read at its index. -/
theorem try_get_of_cell {T : Type} {a : verified_arena.Arena T} {n : Nat} {x : T}
    (h : arenaCell a n = some x) : ∃ i : Usize, i.val = n ∧ verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) := by
  unfold arenaCell at h
  split at h
  · rename_i hn
    dsimp only at h
    split at h
    · rename_i hex
      have hs := Classical.choose_spec hex
      rw [h] at hs
      refine ⟨_, ?_, hs⟩
      simp
    · cases h
  · cases h

/-- An arena index returns exactly the returning reads. -/
theorem index_iff_try_get {T : Type} {a : verified_arena.Arena T} {i : Usize} {x : T} :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i = Result.ok x ↔
      verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record verified_arena.Arena.get
    verified_arena.Arena.try_get
  simp only [lift, alloc.sync.Arc.deref, bind_ok]
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none => simp [core.option.Option.expect, ofOption] at h
    | some y =>
      simp only [core.option.Option.expect, ofOption] at h
      cases Result.ok_injective h
      exact ho
  · intro h
    rw [h, bind_ok]
    simp [core.option.Option.expect, ofOption]

/-- The returning reads of an arena are returning reads of a base: the base of the layout and the
cache premise that the frozen and thawed copies of the arena read. -/
structure BaseKeeps {T : Type} (a : verified_arena.Arena T) (b : storage.Base T) : Prop where
  layout : BaseLayout b
  cache : CacheFamily b
  reads : ∀ i x, verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) →
    storage.Base.get b i = Result.ok (some x)

theorem BaseKeeps.renew {T : Type} {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hr : storage.Base.renew_pages b = Result.ok b') : BaseKeeps a b' :=
  have ⟨hl, hc, hg⟩ := renew_get h.layout h.cache hr
  ⟨hl, hc, fun i x hx => hg i x (h.reads i x hx)⟩

theorem BaseKeeps.share {T : Type} {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hs : storage.Base.share b = Result.ok b') : BaseKeeps a b' :=
  have ⟨hl, hc, hg⟩ := share_get h.layout h.cache hs
  ⟨hl, hc, fun i x hx => hg i x (h.reads i x hx)⟩

theorem BaseKeeps.seal_shared {T : Type} {a a' : verified_arena.Arena T} {b : storage.Base T}
    (arc : ArcBaseGetMutLaw) (hl : ArenaLayout a) (hc : CacheFamily a.base)
    (h : verified_arena.Arena.seal_shared a = Result.ok (some b, a')) : BaseKeeps a b :=
  have ⟨hl', hc', hg⟩ := seal_shared_cells arc hl hc h
  ⟨hl', hc', hg⟩

/-- An arena built over a base its source's reads are kept in extends the source, in cells and in
indexing. -/
theorem BaseKeeps.from_base {T : Type} {a a' : verified_arena.Arena T} {b : storage.Base T}
    (h : BaseKeeps a b) (hf : verified_arena.Arena.from_base b = Result.ok a') :
    ArenaExtends a a' ∧ IndexExtends a a' := by
  refine ⟨fun n x hx => ?_, fun i x hx => ?_⟩
  · obtain ⟨i, rfl, hi⟩ := try_get_of_cell hx
    exact Leap.Image.arenaCell_of_try_get (by rw [from_base_get hf]; exact h.reads i x hi)
  · exact index_iff_try_get.mpr (by rw [from_base_get hf]; exact h.reads i x (index_iff_try_get.mp hx))

/-- An in-memory arena has the layout and no cache. -/
theorem InMemoryArenaWF.layout {T : Type} {a : verified_arena.Arena T} (h : InMemoryArenaWF a) :
    ArenaLayout a ∧ CacheFamily a.base := by
  refine ⟨⟨⟨by simp only [BaseLenWF, h.unpacked]; exact h.baseLen, fun _ hf => by simp [h.unpacked] at hf⟩,
    by simpa [Leap.EndStatement.arenaLen] using h.bounded⟩, CacheFamily.of_none h.unpacked⟩

/-- The layout the uncached reads agree under follows from an arena's layout. -/
theorem ArenaLayout.mappedWF {T : Type} {a : verified_arena.Arena T} (h : ArenaLayout a) :
    Leap.Image.MappedBaseWF a := by
  have hbl := h.base.len
  refine ⟨?_, fun fl hf => (h.base.tiles fl hf).1, h.bounded⟩
  cases hf : a.base.flat with
  | none => simp only [BaseLenWF, hf] at hbl; omega
  | some f => simp only [BaseLenWF, hf] at hbl; simp [hbl.1]

end Layered.Check
