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
theorem get_flat {T : Type} (inst : storage.PageRecord T) {b : storage.Base T} {f : storage.Flat T} (hl : BaseLayout b)
    (hf : b.flat = some f) (i : Usize) :
    storage.Base.get inst b i =
      if f.sealed_len.val ≤ i.val then Result.ok f.tail.val[i.val - f.sealed_len.val]?
      else if i.val < f.prefix_len.val then
        (match f.pages with
         | some p => do let t ← storage.page_cache.Pages.get inst p i; Result.ok (some t)
         | none => Result.ok none)
      else Result.ok (tileGet f.chunks.val i.val) := by
  sorry

theorem get_plain {T : Type} (inst : storage.PageRecord T) {b : storage.Base T} (hf : b.flat = none) (i : Usize) :
    storage.Base.get inst b i = Result.ok b.values.val[i.val]? := by
  sorry

/-- `seal` moves the materialized values, or a flat part's tail, into a chunk at the sealed length:
it keeps the layout and every read, and leaves a flat part with no values and an empty tail whose
cache is the input's. -/
theorem seal_get {T : Type} (inst : storage.PageRecord T) {b b' : storage.Base T} (hl : BaseLayout b)
    (h : storage.Base.seal b = Result.ok b') :
    BaseLayout b' ∧ b'.values.val = [] ∧
      (∃ f', b'.flat = some f' ∧ f'.tail.val = [] ∧ f'.pages = b.flat.bind (·.pages)) ∧
      ∀ i, storage.Base.get inst b' i = storage.Base.get inst b i := by
  sorry

/-- A base's image cache, if any, is a handle of some page family whose two rules hold and whose
records end, with a page, within `usize`. -/
def CacheFamily {T : Type} (inst : storage.PageRecord T) (b : storage.Base T) : Prop :=
  ∀ fl p, b.flat = some fl → fl.pages = some p →
    ∃ (image : alloc.sync.Arc flat.Image) (len : Usize),
      Leap.Image.PagesHandle inst image len p ∧ Leap.Image.PagesFamilyReturn inst image len ∧
      Leap.Image.PagesFamilyHostReads inst image len ∧ len.val + 64 ≤ Usize.max

theorem CacheFamily.of_prov {T : Type} {inst : storage.PageRecord T} {image : alloc.sync.Arc flat.Image}
    {len : Usize} {b : storage.Base T} (hprov : Leap.Image.ProvAt inst image len b)
    (hret : Leap.Image.PagesFamilyReturn inst image len) (hreads : Leap.Image.PagesFamilyHostReads inst image len)
    (hlen : len.val + 64 ≤ Usize.max) : CacheFamily inst b := by
  sorry

theorem CacheFamily.of_none {T : Type} (inst : storage.PageRecord T) {b : storage.Base T} (hf : b.flat = none) : CacheFamily inst b := by
  sorry

/-- A read that returned through one handle of a family returns the same through another. -/
theorem handle_get {T : Type} {inst : storage.PageRecord T} {image : alloc.sync.Arc flat.Image}
    {len : Usize} {p q : storage.page_cache.Pages T}
    (hp : Leap.Image.PagesHandle inst image len p) (hq : Leap.Image.PagesHandle inst image len q)
    (hret : Leap.Image.PagesFamilyReturn inst image len) (hreads : Leap.Image.PagesFamilyHostReads inst image len)
    (hlen : len.val + 64 ≤ Usize.max) {i : Usize} {w : T}
    (h : storage.page_cache.Pages.get inst p i = Result.ok w) :
    storage.page_cache.Pages.get inst q i = Result.ok w := by
  sorry

/-- `share` keeps the layout, the chunks and the sealed part, and reads through the handle the
`share` closure gives on the cache: in the family, so every read that returned still returns. -/
theorem share_get {T : Type} (inst : storage.PageRecord T) {b b' : storage.Base T} (hl : BaseLayout b) (hc : CacheFamily inst b)
    (h : storage.Base.share b = Result.ok b') :
    BaseLayout b' ∧ CacheFamily inst b' ∧
      ∀ i v, storage.Base.get inst b i = Result.ok (some v) → storage.Base.get inst b' i = Result.ok (some v) := by
  sorry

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
theorem get_with_tail_nil {T : Type} (inst : storage.PageRecord T) (b : storage.Base T) (i : Usize) {s : Slice T} (hs : s.val = []) :
    storage.Base.get_with_tail inst b i s = storage.Base.get inst b i := by
  sorry

/-- An arena of the layout reads its base below the base's length and its tail from there. -/
theorem try_get_layout {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T} (hl : ArenaLayout a) (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i =
      if i.val < a.base.len.val then storage.Base.get Leap.EndStatement.ArenaRecord.record a.base i
      else Result.ok a.tail.val[i.val - a.base.len.val]? := by
  sorry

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
theorem append_get {T : Type} (inst : storage.PageRecord T) {b b' : storage.Base T} {tail tail' : alloc.vec.Vec T} (hl : BaseLayout b)
    (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    BaseLayout b' ∧ b'.len.val = b.len.val + tail.val.length ∧ tail'.val = [] ∧
      (∀ fl, b'.flat = some fl → ∃ f, b.flat = some f ∧ fl.pages = f.pages) ∧
      ∀ i, storage.Base.get inst b' i =
        if i.val < b.len.val then storage.Base.get inst b i else Result.ok tail.val[i.val - b.len.val]? := by
  sorry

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
theorem freeze_cells {T : Type} [Leap.EndStatement.ArenaRecord T] {a a' : verified_arena.Arena T} (arc : ArcBaseGetMutLaw) (hl : ArenaLayout a)
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    BaseLayout a'.base ∧
      (∀ fl, a'.base.flat = some fl → ∃ f, a.base.flat = some f ∧ fl.pages = f.pages) ∧
      ∀ i, storage.Base.get Leap.EndStatement.ArenaRecord.record a'.base i = verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i := by
  sorry

/-- The base a returning `seal_shared` gives: `freeze`, then the base lent under the `Arc::get_mut`
contract, sealed and shared. It keeps the layout and the cache family, and reads every cell of the
arena. -/
theorem seal_shared_cells {T : Type} [Leap.EndStatement.ArenaRecord T] {a a' : verified_arena.Arena T} {b1 : storage.Base T}
    (arc : ArcBaseGetMutLaw) (hl : ArenaLayout a) (hc : CacheFamily Leap.EndStatement.ArenaRecord.record a.base)
    (h : verified_arena.Arena.seal_shared a = Result.ok (some b1, a')) :
    BaseLayout b1 ∧ CacheFamily Leap.EndStatement.ArenaRecord.record b1 ∧
      ∀ i x, verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) →
        storage.Base.get Leap.EndStatement.ArenaRecord.record b1 i = Result.ok (some x) := by
  sorry

/-- `renew_pages` swaps the cache for the one `renewed` gives, in the family: it keeps the layout
and every returning read. -/
theorem renew_get {T : Type} (inst : storage.PageRecord T) {b b' : storage.Base T} (hl : BaseLayout b) (hc : CacheFamily inst b)
    (h : storage.Base.renew_pages b = Result.ok b') :
    BaseLayout b' ∧ CacheFamily inst b' ∧
      ∀ i v, storage.Base.get inst b i = Result.ok (some v) → storage.Base.get inst b' i = Result.ok (some v) := by
  sorry

/-- An arena built over a base reads the base. -/
theorem from_base_get {T : Type} [Leap.EndStatement.ArenaRecord T] {b : storage.Base T} {a : verified_arena.Arena T}
    (h : verified_arena.Arena.from_base b = Result.ok a) (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = storage.Base.get Leap.EndStatement.ArenaRecord.record b i := by
  sorry

/-- A cell is a returning read at its index. -/
theorem try_get_of_cell {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T} {n : Nat} {x : T}
    (h : arenaCell a n = some x) : ∃ i : Usize, i.val = n ∧ verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) := by
  sorry

/-- An arena index returns exactly the returning reads. -/
theorem index_iff_try_get {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T} {i : Usize} {x : T} :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i = Result.ok x ↔
      verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) := by
  sorry

/-- The returning reads of an arena are returning reads of a base: the base of the layout and the
cache premise that the frozen and thawed copies of the arena read. -/
structure BaseKeeps {T : Type} [Leap.EndStatement.ArenaRecord T] (a : verified_arena.Arena T) (b : storage.Base T) : Prop where
  layout : BaseLayout b
  cache : CacheFamily Leap.EndStatement.ArenaRecord.record b
  reads : ∀ i x, verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x) →
    storage.Base.get Leap.EndStatement.ArenaRecord.record b i = Result.ok (some x)

theorem BaseKeeps.renew {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hr : storage.Base.renew_pages b = Result.ok b') : BaseKeeps a b' := by
  sorry

theorem BaseKeeps.share {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hs : storage.Base.share b = Result.ok b') : BaseKeeps a b' := by
  sorry

theorem BaseKeeps.seal_shared {T : Type} [Leap.EndStatement.ArenaRecord T] {a a' : verified_arena.Arena T} {b : storage.Base T}
    (arc : ArcBaseGetMutLaw) (hl : ArenaLayout a) (hc : CacheFamily Leap.EndStatement.ArenaRecord.record a.base)
    (h : verified_arena.Arena.seal_shared a = Result.ok (some b, a')) : BaseKeeps a b := by
  sorry

/-- An arena built over a base its source's reads are kept in extends the source, in cells and in
indexing. -/
theorem BaseKeeps.from_base {T : Type} [Leap.EndStatement.ArenaRecord T] {a a' : verified_arena.Arena T} {b : storage.Base T}
    (h : BaseKeeps a b) (hf : verified_arena.Arena.from_base b = Result.ok a') :
    ArenaExtends a a' ∧ IndexExtends a a' := by
  sorry

/-- An in-memory arena has the layout and no cache. -/
theorem ArenaWF.layout {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T} (h : ArenaWF a) :
    ArenaLayout a ∧ CacheFamily Leap.EndStatement.ArenaRecord.record a.base := by
  sorry

/-- The layout the uncached reads agree under follows from an arena's layout. -/
theorem ArenaLayout.mappedWF {T : Type} {a : verified_arena.Arena T} (h : ArenaLayout a) :
    Leap.Image.MappedBaseWF a := by
  have hbl := h.base.len
  refine ⟨?_, fun fl hf => (h.base.tiles fl hf).1, h.bounded⟩
  cases hf : a.base.flat with
  | none => simp only [BaseLenWF, hf] at hbl; omega
  | some f => simp only [BaseLenWF, hf] at hbl; simp [hbl.1]

/-- The six read arenas of a term storage have the layout and the cache premise that sealing an arena takes
(`BaseKeeps.seal_shared`). -/
def StorageLayout (s : scope_backend.Storage) : Prop :=
  (ArenaLayout s.packed ∧ CacheFamily Leap.EndStatement.ArenaRecord.record s.packed.base) ∧
  (ArenaLayout s.extra ∧ CacheFamily Leap.EndStatement.ArenaRecord.record s.extra.base) ∧
  (ArenaLayout s.level_args ∧ CacheFamily Leap.EndStatement.ArenaRecord.record s.level_args.base) ∧
  (ArenaLayout s.wide_masks ∧ CacheFamily Leap.EndStatement.ArenaRecord.record s.wide_masks.base) ∧
  (ArenaLayout s.nats ∧ CacheFamily Leap.EndStatement.ArenaRecord.record s.nats.base) ∧
  (ArenaLayout s.strs ∧ CacheFamily Leap.EndStatement.ArenaRecord.record s.strs.base)

/-- The reads of a term storage's six read arenas are kept in the bases of a frozen storage. -/
structure FrozenKeeps (s : scope_backend.Storage) (fs : scope_backend.FrozenStorage) : Prop where
  packed : BaseKeeps s.packed fs.packed
  extra : BaseKeeps s.extra fs.extra
  level_args : BaseKeeps s.level_args fs.level_args
  wide_masks : BaseKeeps s.wide_masks fs.wide_masks
  nats : BaseKeeps s.nats fs.nats
  strs : BaseKeeps s.strs fs.strs

/-- Sealing a term storage freezes bases that keep its reads. -/
theorem FrozenKeeps.seal_shared (arc : ArcBaseGetMutLaw) {s s' : scope_backend.Storage}
    {fs : scope_backend.FrozenStorage} (hl : StorageLayout s)
    (h : scope_backend.Storage.seal_shared s = Result.ok (some fs, s')) : FrozenKeeps s fs := by
  sorry

/-- Renewing a frozen storage's pages keeps the reads its bases keep. -/
theorem FrozenKeeps.renew {s : scope_backend.Storage} {fs fs' : scope_backend.FrozenStorage}
    (h : FrozenKeeps s fs) (hr : scope_backend.FrozenStorage.renew_pages fs = Result.ok fs') : FrozenKeeps s fs' := by
  sorry

/-- A term storage thawed from a frozen one that keeps `s`'s reads extends `s`. -/
theorem FrozenKeeps.from_frozen {s s' : scope_backend.Storage} {fs : scope_backend.FrozenStorage}
    (h : FrozenKeeps s fs) (hf : scope_backend.Storage.from_frozen fs = Result.ok s') : TermArenasExtend s s' := by
  sorry

end Layered.Check
