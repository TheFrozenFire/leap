module

public import Kernel

/-!
# The page cache's premises

`storage::page_cache::Pages` is opaque to the extraction: `Pages.new` and `Pages.get` are axioms
without a law. A cache over `len` records reads record `i` from its page, the records
`i / 64 * 64 … min(len, i / 64 * 64 + 64) - 1`, which `decode_page` decodes in order and then
charges with `decoded_bytes` (`storage/page_cache.rs`). A warm hit reuses an earlier decoding of the
same page, and a parked page is the same allocation of the same cache.

Two rules relate one cache to its decoder, both under the signed stable backing premise:
- `PagesReturnAt`, a return-value rule from the source: a returning `get` read an in-range record
  whose page decodes, and returns that record's decoding.
- `PagesHostReadsAt`, a named host idealisation: an in-range record whose page decodes and whose
  page start plus 64 is representable is read, and its page's charge returns. It leaves unrelated
  the allocations (the page vector, the super-block array, the residents queue), the residents' lock
  being poisoned, `OnceLock` initialisation under concurrent readers, and the value of the charge.

`PagesReturn` and `PagesHostReads` are the rules at a cache `Pages.new` returned. `PagesHandle` is
the caches derived from one `Pages.new` call by successful calls of the `share` closure, of
`renewed` and of `trim` (`storage/page_cache.rs:56–83`: `share` reads through the same decode
cache, `renewed` builds a new one exactly as `new` does, and `trim`, only on a cache no other handle
shares, empties or parks decoded page slots of the same image, record count and decoder,
`:160–189`). It adds no law for those calls themselves: in particular a `trim` can panic, and the
rule is about one that returned. A trimmed cache replaces its source, which `trim` takes by `&mut`;
nothing reads through the source after the call. `PagesFamilyReturn` and `PagesFamilyHostReads` are
the rules at every such cache. `get_eq_ok_iff` is the rules' consequence for an in-range record.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- The records of record `i`'s page in a cache over `len` records, in order. -/
def pageRecords (len i : Nat) : List Nat :=
  (List.range (min len (i / 64 * 64 + 64) - i / 64 * 64)).map (i / 64 * 64 + ·)

/-- Record `i`'s page decoded in order, as `decode_page` decodes it. -/
def pageValues {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len i : Nat) : Result (List T) :=
  (pageRecords len i).mapM fun k =>
    if h : k < 2 ^ UScalarTy.Usize.numBits then inst.decode image (UScalar.ofNatCore k h)
    else fail .panic

/-- The return rule at one cache: a returning `get` read an in-range record whose page decodes, and
returns that record's decoding. -/
def PagesReturnAt {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : _root_.storage.page_cache.Pages T) : Prop :=
  ∀ (i : Usize) (v : T), _root_.storage.page_cache.Pages.get pages i = ok v →
    i.val < len.val ∧ (∃ vs, pageValues inst image len.val i.val = ok vs) ∧
      inst.decode image i = ok v

/-- The host idealisation at one cache: an in-range record whose page decodes and whose page start
plus 64 is representable is read, and the charge of its decoded page returns. -/
def PagesHostReadsAt {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : _root_.storage.page_cache.Pages T) : Prop :=
  ∀ i : Usize, i.val < len.val → i.val / 64 * 64 + 64 ≤ Usize.max →
    ∀ vs, pageValues inst image len.val i.val = ok vs →
      (∀ s : Slice T, s.val = vs → ∃ n, inst.decoded_bytes s = ok n) ∧
        ∃ v, _root_.storage.page_cache.Pages.get pages i = ok v

/-- The return rule of a cache `Pages.new` returned. -/
def PagesReturn {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : _root_.storage.page_cache.Pages T) : Prop :=
  _root_.storage.page_cache.Pages.new inst image len = ok pages → PagesReturnAt inst image len pages

/-- The host idealisation of a cache `Pages.new` returned. -/
def PagesHostReads {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : _root_.storage.page_cache.Pages T) : Prop :=
  _root_.storage.page_cache.Pages.new inst image len = ok pages →
    PagesHostReadsAt inst image len pages

/-- The caches of one `Pages.new` call: the cache it returned, a handle the `share` closure gives
on one of them (the same decode cache), the cache `renewed` gives (a new empty decode cache over
the same image, record count and decoder dictionary), and the cache a returning `trim` gives (the
same decode cache with page slots emptied or parked). -/
inductive PagesHandle {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) :
    _root_.storage.page_cache.Pages T → Prop
  | new {p} : _root_.storage.page_cache.Pages.new inst image len = ok p → PagesHandle inst image len p
  | share {p q} : PagesHandle inst image len p →
      _root_.storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
        () p = ok q →
      PagesHandle inst image len q
  | renewed {p q} : PagesHandle inst image len p →
      _root_.storage.page_cache.Pages.renewed p = ok q → PagesHandle inst image len q
  | trim {p q} {limit : Usize} : PagesHandle inst image len p →
      _root_.storage.page_cache.Pages.trim p limit = ok q → PagesHandle inst image len q

/-- The return rule at every cache of one `Pages.new` call. -/
def PagesFamilyReturn {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) : Prop :=
  ∀ pages : _root_.storage.page_cache.Pages T, PagesHandle inst image len pages →
    PagesReturnAt inst image len pages

/-- The host idealisation at every cache of one `Pages.new` call, per cache: caches that share one
decode cache share its residents' lock and page slots. -/
def PagesFamilyHostReads {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) : Prop :=
  ∀ pages : _root_.storage.page_cache.Pages T, PagesHandle inst image len pages →
    PagesHostReadsAt inst image len pages

/-- Under both rules at a cache, an in-range record is read exactly when its page decodes, as its
decoding. -/
theorem get_eq_ok_iff {D T : Type} {inst : Kernel.storage.Decoder D T}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize}
    {pages : _root_.storage.page_cache.Pages T}
    (hret : PagesReturnAt inst image len pages) (hreads : PagesHostReadsAt inst image len pages)
    (i : Usize) (hi : i.val < len.val) (hwrap : i.val / 64 * 64 + 64 ≤ Usize.max) (v : T) :
    _root_.storage.page_cache.Pages.get pages i = ok v ↔
      (∃ vs, pageValues inst image len.val i.val = ok vs) ∧ inst.decode image i = ok v := by
  constructor
  · intro h
    exact (hret i v h).2
  · rintro ⟨⟨vs, hvs⟩, hdec⟩
    obtain ⟨-, w, hw⟩ := hreads i hi hwrap vs hvs
    obtain ⟨-, -, hdw⟩ := hret i w hw
    rw [hdec] at hdw
    rw [hw, Result.ok_injective hdw]

end Leap.Image
