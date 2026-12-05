module

public import Kernel

/-!
# The page cache's premises

`storage::page_cache::Pages` is opaque to the extraction: `Pages.new` and `Pages.get` are axioms
without a law. A cache over `len` records reads record `i` from its page, the records
`i / 64 * 64 … min(len, i / 64 * 64 + 64) - 1`, which `decode_page` decodes in order and then
charges with `decoded_bytes` (`storage/page_cache.rs`). A warm hit reuses an earlier decoding of the
same page, and a parked page is the same allocation of the same cache.

Two premises relate a cache that `Pages.new` returned to its decoder, both under the signed stable
backing premise:
- `PagesReturn`, a return-value rule from the source: a returning `get` read an in-range record
  whose page decodes, and returns that record's decoding.
- `PagesHostReads`, a named host idealisation: an in-range record whose page decodes and whose page
  start plus 64 is representable is read, and its page's charge returns. It leaves unrelated the
  allocations (the page vector, the super-block array, the residents queue), the residents' lock
  being poisoned, `OnceLock` initialisation under concurrent readers, and the value of the charge.

Neither speaks of a cache that `share`, `renewed` or `trim` returned. `get_eq_ok_iff` is their
consequence for an in-range record.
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

/-- The return rule of a cache `Pages.new` returned: a returning `get` read an in-range record whose
page decodes, and returns that record's decoding. -/
def PagesReturn {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : _root_.storage.page_cache.Pages T) : Prop :=
  _root_.storage.page_cache.Pages.new inst image len = ok pages →
  ∀ (i : Usize) (v : T), _root_.storage.page_cache.Pages.get pages i = ok v →
    i.val < len.val ∧ (∃ vs, pageValues inst image len.val i.val = ok vs) ∧
      inst.decode image i = ok v

/-- The host idealisation of a cache `Pages.new` returned: an in-range record whose page decodes
and whose page start plus 64 is representable is read, and the charge of its decoded page
returns. -/
def PagesHostReads {D T : Type} (inst : Kernel.storage.Decoder D T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (pages : _root_.storage.page_cache.Pages T) : Prop :=
  _root_.storage.page_cache.Pages.new inst image len = ok pages →
  ∀ i : Usize, i.val < len.val → i.val / 64 * 64 + 64 ≤ Usize.max →
    ∀ vs, pageValues inst image len.val i.val = ok vs →
      (∀ s : Slice T, s.val = vs → ∃ n, inst.decoded_bytes s = ok n) ∧
        ∃ v, _root_.storage.page_cache.Pages.get pages i = ok v

/-- Under both premises, an in-range record of a cache `Pages.new` returned is read exactly when
its page decodes, as its decoding. -/
theorem get_eq_ok_iff {D T : Type} {inst : Kernel.storage.Decoder D T}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize}
    {pages : _root_.storage.page_cache.Pages T}
    (hnew : _root_.storage.page_cache.Pages.new inst image len = ok pages)
    (hret : PagesReturn inst image len pages) (hreads : PagesHostReads inst image len pages)
    (i : Usize) (hi : i.val < len.val) (hwrap : i.val / 64 * 64 + 64 ≤ Usize.max) (v : T) :
    _root_.storage.page_cache.Pages.get pages i = ok v ↔
      (∃ vs, pageValues inst image len.val i.val = ok vs) ∧ inst.decode image i = ok v := by
  constructor
  · intro h
    exact (hret hnew i v h).2
  · rintro ⟨⟨vs, hvs⟩, hdec⟩
    obtain ⟨-, w, hw⟩ := hreads hnew i hi hwrap vs hvs
    obtain ⟨-, -, hdw⟩ := hret hnew i w hw
    rw [hdec] at hdw
    rw [hw, Result.ok_injective hdw]

end Leap.Image
