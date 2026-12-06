module

public import LeapRefinement.Image.WriterSource
public import LeapRefinement.Models.Host

/-!
# An uncached read is the arena's cell

Under the arena's layout, the family premises of its cache and the validity of a prefix record's
page, the entry `with_uncached` reads is the cell `arenaCell` reads (`uncached_agrees`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement Leap.Refinement.Models

theorem arenaCell_of_try_get {T : Type} {a : Kernel.verified_arena.Arena T} {i : Usize} {v : T}
    (h : Kernel.verified_arena.Arena.try_get a i = Result.ok (some v)) : arenaCell a i.val = some v := by
  unfold arenaCell
  have hi : i.val ≤ Usize.max := by scalar_tac
  simp only [hi, ↓reduceDIte]
  have hidx : Usize.ofNatCore i.val (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega) = i := by
    apply UScalar.eq_of_val_eq; simp
  rw [hidx]
  have hex : ∃ o : Option T, Kernel.verified_arena.Arena.try_get a i = Result.ok o := ⟨_, h⟩
  simp only [hex, ↓reduceDIte]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans h)

theorem uncached_agrees : UncachedAgrees := by
  intro D T dec image len a i v hwf hprov hret hreads hpage hu
  apply arenaCell_of_try_get
  unfold Kernel.verified_arena.Arena.try_get Kernel.storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, bind_tc_ok, Std.bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val]
  have hsize : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hiv : i.val ≤ Usize.max := by scalar_tac
  have hlv : a.base.len.val ≤ Usize.max := by scalar_tac
  have hb := hwf.bounded
  unfold UncachedEntry at hu
  split at hu
  · rename_i hlt
    have hwrap : (core.num.Usize.wrapping_sub i a.base.len).val = i.val + (Usize.max + 1) - a.base.len.val := by
      rw [core.num.Usize.wrapping_sub_val_eq, hsize]
      rw [show i.val + (Usize.max + 1 - a.base.len.val) = i.val + (Usize.max + 1) - a.base.len.val by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have htail : a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none :=
      List.getElem?_eq_none (by rw [hwrap]; omega)
    rcases hu with ⟨hlt', rfl⟩ | ⟨hge, fl, hfl, ⟨hp, hpk⟩ | ⟨hp, ⟨p, hpg⟩, hdec⟩⟩
    · rw [List.getElem?_eq_getElem hlt']
    · rw [List.getElem?_eq_none hge]
      simp only [htail, hpk]
    · rw [List.getElem?_eq_none hge]
      simp only [htail]
      have hsl := hwf.sealed fl hfl
      obtain ⟨hil, hw64, vs, hvs⟩ := hpage fl hfl hp
      have hh := hprov fl p hfl hpg
      have hget := (get_eq_ok_iff (hret p hh) (hreads p hh) i hil hw64 v).mpr ⟨⟨vs, hvs⟩, hdec⟩
      unfold Kernel.storage.Base.get_packed
      simp only [core.option.Option.as_ref, hfl, bind_tc_ok, Std.bind_ok]
      have hns : ¬ i ≥ fl.sealed_len := by
        intro hc; have : fl.sealed_len.val ≤ i.val := hc; omega
      have hpl : i < fl.prefix_len := hp
      simp only [hns, ↓reduceIte, hpl, hpg, hget, bind_tc_ok, Std.bind_ok]
  · rename_i hge
    have hge' : a.base.len.val ≤ i.val := Nat.le_of_not_lt hge
    rw [List.getElem?_eq_none (by have := hwf.values; omega)]
    have hnw : (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val := by
      rw [core.num.Usize.wrapping_sub_val_eq, hsize]
      rw [show i.val + (Usize.max + 1 - a.base.len.val) = (i.val - a.base.len.val) + (Usize.max + 1) by omega]
      simp only [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hnw, hu]

end Leap.Image
