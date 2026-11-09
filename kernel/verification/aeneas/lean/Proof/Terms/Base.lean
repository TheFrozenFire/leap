import Proof.Levels.Base
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms


/-- Appending a vector to a frozen base preserves the concatenated logical
sequence, including the vector returned for reuse by the arena. -/
theorem base_append_data {α : Type} {a b : storage.Base α} {tail rest : alloc.vec.Vec α}
    (h : storage.Base.append a tail = ok (b, rest)) :
    baseData b ++ rest.val = baseData a ++ tail.val := by
  unfold storage.Base.append at h
  obtain ⟨length, _, h⟩ := bind_eq_ok h
  cases hf : a.flat with
  | none =>
    simp only [hf, bind_ok, alloc.vec.Vec.is_empty] at h
    dsimp! only at h
    split at h
    · next hempty =>
      cases Result.ok_injective h
      have he : a.values.val = [] := by simpa only [List.isEmpty_iff] using hempty
      simp [baseData, hf, core.mem.swap, he]
    · obtain ⟨⟨values, tail'⟩, ha, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold alloc.vec.Vec.append at ha
      split at ha
      · cases Result.ok_injective ha
        simp [baseData, hf, alloc.vec.Vec.new]
      · simp_all
  | some flat =>
    simp only [hf, bind_ok, alloc.vec.Vec.is_empty] at h
    dsimp! only at h
    split at h
    · next hempty =>
      cases Result.ok_injective h
      have he : flat.tail.val = [] := by simpa only [List.isEmpty_iff] using hempty
      simp [baseData, hf, core.mem.swap, he]
      exact congrArg (fun xs : List α => xs ++ tail.val)
        (List.append_nil (show List α from flat.pages)).symm
    · obtain ⟨⟨values, tail'⟩, ha, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      unfold alloc.vec.Vec.append at ha
      split at ha
      · cases Result.ok_injective ha
        simp [baseData, hf, alloc.vec.Vec.new]
        exact (List.append_assoc (show List α from flat.pages) flat.tail.val tail.val).symm
      · simp_all

/-- Capacity reservation preserves the complete base representation. -/
theorem base_reserve_eq {α : Type} {a b : storage.Base α} {n}
    (h : storage.Base.reserve a n = ok b) : b = a := by
  unfold storage.Base.reserve at h
  cases hf : a.flat with
  | none =>
    simp only [hf] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.reserve at hv
    split at hv
    · cases Result.ok_injective hv
      cases Result.ok_injective h
      cases a
      simp_all
    · simp_all
  | some flat =>
    simp only [hf] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.reserve at hv
    split at hv
    · cases Result.ok_injective hv
      cases Result.ok_injective h
      cases a
      simp_all
    · simp_all

/-- Reserving capacity preserves every frozen logical slot. -/
theorem base_reserve_data {α : Type} {a b : storage.Base α} {n}
    (h : storage.Base.reserve a n = ok b) : baseData b = baseData a :=
  congrArg baseData (base_reserve_eq h)

/-- Freezing an append suffix preserves the base representation. The generated
checked addition supplies the length bound for the combined allocation. -/
theorem base_append_wf {α : Type} {a b : storage.Base α} {tail rest : alloc.vec.Vec α}
    (hw : BaseWF a) (h : storage.Base.append a tail = ok (b, rest)) : BaseWF b := by
  unfold storage.Base.append at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  have hs := UScalar.add_equiv a.len (alloc.vec.Vec.len tail)
  rw [hl] at hs
  have hlength : length.val = a.len.val + tail.val.length := by
    simpa only [alloc.vec.Vec.len_val] using hs.2.1
  cases hf : a.flat with
  | none =>
    have ha : a.len.val = a.values.val.length := by simpa only [baseData, hf] using hw.length
    simp only [hf, bind_ok, alloc.vec.Vec.is_empty] at h
    dsimp! only at h
    split at h
    · next hempty =>
      cases Result.ok_injective h
      have he : a.values.val = [] := by simpa only [List.isEmpty_iff] using hempty
      refine ⟨?_, trivial⟩
      simp only [baseData, core.mem.swap]
      simp only [he, List.length_nil] at ha
      omega
    · obtain ⟨⟨values, tail'⟩, hv, h⟩ := bind_eq_ok h
      unfold alloc.vec.Vec.append at hv
      split at hv
      · cases Result.ok_injective hv
        cases Result.ok_injective h
        refine ⟨?_, trivial⟩
        simp only [baseData, alloc.vec.Vec.from_val, List.length_append]
        omega
      · simp_all
  | some flat =>
    have hp := hw.layout
    simp only [hf] at hp
    have ha := hw.length
    simp only [baseData, hf] at ha
    change a.len.val = ((show List α from flat.pages) ++ flat.tail.val).length at ha
    rw [List.length_append] at ha
    simp only [hf, bind_ok, alloc.vec.Vec.is_empty] at h
    dsimp! only at h
    split at h
    · next hempty =>
      cases Result.ok_injective h
      have he : flat.tail.val = [] := by simpa only [List.isEmpty_iff] using hempty
      refine ⟨?_, hp⟩
      simp only [baseData, core.mem.swap]
      change length.val = ((show List α from flat.pages) ++ tail.val).length
      rw [List.length_append]
      change a.len.val = (show List α from flat.pages).length + flat.tail.val.length at ha
      have haz : a.len.val = (show List α from flat.pages).length := by
        simpa only [he, List.length_nil, Nat.add_zero] using ha
      exact hlength.trans (congrArg (fun size => size + tail.val.length) haz)
    · obtain ⟨⟨values, tail'⟩, hv, h⟩ := bind_eq_ok h
      unfold alloc.vec.Vec.append at hv
      split at hv
      · cases Result.ok_injective hv
        cases Result.ok_injective h
        refine ⟨?_, hp⟩
        simp only [baseData, alloc.vec.Vec.from_val]
        change length.val = ((show List α from flat.pages) ++ (flat.tail.val ++ tail.val)).length
        rw [List.length_append, List.length_append]
        omega
      · simp_all

/-- Successful truncation retains the logical prefix, including packed pages.
The checked subtraction rejects truncation below the immutable packed prefix. -/
theorem base_truncate_data {α : Type} {a b : storage.Base α} {n : Usize}
    (hw : BaseWF a) (h : storage.Base.truncate a n = ok b) :
    baseData b = (baseData a).take n.val ∧ BaseWF b := by
  unfold storage.Base.truncate at h
  cases hf : a.flat with
  | none =>
    simp only [hf, alloc.vec.Vec.truncate, bind_ok, lift, Result.ok.injEq] at h
    subst b
    refine ⟨by simp [baseData, hf], ?_, trivial⟩
    simp only [baseData, hf, alloc.vec.Vec.from_val]
    change (core.cmp.impls.OrdUsize.min a.len n).val = (a.values.val.take n.val).length
    rw [core.cmp.impls.OrdUsize.min_val, List.length_take]
    have hl : a.len.val = a.values.val.length := by simpa only [baseData, hf] using hw.length
    omega
  | some flat =>
    have hp := hw.layout
    simp only [hf] at hp
    have hl := hw.length
    change a.len.val = (baseData a).length at hl
    simp only [baseData, hf] at hl
    change a.len.val = ((show List α from flat.pages) ++ flat.tail.val).length at hl
    rw [List.length_append] at hl
    simp only [hf, lift, bind_ok] at h
    have hs := Usize.checked_sub_bv_spec n flat.prefix_len
    cases ho : Usize.checked_sub n flat.prefix_len with
    | none => simp [ho, core.option.Option.expect] at h
    | some k =>
      simp only [ho] at hs
      simp only [ho, core.option.Option.expect, Result.ofOption, bind_ok,
        alloc.vec.Vec.truncate, lift, Result.ok.injEq] at h
      subst b
      have hk : k.val = n.val - (show List α from flat.pages).length := by simpa only [hp.2] using hs.2.1
      have hn : (show List α from flat.pages).length ≤ n.val := by simpa only [hp.2] using hs.1
      refine ⟨?_, ?_, ?_⟩
      · simp only [baseData, hf, alloc.vec.Vec.from_val]
        change (show List α from flat.pages) ++ flat.tail.val.take k.val = ((show List α from flat.pages) ++ flat.tail.val).take n.val
        rw [List.take_append, List.take_of_length_le hn, hk]
      · simp only [baseData, hf, alloc.vec.Vec.from_val]
        change (core.cmp.impls.OrdUsize.min a.len n).val = ((show List α from flat.pages) ++ flat.tail.val.take k.val).length
        rw [core.cmp.impls.OrdUsize.min_val, List.length_append, List.length_take]
        omega
      · exact hp

/-- Successful suffix splitting returns exactly the logical suffix and leaves
its prefix, preserving the packed representation. -/
theorem base_split_off_data {α : Type} {a b : storage.Base α}
    {n : Usize} {suffix : alloc.vec.Vec α}
    (hw : BaseWF a) (h : storage.Base.split_off a n = ok (suffix, b)) :
    baseData b = (baseData a).take n.val ∧
      suffix.val = (baseData a).drop n.val ∧ BaseWF b := by
  unfold storage.Base.split_off at h
  cases hf : a.flat with
  | none =>
    simp only [hf] at h
    unfold alloc.vec.Vec.split_off at h
    split at h
    · next hn =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      refine ⟨by simp [baseData, hf], by simp [baseData, hf], ?_, trivial⟩
      simpa [baseData] using (Nat.min_eq_left hn).symm
    · simp_all
  | some flat =>
    have hp := hw.layout
    simp only [hf] at hp
    simp only [hf, lift, bind_ok] at h
    have hs := Usize.checked_sub_bv_spec n flat.prefix_len
    cases ho : Usize.checked_sub n flat.prefix_len with
    | none => simp [ho, core.option.Option.expect] at h
    | some k =>
      simp only [ho] at hs
      simp only [ho, core.option.Option.expect, Result.ofOption, bind_ok] at h
      unfold alloc.vec.Vec.split_off at h
      split at h
      · next hkbound =>
        simp only [bind_ok] at h
        cases Result.ok_injective h
        have hk : k.val = n.val - (show List α from flat.pages).length := by simpa only [hp.2] using hs.2.1
        have hn : (show List α from flat.pages).length ≤ n.val := by simpa only [hp.2] using hs.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [baseData, hf, alloc.vec.Vec.from_val]
          change (show List α from flat.pages) ++ flat.tail.val.take k.val = ((show List α from flat.pages) ++ flat.tail.val).take n.val
          rw [List.take_append, List.take_of_length_le hn, hk]
        · simp only [baseData, hf, alloc.vec.Vec.from_val]
          change flat.tail.val.drop k.val = ((show List α from flat.pages) ++ flat.tail.val).drop n.val
          rw [List.drop_append, List.drop_of_length_le hn, List.nil_append, hk]
        · simp only [baseData, hf, alloc.vec.Vec.from_val]
          change n.val = ((show List α from flat.pages) ++ flat.tail.val.take k.val).length
          rw [List.length_append, List.length_take]
          omega
        · exact hp
      · simp_all

end Kernel.Proof.Terms
