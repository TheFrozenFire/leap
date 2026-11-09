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

/-- Reserving capacity leaves the physical base's logical contents unchanged. -/
theorem base_reserve_data {α : Type} {a b : storage.Base α} {n}
    (h : storage.Base.reserve a n = ok b) : baseData b = baseData a := by
  unfold storage.Base.reserve at h
  cases hf : a.flat with
  | none =>
    simp only [hf] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.reserve at hv
    split at hv
    · cases Result.ok_injective hv
      cases Result.ok_injective h
      simp [baseData, hf]
    · simp_all
  | some flat =>
    simp only [hf] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.reserve at hv
    split at hv
    · cases Result.ok_injective hv
      cases Result.ok_injective h
      simp [baseData, hf]
    · simp_all

end Kernel.Proof.Terms
