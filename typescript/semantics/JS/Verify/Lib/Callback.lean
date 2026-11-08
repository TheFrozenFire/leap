import JS.Shallow
import JS.Verify.Lib.Simp

/-!
# Callbacks of the array methods in contracts

The models of the array methods take callbacks that may read the index. When a callback ignores
it, as most do, the models are Lean's `Array.filter`, `Array.map`, `Array.any`, `Array.all`,
`Array.findIdx?` and `Array.foldl`, whose library facts the automation then uses: these
equations are `ts_simp` lemmas.
-/

namespace JS.Shallow

open JS.Logic

section bridge
variable {α β : Type}

theorem take_succ_of_lt (xs : Array α) {i : Nat} (hi : i < xs.size) :
    xs.toList.take (i + 1) = xs.toList.take i ++ [xs[i]] := by
  rw [List.take_add_one]; simp [Array.getElem?_eq_getElem hi]

theorem take_succ_of_ge (xs : Array α) {i : Nat} (hi : xs.size ≤ i) :
    xs.toList.take (i + 1) = xs.toList.take i := by
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]

theorem filterUpTo_toList (xs : Array α) (p : α → Bool) :
    ∀ i, (filterUpTo xs (fun x _ => p x) i).toList = (xs.toList.take i).filter p
  | 0 => by simp [filterUpTo]
  | i + 1 => by
    simp only [filterUpTo]
    split
    · rename_i hi
      rw [take_succ_of_lt xs hi, List.filter_append, ← filterUpTo_toList xs p i]
      split <;> simp_all
    · rw [take_succ_of_ge xs (by omega), filterUpTo_toList xs p i]

@[simp, ts_simp] theorem filterI_eq (xs : Array α) (p : α → Bool) : filterI xs (fun x _ => p x) = xs.filter p := by
  apply Array.toList_inj.1
  rw [filterI, filterUpTo_toList, Array.toList_filter, List.take_of_length_le (by simp)]

theorem mapUpTo_toList (xs : Array α) (f : α → β) :
    ∀ i, (mapUpTo xs (fun x _ => f x) i).toList = (xs.toList.take i).map f
  | 0 => by simp [mapUpTo]
  | i + 1 => by
    simp only [mapUpTo]
    split
    · rename_i hi
      rw [take_succ_of_lt xs hi, List.map_append, ← mapUpTo_toList xs f i]; simp
    · rw [take_succ_of_ge xs (by omega), mapUpTo_toList xs f i]

@[simp, ts_simp] theorem mapI_eq (xs : Array α) (f : α → β) : mapI xs (fun x _ => f x) = xs.map f := by
  apply Array.toList_inj.1
  rw [mapI, mapUpTo_toList, Array.toList_map, List.take_of_length_le (by simp)]

theorem findIdxUpTo_eq (xs : Array α) (p : α → Bool) :
    ∀ i, findIdxUpTo xs (fun x _ => p x) i = (xs.toList.take i).findIdx? p
  | 0 => by simp [findIdxUpTo]
  | i + 1 => by
    simp only [findIdxUpTo, findIdxUpTo_eq xs p i]
    by_cases hi : i < xs.size
    · rw [take_succ_of_lt xs hi, List.findIdx?_append]
      cases h : (xs.toList.take i).findIdx? p with
      | some k => simp
      | none =>
        have hlen : (xs.toList.take i).length = i := by simp; omega
        simp [hi, hlen]
    · rw [take_succ_of_ge xs (by omega)]
      cases (xs.toList.take i).findIdx? p <;> simp [hi]

theorem findIdx?_toList (xs : Array α) (p : α → Bool) : xs.toList.findIdx? p = xs.findIdx? p := by
  rw [← List.findIdx?_toArray, Array.toArray_toList]

theorem findIdxI_eq (xs : Array α) (p : α → Bool) : findIdxI xs (fun x _ => p x) = xs.findIdx? p := by
  rw [findIdxI, findIdxUpTo_eq, List.take_of_length_le (by simp), findIdx?_toList]

@[simp, ts_simp] theorem someI_eq (xs : Array α) (p : α → Bool) : someI xs (fun x _ => p x) = xs.any p := by
  rw [someI, findIdxI_eq, ← findIdx?_toList, List.findIdx?_isSome, Array.any_toList]

@[simp, ts_simp] theorem everyI_eq (xs : Array α) (p : α → Bool) : everyI xs (fun x _ => p x) = xs.all p := by
  rw [everyI, findIdxI_eq (p := fun x => !p x), ← findIdx?_toList, ← Array.all_toList]
  cases h : List.findIdx? (fun x => !p x) xs.toList with
  | none =>
    simp only [Option.isNone_none]
    rw [List.findIdx?_eq_none_iff] at h
    symm; rw [List.all_eq_true]; intro x hx; simpa using h x hx
  | some k =>
    simp only [Option.isNone_some]
    rw [List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hk, hpk, -⟩ := h
    symm; simp only [List.all_eq_false]; exact ⟨_, List.getElem_mem hk, by simpa using hpk⟩

@[simp, ts_simp] theorem findIndexI_eq (xs : Array α) (p : α → Bool) :
    findIndexI xs (fun x _ => p x) = ((xs.findIdx? p).map Int.ofNat).getD (-1) := by
  rw [findIndexI, findIdxI_eq]

theorem foldUpTo_eq (xs : Array α) (g : β → α → β) (init : β) :
    ∀ i, foldUpTo xs (fun acc x _ => g acc x) init i = (xs.toList.take i).foldl g init
  | 0 => by simp [foldUpTo]
  | i + 1 => by
    simp only [foldUpTo]
    split
    · rename_i hi; rw [take_succ_of_lt xs hi, List.foldl_append, foldUpTo_eq xs g init i]; simp
    · rw [take_succ_of_ge xs (by omega), foldUpTo_eq xs g init i]

@[simp, ts_simp] theorem reduceI_eq (xs : Array α) (g : β → α → β) (init : β) :
    reduceI xs (fun acc x _ => g acc x) init = xs.foldl g init := by
  rw [reduceI, foldUpTo_eq, List.take_of_length_le (by simp), Array.foldl_toList]

end bridge
end JS.Shallow
