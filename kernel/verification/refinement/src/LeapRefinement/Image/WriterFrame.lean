module

public import LeapRefinement.Image.Writer

/-!
# The section view of a writer

`secView done cur j` is section `j` (zero-based) of a writer whose sections `done` have ended and
whose open section holds `cur`: an ended section, the open one, or empty. A finished writer's
sections are this view (`closedSecs_view`), and a `put` to section `id` at or after the open one
appends to section `id - 1` of the view and leaves the others (`secView_put`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

def secView (done : List (List U8)) (cur : List U8) (j : Nat) : List U8 :=
  if h : j < done.length then done[j] else if j = done.length then cur else List.nil

theorem secView_put {done : List (List U8)} {cur bytes : List U8} {id : Nat}
    (hid : done.length + 1 ≤ id) (j : Nat) :
    secView (openAt done cur id).1 ((openAt done cur id).2 ++ bytes) j =
      if j = id - 1 then secView done cur j ++ bytes else secView done cur j := by
  unfold openAt secView
  by_cases h1 : done.length + 1 < id
  · simp only [h1, ↓reduceIte, List.length_append, List.length_singleton, List.length_replicate,
      List.nil_append]
    by_cases hj1 : j < done.length
    · have : j ≠ id - 1 := by omega
      simp only [show j < done.length + 1 + (id - done.length - 2) by omega, ↓reduceDIte, hj1, this,
        ↓reduceIte, List.append_assoc, List.getElem_append_left hj1]
    · by_cases hj2 : j = done.length
      · subst hj2
        have : done.length ≠ id - 1 := by omega
        simp only [show done.length < done.length + 1 + (id - done.length - 2) by omega, ↓reduceDIte,
          hj1, this, ↓reduceIte]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · by_cases hj3 : j < done.length + 1 + (id - done.length - 2)
        · have : j ≠ id - 1 := by omega
          simp only [hj3, ↓reduceDIte, hj1, hj2, this, ↓reduceIte, _root_.dite_false]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        · simp only [hj3, ↓reduceDIte, hj1, hj2, _root_.dite_false, ↓reduceIte]
          by_cases hj4 : j = done.length + 1 + (id - done.length - 2)
          · have : j = id - 1 := by omega
            simp only [List.length_append, List.length_singleton, List.length_replicate, Nat.lt_irrefl,
              ↓reduceDIte, ↓reduceIte, List.nil_append]
            split_ifs <;> first | rfl | omega | simp_all
          · have : j ≠ id - 1 := by omega
            simp [hj4, this]
  · simp only [h1, ↓reduceIte]
    have hid' : id = done.length + 1 := by omega
    subst hid'
    by_cases hj1 : j < done.length
    · have : j ≠ done.length + 1 - 1 := by omega
      simp only [hj1, ↓reduceDIte, this, ↓reduceIte]
    · by_cases hj2 : j = done.length
      · subst hj2; simp
      · have : j ≠ done.length + 1 - 1 := by omega
        simp [hj1, hj2, this]

end Leap.Image
