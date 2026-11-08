import JS.Verify
import JS.Verify.Lib

verify_ts "../thealgorithms/shallow/insertion_sort.ts"

open JS.Verify.Lib

open JS JS.Shallow

namespace «insertionSort»

/-- The test of the inner `while` loop. -/
def condF : State → Option Bool := fun (s : State) => ((some s.«j»).bind fun x8 => (some (0 : Int)).bind fun x9 => some (decide (x9 ≤ x8))).bind fun x13 => if x13 then ((some s.«j»).bind fun x10 => read s.«arr» x10).bind fun x11 => (some s.«temp»).bind fun x12 => some (gt (Numeric.toNum x11) (Numeric.toNum x12)) else some false

/-- The body of the inner `while` loop: `arr[j + 1] = arr[j]; j--`. -/
def shift : SM State R Unit :=
  SM.seq
    (SM.step fun (s : State) => ((some s.«j»).bind fun x14 => (some (1 : Int)).bind fun x15 => iadd x14 x15).bind fun x17 => (((some s.«j»).bind fun x16 => JS.Shallow.read s.«arr» x16).bind id).bind fun x18 => (JS.Shallow.upd s.«arr» x17 x18).map fun x19 => { s with «arr» := x19 })
    (SM.seq
      (SM.step fun (s : State) => (isub s.«j» 1).map fun x20 => { s with «j» := x20 })
      (SM.skip))

/-- `arr[j + 1] = temp`. -/
def place : SM State R Unit :=
  SM.seq
    (SM.step fun (s : State) => ((some s.«j»).bind fun x21 => (some (1 : Int)).bind fun x22 => iadd x21 x22).bind fun x23 => (some s.«temp»).bind fun x24 => (JS.Shallow.upd s.«arr» x23 x24).map fun x25 => { s with «arr» := x25 })
    (SM.skip)

/-- The inner `while` loop. -/
def inner : SM State R Unit :=
  SM.whileLoop [] (fun (s : State) => (s.«j» - (0 : Int) + 1).toNat) (SM.lift condF) shift

/-- The body of the outer `for` loop. -/
def iter : SM State R Unit :=
  SM.seq
    (SM.step fun (s : State) => (((some s.«i»).bind fun x3 => JS.Shallow.read s.«arr» x3).bind id).map fun x4 => { s with «temp» := x4 })
    (SM.seq
      (SM.step fun (s : State) => ((some s.«i»).bind fun x5 => (some (1 : Int)).bind fun x6 => isub x5 x6).map fun x7 => { s with «j» := x7 })
      (SM.seq inner place))

/-- The test of the outer `for` loop. -/
def ocondF : State → Option Bool := fun (s : State) => (some s.«i»).bind fun x0 => (some (len s.«arr»)).bind fun x1 => some (decide (x0 < x1))

/-- The update of the outer `for` loop. -/
def oupd : SM State R Unit :=
  SM.step fun (s : State) => (iadd s.«i» 1).map fun x2 => { s with «i» := x2 }

/-- The outer `for` loop. -/
def outer : SM State R Unit :=
  SM.forLoop [] (fun (s : State) => (JS.Shallow.len s.«arr» - s.«i»).toNat) (SM.lift ocondF) oupd iter

/-- `i = 1`. -/
def init : SM State R Unit :=
  SM.step fun (s : State) => (some (1 : Int)).map fun x26 => { s with «i» := x26 }

theorem init_ok (s : State) : init s = .ok () { s with «i» := 1 } := rfl

theorem body_eq : body = SM.seq (SM.seq init outer) (SM.seq (SM.ret fun s => some s.«arr») SM.skip) := rfl

/-! ## The inner loop -/

/-- The inner loop's invariant for the sorted prefix `P`, the rest `R` and the held `temp = t`:
`arr` is `P` with a hole at `j + 1` before `R`, and the elements of `P` after the hole are greater
than `t`. -/
def Inner (P R : List Number) (t : Number) (s : State) : Prop :=
  s.«temp» = t ∧ s.«i» = P.length ∧ ∃ h : Nat, s.«j» + 1 = h ∧ h ≤ P.length ∧
    (∃ x, s.«arr».toList = P.take h ++ x :: (P.drop h ++ R)) ∧
    ∀ b ∈ P.drop h, Number.lessThan t b = some true

/-- The inner loop's exit: `Inner`, with the elements of `P` before the hole `<= t`. -/
def InnerDone (P R : List Number) (t : Number) (s : State) : Prop :=
  s.«temp» = t ∧ s.«i» = P.length ∧ ∃ h : Nat, s.«j» + 1 = h ∧ h ≤ P.length ∧
    (∃ x, s.«arr».toList = P.take h ++ x :: (P.drop h ++ R)) ∧
    (∀ b ∈ P.drop h, Number.lessThan t b = some true) ∧ ∀ a ∈ P.take h, JS.Verify.Lib.le a t

theorem inner_spec {P R : List Number} {t : Number} (hP : P.Pairwise JS.Verify.Lib.le)
    (hn : ∀ x ∈ P, x.isNaN = false) (ht : t.isNaN = false) (hsz : P.length + 1 + R.length < 2^32) :
    ∀ s, Inner P R t s → ∃ s', inner s = .ok () s' ∧ InnerDone P R t s' := by
  apply while_rule
  rintro ⟨arr, i, temp, j⟩ ⟨htemp, hi, h, hj, hh, ⟨x, hx⟩, hb⟩
  dsimp only at htemp hi hj hx
  subst htemp
  have hsize : arr.size = P.length + 1 + R.length := by
    rw [← Array.length_toList, hx]; simp; omega
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · left
    have hj' : j = -1 := by omega
    subst hj'
    exact ⟨by simp [condF], rfl, hi, 0, rfl, Nat.zero_le _, ⟨x, hx⟩, hb, by simp⟩
  · have hp : h - 1 < P.length := by omega
    have hread : read arr j = some (some P[h - 1]) := by
      have : j.toNat = h - 1 := by omega
      have hl : (P.take h).length = h := by simp; omega
      unfold Shallow.read
      rw [ite_eq_left (by omega), idx_of (by omega), hx, this,
        List.getElem?_append_left (by omega), List.getElem?_take]
      simp [hp]; omega
    by_cases hlt : Number.lessThan temp P[h - 1] = some true
    · right
      refine ⟨by simp [condF, hread, gt, num, toNum_number, toNum_option, hlt, show 0 ≤ j by omega], ⟨arr.set! h P[h - 1], i, temp, j - 1⟩, ?_,
        ⟨rfl, hi, h - 1, by dsimp only; omega, by omega, ⟨P[h - 1], ?_⟩, ?_⟩, by dsimp only; omega⟩
      · unfold shift
        rw [seq_ok (s' := ⟨arr.set! h P[h - 1], i, temp, j⟩) (step_ok ?_),
          seq_ok (s' := ⟨arr.set! h P[h - 1], i, temp, j - 1⟩) (step_ok ?_)]
        · rfl
        · simp only [Option.map, isub_of (show (j - 1).natAbs ≤ 2^53 by omega)]
        · simp only [Option.bind, Option.map, id, iadd_of (show (j + 1).natAbs ≤ 2^53 by omega), hj, hread,
            upd_of _ (show h < arr.size by omega)]
      · dsimp only
        rw [toList_set!, hx, set_hole hh, shift_hole hpos hh]
      · intro b hb'
        rw [List.drop_eq_getElem_cons hp, Nat.sub_add_cancel hpos] at hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hlt
        · exact hb b hb'
    · left
      have hle : JS.Verify.Lib.le P[h - 1] temp := (lt_or_le ht (hn _ (List.getElem_mem hp))).resolve_left hlt
      refine ⟨by simp [condF, hread, gt, num, toNum_number, toNum_option, hlt, show 0 ≤ j by omega],
        rfl, hi, h, hj, hh, ⟨x, hx⟩, hb, ?_⟩
      have hs : (P.take h).Pairwise JS.Verify.Lib.le := hP.sublist (List.take_sublist _ _)
      rw [take_pred hpos hp] at hs ⊢
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact JS.Verify.Lib.le_trans ((List.pairwise_append.mp hs).2.2 a ha _ (List.mem_singleton_self _)) hle
      · rw [List.mem_singleton.mp ha]; exact hle

theorem temp_ok {arr : Array Number} {k : Int} {temp v : Number} {j : Int}
    (hr : Shallow.read arr k = some (some v)) :
    (fun (s : State) => (((some s.«i»).bind fun x3 => Shallow.read s.«arr» x3).bind id).map
      fun x4 => { s with «temp» := x4 }) ⟨arr, k, temp, j⟩ = some ⟨arr, k, v, j⟩ := by
  simp [hr]

/-! ## The outer loop -/

/-- The outer loop's invariant: `arr` is a permutation of the input `a0` whose first `i` elements
are sorted. -/
def Outer (a0 : Array Number) (s : State) : Prop :=
  ∃ k : Nat, s.«i» = k ∧ 1 ≤ k ∧ s.«arr».toList.Perm a0.toList ∧
    (s.«arr».toList.take k).Pairwise JS.Verify.Lib.le

/-- The outer loop's exit: `arr` is a sorted permutation of the input `a0`. -/
def OuterDone (a0 : Array Number) (s : State) : Prop :=
  s.«arr».toList.Perm a0.toList ∧ Sorted s.«arr»

theorem outer_spec {a0 : Array Number} (hn : NoNaN a0) (hsz : a0.size < 2^32) :
    ∀ s, Outer a0 s → ∃ s', outer s = .ok () s' ∧ OuterDone a0 s' := by
  apply for_rule
  rintro ⟨arr, i, temp, j⟩ ⟨k, hi, hk, hperm, hsorted⟩
  dsimp only at hi hperm hsorted
  subst hi
  have hsize : arr.size = a0.size := by
    rw [← Array.length_toList, ← Array.length_toList, hperm.length_eq]
  have hnan : ∀ x ∈ arr.toList, x.isNaN = false := fun x hx =>
    hn x (Array.mem_def.mpr (hperm.mem_iff.mp hx))
  by_cases hlt : k < arr.size
  · right
    have hkl : k < arr.toList.length := by simpa using hlt
    obtain ⟨P, hPdef⟩ : ∃ P, P = arr.toList.take k := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R, R = arr.toList.drop (k + 1) := ⟨_, rfl⟩
    obtain ⟨t, htdef⟩ : ∃ t, t = arr.toList[k] := ⟨_, rfl⟩
    have hdecomp : arr.toList = P ++ t :: R := by
      rw [hPdef, hRdef, htdef, ← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    have hPlen : P.length = k := by rw [hPdef]; simp; omega
    have hlen : P.length + 1 + R.length = arr.size := by
      rw [← Array.length_toList, hdecomp]; simp; omega
    rw [← hPdef] at hsorted
    have hnP : ∀ x ∈ P, x.isNaN = false := fun x hx => hnan x (by rw [hdecomp]; simp [hx])
    have hnt : t.isNaN = false := hnan t (by rw [hdecomp]; simp)
    obtain ⟨⟨arr3, i3, temp3, j3⟩, h3, htemp3, hi3, h, hj3, hh, ⟨x, hx⟩, hb, ha⟩ :=
      inner_spec (R := R) hsorted hnP hnt (by omega) ⟨arr, k, t, k - 1⟩
        ⟨rfl, by simp [hPlen], k, by dsimp only; omega, by omega,
          ⟨t, by rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; simpa using hdecomp⟩,
          by simp [List.drop_of_length_le (show P.length ≤ k by omega)]⟩
    dsimp only at htemp3 hi3 hj3 hx
    subst htemp3 hi3
    have h3size : arr3.size = arr.size := by
      rw [← Array.length_toList, hx, ← hlen]; simp; omega
    have h4 : (arr3.set! h temp3).toList = P.take h ++ temp3 :: (P.drop h ++ R) := by
      rw [toList_set!, hx, set_hole hh]
    have h4size : (arr3.set! h temp3).size = arr.size := by
      rw [← Array.length_toList, h4, ← hlen]; simp; omega
    refine ⟨by simp [ocondF, len]; omega, ⟨arr3.set! h temp3, P.length, temp3, j3⟩,
      ⟨arr3.set! h temp3, k + 1, temp3, j3⟩, ?_, ?_, ⟨k + 1, by simp, by omega, ?_, ?_⟩, ?_⟩
    · unfold iter
      rw [seq_ok (s' := ⟨arr, k, temp3, j⟩) (step_ok ?_), seq_ok (s' := ⟨arr, k, temp3, k - 1⟩) (step_ok ?_),
        seq_ok h3]
      · unfold place
        rw [seq_ok (step_ok ?_)]
        · rfl
        · simp only [Option.bind, Option.map, iadd_of (show (j3 + 1).natAbs ≤ 2^53 by omega), hj3,
            upd_of _ (show h < arr3.size by omega)]
      · simp only [Option.bind, Option.map, isub_of (show ((k : Int) - 1).natAbs ≤ 2^53 by omega)]
      · have hr : Shallow.read arr k = some (some temp3) := by
          rw [read_of (by omega), List.getElem?_eq_getElem hkl, htdef]
        exact temp_ok hr
    · rw [hPlen]
      exact step_ok (by simp only [Option.map, iadd_of (show ((k : Int) + 1).natAbs ≤ 2^53 by omega)])
    · dsimp only
      rw [h4]
      refine List.perm_middle.trans (List.Perm.trans ?_ hperm)
      rw [← List.append_assoc, List.take_append_drop, hdecomp]
      exact List.perm_middle.symm
    · dsimp only
      rw [h4, show P.take h ++ temp3 :: (P.drop h ++ R) = (P.take h ++ temp3 :: P.drop h) ++ R by simp,
        List.take_left' (by simp; omega)]
      exact sorted_insert hsorted ha hb
    · simp only [len, h4size]; omega
  · left
    refine ⟨by simp [ocondF, len]; omega, hperm, ?_⟩
    rw [List.take_of_length_le (by simp; omega)] at hsorted
    exact hsorted

end «insertionSort»

/-- `insertionSort` is not stuck on arrays without NaN that JavaScript can hold, and it sorts the
array in place and returns it. -/
theorem insertionSort_correct (arr : Array JS.Number) (hn : NoNaN arr) (hsize : arr.size < 2^32) :
    ∃ a, «insertionSort» arr = some (a, a) ∧ Sorted a ∧ a.toList.Perm arr.toList := by
  obtain ⟨s, hs, hperm, hsorted⟩ := «insertionSort».outer_spec hn hsize ⟨arr, 1, JS.Number.posZero, 0⟩
    ⟨1, rfl, Nat.le_refl _, List.Perm.refl _, by generalize arr.toList = l; cases l <;> simp⟩
  refine ⟨s.«arr», ?_, hsorted, hperm⟩
  have hb : «insertionSort».body ⟨arr, 0, JS.Number.posZero, 0⟩ = .ret s.«arr» s := by
    rw [«insertionSort».body_eq,
      JS.Verify.Lib.seq_ok ((JS.Verify.Lib.seq_ok («insertionSort».init_ok _)).trans hs)]
    rfl
  unfold «insertionSort» runModel
  rw [hb]

theorem insertionSort.returns := by
  obtain ⟨a, h, -, -⟩ := insertionSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  exact ⟨_, h⟩

theorem insertionSort.ensures_1 := by
  intro r hr
  obtain ⟨a, h, -, -⟩ := insertionSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  rfl

theorem insertionSort.ensures_2 := by
  intro r hr
  obtain ⟨a, h, -, hp⟩ := insertionSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  exact hp

theorem insertionSort.ensures_3 := by
  intro r hr
  obtain ⟨a, h, hs, -⟩ := insertionSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  simpa only [and_imp] using sorted_bang_iff.mpr hs
