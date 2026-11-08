import JS.Verify
import JS.Verify.Lib

verify_ts "../thealgorithms/shallow/binary_search.ts"

open JS.Verify.Lib

namespace TheAlgorithmsShallowProofs.BinarySearchIterative

open JS.Shallow

/-! ## The model -/

abbrev St := «binarySearchIterative».State
abbrev R := «binarySearchIterative».R

/-- The early return for an empty array. -/
def emptyCheck : SM St R Unit :=
  SM.ite (SM.lift fun (s : St) => (some (JS.Shallow.len s.«array»)).bind fun x0 => (some (0 : Int)).bind fun x1 => some (decide (x0 = x1)))
    (SM.ret fun (_ : St) => (some none).map id)
    SM.skip

/-- The early return for a target outside `array[start]..array[end]`. -/
def boundsCheck : SM St R Unit :=
  SM.ite (SM.lift fun (s : St) => ((some s.«target»).bind fun x3 => ((some s.«start»).bind fun x2 => JS.Shallow.read s.«array» x2).bind fun x4 => some (JS.Shallow.lt (Numeric.toNum x3) (Numeric.toNum x4))).bind fun x8 => if x8 then some true else (some s.«target»).bind fun x6 => ((some s.«end»).bind fun x5 => JS.Shallow.read s.«array» x5).bind fun x7 => some (JS.Shallow.gt (Numeric.toNum x6) (Numeric.toNum x7)))
    (SM.ret fun (_ : St) => (some none).map id)
    SM.skip

/-- `middle = (start + end) >> 1`. -/
def setMiddle : SM St R Unit :=
  SM.step fun (s : St) => (((some s.«start»).bind fun x9 => (some s.«end»).bind fun x10 => iadd x9 x10).bind isar1).map fun x11 => { s with «middle» := x11 }

/-- The loop test `array[middle] !== target && start <= end`. -/
def cond : SM St R Bool :=
  SM.lift fun (s : St) => (((some s.«middle»).bind fun x12 => JS.Shallow.read s.«array» x12).bind fun x13 => (some s.«target»).bind fun x14 => some (eqU x13 x14 != true)).bind fun x17 => if x17 then (some s.«start»).bind fun x15 => (some s.«end»).bind fun x16 => some (decide (x15 ≤ x16)) else some false

/-- The loop body, halving the window `start..end`. -/
def loopBody : SM St R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => (some s.«target»).bind fun x19 => ((some s.«middle»).bind fun x18 => JS.Shallow.read s.«array» x18).bind fun x20 => some (JS.Shallow.lt (Numeric.toNum x19) (Numeric.toNum x20)))
      (SM.step fun (s : St) => ((some s.«middle»).bind fun x22 => (some (1 : Int)).bind fun x23 => isub x22 x23).map fun x21 => { s with «end» := x21 })
      (SM.step fun (s : St) => ((some s.«middle»).bind fun x25 => (some (1 : Int)).bind fun x26 => iadd x25 x26).map fun x24 => { s with «start» := x24 }))
    (SM.seq
      (SM.step fun (s : St) => (((some s.«start»).bind fun x28 => (some s.«end»).bind fun x29 => iadd x28 x29).bind isar1).map fun x27 => { s with «middle» := x27 })
      (SM.skip))

/-- The `while` loop, with the measure `end - start + 1`. -/
def loop : SM St R Unit :=
  SM.whileLoop [] (fun (s : St) => (s.«end» - s.«start» + 1).toNat) cond loopBody

/-- The final `return array[middle] === target ? middle : null`. -/
def final : SM St R Unit :=
  SM.seq
    (SM.ret fun (s : St) => ((((some s.«middle»).bind fun x30 => JS.Shallow.read s.«array» x30).bind fun x31 => (some s.«target»).bind fun x32 => some (eqU x31 x32 != false)).bind fun x33 => if x33 then (some s.«middle»).map some else some none).map id)
    (SM.skip)

theorem body_eq : «binarySearchIterative».body =
    SM.seq emptyCheck (SM.seq boundsCheck (SM.seq setMiddle (SM.seq loop final))) := rfl

/-- The search window `start..end` of the loop: every element before it is below the target and
every element after it is above. -/
structure Inv (a : Array JS.Number) (t : JS.Number) (st en : Int) : Prop where
  start_nonneg : 0 ≤ st
  end_lt : en < a.size
  start_le : st ≤ en + 1
  below : ∀ (i : Nat) (h : i < a.size), (i : Int) < st → lt a[i] t = true
  above : ∀ (i : Nat) (h : i < a.size), en < i → lt t a[i] = true

theorem cond_eq {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x)) :
    cond ⟨a, t, st, en, m⟩ = .ok (!(JS.Number.equal x t) && decide (st ≤ en)) ⟨a, t, st, en, m⟩ := by
  simp only [cond, SM.lift, Option.bind_some]
  rw [hr]
  cases h : JS.Number.equal x t <;> simp [eqU, h]

theorem loopBody_lt {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x))
    (hlt : lt t x = true) (h₀ : 0 ≤ st) (h₁ : st ≤ m) (h₂ : m < 2^30) :
    loopBody ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, st, m - 1, (st + (m - 1)) / 2⟩ := by
  have e₁ : isub m 1 = some (m - 1) := isub_of (by omega)
  have e₂ : iadd st (m - 1) = some (st + (m - 1)) := iadd_of (by omega)
  have e₃ : isar1 (st + (m - 1)) = some ((st + (m - 1)) / 2) := isar1_of (by omega) (by omega)
  simp [loopBody, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, hr, toNum_option, num_some, toNum_number, hlt, e₁, e₂, e₃]

theorem loopBody_ge {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x))
    (hlt : lt t x = false) (h₀ : 0 ≤ m) (h₁ : m ≤ en) (h₂ : en < 2^30) :
    loopBody ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, m + 1, en, (m + 1 + en) / 2⟩ := by
  have e₁ : iadd m 1 = some (m + 1) := iadd_of (by omega)
  have e₂ : iadd (m + 1) en = some (m + 1 + en) := iadd_of (by omega)
  have e₃ : isar1 (m + 1 + en) = some ((m + 1 + en) / 2) := isar1_of (by omega) (by omega)
  simp [loopBody, SM.seq, SM.bind, SM.ite, SM.lift, SM.step, SM.skip, hr, toNum_option, num_some, toNum_number, hlt, e₁, e₂, e₃]

/-- The window does not end before the first element, which is not above the target. -/
theorem Inv.end_nonneg {a : Array JS.Number} {t : JS.Number} {st en : Int} (hI : Inv a t st en)
    (hne : 0 < a.size) (h0 : lt t a[0] = false) : 0 ≤ en := by
  refine Int.not_lt.mp fun hc => ?_
  have := hI.above 0 hne (by omega)
  simp [h0] at this

/-- The loop ends in a window satisfying the invariant, either at a middle element strictly equal to
the target or with the window empty. -/
theorem loop_spec {a : Array JS.Number} {t : JS.Number} (hs : Sorted a) (hn : NoNaN a)
    (ht : t.isNaN = false) (hsize : a.size ≤ 2^30) (hne : 0 < a.size) (h0 : lt t a[0] = false)
    (st en : Int) (hI : Inv a t st en) :
    ∃ st' en', loop ⟨a, t, st, en, (st + en) / 2⟩ = .ok () ⟨a, t, st', en', (st' + en') / 2⟩ ∧
      Inv a t st' en' ∧
      (en' < st' ∨ ∃ h : ((st' + en') / 2).toNat < a.size, JS.Number.equal a[((st' + en') / 2).toNat] t = true) := by
  have hen := hI.end_nonneg hne h0
  have hst := hI.start_nonneg
  have hel := hI.end_lt
  have hsl := hI.start_le
  have hm : ((st + en) / 2).toNat < a.size := by omega
  have hr := read_getElem (a := a) (k := (st + en) / 2) (by omega) (by omega) (by omega)
  rw [loop, SM.whileLoop_eq, cond_eq hr]
  cases hc : (!(JS.Number.equal a[((st + en) / 2).toNat] t) && decide (st ≤ en))
  · refine ⟨st, en, rfl, hI, ?_⟩
    cases heq : JS.Number.equal a[((st + en) / 2).toNat] t
    · simp [heq] at hc; exact .inl (by omega)
    · exact .inr ⟨hm, heq⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hc
    obtain ⟨heq, hle⟩ := hc
    cases hlt : lt t a[((st + en) / 2).toNat]
    · dsimp only
      rw [loopBody_ge hr hlt (by omega) (by omega) (by omega)]
      dsimp only [SM.afterBody]
      rw [ite_eq_left (by omega)]
      have hlm := lt_of_not_lt_of_ne (hn _ (Array.getElem_mem hm)) ht hlt heq
      refine loop_spec hs hn ht hsize hne h0 ((st + en) / 2 + 1) en ⟨by omega, hel, by omega, ?_, hI.above⟩
      intro i hi hi'
      exact lt_of_le_of_lt (sorted_le hs hn hi hm (by omega)) hlm
    · dsimp only
      rw [loopBody_lt hr hlt hst (by omega) (by omega)]
      dsimp only [SM.afterBody]
      rw [ite_eq_left (by omega)]
      refine loop_spec hs hn ht hsize hne h0 st ((st + en) / 2 - 1) ⟨hst, by omega, by omega, hI.below, ?_⟩
      intro i hi hi'
      exact lt_of_lt_of_le hlt (sorted_le hs hn hm hi (by omega))
termination_by (en - st + 1).toNat
decreasing_by all_goals omega

theorem emptyCheck_empty {a : Array JS.Number} {t : JS.Number} {st en m : Int} (h : a.size = 0) :
    emptyCheck ⟨a, t, st, en, m⟩ = .ret none ⟨a, t, st, en, m⟩ := by
  simp [emptyCheck, SM.ite, SM.bind, SM.lift, SM.ret, len, h]

theorem emptyCheck_ne {a : Array JS.Number} {t : JS.Number} {st en m : Int} (h : 0 < a.size) :
    emptyCheck ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, st, en, m⟩ := by
  have ha : a ≠ #[] := by rintro rfl; simp at h
  simp [emptyCheck, SM.ite, SM.bind, SM.lift, SM.skip, len, ha]

theorem boundsCheck_eq {a : Array JS.Number} {t x y : JS.Number} {st en m : Int}
    (hx : read a st = some (some x)) (hy : read a en = some (some y)) :
    boundsCheck ⟨a, t, st, en, m⟩ =
      if (lt t x || lt y t) = true then .ret none ⟨a, t, st, en, m⟩ else .ok () ⟨a, t, st, en, m⟩ := by
  simp only [boundsCheck, SM.ite, SM.bind, SM.lift, Option.bind_some]
  rw [hx, hy]
  have hg : gt t y = lt y t := rfl
  cases h₁ : JS.Shallow.lt t x <;> cases h₂ : JS.Shallow.lt y t <;> simp [toNum_option, num_some, toNum_number, hg, h₁, h₂, SM.ret, SM.skip]

theorem boundsCheck_below {a : Array JS.Number} {t x y : JS.Number} {st en m : Int}
    (hx : read a st = some (some x)) (hy : read a en = some (some y)) (h : lt t x = true) :
    boundsCheck ⟨a, t, st, en, m⟩ = .ret none ⟨a, t, st, en, m⟩ := by
  rw [boundsCheck_eq hx hy]; simp [h]

theorem boundsCheck_above {a : Array JS.Number} {t x y : JS.Number} {st en m : Int}
    (hx : read a st = some (some x)) (hy : read a en = some (some y)) (h : lt y t = true) :
    boundsCheck ⟨a, t, st, en, m⟩ = .ret none ⟨a, t, st, en, m⟩ := by
  rw [boundsCheck_eq hx hy]; simp [h]

theorem boundsCheck_within {a : Array JS.Number} {t x y : JS.Number} {st en m : Int}
    (hx : read a st = some (some x)) (hy : read a en = some (some y)) (h₁ : lt t x = false)
    (h₂ : lt y t = false) : boundsCheck ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, st, en, m⟩ := by
  rw [boundsCheck_eq hx hy]; simp [h₁, h₂]

theorem setMiddle_eq {a : Array JS.Number} {t : JS.Number} {st en m : Int} (h₀ : -2^31 ≤ st + en)
    (h₁ : st + en < 2^31) : setMiddle ⟨a, t, st, en, m⟩ = .ok () ⟨a, t, st, en, (st + en) / 2⟩ := by
  have e₁ : iadd st en = some (st + en) := iadd_of (by omega)
  have e₂ : isar1 (st + en) = some ((st + en) / 2) := isar1_of (by omega) (by omega)
  simp [setMiddle, SM.step, e₁, e₂]

theorem final_eq {a : Array JS.Number} {t x : JS.Number} {st en m : Int} (hr : read a m = some (some x)) :
    final ⟨a, t, st, en, m⟩ = .ret (if JS.Number.equal x t then some m else none) ⟨a, t, st, en, m⟩ := by
  simp only [final, SM.seq, SM.bind, SM.ret, Option.bind_some]
  rw [hr]
  cases h : JS.Number.equal x t <;> simp [eqU, h]

/-- `binarySearchIterative(array, target, 0, array.length - 1)` on a sorted array without NaN, for a
non-NaN target and at most `2^30` elements, returns an index of an element strictly equal to the
target, or `null` when no element is. -/
theorem binarySearchIterative_correct (array : Array JS.Number) (target : JS.Number)
    (hs : Sorted array) (hn : NoNaN array) (ht : target.isNaN = false) (hsize : array.size ≤ 2^30) :
    ∃ r, «binarySearchIterative» array target 0 ((array.size : Int) - 1) = some r ∧
      (∀ i, r = some i → ∃ (k : Nat) (h : k < array.size), i = k ∧ JS.Number.equal array[k] target = true) ∧
      (r = none → ∀ x ∈ array, JS.Number.equal x target = false) := by
  unfold «binarySearchIterative» runModel
  rw [body_eq]
  rcases Nat.eq_zero_or_pos array.size with hz | hne
  · rw [seq_ret (emptyCheck_empty hz)]
    refine ⟨none, rfl, by simp, fun _ x hx => ?_⟩
    have := Array.size_pos_of_mem hx
    omega
  rw [seq_ok (emptyCheck_ne hne)]
  have h₀ := read_getElem (a := array) (k := 0) (by omega) (by omega) (by omega)
  have h₁ := read_getElem (a := array) (k := (array.size : Int) - 1) (by omega) (by omega) (by omega)
  simp only [Int.toNat_zero] at h₀
  have hlast : ((array.size : Int) - 1).toNat < array.size := by omega
  cases hlo : lt target array[0]
  case true =>
    rw [seq_ret (boundsCheck_below h₀ h₁ hlo)]
    refine ⟨none, rfl, by simp, fun _ x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    exact equal_false_of_gt (lt_of_lt_of_le hlo (sorted_le hs hn hne hi (Nat.zero_le _)))
  cases hhi : lt array[((array.size : Int) - 1).toNat] target
  case true =>
    rw [seq_ret (boundsCheck_above h₀ h₁ hhi)]
    refine ⟨none, rfl, by simp, fun _ x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    exact equal_false_of_lt (lt_of_le_of_lt (sorted_le hs hn hi hlast (by omega)) hhi)
  rw [seq_ok (boundsCheck_within h₀ h₁ hlo hhi)]
  rw [seq_ok (setMiddle_eq (by omega) (by omega))]
  obtain ⟨st, en, hl, hI, hex⟩ := loop_spec hs hn ht hsize hne hlo 0 ((array.size : Int) - 1)
    ⟨Int.le_refl 0, by omega, by omega, fun _ _ h => by omega, fun _ _ h => by omega⟩
  rw [seq_ok hl]
  have hen := hI.end_nonneg hne hlo
  have hst := hI.start_nonneg
  have hel := hI.end_lt
  have hsl := hI.start_le
  have hm : ((st + en) / 2).toNat < array.size := by omega
  have hr := read_getElem (a := array) (k := (st + en) / 2) (by omega) (by omega) (by omega)
  rw [final_eq hr]
  cases heq : JS.Number.equal array[((st + en) / 2).toNat] target
  · refine ⟨none, by simp, by simp, fun _ x hx => ?_⟩
    have hlt : en < st := hex.resolve_right fun ⟨_, h⟩ => by simp [heq] at h
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    by_cases hi' : (i : Int) < st
    · exact equal_false_of_lt (hI.below i hi hi')
    · exact equal_false_of_gt (hI.above i hi (by omega))
  · refine ⟨some ((st + en) / 2), by simp, fun i hi => ⟨_, hm, ?_, heq⟩, by simp⟩
    simp only [Option.some.injEq] at hi
    omega

end TheAlgorithmsShallowProofs.BinarySearchIterative

namespace TheAlgorithmsShallowProofs.BinarySearchRecursive

open JS JS.Number JS.Shallow

/-- `r` is a correct result of a search for `t` in `a`: an index of an element strictly equal to `t`, or `null`
when no element is. -/
def Correct (a : Array Number) (t : Number) (r : Option Int) : Prop :=
  (∀ i, r = some i → 0 ≤ i ∧ ∃ h : i.toNat < a.size, equal a[i.toNat] t = true) ∧
  (r = none → ∀ x ∈ a, equal x t = false)

private theorem correct_none {a : Array Number} {t : Number}
    (h : ∀ i (hi : i < a.size), equal a[i] t = false) : Correct a t none := by
  refine ⟨by simp, fun _ x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact h i hi

/-- The model on a window `[s, e]` of a sorted NaN-free array, where every element left of the window is
below `t` and every element right of it is above `t`. -/
theorem window (a : Array Number) (t : Number) (hsorted : Sorted a) (hnan : NoNaN a)
    (ht : t.isNaN = false) (hsize : a.size ≤ 2^30) (n : Nat) :
    ∀ s e : Int, (e - s + 1).toNat < n → 0 ≤ s → s ≤ e + 1 → e < a.size →
      (∀ i (hi : i < a.size), (i : Int) < s → lessThan a[i] t = some true) →
      (∀ i (hi : i < a.size), e < i → lessThan t a[i] = some true) →
      ∃ r, «binarySearchRecursive» a t s e = some r ∧ Correct a t r := by
  induction n with
  | zero => intro s e h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro s e hμ hs hse he hlo hhi
  rw [«binarySearchRecursive»]
  by_cases h0 : a.size = 0
  · refine ⟨none, ?_, correct_none fun i hi => absurd hi (by omega)⟩
    simp [runModel, «binarySearchRecursive».body, SM.seq, SM.ite, SM.bind, SM.lift, SM.ret, len, h0]
  simp only [runModel, «binarySearchRecursive».body, SM.seq, SM.ite, SM.bind, SM.lift, SM.step, SM.retWith,
    SM.skip, len]
  have hne : a ≠ #[] := by rintro rfl; exact h0 rfl
  have hrs := read_of_bound (a := a) hs (by omega)
  by_cases hc1 : lt t (num (idx a s)) = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_option, hne, hrs, hc1]
    have hsl : s < a.size := by
      refine Int.not_le.mp fun h => ?_
      rw [idx_of_ge h, num, lt_nan] at hc1
      exact Bool.false_ne_true hc1
    rw [idx_of_lt hs hsl] at hc1
    simp only [num, lt, beq_iff_eq] at hc1
    refine correct_none fun i hi => ?_
    by_cases his : (i : Int) < s
    · exact (not_equal_of_lt (hlo i hi his)).1
    · exact (not_equal_of_lt (JS.Number.lessThan_of_lt_of_le hc1 (sorted_le hsorted hnan (by omega) hi (by omega)))).2
  have he0 : 0 ≤ e := by
    refine Int.not_lt.mp fun h => ?_
    have hs0 : s = 0 := by omega
    subst hs0
    rw [idx_of_lt (Int.le_refl 0) (by omega)] at hc1
    have := hhi 0 (by omega) (by omega)
    simp [num, lt, this] at hc1
  have hel : e.toNat < a.size := by omega
  have hre := read_of_bound (a := a) he0 (by omega)
  rw [idx_of_lt he0 he] at hre
  by_cases hc2 : gt t a[e.toNat] = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2]
    simp only [gt, beq_iff_eq] at hc2
    refine correct_none fun i hi => ?_
    by_cases hie : e < i
    · exact (not_equal_of_lt (hhi i hi hie)).2
    · exact (not_equal_of_lt (JS.Number.lessThan_of_le_of_lt (sorted_le hsorted hnan (by omega) hel (by omega)) hc2)).1
  have hse' : s ≤ e := by
    refine Int.not_lt.mp fun h => ?_
    by_cases hsl : s < a.size
    · rw [idx_of_lt hs hsl] at hc1
      have := hhi s.toNat (by omega) (by omega)
      simp [num, lt, this] at hc1
    · have := hlo e.toNat hel (by omega)
      simp [gt, this] at hc2
  obtain ⟨m, hm⟩ : ∃ m, (s + e) / 2 = m := ⟨_, rfl⟩
  have hadd : iadd s e = some (s + e) := iadd_of (by omega)
  have hsar : isar1 (s + e) = some m := by rw [← hm]; exact isar1_of (by omega) (by omega)
  have hml : m.toNat < a.size := by omega
  have hrm := read_of_bound (a := a) (k := m) (by omega) (by omega)
  rw [idx_of_lt (by omega) (by omega)] at hrm
  by_cases hc3 : equal a[m.toNat] t = true
  · simp [SM.skip, SM.ret, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3]
    exact ⟨fun i hi => by cases hi; exact ⟨by omega, hml, hc3⟩, by simp⟩
  have hnm : a[m.toNat].isNaN = false := hnan _ (Array.getElem_mem _)
  by_cases hc5 : lt t a[m.toNat] = true
  · have hsub : isub m 1 = some (m - 1) := isub_of (by omega)
    have hμ' : «binarySearchRecursive».measure a t s (m - 1) < «binarySearchRecursive».measure a t s e := by
      unfold «binarySearchRecursive».measure; omega
    have hlt : lessThan t a[m.toNat] = some true := by simpa [lt] using hc5
    obtain ⟨r, hr, hcr⟩ := ih s (m - 1) (by omega) hs (by omega) (by omega) hlo fun i hi him =>
      JS.Number.lessThan_of_lt_of_le hlt (sorted_le hsorted hnan (by omega) hi (by omega))
    refine ⟨r, ?_, hcr⟩
    simp [SM.skip, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3,
      Int.not_lt.mpr hse', hc5, hsub, hμ', hr]
  · have hinc : iadd m 1 = some (m + 1) := iadd_of (by omega)
    have hμ' : «binarySearchRecursive».measure a t (m + 1) e < «binarySearchRecursive».measure a t s e := by
      unfold «binarySearchRecursive».measure; omega
    have hlt : lessThan a[m.toNat] t = some true :=
      lt_of_not_lt_of_not_equal ht hnm (by simpa [lt] using hc5) (by simpa using hc3)
    obtain ⟨r, hr, hcr⟩ := ih (m + 1) e (by omega) (by omega) (by omega) he (fun i hi him =>
      JS.Number.lessThan_of_le_of_lt (sorted_le hsorted hnan (by omega) hml (by omega)) hlt) hhi
    refine ⟨r, ?_, hcr⟩
    simp [SM.skip, toNum_number, toNum_option, num_some, hne, hrs, hc1, hre, hc2, hadd, hsar, hrm, eqU, hc3,
      Int.not_lt.mpr hse', hc5, hinc, hμ', hr]

/-- `binarySearchRecursive(array, target, 0, array.length - 1)` on a sorted NaN-free array of at most `2^30`
elements and a non-NaN target returns an index of an element strictly equal to the target, or `null` when no
element is. -/
theorem binarySearchRecursive_correct (array : Array Number) (target : Number)
    (hsorted : Sorted array) (hnan : NoNaN array) (htarget : target.isNaN = false)
    (hsize : array.size ≤ 2^30) :
    ∃ r, «binarySearchRecursive» array target 0 (array.size - 1) = some r ∧
      (∀ i, r = some i → 0 ≤ i ∧ ∃ h : i.toNat < array.size, equal array[i.toNat] target = true) ∧
      (r = none → ∀ x ∈ array, equal x target = false) :=
  window array target hsorted hnan htarget hsize _ 0 (array.size - 1) (Nat.lt_succ_self _) (Int.le_refl 0)
    (by omega) (by omega) (fun _ _ hi => absurd hi (by omega)) (fun _ hi hi' => absurd hi' (by omega))

end TheAlgorithmsShallowProofs.BinarySearchRecursive

theorem binarySearchIterative.returns := by
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r, h, -, -⟩ := TheAlgorithmsShallowProofs.BinarySearchIterative.binarySearchIterative_correct array target
    (sorted_bang_iff.mp (by simpa only [and_imp] using requires_3)) (noNaN_bang_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  exact ⟨r, h⟩

theorem binarySearchIterative.ensures_1 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', h, h₁, -⟩ := TheAlgorithmsShallowProofs.BinarySearchIterative.binarySearchIterative_correct array target
    (sorted_bang_iff.mp (by simpa only [and_imp] using requires_3)) (noNaN_bang_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [h] at hr
  cases hr
  cases r with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨k, hk, rfl, he⟩ := h₁ i rfl
    exact .inr ⟨⟨by simp, by simp [hk]⟩, by simp [getElem!_pos array k hk, he]⟩

theorem binarySearchIterative.ensures_2 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', h, -, h₂⟩ := TheAlgorithmsShallowProofs.BinarySearchIterative.binarySearchIterative_correct array target
    (sorted_bang_iff.mp (by simpa only [and_imp] using requires_3)) (noNaN_bang_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [h] at hr
  cases hr
  cases r with
  | some i => exact .inl (by simp)
  | none => exact .inr fun k hk => by rw [getElem!_pos array k hk]; exact h₂ rfl _ (Array.getElem_mem hk)

theorem binarySearchRecursive.returns := by
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r, h, -, -⟩ := TheAlgorithmsShallowProofs.BinarySearchRecursive.binarySearchRecursive_correct array target
    (sorted_bang_iff.mp (by simpa only [and_imp] using requires_3)) (noNaN_bang_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  exact ⟨r, h⟩

theorem binarySearchRecursive.ensures_1 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', h, h₁, -⟩ := TheAlgorithmsShallowProofs.BinarySearchRecursive.binarySearchRecursive_correct array target
    (sorted_bang_iff.mp (by simpa only [and_imp] using requires_3)) (noNaN_bang_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [h] at hr
  cases hr
  cases r with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨h0, hk, he⟩ := h₁ i rfl
    exact .inr ⟨⟨by simpa using h0, by simp; omega⟩, by simp [getElem!_pos array i.toNat hk, he]⟩

theorem binarySearchRecursive.ensures_2 := by
  intro r hr
  obtain ⟨rfl, rfl⟩ := requires_1
  obtain ⟨r', h, -, h₂⟩ := TheAlgorithmsShallowProofs.BinarySearchRecursive.binarySearchRecursive_correct array target
    (sorted_bang_iff.mp (by simpa only [and_imp] using requires_3)) (noNaN_bang_iff.mp requires_2.2) (by simpa using requires_2.1) requires_4
  simp only [Int.natCast_zero, Int.natCast_one] at hr
  rw [h] at hr
  cases hr
  cases r with
  | some i => exact .inl (by simp)
  | none => exact .inr fun k hk => by rw [getElem!_pos array k hk]; exact h₂ rfl _ (Array.getElem_mem hk)
