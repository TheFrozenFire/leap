import JS.Verify
import JS.Verify.Lib

verify_ts "../thealgorithms/shallow/selection_sort.ts"

open JS.Verify.Lib

/-!
# Correctness of the shallow `selectionSort` model

The model sorts every NaN-free array of at most `2^32 - 1` elements, the most a JavaScript array
holds, in place and returns it. The proof names the pieces of `«selectionSort».body`, evaluates
each on states of `Int` variables, and runs both loops by induction on their measures. Indices
stay opaque `Int` variables in the evaluation lemmas: on a `Nat` cast, the kernel would decide
`read`'s bound `k < 2^32 - 1` by unfolding the literal.
-/

namespace TheAlgorithmsShallowProofs.SelectionSort

open JS.Shallow

abbrev St := «selectionSort».State

/-! The pieces of `«selectionSort».body`. -/

/-- The inner loop's test `j < items.length`. -/
def jc : SM St «selectionSort».R Bool :=
  SM.lift fun (s : St) => (some s.«j»).bind fun x6 => (some (JS.Shallow.len s.«items»)).bind fun x7 => some (decide (x6 < x7))

/-- The inner loop's update `j++`. -/
def ju : SM St «selectionSort».R Unit :=
  SM.step fun (s : St) => (iadd s.«j» 1).map fun x8 => { s with «j» := x8 }

/-- The inner loop's body `if (items[j] < items[min]) min = j`. -/
def jb : SM St «selectionSort».R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => ((some s.«j»).bind fun x9 => JS.Shallow.read s.«items» x9).bind fun x11 => ((some s.«min»).bind fun x10 => JS.Shallow.read s.«items» x10).bind fun x12 => some (JS.Shallow.lt (Numeric.toNum x11) (Numeric.toNum x12)))
      (SM.seq
        (SM.step fun (s : St) => (some s.«j»).map fun x13 => { s with «min» := x13 })
        (SM.skip))
      SM.skip)
    (SM.skip)

/-- The inner loop, scanning `items[j..]` for an element smaller than `items[min]`. -/
def inner : SM St «selectionSort».R Unit :=
  SM.forLoop [] (fun (s : St) => (JS.Shallow.len s.«items» - s.«j»).toNat) jc ju jb

/-- `if (i !== min) [items[i], items[min]] = [items[min], items[i]]`. -/
def swap : SM St «selectionSort».R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => (some s.«i»).bind fun x15 => (some s.«min»).bind fun x16 => some (decide (x15 ≠ x16)))
      (SM.seq
        (SM.skip)
        (SM.seq
          (SM.step fun (s : St) => (((some s.«min»).bind fun x17 => JS.Shallow.read s.«items» x17).bind id).bind fun x19 => (((some s.«i»).bind fun x18 => JS.Shallow.read s.«items» x18).bind id).bind fun x20 => (some s.«i»).bind fun x21 => (some s.«min»).bind fun x22 => (JS.Shallow.upd s.«items» x21 x19).bind fun x23 => (JS.Shallow.upd x23 x22 x20).map fun x24 => { s with «items» := x24 })
          (SM.skip)))
      SM.skip)
    (SM.skip)

/-- The outer loop's test `i < items.length`. -/
def ic : SM St «selectionSort».R Bool :=
  SM.lift fun (s : St) => (some s.«i»).bind fun x0 => (some (JS.Shallow.len s.«items»)).bind fun x1 => some (decide (x0 < x1))

/-- The outer loop's update `i++`. -/
def iu : SM St «selectionSort».R Unit :=
  SM.step fun (s : St) => (iadd s.«i» 1).map fun x2 => { s with «i» := x2 }

/-- The outer loop's body: find the least element of `items[i..]` and swap it to position `i`. -/
def ob : SM St «selectionSort».R Unit :=
  SM.seq (SM.step fun (s : St) => (some s.«i»).map fun x3 => { s with «min» := x3 })
    (SM.seq
      (SM.seq (SM.step fun (s : St) => ((some s.«i»).bind fun x4 => (some (1 : Int)).bind fun x5 => iadd x4 x5).map fun x14 => { s with «j» := x14 })
        inner)
      swap)

/-- The outer loop. -/
def outer : SM St «selectionSort».R Unit :=
  SM.forLoop [] (fun (s : St) => (JS.Shallow.len s.«items» - s.«i»).toNat) ic iu ob

theorem body_eq : «selectionSort».body =
    SM.seq (SM.seq (SM.step fun (s : St) => (some (0 : Int)).map fun x25 => { s with «i» := x25 }) outer)
      (SM.seq (SM.ret fun s => some s.«items») SM.skip) := rfl

theorem jb_eval {a : Array JS.Number} (hs : a.size < 2^32) {i m j : Int} (hj0 : 0 ≤ j)
    (hj : j < a.size) (hm0 : 0 ≤ m) (hm : m < a.size) :
    jb ⟨a, i, m, j⟩ = .ok () ⟨a, i, if lt a[j.toNat]! a[m.toNat]! then j else m, j⟩ := by
  by_cases hlt : lt a[j.toNat]! a[m.toNat]! = true <;>
    simp [-getElem!_pos, jb, SM.lift, SM.seq, SM.bind, SM.ite, SM.step, SM.skip,
      read_int hj0 hj hs, read_int hm0 hm hs, Numeric.toNum, num, hlt]

theorem ju_eval {a : Array JS.Number} {i m j : Int} (hj0 : 0 ≤ j) (hj : j < 2^53) :
    ju ⟨a, i, m, j⟩ = .ok () ⟨a, i, m, j + 1⟩ := by
  simp [ju, SM.step, iadd_int hj0 hj]

theorem jc_eval (a : Array JS.Number) (i m j : Int) :
    jc ⟨a, i, m, j⟩ = .ok (decide (j < a.size)) ⟨a, i, m, j⟩ := rfl

/-- The inner loop finds the position `m'` of a least element of `items[i..]`, given that `items[m]`
is least in `items[i..j)`. -/
theorem inner_spec {a : Array JS.Number} (hn : NoNaN a) (hs : a.size < 2^32) (i : Int) :
    ∀ d (j m : Int), (a.size - j).toNat = d → j ≤ a.size → 0 ≤ i → i ≤ m → m < j →
      (∀ k : Nat, k < a.size → i ≤ k → k < j → JS.Verify.Lib.le a[m.toNat]! a[k]!) →
      ∃ m' j' : Int, i ≤ m' ∧ m' < a.size ∧ (∀ k : Nat, k < a.size → i ≤ k → JS.Verify.Lib.le a[m'.toNat]! a[k]!) ∧
        inner ⟨a, i, m, j⟩ = .ok () ⟨a, i, m', j'⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j m hd hj hi0 him hmj hmin
  rw [inner, SM.forLoop_eq, jc_eval]
  by_cases hjn : j < a.size
  · have hm : m < a.size := by omega
    have hj0 : 0 ≤ j := by omega
    have hm0 : 0 ≤ m := by omega
    obtain ⟨m', j', h1, h2, h3, heq⟩ := ih (a.size - (j + 1)).toNat (by omega) (j + 1)
      (if lt a[j.toNat]! a[m.toNat]! then j else m) rfl (by omega) hi0
      (by split <;> omega) (by split <;> omega) (by
        intro k hk hik hkj
        have hjk : k < a.size := hk
        split
        · rename_i hlt
          by_cases hkj' : (k : Int) < j
          · exact JS.Verify.Lib.le_trans (le_of_lt hlt) (hmin k hk hik hkj')
          · have : j.toNat = k := by omega
            rw [this]; exact JS.Verify.Lib.le_refl (nan_at hn hk)
        · rename_i hlt
          by_cases hkj' : (k : Int) < j
          · exact hmin k hk hik hkj'
          · have : j.toNat = k := by omega
            have hjm := le_of_not_lt (nan_at hn (show j.toNat < a.size by omega))
              (nan_at hn (show m.toNat < a.size by omega)) (Bool.eq_false_iff.mpr hlt)
            rw [this] at hjm; exact hjm)
    refine ⟨m', j', h1, h2, h3, ?_⟩
    have hμ : (len a - (j + 1)).toNat < (len a - j).toNat := by simp only [len]; omega
    simp only [hjn, decide_true, jb_eval hs hj0 hjn hm0 hm, SM.afterBody,
      ju_eval hj0 (show j < 2^53 by omega), hμ, ↓reduceIte]
    exact heq
  · refine ⟨m, j, him, by omega, fun k hk hik => hmin k hk hik (by omega), ?_⟩
    simp [hjn]

theorem swap_eval {a : Array JS.Number} {i m j : Int} (hi0 : 0 ≤ i) (hi : i < a.size) (hm0 : 0 ≤ m)
    (hm : m < a.size) (hs : a.size < 2^32) :
    swap ⟨a, i, m, j⟩ = .ok () ⟨if i = m then a else sw a i.toNat m.toNat, i, m, j⟩ := by
  by_cases him : i = m
  · simp [swap, SM.seq, SM.bind, SM.ite, SM.lift, SM.skip, him]
  · have hi' : i < (a.set! i.toNat a[m.toNat]!).size := by simpa using hi
    have hm' : m < (a.set! i.toNat a[m.toNat]!).size := by simpa using hm
    simp [-getElem!_pos, -Array.set!_eq_setIfInBounds, swap, SM.seq, SM.bind, SM.ite, SM.lift,
      SM.skip, SM.step, him, read_int hi0 hi hs, read_int hm0 hm hs, upd_int hi0 hi,
      upd_int hm0 hm', sw]

theorem ic_eval (a : Array JS.Number) (i m j : Int) :
    ic ⟨a, i, m, j⟩ = .ok (decide (i < a.size)) ⟨a, i, m, j⟩ := rfl

theorem iu_eval {a : Array JS.Number} {i m j : Int} (hi0 : 0 ≤ i) (hi : i < 2^53) :
    iu ⟨a, i, m, j⟩ = .ok () ⟨a, i + 1, m, j⟩ := by
  simp [iu, SM.step, iadd_int hi0 hi]

/-- One outer iteration finds a least element of `items[i..]` at `m'` and swaps it to `i`. -/
theorem ob_eval {a : Array JS.Number} (hn : NoNaN a) (hs : a.size < 2^32) {i : Int}
    (hi0 : 0 ≤ i) (hi : i < a.size) (m j : Int) :
    ∃ m' j' : Int, i ≤ m' ∧ m' < a.size ∧ (∀ k : Nat, k < a.size → i ≤ k → JS.Verify.Lib.le a[m'.toNat]! a[k]!) ∧
      ob ⟨a, i, m, j⟩ = .ok () ⟨if i = m' then a else sw a i.toNat m'.toNat, i, m', j'⟩ := by
  obtain ⟨m', j', h1, h2, h3, hin⟩ := inner_spec hn hs i (a.size - (i + 1)).toNat (i + 1) i rfl
    (by omega) hi0 (Int.le_refl _) (by omega) (by
      intro k hk hik hki
      have : i.toNat = k := by omega
      rw [this]; exact JS.Verify.Lib.le_refl (nan_at hn hk))
  refine ⟨m', j', h1, h2, h3, ?_⟩
  have hinit : (SM.step fun (s : St) => ((some s.«i»).bind fun x4 => (some (1 : Int)).bind fun x5 => iadd x4 x5).map fun x14 => { s with «j» := x14 } : SM St «selectionSort».R Unit) ⟨a, i, i, j⟩ = .ok () ⟨a, i, i, i + 1⟩ := by
    simp [SM.step, iadd_int hi0 (by omega)]
  have hset : (SM.step fun (s : St) => (some s.«i»).map fun x3 => { s with «min» := x3 } : SM St «selectionSort».R Unit) ⟨a, i, m, j⟩ = .ok () ⟨a, i, i, j⟩ := rfl
  rw [ob, seq_ok hset, seq_ok ((seq_ok hinit).trans hin),
    swap_eval hi0 hi (by omega) h2 hs]

/-- The outer loop sorts `items[i..]` below a sorted prefix that is below the rest. -/
theorem outer_spec {items : Array JS.Number} (hn : NoNaN items) (hs : items.size < 2^32) :
    ∀ d (a : Array JS.Number) (i m j : Int), (a.size - i).toNat = d → a.size = items.size →
      a.toList.Perm items.toList → 0 ≤ i → i ≤ a.size →
      (∀ p q : Nat, p < q → q < a.size → (p : Int) < i → JS.Verify.Lib.le a[p]! a[q]!) →
      ∃ (a' : Array JS.Number) (i' m' j' : Int), outer ⟨a, i, m, j⟩ = .ok () ⟨a', i', m', j'⟩ ∧
        a'.toList.Perm items.toList ∧ Sorted a' := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro a i m j hd hsz hperm hi0 hin hP
  have hs' : a.size < 2^32 := by omega
  have hna : NoNaN a := noNaN_of_perm hperm hn
  rw [outer, SM.forLoop_eq, ic_eval]
  by_cases hia : i < a.size
  · obtain ⟨m', j', h1, h2, h3, hob⟩ := ob_eval hna hs' hi0 hia m j
    obtain ⟨a', ha'⟩ : ∃ a', (if i = m' then a else sw a i.toNat m'.toNat) = a' := ⟨_, rfl⟩
    rw [ha'] at hob
    have hsz' : a'.size = a.size := by
      rw [← ha']; split
      · rfl
      · exact size_sw _ _ _
    have hperm' : a'.toList.Perm a.toList := by
      rw [← ha']; split
      · exact List.Perm.refl _
      · exact sw_perm (by omega) (by omega)
    have hget : ∀ k, k < a.size → a'[k]! =
        if k = m'.toNat then a[i.toNat]! else if k = i.toNat then a[m'.toNat]! else a[k]! := by
      intro k hk
      rw [← ha']
      split
      · rename_i h
        subst h
        by_cases hk' : k = i.toNat
        · simp only [hk', ↓reduceIte]
        · simp only [hk', ↓reduceIte]
      · exact getElem!_sw (by omega) (by omega) hk
    have hP' := selection_step (I := i.toNat) (M := m'.toNat) (by omega) (by omega) hsz' hget
      (fun p q hpq hq hp => hP p q hpq hq (by omega)) (fun k hk hik => h3 k hk (by omega))
    obtain ⟨a'', i'', m'', j'', hout, hperm'', hsorted⟩ := ih (a'.size - (i + 1)).toNat (by omega)
      a' (i + 1) m' j' rfl (by omega) (hperm'.trans hperm) (by omega) (by omega)
      (fun p q hpq hq hp => hP' p q hpq hq (by omega))
    refine ⟨a'', i'', m'', j'', ?_, hperm'', hsorted⟩
    have hμ : (len a' - (i + 1)).toNat < (len a - i).toNat := by simp only [len]; omega
    simp only [hia, decide_true, hob, SM.afterBody, iu_eval hi0 (show i < 2^53 by omega), hμ,
      ↓reduceIte]
    exact hout
  · refine ⟨a, i, m, j, by simp [hia], hperm, sorted_of_getElem! fun p q hpq hq => hP p q hpq hq (by omega)⟩

/-- The model of `selectionSort` sorts every NaN-free array in place and returns it. -/
theorem selectionSort_correct (items : Array JS.Number) (hn : NoNaN items)
    (hsize : items.size < 2^32) :
    ∃ a, «selectionSort» items = some (a, a) ∧ Sorted a ∧ a.toList.Perm items.toList := by
  obtain ⟨a, i, m, j, hout, hperm, hsorted⟩ := outer_spec hn hsize _ items 0 0 0 rfl rfl
    (List.Perm.refl _) (Int.le_refl 0) (by omega) (fun p q hpq hq hp => by omega)
  refine ⟨a, ?_, hsorted, hperm⟩
  have hb : «selectionSort».body ⟨items, 0, 0, 0⟩ = .ret a ⟨a, i, m, j⟩ := by
    have hset : (SM.step fun (s : St) => (some (0 : Int)).map fun x25 => { s with «i» := x25 } : SM St «selectionSort».R Unit) ⟨items, 0, 0, 0⟩ = .ok () ⟨items, 0, 0, 0⟩ := rfl
    rw [body_eq, seq_ok ((seq_ok hset).trans hout)]
    rfl
  simp [«selectionSort», runModel, hb]


theorem selectionSort.returns := by
  obtain ⟨a, h, -, -⟩ := selectionSort_correct items (noNaN_bang_iff.mp requires_1) (by omega)
  exact ⟨_, h⟩

theorem selectionSort.ensures_1 := by
  intro r hr
  obtain ⟨a, h, -, -⟩ := selectionSort_correct items (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  rfl

theorem selectionSort.ensures_2 := by
  intro r hr
  obtain ⟨a, h, -, hp⟩ := selectionSort_correct items (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  exact hp

theorem selectionSort.ensures_3 := by
  intro r hr
  obtain ⟨a, h, hs, -⟩ := selectionSort_correct items (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  simpa only [and_imp] using sorted_bang_iff.mpr hs

end TheAlgorithmsShallowProofs.SelectionSort
