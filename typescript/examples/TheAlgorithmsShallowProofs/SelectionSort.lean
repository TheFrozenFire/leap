import TheAlgorithmsShallow.SelectionSort
import Sorting.Order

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
  SM.lift fun (s : St) => (some s.«j»).bind fun x6 => (some (len s.«items»)).bind fun x7 => some (decide (x6 < x7))

/-- The inner loop's update `j++`. -/
def ju : SM St «selectionSort».R Unit :=
  SM.step fun (s : St) => (iadd s.«j» 1).map fun x8 => { s with «j» := x8 }

/-- The inner loop's body `if (items[j] < items[min]) min = j`. -/
def jb : SM St «selectionSort».R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => ((some s.«j»).bind fun x9 => read s.«items» x9).bind fun x11 => ((some s.«min»).bind fun x10 => read s.«items» x10).bind fun x12 => some (lt (Numeric.toNum x11) (Numeric.toNum x12)))
      (SM.seq
        (SM.step fun (s : St) => (some s.«j»).map fun x13 => { s with «min» := x13 })
        (SM.skip))
      SM.skip)
    (SM.skip)

/-- The inner loop, scanning `items[j..]` for an element smaller than `items[min]`. -/
def inner : SM St «selectionSort».R Unit :=
  SM.forLoop [] (fun (s : St) => (len s.«items» - s.«j»).toNat) jc ju jb

/-- `if (i !== min) [items[i], items[min]] = [items[min], items[i]]`. -/
def swap : SM St «selectionSort».R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => (some s.«i»).bind fun x15 => (some s.«min»).bind fun x16 => some (decide (x15 ≠ x16)))
      (SM.seq
        (SM.skip)
        (SM.seq
          (SM.step fun (s : St) => (((some s.«min»).bind fun x17 => read s.«items» x17).bind id).bind fun x19 => (((some s.«i»).bind fun x18 => read s.«items» x18).bind id).bind fun x20 => (some s.«i»).bind fun x21 => (some s.«min»).bind fun x22 => (upd s.«items» x21 x19).bind fun x23 => (upd x23 x22 x20).map fun x24 => { s with «items» := x24 })
          (SM.skip)))
      SM.skip)
    (SM.skip)

/-- The outer loop's test `i < items.length`. -/
def ic : SM St «selectionSort».R Bool :=
  SM.lift fun (s : St) => (some s.«i»).bind fun x0 => (some (len s.«items»)).bind fun x1 => some (decide (x0 < x1))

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
  SM.forLoop [] (fun (s : St) => (len s.«items» - s.«i»).toNat) ic iu ob

theorem body_eq : «selectionSort».body =
    SM.seq (SM.seq (SM.step fun (s : St) => (some (0 : Int)).map fun x25 => { s with «i» := x25 }) outer)
      (SM.seq (SM.ret fun _ => some .«items») SM.skip) := rfl

theorem read_int {a : Array JS.Number} {k : Int} (h0 : 0 ≤ k) (hk : k < a.size)
    (hs : a.size < 2^32) : read a k = some (some a[k.toNat]!) := by
  have : k.toNat < a.size := by omega
  simp [JS.Shallow.read, idx, this]; omega

theorem iadd_int {k : Int} (h0 : 0 ≤ k) (hk : k < 2^53) : iadd k 1 = some (k + 1) := by
  simp [iadd, safe]; omega

/-- `lessThan` is defined outside NaN. -/
theorem lessThan_some {a b : JS.Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ∃ c, JS.Number.lessThan a b = some c := by
  unfold JS.Number.lessThan
  simp only [ha, hb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

/-- `a < b` being false is `b <= a` outside NaN. -/
theorem le_of_not_lt {a b : JS.Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : lt a b = false) : Sorting.le b a := by
  obtain ⟨c, hc⟩ := lessThan_some ha hb
  cases c
  · exact hc
  · simp [lt, hc] at h

/-- `a < b` being true gives `a <= b`. -/
theorem le_of_lt {a b : JS.Number} (h : lt a b = true) : Sorting.le a b := by
  have hab : JS.Number.lessThan a b = some true := by simpa [lt] using h
  obtain ⟨ha, hb⟩ := JS.Number.isNaN_of_lessThan hab
  rcases Sorting.le_total ha hb with h' | h'
  · exact h'
  · simp [Sorting.le, hab] at h'

theorem nan_at {a : Array JS.Number} (hn : Sorting.NoNaN a) {k : Nat} (hk : k < a.size) :
    a[k]!.isNaN = false := by
  rw [getElem!_pos a k hk]; exact hn _ (Array.getElem_mem hk)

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
theorem inner_spec {a : Array JS.Number} (hn : Sorting.NoNaN a) (hs : a.size < 2^32) (i : Int) :
    ∀ d (j m : Int), (a.size - j).toNat = d → j ≤ a.size → 0 ≤ i → i ≤ m → m < j →
      (∀ k : Nat, k < a.size → i ≤ k → k < j → Sorting.le a[m.toNat]! a[k]!) →
      ∃ m' j' : Int, i ≤ m' ∧ m' < a.size ∧ (∀ k : Nat, k < a.size → i ≤ k → Sorting.le a[m'.toNat]! a[k]!) ∧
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
          · exact Sorting.le_trans (le_of_lt hlt) (hmin k hk hik hkj')
          · have : j.toNat = k := by omega
            rw [this]; exact Sorting.le_refl (nan_at hn hk)
        · rename_i hlt
          by_cases hkj' : (k : Int) < j
          · exact hmin k hk hik hkj'
          · have : j.toNat = k := by omega
            have hjm := le_of_not_lt (nan_at hn (show j.toNat < a.size by omega))
              (nan_at hn (show m.toNat < a.size by omega)) (by simpa using hlt)
            rw [this] at hjm; exact hjm)
    refine ⟨m', j', h1, h2, h3, ?_⟩
    have hμ : (len a - (j + 1)).toNat < (len a - j).toNat := by simp only [len]; omega
    simp only [hjn, decide_true, jb_eval hs hj0 hjn hm0 hm, SM.afterBody,
      ju_eval hj0 (show j < 2^53 by omega), hμ, ↓reduceIte]
    exact heq
  · refine ⟨m, j, him, by omega, fun k hk hik => hmin k hk hik (by omega), ?_⟩
    simp [hjn]

theorem seq_ok {m k : SM St «selectionSort».R Unit} {s s' : St} (h : m s = .ok () s') :
    SM.seq m k s = k s' := by
  simp [SM.seq, SM.bind, h]

theorem upd_int {a : Array JS.Number} {k : Int} (h0 : 0 ≤ k) (hk : k < a.size) (v : JS.Number) :
    upd a k v = some (a.set! k.toNat v) := by
  have : k.toNat < a.size := by omega
  simp [upd, h0, this]

/-- The destructuring swap of `items[p]` and `items[q]`. -/
def sw (a : Array JS.Number) (p q : Nat) : Array JS.Number := (a.set! p a[q]!).set! q a[p]!

theorem size_sw (a : Array JS.Number) (p q : Nat) : (sw a p q).size = a.size := by
  simp [sw]

theorem getElem!_sw {a : Array JS.Number} {p q k : Nat} (hp : p < a.size) (hq : q < a.size)
    (hk : k < a.size) :
    (sw a p q)[k]! = if k = q then a[p]! else if k = p then a[q]! else a[k]! := by
  simp only [sw, Array.set!_eq_setIfInBounds]
  rw [getElem!_pos _ k (by simpa using hk), Array.getElem_setIfInBounds (by simpa using hk),
    Array.getElem_setIfInBounds hk]
  by_cases h1 : k = q
  · subst h1; simp
  · by_cases h2 : k = p
    · subst h2; simp [Ne.symm h1, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2, getElem!_pos a k hk]

theorem sw_perm {a : Array JS.Number} {p q : Nat} (hp : p < a.size) (hq : q < a.size) :
    (sw a p q).toList.Perm a.toList := by
  have h := List.set_set_perm (as := a.toList) (i := p) (j := q) (by simpa using hp) (by simpa using hq)
  simpa [sw, getElem!_pos a p hp, getElem!_pos a q hq] using h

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
theorem ob_eval {a : Array JS.Number} (hn : Sorting.NoNaN a) (hs : a.size < 2^32) {i : Int}
    (hi0 : 0 ≤ i) (hi : i < a.size) (m j : Int) :
    ∃ m' j' : Int, i ≤ m' ∧ m' < a.size ∧ (∀ k : Nat, k < a.size → i ≤ k → Sorting.le a[m'.toNat]! a[k]!) ∧
      ob ⟨a, i, m, j⟩ = .ok () ⟨if i = m' then a else sw a i.toNat m'.toNat, i, m', j'⟩ := by
  obtain ⟨m', j', h1, h2, h3, hin⟩ := inner_spec hn hs i (a.size - (i + 1)).toNat (i + 1) i rfl
    (by omega) hi0 (Int.le_refl _) (by omega) (by
      intro k hk hik hki
      have : i.toNat = k := by omega
      rw [this]; exact Sorting.le_refl (nan_at hn hk))
  refine ⟨m', j', h1, h2, h3, ?_⟩
  have hinit : (SM.step fun (s : St) => ((some s.«i»).bind fun x4 => (some (1 : Int)).bind fun x5 => iadd x4 x5).map fun x14 => { s with «j» := x14 } : SM St «selectionSort».R Unit) ⟨a, i, i, j⟩ = .ok () ⟨a, i, i, i + 1⟩ := by
    simp [SM.step, iadd_int hi0 (by omega)]
  have hset : (SM.step fun (s : St) => (some s.«i»).map fun x3 => { s with «min» := x3 } : SM St «selectionSort».R Unit) ⟨a, i, m, j⟩ = .ok () ⟨a, i, i, j⟩ := rfl
  rw [ob, seq_ok hset, seq_ok ((seq_ok hinit).trans hin),
    swap_eval hi0 hi (by omega) h2 hs]

/-- Swapping a least element of `a[I..]` to `I` extends the sorted prefix that is below the rest. -/
theorem step_inv {a a' : Array JS.Number} {I M : Nat} (hI : I ≤ M) (hM : M < a.size)
    (hsz : a'.size = a.size)
    (hget : ∀ k, k < a.size → a'[k]! = if k = M then a[I]! else if k = I then a[M]! else a[k]!)
    (hP : ∀ p q : Nat, p < q → q < a.size → p < I → Sorting.le a[p]! a[q]!)
    (hmin : ∀ k : Nat, k < a.size → I ≤ k → Sorting.le a[M]! a[k]!) :
    ∀ p q : Nat, p < q → q < a'.size → p < I + 1 → Sorting.le a'[p]! a'[q]! := by
  intro p q hpq hq hp
  rw [hsz] at hq
  rw [hget p (by omega), hget q hq]
  by_cases hpI : p < I
  · have h1 : p ≠ M := by omega
    have h2 : p ≠ I := by omega
    simp only [h1, h2, ↓reduceIte]
    split
    · exact hP p I hpI (by omega) hpI
    · split
      · exact hP p M (by omega) hM hpI
      · exact hP p q hpq hq hpI
  · have hpI' : p = I := by omega
    rw [hpI']
    have hq1 : q ≠ I := by omega
    have hl : (if I = M then a[I]! else if I = I then a[M]! else a[I]!) = a[M]! := by
      by_cases h : I = M
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    rw [hl]
    split
    · exact hmin I (by omega) (Nat.le_refl _)
    · exact hmin q hq (by omega)

theorem sorted_of {a : Array JS.Number} (hP : ∀ p q : Nat, p < q → q < a.size → Sorting.le a[p]! a[q]!) :
    Sorting.Sorted a := by
  unfold Sorting.Sorted
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  simp only [Array.length_toList] at hp hq
  have := hP p q hpq hq
  simpa [getElem!_pos a p hp, getElem!_pos a q hq] using this

/-- The outer loop sorts `items[i..]` below a sorted prefix that is below the rest. -/
theorem outer_spec {items : Array JS.Number} (hn : Sorting.NoNaN items) (hs : items.size < 2^32) :
    ∀ d (a : Array JS.Number) (i m j : Int), (a.size - i).toNat = d → a.size = items.size →
      a.toList.Perm items.toList → 0 ≤ i → i ≤ a.size →
      (∀ p q : Nat, p < q → q < a.size → (p : Int) < i → Sorting.le a[p]! a[q]!) →
      ∃ (a' : Array JS.Number) (i' m' j' : Int), outer ⟨a, i, m, j⟩ = .ok () ⟨a', i', m', j'⟩ ∧
        a'.toList.Perm items.toList ∧ Sorting.Sorted a' := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro a i m j hd hsz hperm hi0 hin hP
  have hs' : a.size < 2^32 := by omega
  have hna : Sorting.NoNaN a := fun x hx =>
    hn x (Array.mem_toList_iff.mp (hperm.mem_iff.mp (Array.mem_toList_iff.mpr hx)))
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
    have hP' := step_inv (I := i.toNat) (M := m'.toNat) (by omega) (by omega) hsz' hget
      (fun p q hpq hq hp => hP p q hpq hq (by omega)) (fun k hk hik => h3 k hk (by omega))
    obtain ⟨a'', i'', m'', j'', hout, hperm'', hsorted⟩ := ih (a'.size - (i + 1)).toNat (by omega)
      a' (i + 1) m' j' rfl (by omega) (hperm'.trans hperm) (by omega) (by omega)
      (fun p q hpq hq hp => hP' p q hpq hq (by omega))
    refine ⟨a'', i'', m'', j'', ?_, hperm'', hsorted⟩
    have hμ : (len a' - (i + 1)).toNat < (len a - i).toNat := by simp only [len]; omega
    simp only [hia, decide_true, hob, SM.afterBody, iu_eval hi0 (show i < 2^53 by omega), hμ,
      ↓reduceIte]
    exact hout
  · refine ⟨a, i, m, j, by simp [hia], hperm, sorted_of fun p q hpq hq => hP p q hpq hq (by omega)⟩

/-- The model of `selectionSort` sorts every NaN-free array in place and returns it. -/
theorem selectionSort_correct (items : Array JS.Number) (hn : Sorting.NoNaN items)
    (hsize : items.size < 2^32) :
    ∃ a, «selectionSort» items = some (a, a) ∧ Sorting.Sorted a ∧ a.toList.Perm items.toList := by
  obtain ⟨a, i, m, j, hout, hperm, hsorted⟩ := outer_spec hn hsize _ items 0 0 0 rfl rfl
    (List.Perm.refl _) (Int.le_refl 0) (by omega) (fun p q hpq hq hp => by omega)
  refine ⟨a, ?_, hsorted, hperm⟩
  have hb : «selectionSort».body ⟨items, 0, 0, 0⟩ = .ret .«items» ⟨a, i, m, j⟩ := by
    have hset : (SM.step fun (s : St) => (some (0 : Int)).map fun x25 => { s with «i» := x25 } : SM St «selectionSort».R Unit) ⟨items, 0, 0, 0⟩ = .ok () ⟨items, 0, 0, 0⟩ := rfl
    rw [body_eq, seq_ok ((seq_ok hset).trans hout)]
    rfl
  simp [«selectionSort», runModel, hb]

end TheAlgorithmsShallowProofs.SelectionSort
