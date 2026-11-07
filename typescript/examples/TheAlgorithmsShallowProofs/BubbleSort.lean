import TheAlgorithmsShallow.BubbleSort
import Sorting.Order

namespace TheAlgorithmsShallowProofs.BubbleSort

open JS.Shallow Sorting

abbrev St := «bubbleSort».State
abbrev R := «bubbleSort».R

/-- A `for` loop that keeps `I` until its test is false, where it establishes `Q`, and whose
iterations decrease the measure, completes normally in a state satisfying `Q`. -/
theorem forLoop_rule (μ : St → Nat) (c : SM St R Bool) (u b : SM St R Unit) (I Q : St → Prop)
    (h : ∀ s, I s → (c s = .ok false s ∧ Q s) ∨
      (c s = .ok true s ∧ ∃ s₂ s₃, b s = .ok () s₂ ∧ u s₂ = .ok () s₃ ∧ μ s₃ < μ s ∧ I s₃))
    (s : St) (hs : I s) : ∃ s', SM.forLoop [] μ c u b s = .ok () s' ∧ Q s' := by
  rcases h s hs with ⟨hc, hq⟩ | ⟨hc, s₂, s₃, hb, hu, hlt, hi⟩
  · rw [SM.forLoop_eq, hc]
    exact ⟨s, rfl, hq⟩
  · obtain ⟨s', hl, hq⟩ := forLoop_rule μ c u b I Q h s₃ hi
    rw [SM.forLoop_eq, hc]
    refine ⟨s', ?_, hq⟩
    simp only [SM.afterBody, hb, hu, hlt, ↓reduceIte, hl]
termination_by μ s

/-- `Option.bind_some` as a rewrite that is not definitional for `simp`: used definitionally, the
kernel checks `(some k).bind fun x => read a x` against `read a k` by unfolding `read`, which
recurses too deeply. -/
theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a := by
  rw [Option.bind_some]

/-- `Option.map_some` as a rewrite that is not definitional for `simp`, like `bind_some'`. -/
theorem map_some' {α β : Type} (a : α) (f : α → β) : (some a).map f = some (f a) := by
  rw [Option.map_some]

theorem seq_ok {m k : SM St R Unit} {s s₁ : St} (h : m s = .ok () s₁) : SM.seq m k s = k s₁ := by
  simp only [SM.seq, SM.bind, h]

theorem step_ok {f : St → Option St} {s s' : St} (h : f s = some s') : (SM.step f : SM St R Unit) s = .ok () s' := by
  simp only [SM.step, h]

theorem lift_ok {α : Type} {f : St → Option α} {s : St} {a : α} (h : f s = some a) :
    (SM.lift f : SM St R α) s = .ok a s := by
  simp only [SM.lift, h]

theorem ite_ok {c : SM St R Bool} {t e : SM St R Unit} {s : St} {b : Bool} (h : c s = .ok b s) :
    SM.ite c t e s = (if b then t else e) s := by
  simp only [SM.ite, SM.bind, h]

/-- The test of the inner loop. -/
def innerC : SM St R Bool :=
  SM.lift fun (s : St) => (some s.«j»).bind fun x5 => ((some (len s.«arr»)).bind fun x3 => (some (1 : Int)).bind fun x4 => isub x3 x4).bind fun x6 => some (decide (x5 < x6))

/-- The update of the inner loop. -/
def innerU : SM St R Unit := SM.step fun (s : St) => (iadd s.«j» 1).map fun x7 => { s with «j» := x7 }

/-- The body of the inner loop: compare `arr[j]` and `arr[j + 1]` and swap them if out of order. -/
def innerB : SM St R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => ((some s.«j»).bind fun x8 => read s.«arr» x8).bind fun x12 => (((some s.«j»).bind fun x9 => (some (1 : Int)).bind fun x10 => iadd x9 x10).bind fun x11 => read s.«arr» x11).bind fun x13 => some (gt (Numeric.toNum x12) (Numeric.toNum x13)))
      (SM.seq
        (SM.step fun (s : St) => (((some s.«j»).bind fun x14 => read s.«arr» x14).bind id).map fun x15 => { s with «temp» := x15 })
        (SM.seq
          (SM.step fun (s : St) => (some s.«j»).bind fun x19 => ((((some s.«j»).bind fun x16 => (some (1 : Int)).bind fun x17 => iadd x16 x17).bind fun x18 => read s.«arr» x18).bind id).bind fun x20 => (upd s.«arr» x19 x20).map fun x21 => { s with «arr» := x21 })
          (SM.seq
            (SM.step fun (s : St) => ((some s.«j»).bind fun x22 => (some (1 : Int)).bind fun x23 => iadd x22 x23).bind fun x24 => (some s.«temp»).bind fun x25 => (upd s.«arr» x24 x25).map fun x26 => { s with «arr» := x26 })
            (SM.skip))))
      SM.skip)
    (SM.skip)

/-- The inner loop of the model: one pass over adjacent pairs of `arr`. -/
def inner : SM St R Unit :=
  SM.forLoop [] (fun (s : St) => ((len s.«arr» - (1 : Int)) - s.«j»).toNat) innerC innerU innerB

/-- The outer loop of the model, running `inner` for each `i`. -/
def outer : SM St R Unit :=
  SM.forLoop [] (fun (s : St) => (len s.«arr» - s.«i»).toNat) (SM.lift fun (s : St) => (some s.«i»).bind fun x0 => (some (len s.«arr»)).bind fun x1 => some (decide (x0 < x1)))
    (SM.step fun (s : St) => (iadd s.«i» 1).map fun x2 => { s with «i» := x2 })
    (SM.seq
      (SM.seq (SM.step fun (s : St) => (some (0 : Int)).map fun x27 => { s with «j» := x27 })
        inner)
      (SM.skip))

theorem body_eq : «bubbleSort».body =
    SM.seq (SM.seq (SM.step fun (s : St) => (some (0 : Int)).map fun x28 => { s with «i» := x28 }) outer)
      (SM.seq (SM.ret fun _ => some .«arr») SM.skip) := rfl

theorem read_nat {a : Array JS.Number} {k : Nat} (hk : k < a.size) (hs : a.size < 2^32) :
    read a (k : Int) = some (some a[k]) := by
  simp [JS.Shallow.read, idx, hk]; omega

theorem upd_nat {a : Array JS.Number} {k : Nat} (hk : k < a.size) (v : JS.Number) :
    upd a (k : Int) v = some (a.setIfInBounds k v) := by
  simp [upd, hk]

theorem iadd_nat {k : Nat} (hk : k < 2^53) : iadd (k : Int) 1 = some ((k + 1 : Nat) : Int) := by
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

/-- `a > b` being false is `a <= b` outside NaN. -/
theorem le_of_not_gt {a b : JS.Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : gt a b = false) : Sorting.le a b := by
  obtain ⟨c, hc⟩ := lessThan_some hb ha
  cases c
  · exact hc
  · simp [gt, hc] at h

/-- `a > b` being true gives `b <= a`. -/
theorem le_of_gt {a b : JS.Number} (h : gt a b = true) : Sorting.le b a := by
  have hab : JS.Number.lessThan b a = some true := by simpa [gt] using h
  obtain ⟨hb, ha⟩ := JS.Number.isNaN_of_lessThan hab
  rcases le_total ha hb with h' | h'
  · simp [Sorting.le, hab] at h'
  · exact h'

theorem not_gt_of_le {a b : JS.Number} (h : Sorting.le a b) : gt a b = false := by
  simp [gt, Sorting.le] at *; simp [h]

theorem noNaN_of_perm {a arr : Array JS.Number} (hp : a.toList.Perm arr.toList) (hn : NoNaN arr)
    (k : Nat) (hk : k < a.size) : a[k].isNaN = false :=
  hn _ (Array.mem_toList_iff.mp (hp.mem_iff.mp (Array.mem_toList_iff.mpr (Array.getElem_mem hk))))

theorem swap_eq {a : Array JS.Number} {j : Nat} (h : j + 1 < a.size) :
    (a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j] = a.swap j (j + 1) (by omega) h := by
  ext k hk₁ hk₂
  · simp
  · simp only [Array.getElem_swap]
    grind

/-- Every element at or after position `a.size - i` is in its final place: it is `<=` every later
element and every earlier one is `<=` it. -/
def Top (a : Array JS.Number) (i : Nat) : Prop :=
  ∀ p q (hpq : p < q) (hq : q < a.size), a.size - i ≤ q → Sorting.le a[p] a[q]

/-- The state of a pass of the inner loop over `b` at `j`, in the `i`-th run of the outer loop:
`b[j]` is the largest of `b[..j]` while `j` is before the final places, and `b[m]` is the largest
of `b[..m]` for the last position `m` before them once `j` has reached it. -/
structure Pass (arr : Array JS.Number) (i : Nat) (b : Array JS.Number) (j : Nat) : Prop where
  size : b.size = arr.size
  hj : j + 1 ≤ arr.size
  perm : b.toList.Perm arr.toList
  top : Top b i
  maxj : j + i + 1 ≤ arr.size → ∀ p (hp : p < j), Sorting.le (b[p]'(by omega)) (b[j]'(by omega))
  maxm : ∀ q (hq : q < b.size), q + i + 1 = arr.size → q ≤ j → ∀ p (hp : p < q), Sorting.le b[p] b[q]

theorem Pass.start {arr b : Array JS.Number} {i : Nat} (hi : i < arr.size) (hsz : b.size = arr.size)
    (hp : b.toList.Perm arr.toList) (ht : Top b i) : Pass arr i b 0 :=
  ⟨hsz, by omega, hp, ht, fun _ p hp => absurd hp (by omega),
    fun q _ _ hq p hp => absurd hp (by omega)⟩

theorem Pass.step {arr b : Array JS.Number} {i j : Nat} (hn : NoNaN arr) (hP : Pass arr i b j)
    (hb : j + 1 < b.size) :
    Pass arr i (if gt b[j] b[j + 1] then b.swap j (j + 1) (by omega) hb else b) (j + 1) := by
  have nn : ∀ k (hk : k < b.size), b[k].isNaN = false := noNaN_of_perm hP.perm hn
  have hsz := hP.size
  cases hg : gt b[j] b[j + 1]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle := le_of_not_gt (nn _ _) (nn _ _) hg
    have maxj : j + 1 + i + 1 ≤ arr.size → ∀ p (hp : p < j + 1), Sorting.le b[p] b[j + 1] := by
      intro hm p hp
      by_cases hpj : p = j
      · subst hpj; exact hle
      · exact le_trans (hP.maxj (by omega) p (by omega)) hle
    refine ⟨hsz, by omega, hP.perm, hP.top, maxj, fun q hq hqi hqj p hp => ?_⟩
    by_cases hqj' : q ≤ j
    · exact hP.maxm q hq hqi hqj' p hp
    · obtain rfl : q = j + 1 := by omega
      exact maxj (by omega) p hp
  · simp only [↓reduceIte]
    have hm : j + 1 + i + 1 ≤ arr.size := by
      refine Classical.byContradiction fun hm => ?_
      have := not_gt_of_le (hP.top j (j + 1) (by omega) hb (by omega))
      rw [hg] at this; cases this
    have hne : j + 1 ≠ j := by omega
    have maxj : j + 1 + i + 1 ≤ arr.size → ∀ p (hp : p < j + 1),
        Sorting.le ((b.swap j (j + 1) (by omega) hb)[p]'(by simp; omega))
          ((b.swap j (j + 1) (by omega) hb)[j + 1]'(by simp; omega)) := by
      intro _ p hp
      simp only [Array.getElem_swap, hne, ↓reduceIte]
      by_cases hpj : p = j
      · simp only [hpj, ↓reduceIte]; exact le_of_gt hg
      · have h2 : p ≠ j + 1 := by omega
        simp only [hpj, h2, ↓reduceIte]
        exact hP.maxj (by omega) p (by omega)
    refine ⟨by simp [hsz], by omega,
      (Array.perm_iff_toList_perm.mp (Array.swap_perm _ _)).trans hP.perm, ?_, maxj, ?_⟩
    · intro p q hpq hq hqi
      simp only [Array.size_swap] at hq hqi
      simp only [Array.getElem_swap]
      have h1 : q ≠ j := by omega
      have h2 : q ≠ j + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases hp1 : p = j
      · simp only [hp1, ↓reduceIte]; exact hP.top _ _ (by omega) hq hqi
      · by_cases hp2 : p = j + 1
        · simp only [hp2, hne, ↓reduceIte]; exact hP.top _ _ (by omega) hq hqi
        · simp only [hp1, hp2, ↓reduceIte]; exact hP.top _ _ hpq hq hqi
    · intro q hq hqi hqj p hp
      obtain rfl : q = j + 1 := by omega
      exact maxj hm p hp

theorem Pass.finish {arr b : Array JS.Number} {i j : Nat} (hi : i < arr.size) (hP : Pass arr i b j)
    (hj : ¬ j + 1 < arr.size) : Top b (i + 1) := by
  intro p q hpq hq hqi
  have := hP.size
  by_cases hq' : b.size - i ≤ q
  · exact hP.top p q hpq hq hq'
  · exact hP.maxm q hq (by omega) (by omega) p hpq

theorem innerC_eq (s : St) (hs : s.«arr».size < 2^32) :
    innerC s = .ok (decide (s.«j» < len s.«arr» - 1)) s := by
  have : isub (len s.«arr») 1 = some (len s.«arr» - 1) := by
    unfold isub safe len; simp only [ite_eq_left_iff, reduceCtorEq]; omega
  simp [innerC, SM.lift, this]

theorem innerB_eq (s : St) (j : Nat) (hj : s.«j» = j) (h : j + 1 < s.«arr».size)
    (hs : s.«arr».size < 2^32) : ∃ s₂, innerB s = .ok () s₂ ∧
      s₂.«arr» = (if gt s.«arr»[j] s.«arr»[j + 1] then s.«arr».swap j (j + 1) (by omega) h else s.«arr») ∧
      s₂.«i» = s.«i» ∧ s₂.«j» = s.«j» := by
  obtain ⟨a, i', j', t⟩ := s
  simp only at hj h hs ⊢
  subst hj
  have r1 := read_nat (a := a) (k := j) (by omega) hs
  have r2 : JS.Shallow.read a ((j : Int) + 1) = some (some a[j + 1]) := by
    simpa using read_nat (a := a) (k := j + 1) h hs
  have ia : iadd (j : Int) 1 = some ((j : Int) + 1) := by simpa using iadd_nat (k := j) (by omega)
  have u1 := upd_nat (a := a) (k := j) (by omega) a[j + 1]
  have u2 : upd (a.setIfInBounds j a[j + 1]) ((j : Int) + 1) a[j] =
      some ((a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j]) := by
    simpa using upd_nat (a := a.setIfInBounds j a[j + 1]) (k := j + 1) (by simp; omega) a[j]
  cases hg : gt a[j] a[j + 1]
  · refine ⟨⟨a, i', j, t⟩, ?_, by simp, rfl, rfl⟩
    unfold innerB
    rw [seq_ok (s₁ := ⟨a, i', j, t⟩) ?_]
    · rfl
    rw [ite_ok (b := false) (lift_ok ?_)]
    · rfl
    simp only [bind_some', r1, r2, ia, hg, Numeric.toNum, num]
  · refine ⟨⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩, ?_, by simp [swap_eq h], rfl, rfl⟩
    unfold innerB
    rw [seq_ok (s₁ := ⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩) ?_]
    · rfl
    rw [ite_ok (b := true) (lift_ok ?_)]
    · simp only [↓reduceIte]
      rw [seq_ok (step_ok (s' := ⟨a, i', j, a[j]⟩) ?_), seq_ok (step_ok (s' := ⟨a.setIfInBounds j a[j + 1], i', j, a[j]⟩) ?_),
        seq_ok (step_ok (s' := ⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩) ?_)]
      · rfl
      · simp only [bind_some', ia, u2, map_some']
      · simp only [bind_some', ia, r2, u1, map_some', id]
      · simp only [bind_some', r1, map_some', id]
    simp only [bind_some', r1, r2, ia, hg, Numeric.toNum, num]

/-- A run of the inner loop from a pass state ends with the final places extended by one. -/
theorem inner_run {arr : Array JS.Number} (hn : NoNaN arr) (hs : arr.size < 2^32) {i : Nat}
    (hi : i < arr.size) (s : St) (j : Nat) (hj : s.«j» = j) (hsi : s.«i» = i) (hP : Pass arr i s.«arr» j) :
    ∃ s', inner s = .ok () s' ∧ s'.«i» = i ∧ s'.«arr».size = arr.size ∧
      s'.«arr».toList.Perm arr.toList ∧ Top s'.«arr» (i + 1) := by
  unfold inner
  refine forLoop_rule _ _ _ _ (fun s => ∃ j : Nat, s.«j» = j ∧ s.«i» = i ∧ Pass arr i s.«arr» j) _ ?_ s
    ⟨j, hj, hsi, hP⟩
  rintro s ⟨j, hj, hsi, hP⟩
  have hsz := hP.size
  rw [innerC_eq s (by omega), hj]
  by_cases hlt : j + 1 < arr.size
  · right
    refine ⟨by simp only [len, hsz]; congr 1; simp only [decide_eq_true_eq]; omega, ?_⟩
    obtain ⟨s₂, hb, ha, hi₂, hj₂⟩ := innerB_eq s j hj (by omega) (by omega)
    have hsz₂ : s₂.«arr».size = s.«arr».size := by rw [ha]; split <;> simp
    refine ⟨s₂, { s₂ with «j» := ((j + 1 : Nat) : Int) }, hb, ?_, ?_, j + 1, rfl, hi₂.trans hsi, ?_⟩
    · unfold innerU
      apply step_ok
      rw [hj₂, hj, iadd_nat (by omega), map_some']
    · simp only [len, hsz₂]; omega
    · show Pass arr i s₂.«arr» (j + 1)
      rw [ha]
      exact hP.step hn _
  · left
    exact ⟨by simp only [len, hsz]; congr 1; simp only [decide_eq_false_iff_not]; omega,
      hsi, hsz, hP.perm, hP.finish hi hlt⟩

/-- A run of the outer loop from `i` with final places from `arr.size - i` on sorts the array. -/
theorem outer_run {arr : Array JS.Number} (hn : NoNaN arr) (hs : arr.size < 2^32) (s : St) (i : Nat)
    (hi : s.«i» = i) (hin : i ≤ arr.size) (hsz : s.«arr».size = arr.size)
    (hp : s.«arr».toList.Perm arr.toList) (ht : Top s.«arr» i) :
    ∃ s', outer s = .ok () s' ∧ s'.«arr».toList.Perm arr.toList ∧ Top s'.«arr» arr.size := by
  unfold outer
  refine forLoop_rule _ _ _ _ (fun s => ∃ i : Nat, s.«i» = i ∧ i ≤ arr.size ∧ s.«arr».size = arr.size ∧
    s.«arr».toList.Perm arr.toList ∧ Top s.«arr» i) _ ?_ s ⟨i, hi, hin, hsz, hp, ht⟩
  rintro s ⟨i, hi, hin, hsz, hp, ht⟩
  have hc : ∀ b : Bool, decide ((i : Int) < (arr.size : Int)) = b →
      (SM.lift fun (s : St) => (some s.«i»).bind fun x0 => (some (len s.«arr»)).bind fun x1 =>
        some (decide (x0 < x1)) : SM St R Bool) s = .ok b s := by
    intro b hb
    apply lift_ok
    simp only [bind_some', hi, len, hsz, hb]
  by_cases hlt : i < arr.size
  · right
    refine ⟨hc true (by simp only [decide_eq_true_eq]; omega), ?_⟩
    obtain ⟨s', hl, hi', hsz', hp', ht'⟩ := inner_run hn hs hlt { s with «j» := 0 } 0 rfl hi
      (Pass.start hlt hsz hp ht)
    refine ⟨s', { s' with «i» := ((i + 1 : Nat) : Int) }, ?_, ?_, ?_, i + 1, rfl, by omega, hsz', hp', ht'⟩
    · rw [seq_ok (s₁ := s') ?_]
      · rfl
      rw [seq_ok (step_ok ?_)]
      · exact hl
      · exact map_some' _ _
    · apply step_ok
      rw [hi', iadd_nat (by omega), map_some']
    · simp only [len, hsz', hsz, hi]; omega
  · left
    obtain rfl : i = arr.size := by omega
    exact ⟨hc false (by simp), hp, ht⟩

theorem sorted_of_top {a : Array JS.Number} (h : Top a a.size) : Sorted a :=
  List.pairwise_iff_getElem.mpr fun p q hp hq hpq => by
    simp only [Array.getElem_toList]
    exact h p q hpq (by simpa using hq) (by omega)

/-- The model of `bubbleSort` is not stuck on arrays without NaN of at most `2^32 - 1` elements,
and returns `arr` sorted in place. -/
theorem bubbleSort_correct (arr : Array JS.Number) (hn : NoNaN arr) (hsize : arr.size < 2^32) :
    ∃ a, «bubbleSort» arr = some (a, a) ∧ Sorted a ∧ a.toList.Perm arr.toList := by
  obtain ⟨s', ho, hp, ht⟩ := outer_run hn hsize ⟨arr, 0, 0, JS.Number.posZero⟩ 0 rfl (by omega) rfl
    (List.Perm.refl _) (fun p q hpq hq h => absurd h (by omega))
  have hb : «bubbleSort».body ⟨arr, 0, 0, JS.Number.posZero⟩ = .ret .«arr» s' := by
    rw [body_eq, seq_ok (s₁ := s') ?_]
    · rfl
    rw [seq_ok (step_ok ?_)]
    · exact ho
    · exact map_some' _ _
  have hsz : s'.«arr».size = arr.size := by simpa using hp.length_eq
  refine ⟨s'.«arr», ?_, sorted_of_top (by rw [hsz]; exact ht), hp⟩
  unfold «bubbleSort» runModel
  rw [hb]
  rfl

end TheAlgorithmsShallowProofs.BubbleSort
