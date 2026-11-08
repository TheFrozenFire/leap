import JS.Verify
import JS.Verify.Lib

verify_ts "../thealgorithms/shallow/bubble_sort.ts"

open JS.Verify.Lib

namespace TheAlgorithmsShallowProofs.BubbleSort

open JS.Shallow

abbrev St := «bubbleSort».State
abbrev R := «bubbleSort».R

/-- The test of the inner loop. -/
def innerC : SM St R Bool :=
  SM.lift fun (s : St) => (some s.«j»).bind fun x5 => ((some (JS.Shallow.len s.«arr»)).bind fun x3 => (some (1 : Int)).bind fun x4 => isub x3 x4).bind fun x6 => some (decide (x5 < x6))

/-- The update of the inner loop. -/
def innerU : SM St R Unit := SM.step fun (s : St) => (iadd s.«j» 1).map fun x7 => { s with «j» := x7 }

/-- The body of the inner loop: compare `arr[j]` and `arr[j + 1]` and swap them if out of order. -/
def innerB : SM St R Unit :=
  SM.seq
    (SM.ite (SM.lift fun (s : St) => ((some s.«j»).bind fun x8 => JS.Shallow.read s.«arr» x8).bind fun x12 => (((some s.«j»).bind fun x9 => (some (1 : Int)).bind fun x10 => iadd x9 x10).bind fun x11 => JS.Shallow.read s.«arr» x11).bind fun x13 => some (JS.Shallow.gt (Numeric.toNum x12) (Numeric.toNum x13)))
      (SM.seq
        (SM.step fun (s : St) => (((some s.«j»).bind fun x14 => JS.Shallow.read s.«arr» x14).bind id).map fun x15 => { s with «temp» := x15 })
        (SM.seq
          (SM.step fun (s : St) => (some s.«j»).bind fun x19 => ((((some s.«j»).bind fun x16 => (some (1 : Int)).bind fun x17 => iadd x16 x17).bind fun x18 => JS.Shallow.read s.«arr» x18).bind id).bind fun x20 => (JS.Shallow.upd s.«arr» x19 x20).map fun x21 => { s with «arr» := x21 })
          (SM.seq
            (SM.step fun (s : St) => ((some s.«j»).bind fun x22 => (some (1 : Int)).bind fun x23 => iadd x22 x23).bind fun x24 => (some s.«temp»).bind fun x25 => (JS.Shallow.upd s.«arr» x24 x25).map fun x26 => { s with «arr» := x26 })
            (SM.skip))))
      SM.skip)
    (SM.skip)

/-- The inner loop of the model: one pass over adjacent pairs of `arr`. -/
def inner : SM St R Unit :=
  SM.forLoop [] (fun (s : St) => ((JS.Shallow.len s.«arr» - (1 : Int)) - s.«j»).toNat) innerC innerU innerB

/-- The outer loop of the model, running `inner` for each `i`. -/
def outer : SM St R Unit :=
  SM.forLoop [] (fun (s : St) => (JS.Shallow.len s.«arr» - s.«i»).toNat) (SM.lift fun (s : St) => (some s.«i»).bind fun x0 => (some (JS.Shallow.len s.«arr»)).bind fun x1 => some (decide (x0 < x1)))
    (SM.step fun (s : St) => (iadd s.«i» 1).map fun x2 => { s with «i» := x2 })
    (SM.seq
      (SM.seq (SM.step fun (s : St) => (some (0 : Int)).map fun x27 => { s with «j» := x27 })
        inner)
      (SM.skip))

theorem body_eq : «bubbleSort».body =
    SM.seq (SM.seq (SM.step fun (s : St) => (some (0 : Int)).map fun x28 => { s with «i» := x28 }) outer)
      (SM.seq (SM.ret fun s => some s.«arr») SM.skip) := rfl

theorem innerC_eq (s : St) (hs : s.«arr».size < 2^32) :
    innerC s = .ok (decide (s.«j» < len s.«arr» - 1)) s := by
  have : isub (len s.«arr») 1 = some (len s.«arr» - 1) := by
    exact isub_of (by simp only [len]; omega)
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
    rw [seq_ok (s' := ⟨a, i', j, t⟩) ?_]
    · rfl
    rw [ite_ok (b := false) (lift_ok ?_)]
    · rfl
    simp only [bind_some', r1, r2, ia, hg, Numeric.toNum, num]
  · refine ⟨⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩, ?_, by simpa only [hg, ↓reduceIte] using set_set_eq_swap (xs := a) (i := j) (by omega) h, rfl, rfl⟩
    unfold innerB
    rw [seq_ok (s' := ⟨(a.setIfInBounds j a[j + 1]).setIfInBounds (j + 1) a[j], i', j, a[j]⟩) ?_]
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
  refine forLoop_rule (σ := St) (ρ := R) _ _ _ _ (fun s => ∃ j : Nat, s.«j» = j ∧ s.«i» = i ∧ Pass arr i s.«arr» j) _ ?_ s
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
  refine forLoop_rule (σ := St) (ρ := R) _ _ _ _ (fun s => ∃ i : Nat, s.«i» = i ∧ i ≤ arr.size ∧ s.«arr».size = arr.size ∧
    s.«arr».toList.Perm arr.toList ∧ Top s.«arr» i) _ ?_ s ⟨i, hi, hin, hsz, hp, ht⟩
  rintro s ⟨i, hi, hin, hsz, hp, ht⟩
  have hc : ∀ b : Bool, decide ((i : Int) < (arr.size : Int)) = b →
      (SM.lift fun (s : St) => (some s.«i»).bind fun x0 => (some (JS.Shallow.len s.«arr»)).bind fun x1 =>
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
    · rw [seq_ok (s' := s') ?_]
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

/-- The model of `bubbleSort` is not stuck on arrays without NaN of at most `2^32 - 1` elements,
and returns `arr` sorted in place. -/
theorem bubbleSort_correct (arr : Array JS.Number) (hn : NoNaN arr) (hsize : arr.size < 2^32) :
    ∃ a, «bubbleSort» arr = some (a, a) ∧ Sorted a ∧ a.toList.Perm arr.toList := by
  obtain ⟨s', ho, hp, ht⟩ := outer_run hn hsize ⟨arr, 0, 0, JS.Number.posZero⟩ 0 rfl (by omega) rfl
    (List.Perm.refl _) (fun p q hpq hq h => absurd h (by omega))
  have hb : «bubbleSort».body ⟨arr, 0, 0, JS.Number.posZero⟩ = .ret s'.«arr» s' := by
    rw [body_eq, seq_ok (s' := s') ?_]
    · rfl
    rw [seq_ok (step_ok ?_)]
    · exact ho
    · exact map_some' _ _
  have hsz : s'.«arr».size = arr.size := by simpa using hp.length_eq
  refine ⟨s'.«arr», ?_, sorted_of_top (by rw [hsz]; exact ht), hp⟩
  unfold «bubbleSort» runModel
  rw [hb]

theorem bubbleSort.returns := by
  obtain ⟨a, h, -, -⟩ := bubbleSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  exact ⟨_, h⟩

theorem bubbleSort.ensures_1 := by
  intro r hr
  obtain ⟨a, h, -, -⟩ := bubbleSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  rfl

theorem bubbleSort.ensures_2 := by
  intro r hr
  obtain ⟨a, h, -, hp⟩ := bubbleSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  exact hp

theorem bubbleSort.ensures_3 := by
  intro r hr
  obtain ⟨a, h, hs, -⟩ := bubbleSort_correct arr (noNaN_bang_iff.mp requires_1) (by omega)
  rw [h] at hr
  cases hr
  simpa only [and_imp] using sorted_bang_iff.mpr hs

end TheAlgorithmsShallowProofs.BubbleSort
