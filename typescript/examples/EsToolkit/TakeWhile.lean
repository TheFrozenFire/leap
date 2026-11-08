import JS.Verify
import JS.Verify.Lib

/-!
# `takeWhile`

`takeWhile` calls its predicate on each element with its index and the array, and stops at the first element the predicate rejects. The postconditions say that the result is a prefix of the array, that the predicate accepts every element of it, and that it ends at the end of the array or at a rejected element. The loop invariant's step is proved here, and how the loop ends, at a false test or at the `break`, gives the postconditions.
-/

namespace EsToolkit

verify_ts "../estoolkit/takeWhile.ts"

open JS.Shallow

theorem takeWhile.loop_1.preserved := by
  simp only [SM.ForStep, takeWhile.loop_1.cond, takeWhile.loop_1.body, takeWhile.loop_1.measure,
    takeWhile.loop_1.frame, takeWhile.loop_1.invariant, takeWhile.loop_1.update] at *
  ts_exec []
  all_goals
    have hi0 : 0 ≤ s.i := ‹_›
    have hidx : s.i.toNat < s.arr.size := by omega
    have hr : s.result = s.arr.extract 0 s.i.toNat := ‹_›
    have hsz : s.result.size = s.i.toNat := by rw [hr]; simp; omega
  case pos =>
    have hall : ∀ j : Nat, (j : Int) < s.i → shouldContinueTaking (s.arr[j]!, JS.Number.ofNat j, s.arr) = true := ‹_›
    have hcb : shouldContinueTaking (s.arr[s.i.toNat], JS.Number.ofInt s.i, s.arr) = true := by
      have : ¬(!shouldContinueTaking (s.arr[s.i.toNat], JS.Number.ofInt s.i, s.arr)) = true := ‹_›
      simpa using this
    refine ⟨⟨⟨‹_›, by omega, by omega, by omega⟩, ⟨by omega, ?_⟩, ?_⟩, by omega⟩
    · rw [hr, show (s.i + 1).toNat = s.i.toNat + 1 by omega, Array.push_extract_getElem]; simp
    · intro j hj
      rcases (by omega : (j : Int) < s.i ∨ j = s.i.toNat) with h | rfl
      · exact hall j h
      · rw [getElem!_pos s.arr _ hidx, ← Number.ofInt_eq_ofNat_toNat hi0]; exact hcb
  case neg => omega

/-- The loop body breaks exactly where the predicate rejects the element, keeping `result` and `i`. -/
theorem takeWhile.loop_1.body_brk (p : JS.Number × JS.Number × Array JS.Number → Bool) (s s' : takeWhile.State)
    (h : takeWhile.loop_1.body p s = .brk none s') :
    s'.result = s.result ∧ s'.i = s.i ∧ s'.arr = s.arr ∧
      ∃ h : s.i.toNat < s.arr.size, 0 ≤ s.i ∧ p (s.arr[s.i.toNat], JS.Number.ofInt s.i, s.arr) = false := by
  unfold takeWhile.loop_1.body at h
  simp only [ts_model] at h
  ts_exec []
  all_goals ts_auto [] []

/-- The result of `takeWhile` is the prefix up to some `k` whose elements the predicate accepts, and `k` is the end of the array or the predicate rejects the element at `k`. -/
theorem takeWhile_result (arr : Array JS.Number) (p : JS.Number × JS.Number × Array JS.Number → Bool)
    (hok_0 : arr.size ≤ 4294967295) (r : Array JS.Number) (hr : takeWhile arr p = some r) :
    ∃ k : Nat, k ≤ arr.size ∧ r = arr.extract 0 k ∧ (∀ j : Nat, j < k → p (arr[j]!, JS.Number.ofNat j, arr) = true) ∧
      (k = arr.size ∨ ∃ h : k < arr.size, p (arr[k], JS.Number.ofNat k, arr) = false) := by
  unfold takeWhile at hr
  simp only [ts_model, takeWhile.body] at *
  ts_loop takeWhile.loop_1.measure (fun s h => takeWhile.loop_1.exit arr p hok_0 s s (takeWhile.loop_1.init arr p hok_0 s h)) [takeWhile.loop_1.entry, takeWhile.loop_1.frame, takeWhile.loop_1.invariant, takeWhile.loop_1.cond, takeWhile.loop_1.no_return, ts_model, takeWhile.body]
  simp only [ts_model] at hr
  rcases hexit with ⟨⟨⟨harr, -, -, -, hi0⟩, ⟨hi, hres⟩, hall⟩, hc⟩ | ⟨s₀, ⟨⟨harr, -, -, -, hi0⟩, ⟨hi, hres⟩, hall⟩, -, hb⟩
  · simp only [Option.some.injEq] at hr
    simp only [Option.some.injEq, decide_eq_false_iff_not] at hc
    subst harr hr
    exact ⟨_, by omega, hres, fun j hj => hall j (by omega), .inl (by omega)⟩
  · obtain ⟨hres', hi', harr', hlt, -, hrej⟩ := takeWhile.loop_1.body_brk p s₀ _ hb
    simp only [Option.some.injEq] at hr
    subst harr
    rw [← hr, hres', hres]
    refine ⟨s₀.i.toNat, by omega, rfl, fun j hj => hall j (by omega), .inr ⟨hlt, ?_⟩⟩
    rw [← Number.ofInt_eq_ofNat_toNat hi0]; exact hrej

theorem takeWhile.ensures_1 := by
  intro r hr
  obtain ⟨k, hk, rfl, -, -⟩ := takeWhile_result arr shouldContinueTaking hok_0 r hr
  rw [Array.size_extract, Nat.min_eq_left hk, Nat.sub_zero]

theorem takeWhile.ensures_2 := by
  intro r hr j hj
  obtain ⟨k, hk, rfl, hall, -⟩ := takeWhile_result arr shouldContinueTaking hok_0 r hr
  simp only [Array.size_extract, Nat.min_eq_left hk, Nat.sub_zero] at hj
  exact hall j (by omega)

theorem takeWhile.ensures_3 := by
  intro r hr
  obtain ⟨k, hk, rfl, -, hend⟩ := takeWhile_result arr shouldContinueTaking hok_0 r hr
  simp only [Array.size_extract, Nat.min_eq_left hk, Nat.sub_zero]
  rcases hend with rfl | ⟨hlt, hrej⟩
  · exact .inl rfl
  · exact .inr (by rw [getElem!_pos arr k hlt, hrej]; rfl)

end EsToolkit
