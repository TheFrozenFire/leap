import JS.Verify
import JS.Verify.Lib

/-!
# Linear search

`verify_ts` generates the model of `linear_search.ts`, its link to the reference semantics, and the obligations of its contract: the result is `-1` and no element strictly equals the target, or it is the first index of an element that does. The loop invariant's preservation and the postcondition are proved here; the first from the failed comparison at the current index, the second from how the loop ends, at a false test or at the `break` of a match.
-/

namespace TheAlgorithms

open JS.Number

verify_ts "../thealgorithms/linear_search.ts"

theorem linearSearch.loop_1.preserved := by
  simp only [JS.Shallow.SM.ForStep, linearSearch.loop_1.cond, linearSearch.loop_1.body, linearSearch.loop_1.update, linearSearch.loop_1.measure, linearSearch.loop_1.frame, linearSearch.loop_1.invariant] at *
  ts_exec []
  rename_i hall _ hres habs _ _ _ _ _ hi0 hlt hne
  refine ⟨⟨⟨habs, by omega, by omega, by omega, by omega, by omega, by omega⟩, ⟨by omega, hres⟩, fun k hk => ?_⟩, by omega⟩
  rcases (show (k : Int) < s.i ∨ k = s.i.toNat by omega) with h | rfl
  · exact hall k h
  · rw [getElem!_pos s.array _ (by omega)]
    simpa using hne

/-- The loop body breaks exactly where the element equals the target, with the index as the result. -/
theorem linearSearch.loop_1.body_brk (s s' : linearSearch.State) (h : linearSearch.loop_1.body s = .brk none s') :
    s' = { s with result := s.i } ∧ ∃ h : s.i.toNat < s.array.size, 0 ≤ s.i ∧ JS.Number.equal s.array[s.i.toNat] s.target = true := by
  unfold linearSearch.loop_1.body at h
  simp only [ts_model] at h
  ts_exec []
  all_goals ts_auto [] []

theorem linearSearch.ensures_1 := by
  intro r hr
  unfold linearSearch at hr
  simp only [ts_model, linearSearch.body] at *
  ts_loop linearSearch.loop_1.measure (fun s h => linearSearch.loop_1.exit array target hok_0 s s (linearSearch.loop_1.init array target hok_0 s h)) [linearSearch.loop_1.entry, linearSearch.loop_1.frame, linearSearch.loop_1.invariant, linearSearch.loop_1.cond, linearSearch.loop_1.no_return, ts_model, linearSearch.body]
  simp only [ts_model] at hr
  rcases hexit with ⟨⟨⟨rfl, rfl, -⟩, ⟨hi, hres⟩, hall⟩, hc⟩ | ⟨s₀, ⟨⟨rfl, rfl, -⟩, -, hall⟩, -, hb⟩
  · simp only [id, Option.some.injEq, decide_eq_false_iff_not] at hr hc
    exact .inl ⟨by omega, fun k hk => hall k (by omega)⟩
  · obtain ⟨rfl, hlt, hnn, heq⟩ := linearSearch.loop_1.body_brk s₀ _ hb
    simp only [id, Option.some.injEq] at hr
    refine .inr ⟨s₀.i.toNat, hlt, ⟨by omega, by rw [getElem!_pos s₀.array _ hlt]; exact heq⟩, fun m hm => hall m (by omega)⟩

end TheAlgorithms
