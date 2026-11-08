import JS.Verify

/-!
# Stack and array queue

`verify_ts` generates the models of `Stack` and `ArrayQueue` and the obligations of their
contracts: pushing appends to the stack within its limit, popping removes and returns the last
element, `top` returns it or `null`; enqueueing appends to the queue, dequeueing removes and
returns the first element, `peek` returns it or `null`. The automation proves every obligation
except the two of `push`, whose overflow test compares the integer length plus one with the
Number limit: its proofs rewrite the precondition's `ofNat` as `ofInt`; and `dequeue`'s
postcondition, whose proof runs the model with the facts of `shift` on a nonempty array.
-/

namespace TheAlgorithms

verify_ts "../thealgorithms/data_structures/stack.ts"

theorem «Stack.push».returns := by
  unfold «Stack.push»
  simp only [ts_model, «Stack.push».body, «Stack.length», «Stack.length».body] at *
  ts_exec []
  all_goals ts_auto [JS.Number.ofNat_eq_ofInt] []

theorem «Stack.push».ensures_1 := by
  intro r hr
  unfold «Stack.push» at *
  simp only [ts_model, «Stack.push».body, «Stack.length», «Stack.length».body] at *
  ts_exec []
  all_goals ts_auto [JS.Number.ofNat_eq_ofInt] []

verify_ts "../thealgorithms/data_structures/array_queue.ts"

theorem «ArrayQueue.dequeue».ensures_1 := by
  intro r hr
  have h0 : 0 < this.queue.size := by omega
  unfold «ArrayQueue.dequeue» at hr
  simp [ts_model, «ArrayQueue.dequeue».body, «ArrayQueue.isEmpty», «ArrayQueue.isEmpty».body,
    JS.Verify.Lib.shiftA_of_pos h0, show this.queue.size ≠ 0 by omega] at hr
  subst hr
  exact JS.Verify.Lib.first_append_shift h0

end TheAlgorithms
