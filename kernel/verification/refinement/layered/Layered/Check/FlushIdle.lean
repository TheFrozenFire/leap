import Layered.Check.Transaction
import Layered.Check.FlushFrames

/-! # Successful flushes with no queued jobs or saved batch -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

private theorem settle_without_batch {iter : alloc.vec.into_iter.IntoIter parse.Dispatched}
    {t stores release seen earliest panic1 out}
    (run : parse.Input.settle_batch_loop iter t release stores none seen earliest panic1 = Result.ok out) :
    iter.val = [] ∧ out = (t, release, stores, seen, earliest, panic1) := by
  unfold parse.Input.settle_batch_loop at run
  obtain ⟨⟨o, iter1⟩, next, run⟩ := bind_eq_ok run
  rcases intoIter_next_cases next with ⟨rfl, empty⟩ | ⟨d, rfl, -⟩
  · exact ⟨empty, (Result.ok_injective run).symm⟩
  · iterate 3 obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _, _, _, _⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨o, ho, run⟩ := bind_eq_ok run
    cases Result.ok_injective ho
    obtain ⟨_, impossible, -⟩ := bind_eq_ok run
    simp [core.option.Option.expect] at impossible

/-- A successful finish without a saved batch had no handles to join. -/
theorem finish_without_batch_eq
    (mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (batch : a.pending_batch = none) (run : a.finish = Result.ok (.Ok (), b)) :
    a.pending.val = [] ∧ b = a := by
  unfold parse.Input.finish at run
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at run
  obtain ⟨⟨r, settled⟩, settle, run⟩ := bind_eq_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  unfold parse.Input.settle_batch at settle
  simp only [core.option.Option.take, batch, Aeneas.Std.uncurry_apply_pair, core.option.Option.as_ref,
    core.option.Option.map_or, bind_ok] at settle
  obtain ⟨_, -, settle⟩ := bind_eq_ok settle
  obtain ⟨⟨v, v1⟩, take, settle⟩ := bind_eq_ok settle
  unfold core.mem.take at take
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at take
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
  obtain ⟨iter, it, settle⟩ := bind_eq_ok settle
  cases Result.ok_injective it
  obtain ⟨⟨_, _, _, _, _, _⟩, loop, settle⟩ := bind_eq_ok settle
  obtain ⟨empty, eq⟩ := settle_without_batch loop
  change a.pending.val = [] at empty
  cases eq
  obtain ⟨⟨_, _, _⟩, check, settle⟩ := bind_eq_ok settle
  dsimp only at check
  obtain ⟨_, -, check⟩ := bind_eq_ok check
  obtain ⟨⟨allSeen, _⟩, -, check⟩ := bind_eq_ok check
  cases allSeen with
  | false => simp [massert] at check
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at check
    obtain ⟨rfl, rfl, -⟩ := (by simpa only [Prod.mk.injEq] using Result.ok_injective check)
    obtain ⟨⟨_, t'⟩, mapped, settle⟩ := bind_eq_ok settle
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective settle)
    have terms := (mapErr _ _ _ mapped).2
    have queues : alloc.vec.Vec.new parse.Dispatched = a.pending :=
      alloc.vec.Vec.ext _ _ empty.symm
    exact ⟨empty, by simp only [terms, ← batch, queues]⟩

/-- A flush with no queued jobs and no saved batch returns its input, including its store pool. -/
theorem flush_empty_eq
    (mapErr : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (jobs : a.jobs.val = []) (batch : a.pending_batch = none)
    (run : a.flush = Result.ok (.Ok (), b)) : b = a := by
  obtain ⟨-, -, -, -, -, -, -, -, first, second, before, mid, after⟩ :=
    flush_ok (fun r t t' h => (mapErr r t t' h).1) run
  obtain ⟨-, rfl⟩ := finish_without_batch_eq mapErr batch before
  rcases mid with ⟨-, rfl⟩ | ⟨nonempty, -⟩
  · exact (finish_without_batch_eq mapErr batch after).2
  · exact (nonempty jobs).elim

end Layered.Check
