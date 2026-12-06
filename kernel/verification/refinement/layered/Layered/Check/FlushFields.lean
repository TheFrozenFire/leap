import Layered.Check.FlushFrames

/-! # The input fields a successful flush writes -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

/-- Settlement writes only the joined terms, retired environment, queues, pool and release bit. -/
theorem finish_success_fields
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} (h : inp.finish = Result.ok (.Ok (), inp')) :
    inp' = { inp with
      t := inp'.t, env := inp'.env, pending := inp'.pending,
      pending_batch := inp'.pending_batch, stores := inp'.stores,
      large_checking_release := inp'.large_checking_release } := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some batch2 =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases inp.pending_batch with
        | none =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    cases hpb : inp.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨_, _⟩, -, hset⟩ := bind_eq_ok hset
      cases (Prod.mk.inj (Result.ok_injective hset)).2
      rfl
    | some batch =>
      rw [hpb] at hset
      obtain ⟨released, release, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨_, _⟩, -, hset⟩ := bind_eq_ok hset
      cases (Prod.mk.inj (Result.ok_injective hset)).2
      unfold parse.Input.release_batch at release
      simp only [core.mem.drop, bind_ok] at release
      obtain ⟨_, -, release⟩ := bind_eq_ok release
      cases Result.ok_injective release
      rfl

private theorem dispatch_success_fields {W Work : Type}
    (once : core.ops.function.FnOnce W Unit (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
      nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (make : core.ops.function.FnMut Work (Usize × term.Terms × nbe.Store) W) :
    ∀ iter (a b : parse.Input) work pending done_,
      parse.Input.dispatch_loop once make iter a work pending = Result.ok (.Ok done_, b) →
      b = { a with t := b.t, stores := b.stores } := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter a b work pending done_ run
  beta_reduce at run
  obtain ⟨⟨o, iter'⟩, -, run⟩ := bind_eq_ok run
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective run)).2; rfl
  | some wid =>
    obtain ⟨⟨⟨_, _⟩, t'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, rest⟩, pop, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, work'⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨handle, -, run⟩ := bind_eq_ok run
    cases handle with
    | Err _ =>
      iterate 3 obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok _ =>
      obtain ⟨pending', -, run⟩ := bind_eq_ok run
      rw [(pooled_store_frame pop).1] at run
      exact ih iter' { a with t := t', stores := rest.stores } b work' pending' done_ run

private theorem submit_jobs_verdict_fields {a b : parse.Input} {budget}
    (run : a.submit_jobs budget = Result.ok (.Ok (), b)) :
    b.context_reset = a.context_reset ∧ b.base_verdicts = a.base_verdicts := by
  unfold parse.Input.submit_jobs at run
  iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at run
  iterate 5 obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨owner, dispatched⟩, dispatch, run⟩ := bind_eq_ok run
  cases dispatched with
  | Err _ =>
    iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective run)).2
    split at dispatch
    · obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      have fields := dispatch_success_fields _ _ _ _ _ _ _ _ launch
      have reset := congrArg parse.Input.context_reset fields
      have base := congrArg parse.Input.base_verdicts fields
      exact ⟨reset, base⟩
    · iterate 2 obtain ⟨_, -, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨⟨_, _⟩, launch, dispatch⟩ := bind_eq_ok dispatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective dispatch)
      have fields := dispatch_success_fields _ _ _ _ _ _ _ _ launch
      have reset := congrArg parse.Input.context_reset fields
      have base := congrArg parse.Input.base_verdicts fields
      exact ⟨reset, base⟩

/-- Successful dispatch and settlement keep the outstanding context reset and the base verdict map. -/
theorem flush_verdict_fields
    (mapErr : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} (run : a.flush = Result.ok (.Ok (), b)) :
    b.context_reset = a.context_reset ∧ b.base_verdicts = a.base_verdicts := by
  obtain ⟨-, -, -, -, -, -, -, -, first, second, before, mid, after⟩ :=
    flush_ok (fun r t t' h => (mapErr r t t' h).1) run
  have f := finish_success_fields mapErr before
  have g := finish_success_fields mapErr after
  have kept : second.context_reset = first.context_reset ∧ second.base_verdicts = first.base_verdicts := by
    rcases mid with ⟨-, rfl⟩ | ⟨-, _, -, submit⟩
    · exact ⟨rfl, rfl⟩
    · exact submit_jobs_verdict_fields (a := { first with transaction_failed := true })
        (b := { second with transaction_failed := true }) submit
  have fr := congrArg parse.Input.context_reset f
  have fb := congrArg parse.Input.base_verdicts f
  have gr := congrArg parse.Input.context_reset g
  have gb := congrArg parse.Input.base_verdicts g
  exact ⟨gr.trans (kept.1.trans fr), gb.trans (kept.2.trans fb)⟩

end Layered.Check
