import Kernel
import LeapRefinement.Fixpoint

/-! # The signature check and native retries of a declaration worker -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

abbrev WorkerVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- Signature validation returns its verdict with the terms selected by the checkpoint test. -/
theorem worker_signature_calls {t ev ctx decl r out}
    (run : parse.validate_worker_signature t ev ctx decl = ok (r, out)) :
    ∃ base checked mark,
      term.Terms.checkpoint t = ok base ∧ builtins.validate t ev ctx decl = ok (r, checked) ∧
      term.Terms.checkpoint checked = ok mark ∧
      ((mark = base ∧ out = checked) ∨ (mark ≠ base ∧ term.Terms.rewind checked base = ok out)) := by
  unfold parse.validate_worker_signature at run
  obtain ⟨base, hb, run⟩ := bind_eq_ok run
  obtain ⟨⟨verdict, checked⟩, hv, run⟩ := bind_eq_ok run
  obtain ⟨mark, hm, run⟩ := bind_eq_ok run
  obtain ⟨b, hne, run⟩ := bind_eq_ok run
  have cmp : b = decide (mark ≠ base) := by
    obtain ⟨m, n⟩ := mark
    obtain ⟨i, j⟩ := base
    simp [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.impls.PartialEqUsize.ne, liftFun2] at hne
    by_cases h : m.val = i.val
    · have eq := UScalar.eq_of_val_eq h
      subst i
      by_cases k : n.val = j.val
      · have eq := UScalar.eq_of_val_eq k
        subst j
        simpa using hne.symm
      · have ne : n ≠ j := fun eq => k (eq ▸ rfl)
        simpa [k, ne] using hne.symm
    · have ne : m ≠ i := fun eq => h (eq ▸ rfl)
      simpa [h, ne] using hne.symm
  subst b
  split at run
  · rename_i h
    obtain ⟨rewound, hr, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨base, checked, mark, hb, hv, hm, .inr ⟨of_decide_eq_true h, hr⟩⟩
  · rename_i h
    cases Result.ok_injective run
    exact ⟨base, _, mark, hb, hv, hm, .inl ⟨by simpa using h, rfl⟩⟩

/-- Selection precedes validation. A refused signature returns the selected store untouched. -/
theorem worker_job_calls {t ev store job out}
    (run : parse.check_job t ev store job = ok out) :
    ∃ selected r checked, nbe.Store.for_context store job.context = ok selected ∧
      parse.check_validated t ev selected job = ok out ∧
      parse.validate_worker_signature t ev job.context job.decl = ok (r, checked) ∧
      (match r with
        | .Ok () => check.check_declaration checked ev job.context selected job.decl job.value
            job.theorem job.limits = ok out
        | .Err e => out = (checked, selected, .Err e)) := by
  unfold parse.check_job at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at run
  obtain ⟨selected, hs, validated⟩ := bind_eq_ok run
  have step := validated
  unfold parse.check_validated at step
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at step
  obtain ⟨⟨r, checked⟩, hc, step⟩ := bind_eq_ok step
  refine ⟨selected, r, checked, hs, validated, hc, ?_⟩
  cases r with
  | Err _ => exact (Result.ok_injective step).symm
  | Ok u => cases u; exact step

/-- One complete pass of the checker, including its budget verdict and requested operation. -/
def WorkerAttempt (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) (t : term.Terms) (s : nbe.Store)
    (nextTerms : term.Terms) (saved : nbe.Store) (r : WorkerVerdict) (wanted : Option U32) : Prop :=
  ∃ frozen nodes metas ps en demand depth limited budget inner checked,
    term.Terms.frozen t = ok frozen ∧ term.Frozen.impl.nodes frozen = ok nodes ∧
    term.Frozen.impl.meta frozen = ok metas ∧ alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = ok ps ∧
    nbe.Engine.new t (some nodes) (some metas) ev ctx s ps d.unsafe_ d.partial = ok en ∧
    nbe.Engine.native_on_demand en = ok demand ∧ limits.Limits.impl.max_rec_depth lim = ok depth ∧
    nbe.Engine.limit_recursion demand depth = ok limited ∧ limits.Budget.from lim = ok budget ∧
    check.check_typed {limited with budget} d value thm = ok (inner, checked) ∧
    limits.Budget.finish checked.budget inner = ok r ∧ nbe.Engine.impl.wanted checked = ok wanted ∧
    nbe.Engine.into_parts checked = ok (nextTerms, saved)

/-- Each retry starts with the terms and the verdict map returned by its authorization. -/
inductive WorkerAttempts (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (value : Option U32) (thm : Bool) (lim : limits.Limits) :
    term.Terms → nbe.Store → term.Terms × nbe.Store × WorkerVerdict → Prop
  | done {t s nextTerms saved r} :
      WorkerAttempt ev ctx d value thm lim t s nextTerms saved r none →
      WorkerAttempts ev ctx d value thm lim t s (nextTerms, saved, r)
  | retry {t s nextTerms saved r op vs back b resumed updated out} :
      WorkerAttempt ev ctx d value thm lim t s nextTerms saved r (some op) →
      nbe.Store.verdicts saved = ok (vs, back) →
      native.authorized nextTerms ev ctx vs op = ok (b, resumed, updated) →
      WorkerAttempts ev ctx d value thm lim resumed (back updated) out →
      WorkerAttempts ev ctx d value thm lim t s out

theorem worker_attempts_of_loop (ev ctx d value thm lim) :
    ∀ t s out, check.check_declaration_loop t ev ctx s d value thm lim = ok out →
      WorkerAttempts ev ctx d value thm lim t s out := by
  partial_induct check.check_declaration_loop
  intro loop ih t s out run
  obtain ⟨frozen, hf, run⟩ := bind_eq_ok run
  obtain ⟨nodes, hn, run⟩ := bind_eq_ok run
  obtain ⟨metas, hm, run⟩ := bind_eq_ok run
  obtain ⟨ps, hp, run⟩ := bind_eq_ok run
  obtain ⟨en, he, run⟩ := bind_eq_ok run
  obtain ⟨demand, hd, run⟩ := bind_eq_ok run
  obtain ⟨depth, hl, run⟩ := bind_eq_ok run
  obtain ⟨limited, hlim, run⟩ := bind_eq_ok run
  obtain ⟨budget, hb, run⟩ := bind_eq_ok run
  obtain ⟨⟨inner, checked⟩, hc, run⟩ := bind_eq_ok run
  obtain ⟨r, hr, run⟩ := bind_eq_ok run
  obtain ⟨wanted, hw, run⟩ := bind_eq_ok run
  obtain ⟨⟨nextTerms, saved⟩, hs, run⟩ := bind_eq_ok run
  have attempt : WorkerAttempt ev ctx d value thm lim t s nextTerms saved r wanted :=
    ⟨frozen, nodes, metas, ps, en, demand, depth, limited, budget, inner, checked,
     hf, hn, hm, hp, he, hd, hl, hlim, hb, hc, hr, hw, hs⟩
  cases wanted with
  | none => cases Result.ok_injective run; exact .done attempt
  | some op =>
    obtain ⟨⟨vs, back⟩, hv, run⟩ := bind_eq_ok run
    obtain ⟨⟨b, resumed, updated⟩, ha, run⟩ := bind_eq_ok run
    exact .retry attempt hv ha (ih _ _ _ run)

/-- The outer call attaches a diagnostic after the last pass on a refusal. -/
theorem worker_declaration_calls {t ev ctx s d value thm lim nextTerms saved r}
    (run : check.check_declaration t ev ctx s d value thm lim = ok (nextTerms, saved, r)) :
    synthetic.Context.impl.live ctx = ok false ∧
    ∃ last, WorkerAttempts ev ctx d value thm lim t s (nextTerms, saved, last) ∧
      (match last with
        | .Ok () => r = .Ok ()
        | .Err e => ∃ diag attached, check.declaration_error e nextTerms d value = ok diag ∧
            error.ErrorDiagnostic.attach diag nextTerms ev = ok attached ∧ r = .Err attached) := by
  unfold check.check_declaration at run
  obtain ⟨live, test, run⟩ := bind_eq_ok run
  obtain ⟨_, guard, run⟩ := bind_eq_ok run
  have dead : live = false := by cases live <;> simp_all [massert]
  refine ⟨dead ▸ test, ?_⟩
  obtain ⟨⟨nextTerms', saved', last⟩, hl, run⟩ := bind_eq_ok run
  obtain ⟨verdict, hv, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  refine ⟨last, worker_attempts_of_loop _ _ _ _ _ _ _ _ _ hl, ?_⟩
  cases last with
  | Ok u => cases u; exact (Result.ok_injective hv).symm
  | Err e =>
    obtain ⟨diag, hd, hv⟩ := bind_eq_ok hv
    obtain ⟨attached, ha, hv⟩ := bind_eq_ok hv
    exact ⟨diag, attached, hd, ha, (Result.ok_injective hv).symm⟩

#print axioms worker_job_calls
#print axioms worker_signature_calls
#print axioms worker_declaration_calls

end Layered.Check
