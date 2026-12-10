import Layered.Check.PackageVerdicts
import Layered.Check.FreshEngine
import Layered.Check.Iter

/-! # Context and store selection at the checker binds of inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe.Physical
namespace Layered.Check

/-- A stage's context read and store selection: `stage_store` (`parse.rs`) at the entry input's context, from
the checking store handed to the stage. -/
structure PackageCapture (entry : parse.Input) (checks : nbe.Store) where
  ctx : synthetic.Context
  selected : nbe.Store
  rest : nbe.Store
  capture : parse.views.Input.context entry = Result.ok ctx
  selectStore : parse.Input.stage_store entry checks ctx = Result.ok (selected, rest)

/-- The captured context is the entry input's context. -/
theorem PackageCapture.ctx_eq {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks) :
    p.ctx = entry.context :=
  input_context_eq p.capture

/-- The selected store is justified at a checker over the entry's terms and environment at the captured context. -/
theorem PackageCapture.checker_native {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    {ck : check.Checker} (cache : KnownResolutions entry.env entry.context entry.context.known)
    (holder : HolderOK entry.t entry.env checks.verdict_known checks.native)
    (base : HolderOK entry.t entry.env entry.base_verdicts.1 entry.base_verdicts.2)
    (ht : ck.en.t = entry.t) (he : ck.en.env = entry.env) (hc : ck.en.context = p.ctx) :
    VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native ∧
    NativeOK (engineWorld ck.en) ⟨p.selected, entry.env⟩ := by
  have res : KnownResolutions entry.env p.ctx p.ctx.known := by
    rw [p.ctx_eq]
    exact cache
  obtain ⟨_, _, _, _, _, valid, _⟩ := stage_store_frame res holder base p.selectStore
  have v : VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native := by
    rw [ht, he, hc]
    exact valid
  exact ⟨v, v.nativeOK_for⟩

/-- At an input with a clean cache, the live environment invariant holds at the captured context, over any terms. -/
theorem PackageCapture.envCtx {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : CachedContextOK entry) (names : NameMapTotal entry.env) (route : SpellingRouteTotal entry) :
    ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' entry.env synthetic.Context.LIVE rows' → EnvOK t' entry.env p.ctx rows' :=
  fun _ _ live => input_context_envOK live cache names route p.capture

/-- The locals a checker saves before handing back its parts are the engine's locals. -/
theorem saved_locals_eq {en : nbe.Engine} {s : Slice (U32 × Option U32)} {sl : alloc.vec.Vec (U32 × Option U32)}
    (hs : nbe.Engine.impl.locals en = Result.ok s)
    (hsl : alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s = Result.ok sl) : sl = en.locals := by
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) (alloc.vec.Vec.deref en.locals)
    (fun _ _ => rfl)
  rw [hsl, WP.spec_ok] at hsp
  exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using (congrArg Slice.val hsp).symm)

/-- Successful generation checks four stages, each with a checker on the store `stage_store` selects from the
checking store the previous stage handed back. Dependencies read the context once more. -/
theorem generate_inner_calls {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive reflexive result indexLevels}
    (run : inductive.generate_inner inp checks inds ctors names =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 local2 binders2 formCtorNames shapes onlyProp
      k recPs elim, ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1 before2,
      ∃ p2 : PackageCapture before2 checks1, ∃ ck2 end2 t4 checks2 before3, ∃ p3 : PackageCapture before3 checks2,
      ∃ ck3 end3 t6 checks3 t7 e7, ∃ p4 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck4 end4 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      local2 = end2.en.locals ∧ binders2 = end2.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.declare_checked_inductives { inp with t := t2 } inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing before2.t before2.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result (alloc.vec.Vec.deref formCtorNames) .Positive = Result.ok (.Ok (reflexive, shapes), end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      inductive.declare_constructors { before2 with t := t4 } ctors i.params = Result.ok (.Ok (), before3) ∧
      check.Checker.continuing before3.t before3.env p3.ctx p3.selected ps i.d.unsafe_ local2 binders2 =
        Result.ok ck3 ∧
      inductive.eliminates_only_into_prop ck3 inds ctors (alloc.vec.Vec.deref formerParams) result =
        Result.ok (.Ok onlyProp, end3) ∧
      (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq end3.en.t result 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              Result.ok (end3, decide (ctor.fields = 0#usize))
            else Result.ok (end3, false)
          else Result.ok (end3, false)
        else Result.ok (end3, false)) = Result.ok (end3, k) ∧
      check.Checker.into_parts end3 = Result.ok (t6, checks3) ∧
      (if onlyProp then Result.ok (t6, before3.env, ps, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level t6 (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety t7 e7 p4.ctx p4.selected recPs i.d.unsafe_ = Result.ok ck4 ∧
      inductive.recursor_declarations ck4 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, end4) ∧
      check.Checker.into_parts end4 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  sorry

/-- Checking a recursor's computation rules changes only the input's terms. -/
theorem check_recursor_rules_frame {entry out : parse.Input} {checks checks' : nbe.Store} {d r}
    (h : inductive.check_recursor_rules entry checks d = Result.ok (r, out, checks')) :
    out = { entry with t := out.t } := by
  unfold inductive.check_recursor_rules at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem check_computation_rules_loop_frame :
    ∀ it inp checks res, inductive.check_computation_rules_loop it inp checks = Result.ok res →
      res.2.1 = { inp with t := res.2.1.t } := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih it inp checks res h
  obtain ⟨⟨item, it'⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some d =>
    obtain ⟨⟨answer, inp1, checks1⟩, hcheck, h⟩ := bind_eq_ok h
    have hf := check_recursor_rules_frame hcheck
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases answer with
    | Err err => cases Result.ok_injective h; exact hf
    | Ok u =>
      have hout := ih _ _ _ _ h
      rw [hout, hf]

theorem check_computation_rules_frame {inp out : parse.Input} {checks checks' : nbe.Store} {recs r}
    (run : inductive.check_computation_rules inp checks recs = Result.ok (r, out, checks')) :
    out = { inp with t := out.t } := by
  unfold inductive.check_computation_rules at run
  obtain ⟨it, _, run⟩ := bind_eq_ok run
  exact check_computation_rules_loop_frame it inp checks _ run

#print axioms check_computation_rules_frame

end Layered.Check
