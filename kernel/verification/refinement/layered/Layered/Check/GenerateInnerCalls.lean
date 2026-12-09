import Layered.Check.PackageVerdicts
import Layered.Check.FreshEngine
import Layered.Check.Iter

/-! # Context and store selection at the checker binds of inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe.Physical
namespace Layered.Check

/-- Inputs on both sides of the context capture and the package-store selection. -/
structure PackageCapture (entry : parse.Input) where
  ctx : synthetic.Context
  captured : parse.Input
  selected : nbe.Store
  taken : parse.Input
  capture : parse.views.Input.context entry = Result.ok (ctx, captured)
  selectStore : parse.Input.package_store captured ctx = Result.ok (selected, taken)

/-- The selected map is justified at this checker, including a generation change between stages. -/
theorem PackageCapture.checker_native {entry : parse.Input} (p : PackageCapture entry) {ck : check.Checker}
    (cache : KnownResolutions entry.env entry.context entry.context.known)
    (checks : HolderOK entry.t entry.env entry.package_verdicts.1 entry.package_verdicts.2)
    (base : HolderOK entry.t entry.env entry.base_verdicts.1 entry.base_verdicts.2)
    (ht : ck.en.t = p.taken.t) (he : ck.en.env = p.taken.env) (hc : ck.en.context = p.ctx) :
    VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native ∧
    NativeOK (engineWorld ck.en) ⟨p.selected, p.taken.env⟩ := by
  sorry

/-- The terms, environment and checks of a stage capture are those of its entry. -/
theorem PackageCapture.fields {entry : parse.Input} (p : PackageCapture entry) :
    p.taken.t = entry.t ∧ p.taken.env = entry.env ∧ p.captured.package_verdicts = entry.package_verdicts := by
  sorry

/-- At a capture from an idle input with a clean cache, the live environment invariant holds at the
captured context, over any terms. -/
theorem PackageCapture.envCtx {entry : parse.Input} (p : PackageCapture entry) (cache : CachedContextOK entry)
    (unpacked : entry.env.name_map.flat = none) (route : SpellingRouteTotal entry) :
    ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' p.taken.env synthetic.Context.LIVE rows' → EnvOK t' p.taken.env p.ctx rows' := by
  intro t' rows' live
  obtain ⟨-, he, -⟩ := p.fields
  rw [he] at live ⊢
  exact input_context_envOK live cache unpacked route p.capture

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

/-- Successful generation takes four checker stores. Dependencies use a fifth context capture. -/
theorem generate_inner_calls {inp out : parse.Input} {inds ctors names decls recursive reflexive result indexLevels}
    (run : inductive.generate_inner inp inds ctors names =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), out)) :
    ∃ t i ps levels formerParams local1 binders1 local2 binders2 formCtorNames shapes onlyProp
      k recPs elim, ∃ p1 : PackageCapture {inp with t}, ∃ ck1 end1 before2, ∃ p2 : PackageCapture before2, ∃
      ck2 end2 before3, ∃ p3 : PackageCapture before3, ∃ ck3, ∃ end3 : check.Checker, ∃ t4 e4, ∃
      p4 : PackageCapture {p3.taken with t := t4, env := e4, checks := end3.en.s}, ∃ ck4 end4
      depCtx depInput known without declared checked,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      local2 = end2.en.locals ∧ binders2 = end2.en.local_binders ∧ term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety p1.taken.t p1.taken.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      inductive.has_recursive_ctor end1.en.t p1.taken.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.declare_checked_inductives {p1.taken with t := end1.en.t, checks := end1.en.s}
        inds ctors (alloc.vec.Vec.deref formCtorNames) recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing p2.taken.t p2.taken.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 = Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result (alloc.vec.Vec.deref formCtorNames) .Positive = Result.ok (.Ok (reflexive, shapes), end2) ∧
      inductive.declare_constructors {p2.taken with t := end2.en.t, checks := end2.en.s}
        ctors i.params = Result.ok (.Ok (), before3) ∧
      check.Checker.continuing p3.taken.t p3.taken.env p3.ctx p3.selected ps i.d.unsafe_ local2 binders2 = Result.ok ck3 ∧
      inductive.eliminates_only_into_prop ck3 inds ctors (alloc.vec.Vec.deref formerParams) result = Result.ok (.Ok onlyProp, end3) ∧
      (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq end3.en.t result 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              Result.ok (end3, decide (ctor.fields = 0#usize))
            else Result.ok (end3, false)
          else Result.ok (end3, false)
        else Result.ok (end3, false)) = Result.ok (end3, k) ∧
      (if onlyProp then Result.ok (end3.en.t, p3.taken.env, ps, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe p3.taken.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level end3.en.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t4, e4, recPs, elim) ∧
      check.Checker.with_safety p4.taken.t p4.taken.env p4.ctx p4.selected recPs i.d.unsafe_ = Result.ok ck4 ∧
      inductive.recursor_declarations ck4 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, end4) ∧
      parse.views.Input.context {p4.taken with t := end4.en.t, checks := end4.en.s} = Result.ok (depCtx, depInput) ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check depInput known inds ctors (alloc.vec.Vec.deref decls) = Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare depInput (alloc.vec.Vec.deref without) = Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared (alloc.vec.Vec.deref decls) = Result.ok (.Ok (), checked) ∧
      inductive.install_rules checked (alloc.vec.Vec.deref decls) = Result.ok out := by
  sorry

/-- The state returned by checking computation rules, including captures between recursors. -/
structure RuleCheckFrame (entry out : parse.Input) : Prop where
  fields : out = { entry with
    t := out.t
    checks := out.checks
    context := out.context
    context_source := out.context_source
    context_reset := out.context_reset
    generations := out.generations }
  generations : entry.generations.val ≤ out.generations.val
  cached : CachedContextOK entry → CachedContextOK out
  reuseOrFresh : out.context = entry.context ∨ entry.generations.val < out.context.generation.val

private theorem RuleCheckFrame.trans {a b c} (ab : RuleCheckFrame a b) (bc : RuleCheckFrame b c) :
    RuleCheckFrame a c := by
  refine ⟨?_, ab.generations.trans bc.generations, bc.cached ∘ ab.cached, ?_⟩
  · rw [bc.fields, ab.fields]
  · rcases bc.reuseOrFresh with same | fresh
    · rw [same]; exact ab.reuseOrFresh
    · exact .inr (Nat.lt_of_le_of_lt ab.generations fresh)

theorem check_recursor_rules_frame {entry out : parse.Input} {d r}
    (h : inductive.check_recursor_rules entry d = Result.ok (r, out)) :
    RuleCheckFrame entry out := by
  sorry

private theorem check_computation_rules_loop_frame :
    ∀ it inp res, inductive.check_computation_rules_loop it inp = Result.ok res →
      RuleCheckFrame inp res.2 := by
  sorry

theorem check_computation_rules_frame {inp out : parse.Input} {recs r}
    (run : inductive.check_computation_rules inp recs = Result.ok (r, out)) :
    RuleCheckFrame inp out := by
  sorry

#print axioms check_computation_rules_frame

end Layered.Check
