import Layered.Check.EnvOKSteps
import Layered.Check.QuotientCalls
import Layered.Check.Unwind

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_checker_terms {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (call : check.Checker.new t ev synthetic.Context.LIVE s params = Result.ok ck) :
    ck.en.t = t := by
  unfold check.Checker.new check.Checker.with_safety at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨en, made, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact (engine_new_fields made).1

private theorem quotient_checker_result_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (call : check.Checker.into_parts ck = Result.ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at call
  exact (Prod.mk.inj (Result.ok_injective call)).1.symm

private theorem quotient_eq_terms {t t' start : term.Terms} {e : env.Environment}
    {eq eu param a b : U32} {former ctor : env.Decl} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {ck checked : check.Checker} {rest : nbe.Store}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (read : ∀ key row, env.Environment.get e key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell t.scope) row.ty T)
    (family : env.Environment.get e a = Result.ok (.Ok former))
    (constructor : env.Environment.get e b = Result.ok (.Ok ctor))
    (level : term.Terms.level t (.Param param) = Result.ok (eu, start))
    (fresh : check.Checker.new start e synthetic.Context.LIVE s params = Result.ok ck)
    (accepted : quotient.check_eq ck eq eu former ctor = Result.ok (.Ok (), checked))
    (returned : check.Checker.into_parts checked = Result.ok (t', rest)) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels := by
  sorry

open Lean.Parser.Tactic in
local macro "accept_quotient_guard " h:ident r:ident " unless " p:term : tactic => `(tactic|
  (by_cases wrong : $p = true
   · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at $h:ident
     obtain ⟨_, _, rejected⟩ := bind_eq_ok $h
     exact ($r _ _ (Result.ok_injective rejected).symm).elim
   rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at $h:ident))

set_option maxHeartbeats 2500000 in
-- The equality check inlines its nested row and safety guards.
/-- A successful primitive check reaches the signature's actual sort checker
with intact physical stores, including after the optional equality check. -/
theorem quotient_primitive_sort_entry {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32}
    (run : quotient.check_primitive input d kind quot mk eq = Result.ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (termCell input.t.scope) d.ty T) :
    ∃ start s ps base stage checked l,
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new start input.env synthetic.Context.LIVE s ps = Result.ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  sorry

/-- The replay wrapper can intern a spelling before checking an eliminator.
That step keeps the declaration reads and the same term operands. -/
theorem replayed_quotient_sort_entry {input output : parse.Input} {d : env.Decl} {display : U32}
    {prior : U32 → Option env.Decl}
    (call : quotient.check_replayed input d display = Result.ok (.Ok (), output))
    (table : EnvRows input.env prior)
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, prior key = some row →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (termCell input.t.scope) d.ty T) :
    ∃ e start s ps base stage checked l,
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new start e synthetic.Context.LIVE s ps = Result.ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, named, _, primitive, _⟩ := quotient_replayed_calls call
  have namedTable : EnvRows e prior := by
    rcases named with ⟨_, _, nameAt, _⟩ | ⟨_, _, rfl, _⟩
    · exact table.kept (name_kept nameAt)
    · exact table
  obtain ⟨start, s, ps, base, stage, checked, l, facts⟩ :=
    quotient_primitive_sort_entry primitive store levels inst
      (fun key row found => rows key row ((env_get_rows namedTable key row).mp found)) type
  exact ⟨e, start, s, ps, base, stage, checked, l, facts⟩

private theorem accepted_verdict {T : Type} {en en' : nbe.Engine} {v : T}
    {r : core.result.Result T nbe.Fail}
    (call : nbe.diagnostic.verdict en r = Result.ok (.Ok v, en')) :
    r = .Ok v ∧ en' = en := by
  unfold nbe.diagnostic.verdict at call
  cases r with
  | Ok found =>
    obtain ⟨eq, same⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨congrArg core.result.Result.Ok (core.result.Result.Ok.inj eq), same.symm⟩
  | Err err =>
    unwind call
    all_goals have bad := (Prod.mk.inj (Result.ok_injective call)).1
    all_goals cases bad

private theorem accepted_sort_whnf {en en' : nbe.Engine} {value : nbe.V} {level : U32}
    (call : nbe.Engine.sort_level en value = Result.ok (.Ok level, en')) :
    ∃ whnf, nbe.Engine.whnf en value = Result.ok (.Ok whnf, en') := by
  rw [nbe.Engine.sort_level.eq_def] at call
  obtain ⟨⟨r, normalized⟩, whnf, call⟩ := bind_eq_ok call
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok found =>
    peel call as ⟨view, readView⟩
    peel call as ⟨cell, readCell⟩
    cases cell
    all_goals first
      | (cases Result.ok_injective call; exact ⟨found, whnf⟩)
      | (obtain ⟨_, _, call⟩ := bind_eq_ok call
         cases (Prod.mk.inj (Result.ok_injective call)).1)

/-- Successful sort inference runs inference and weak-head normalization before
its final universe writes. The accepted diagnostic conversions retain their engines. -/
theorem infer_sort_level_steps {ck checked : check.Checker} {e l : U32}
    (call : check.Checker.infer_sort ck e true = Result.ok (.Ok l, checked)) :
    ∃ (inferred normalized : nbe.Engine) (type whnf : nbe.V),
      nbe.Engine.infer ck.en true nbe.ROOT e = Result.ok (.Ok type, inferred) ∧
      nbe.Engine.whnf inferred type = Result.ok (.Ok whnf, normalized) ∧
      LevelSteps normalized.t checked.en.t := by
  unfold check.Checker.infer_sort at call
  obtain ⟨⟨r, inferred⟩, infer, call⟩ := bind_eq_ok call
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok type =>
    obtain ⟨⟨r, normalized⟩, sort, call⟩ := bind_eq_ok call
    obtain ⟨mapped, mapAt, call⟩ := bind_eq_ok call
    unfold core.result.Result.map_err at mapAt
    cases r with
    | Err err =>
      obtain ⟨_, _, mapAt⟩ := bind_eq_ok mapAt
      cases Result.ok_injective mapAt
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok lv =>
      cases Result.ok_injective mapAt
      obtain ⟨⟨_, exported⟩, exportAt, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      unfold nbe.Engine.infer_term at infer
      obtain ⟨⟨observed, engine⟩, ran, accepted⟩ := bind_eq_ok infer
      obtain ⟨rfl, rfl⟩ := accepted_verdict accepted
      unfold nbe.Engine.level_of_sort at sort
      obtain ⟨⟨observed, engine⟩, found, accepted⟩ := bind_eq_ok sort
      obtain ⟨rfl, rfl⟩ := accepted_verdict accepted
      obtain ⟨whnf, head⟩ := accepted_sort_whnf found
      obtain ⟨t, terms, steps⟩ := export_level_frame _ _ _ exportAt
      have exportedEq : exported = { normalized with t } := terms
      subst exported
      exact ⟨inferred, normalized, type, whnf, ran, head, steps⟩

end Layered.Check
