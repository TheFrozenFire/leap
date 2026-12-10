import Layered.Check.EnvOK
import Layered.Terms.Spine

/-! Definition bodies and application arguments read by the native bitwise and fixpoint schemas. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem bitwise_function_row {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {op bitwise f : U32} (table : EnvRows ev rows) (wf : TermStoreWF t.scope)
    (call : native.bitwise_function t ev op bitwise = Result.ok (some f)) :
    ∃ d v hints head us, rows op = some d ∧ d.kind = .Definition v hints ∧
      termCell t.scope v.val = some (.App head f) ∧
      termCell t.scope head.val = some (.Const bitwise us) := by
  sorry

theorem fix_functional_row {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {unary f : U32} {over : Bool} {domain : Option U32}
    (table : EnvRows ev rows) (wf : TermStoreWF t.scope)
    (call : native.fix_functional t ev unary over = Result.ok (some (domain, f))) :
    ∃ d v hints body head args sl, rows unary = some d ∧ d.kind = .Definition v hints ∧
      ((over = false ∧ domain = none ∧ body = v) ∨
       (over = true ∧ ∃ dom, domain = some dom ∧ termCell t.scope v.val = some (.Lam dom body))) ∧
      term.Terms.spine t body = Result.ok (head, args) ∧
      small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = Result.ok sl ∧
      sl.val.length = 4 ∧ sl.val[3]? = some f := by
  sorry

private theorem fourth_spine_argument {t : term.Terms} {body f head : U32}
    {args : small_args.Arguments} {sl : Slice U32} {raw : RawTerm}
    (wf : TermStoreWF t.scope)
    (value : RawTermDenotes (termCell t.scope) body raw)
    (spine : term.Terms.spine t body = Result.ok (head, args))
    (sliced : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args = Result.ok sl)
    (four : sl.val.length = 4) (last : sl.val[3]? = some f) :
    ∃ left right, raw = .app left right ∧ RawTermDenotes (termCell t.scope) f right := by
  sorry

/-- At the boolean-function parameter, the fourth argument is read under the row's lambda.
The bitwise verifier wraps that domain and argument together before applying them. -/
theorem fix_functional_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {unary f : U32} {over : Bool} {domain : Option U32}
    (envOK : EnvOK t ev ctx rows) (wf : TermStoreWF t.scope)
    (call : native.fix_functional t ev unary over = Result.ok (some (domain, f))) :
    ∃ d v hints left right, rows unary = some d ∧ d.kind = .Definition v hints ∧
      RawTermDenotes (termCell t.scope) f right ∧
      ((over = false ∧ domain = none ∧ RawTermDenotes (termCell t.scope) v (.app left right)) ∨
       (over = true ∧ ∃ dom rd, domain = some dom ∧ RawTermDenotes (termCell t.scope) dom rd ∧
          RawTermDenotes (termCell t.scope) v (.lam rd (.app left right)))) := by
  obtain ⟨d,v,hints,body,head,args,sl,row,kind,arm,spine,sliced,four,last⟩ :=
    fix_functional_row envOK.table wf call
  obtain ⟨rv, val, _⟩ := envOK.valueClosed unary d v hints row kind
  rcases arm with ⟨rfl,rfl,rfl⟩ | ⟨rfl, dom, rfl, lam⟩
  · obtain ⟨left, right, rfl, selected⟩ := fourth_spine_argument wf val spine sliced four last
    exact ⟨d,_,hints,left,right,row,kind,selected,.inl ⟨rfl,rfl,val⟩⟩
  · obtain ⟨rd, rb, rfl, hd, hb⟩ := raw_inv lam val
    obtain ⟨left, right, rfl, selected⟩ := fourth_spine_argument wf hb spine sliced four last
    exact ⟨d,v,hints,left,right,row,kind,selected,.inr ⟨rfl,dom,rd,rfl,hd,val⟩⟩

theorem bitwise_function_terms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {op bitwise f : U32}
    (envOK : EnvOK t ev ctx rows) (wf : TermStoreWF t.scope)
    (call : native.bitwise_function t ev op bitwise = Result.ok (some f)) :
    ∃ d v hints us rf, rows op = some d ∧ d.kind = .Definition v hints ∧
      RawTermDenotes (termCell t.scope) v (.app (.const bitwise us) rf) ∧
      RawTermDenotes (termCell t.scope) f rf := by
  obtain ⟨d,v,hints,head,us,row,kind,app,named⟩ := bitwise_function_row envOK.table wf call
  obtain ⟨rv,val,_⟩ := envOK.valueClosed op d v hints row kind
  obtain ⟨rc,rf,rfl,hc,hf⟩ := raw_inv app val
  have eq := raw_inv named hc
  change rc = .const bitwise (UniverseArgs.toList us) at eq
  subst rc
  exact ⟨d,v,hints,_,rf,row,kind,val,hf⟩

end Layered.Check
