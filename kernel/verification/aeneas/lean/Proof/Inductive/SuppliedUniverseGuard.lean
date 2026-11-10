import Proof.Inductive.IteratorQuantifiers
import Proof.Spec.Read

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The universe-hygiene guard checks the supplied syntax before positional universe renaming and leaves the parser input unchanged. -/
noncomputable def suppliedUniverseGuard (input : parse.Input) (actual : inductive.Rec)
    (rules : alloc.vec.Vec env.Rule) (different : Bool) :
    Result (Sum parse.Input (core.result.Result Unit error_ast.Error × parse.Input)) := do
  if different then
    let allowed ← inductive.params_within input.t actual.d.ty actual.d.params.deref
    if allowed then
      let iter ← core.slice.Slice.iter rules.deref
      let (bad, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool iter (input.t, actual)
      if bad then
        let error ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str
          (toStr "recursor mentions an undeclared universe parameter")
        ok (.inr (.Err error, input))
      else ok (.inl input)
    else
      let error ← core.convert.IntoFrom.into error_ast.Error.Insts.CoreConvertFromShared0Str
        (toStr "recursor mentions an undeclared universe parameter")
      ok (.inr (.Err error, input))
  else ok (.inl input)

/-- Every returning universe guard preserves the complete input; a rejected guard returns only an error. -/
theorem suppliedUniverseGuard_frame {input actual rules different out}
    (run : suppliedUniverseGuard input actual rules different = ok out) :
    out = .inl input ∨ ∃ error, out = .inr (.Err error, input) := by
  unfold suppliedUniverseGuard at run
  cases different <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  · exact .inl (Result.ok_injective run).symm
  · obtain ⟨allowed, _, run⟩ := bind_eq_ok run
    cases allowed <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨error, _, run⟩ := bind_eq_ok run
      exact .inr ⟨error, (Result.ok_injective run).symm⟩
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨bad, _⟩, _, run⟩ := bind_eq_ok run
      cases bad <;> dsimp! only at run
      · exact .inl (Result.ok_injective run).symm
      · obtain ⟨error, _, run⟩ := bind_eq_ok run
        exact .inr ⟨error, (Result.ok_injective run).symm⟩

/-- A passing guard with renamed parameters retains the exact successful hygiene calls on the supplied type and every supplied RHS. -/
theorem suppliedUniverseGuard_checks {input actual rules after}
    (run : suppliedUniverseGuard input actual rules true = ok (.inl after)) :
    after = input ∧
      inductive.params_within input.t actual.d.ty actual.d.params.deref = ok true ∧
      ∀ rule ∈ rules.val, inductive.params_within input.t rule.rhs actual.d.params.deref = ok true := by
  unfold suppliedUniverseGuard at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨allowed, typeCall, run⟩ := bind_eq_ok run
  cases allowed with
  | false => obtain ⟨_, _, run⟩ := bind_eq_ok run; simp at run
  | true =>
    simp only [core.slice.Slice.iter, bind_ok] at run
    obtain ⟨⟨bad, closure⟩, checking, run⟩ := bind_eq_ok run
    cases bad with
    | true => obtain ⟨_, _, run⟩ := bind_eq_ok run; simp at run
    | false =>
      cases Result.ok_injective run
      have stable : ∀ state item verdict after,
          inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut state item =
            ok (verdict, after) → after = state := by
        intro state item verdict after call
        unfold inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        exact (congrArg Prod.snd (Result.ok_injective call)).symm
      have allCalls := slice_any_false_calls _ stable _ _ _ checking
      refine ⟨rfl, typeCall, ?_⟩
      intro rule member
      have call := allCalls rule (by simpa only [alloc.vec.Vec.deref, Slice.from_val, List.drop_zero] using member)
      unfold inductive.verify_rec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0RuleBool.call_mut at call
      obtain ⟨allowed, allowedCall, call⟩ := bind_eq_ok call
      cases allowed with
      | false =>
        have impossible := congrArg Prod.fst (Result.ok_injective call)
        cases impossible
      | true => exact allowedCall

end Kernel.Proof.Inductive
