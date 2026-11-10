import Proof.Inductive.CheckedConstructorFields
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The binder list of a recursive field's shape extends the opened values by the field's own argument locals. -/
theorem constructor_callback_binders_loop :
    ∀ iter binders out,
      inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut_loop
        iter binders = ok out → out.val = binders.val ++ iter.slice.val.drop iter.i := by
  partial_induct inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut_loop
  intro rec ih iter binders out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining U32 _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective h
    simp [remaining]
  | some y =>
    dsimp only at remaining h
    obtain ⟨pushed, push, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, Levels.vec_push_val push, remaining]
    simp

/-- Every successful constructor callback supplies a parameter or a newly allocated field; it never stops on a Π. -/
theorem constructor_callback_supplies {next before position domain value after closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      next (before, position, domain) = ok (.Ok value, after, closure, back, back1, back2, back3)) :
    value.isSome = true := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut at call
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  repeat' dependency_step call
  all_goals first | (cases Result.ok_injective call; rfl) | cases Result.ok_injective call

/-- Accepted constructor callbacks retain either the parameter's inference and positive comparison, or the field's sort check, accepted universe guard, positivity check and local allocation; a recursive field then binds its shape over the opened values and its argument locals. The returned closure records the opened value, the recursive fields and the field shapes. -/
theorem constructor_callback_raw_calls {np params opened result inds levels recursiveFields names flag shapes
    before count domain handle after closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    (∃ parameter type inferred compared opened',
      Slice.index_usize params count = ok parameter ∧
      check.Checker.infer before parameter false = ok inferred ∧ inferred.1 = .Ok type ∧
      check.Checker.defeq inferred.2 domain type = ok compared ∧ compared.1 = .Ok true ∧
      after = compared.2 ∧ handle = parameter ∧ count.val < np.val ∧
      alloc.vec.Vec.push opened parameter = ok opened' ∧
      closure = (np, params, opened', result, inds, levels, recursiveFields, names, flag, shapes)) ∨
    (∃ level sorted positive opened' shapes' flag',
      check.Checker.infer_sort before domain false = ok sorted ∧ sorted.1 = .Ok level ∧
      (universe.Terms.level_eq sorted.2.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.2.en.t level result = ok true) ∧
      inductive.positive sorted.2 domain inds params levels recursiveFields.deref (alloc.vec.Vec.new U32) =
        ok positive ∧ positive.1 = .Ok none ∧
      check.Checker.local positive.2 domain none = ok (handle, after) ∧ ¬ count.val < np.val ∧
      alloc.vec.Vec.push shapes none = ok shapes' ∧ alloc.vec.Vec.push opened handle = ok opened' ∧
      closure = (np, params, opened', result, inds, levels, recursiveFields, names, flag', shapes')) ∨
    (∃ level sorted positive family xs allocated cloned iter binders closed shapes' recursive' opened' flag',
      check.Checker.infer_sort before domain false = ok sorted ∧ sorted.1 = .Ok level ∧
      (universe.Terms.level_eq sorted.2.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.2.en.t level result = ok true) ∧
      inductive.positive sorted.2 domain inds params levels recursiveFields.deref (alloc.vec.Vec.new U32) =
        ok positive ∧ positive.1 = .Ok (some (family, xs)) ∧
      check.Checker.local positive.2 domain none = ok (handle, allocated) ∧ ¬ count.val < np.val ∧
      alloc.vec.CloneVec.clone core.clone.CloneU32 opened = ok cloned ∧
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global xs = ok iter ∧
      inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut_loop
        iter cloned = ok binders ∧
      check.Checker.bind allocated binders.deref family false = ok (closed, after) ∧
      alloc.vec.Vec.push shapes (some closed) = ok shapes' ∧
      alloc.vec.Vec.push recursiveFields handle = ok recursive' ∧
      alloc.vec.Vec.push opened handle = ok opened' ∧
      closure = (np, params, opened', result, inds, levels, recursive', names, flag', shapes')) := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut at call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  by_cases parameter : count < np
  · rw [ite_eq_left parameter] at call
    left
    obtain ⟨selectedHandle, selected, call⟩ := bind_eq_ok call
    obtain ⟨inferred, inference, call⟩ := bind_eq_ok call
    rcases inferred with ⟨verdict, checker⟩
    cases verdict with
    | Err e => simp at call
    | Ok type =>
      try dsimp only at call
      obtain ⟨compared, comparison, call⟩ := bind_eq_ok call
      rcases compared with ⟨verdict, checker'⟩
      cases verdict with
      | Err e => simp at call
      | Ok same =>
        try dsimp only at call
        cases same with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          simp at call
        | true =>
          simp only [↓reduceIte] at call
          obtain ⟨opened', push, call⟩ := bind_eq_ok call
          have equal := Result.ok_injective call
          simp only [Prod.mk.injEq] at equal
          obtain ⟨sameHandle, sameAfter, rest⟩ := equal
          have sameClosure := congrArg Prod.fst rest
          cases sameHandle
          subst sameAfter sameClosure
          exact ⟨_, type, (.Ok type, checker), (.Ok true, _), opened', selected, inference, rfl,
            comparison, rfl, rfl, rfl, by scalar_tac, push, rfl⟩
  · rw [ite_eq_right parameter] at call
    right
    have field : ¬ count.val < np.val := by scalar_tac
    obtain ⟨sorted, sorting, call⟩ := bind_eq_ok call
    rcases sorted with ⟨verdict, checker⟩
    cases verdict with
    | Err e => simp at call
    | Ok level =>
      try dsimp only at call
      obtain ⟨eqFlag, eqCall, call⟩ := bind_eq_ok call
      obtain ⟨guarded, guardCall, call⟩ := bind_eq_ok call
      have guard : (universe.Terms.level_eq checker.en.t result 0#u32 = ok true ∨
          universe.Terms.level_le checker.en.t level result = ok true) ∧ guarded = Sum.inl () := by
        cases eqFlag with
        | true =>
          simp only [↓reduceIte] at guardCall
          exact ⟨.inl eqCall, (Result.ok_injective guardCall).symm⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at guardCall
          obtain ⟨leFlag, leCall, guardCall⟩ := bind_eq_ok guardCall
          cases leFlag with
          | true =>
            simp only [↓reduceIte] at guardCall
            exact ⟨.inr leCall, (Result.ok_injective guardCall).symm⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at guardCall
            obtain ⟨_, _, guardCall⟩ := bind_eq_ok guardCall
            cases Result.ok_injective guardCall
            revert call
            dsimp! only
            intro call
            have mismatch := congrArg Prod.fst (Result.ok_injective call)
            cases mismatch
      obtain ⟨guardFact, rfl⟩ := guard
      try dsimp only at call
      obtain ⟨⟨positiveVerdict, positiveChecker⟩, positivity, call⟩ := bind_eq_ok call
      cases positiveVerdict with
      | Err e => simp at call
      | Ok shape =>
        try dsimp only at call
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨fieldHandle, allocated⟩, allocation, call⟩ := bind_eq_ok call
        cases shape with
        | none =>
          left
          try dsimp only at call
          obtain ⟨shapes', shapesPush, call⟩ := bind_eq_ok call
          obtain ⟨opened', openedPush, call⟩ := bind_eq_ok call
          have equal := Result.ok_injective call
          simp only [Prod.mk.injEq] at equal
          obtain ⟨sameHandle, sameAfter, rest⟩ := equal
          have sameClosure := congrArg Prod.fst rest
          cases sameHandle
          subst sameAfter sameClosure
          exact ⟨level, (.Ok level, checker), (.Ok none, positiveChecker), opened', shapes', _, sorting, rfl, guardFact,
            positivity, rfl, allocation, field, shapesPush, openedPush, rfl⟩
        | some found =>
          right
          rcases found with ⟨family, xs⟩
          try dsimp only at call
          obtain ⟨cloned, cloning, call⟩ := bind_eq_ok call
          obtain ⟨iter, iterating, call⟩ := bind_eq_ok call
          obtain ⟨binders, looping, call⟩ := bind_eq_ok call
          obtain ⟨⟨closed, bound⟩, binding, call⟩ := bind_eq_ok call
          obtain ⟨shapes', shapesPush, call⟩ := bind_eq_ok call
          obtain ⟨recursive', recursivePush, call⟩ := bind_eq_ok call
          obtain ⟨opened', openedPush, call⟩ := bind_eq_ok call
          have equal := Result.ok_injective call
          simp only [Prod.mk.injEq] at equal
          obtain ⟨sameHandle, sameAfter, rest⟩ := equal
          have sameClosure := congrArg Prod.fst rest
          cases sameHandle
          subst sameAfter sameClosure
          exact ⟨level, (.Ok level, checker), (.Ok (some (family, xs)), positiveChecker), family, xs, allocated, cloned,
            iter, binders, closed, shapes', recursive', opened', _, sorting, rfl, guardFact, positivity, rfl,
            allocation, field, cloning, iterating, looping, binding, shapesPush, recursivePush, openedPush, rfl⟩

/-- Accepted constructor callbacks keep the parameter count, parameter handles, result level, formers, levels and names, append the returned handle to the opened values, and keep the recursive fields and shapes at a parameter position. -/
theorem constructor_callback_closure {np params opened result inds levels recursiveFields names flag shapes
    before count domain handle after closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    ∃ opened' recursive' flag' shapes',
      closure = (np, params, opened', result, inds, levels, recursive', names, flag', shapes') ∧
      opened'.val = opened.val ++ [handle] ∧
      (count.val < np.val → recursive' = recursiveFields ∧ shapes' = shapes) := by
  rcases constructor_callback_raw_calls call with
    ⟨parameter, _, _, _, opened', _, _, _, _, _, _, rfl, _, push, rfl⟩ |
    ⟨_, _, _, opened', shapes', flag', _, _, _, _, _, _, field, _, push, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, shapes', recursive', opened', flag', _, _, _, _, _, _, field, _, _, _, _, _, _,
      push, rfl⟩
  · exact ⟨opened', _, _, _, rfl, Levels.vec_push_val push, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨opened', _, _, _, rfl, Levels.vec_push_val push, fun below => absurd below field⟩
  · exact ⟨opened', _, _, _, rfl, Levels.vec_push_val push, fun below => absurd below field⟩

/-- A callback beyond the shared parameter prefix sorts the field, passes the universe guard, checks positivity and allocates the field's local. A recursive field binds its shape over the opened values and its argument locals; the recursive fields and shapes record it. -/
theorem constructor_callback_field_calls {np params opened result inds levels recursiveFields names flag shapes
    before count domain handle after closure back back1 back2 back3}
    (field : np.val ≤ count.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    ∃ level sorted positive shape allocated,
      check.Checker.infer_sort before domain false = ok (.Ok level, sorted) ∧
      (universe.Terms.level_eq sorted.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.en.t level result = ok true) ∧
      inductive.positive sorted domain inds params levels recursiveFields.deref (alloc.vec.Vec.new U32) =
        ok (.Ok shape, positive) ∧
      check.Checker.local positive domain none = ok (handle, allocated) ∧
      ((shape = none ∧ after = allocated ∧ closure.2.2.2.2.2.2.1 = recursiveFields ∧
          closure.2.2.2.2.2.2.2.2.2.val = shapes.val ++ [none]) ∨
        ∃ family xs, ∃ binders : alloc.vec.Vec U32, ∃ closed, shape = some (family, xs) ∧
          binders.val = opened.val ++ xs.val ∧
          check.Checker.bind allocated binders.deref family false = ok (closed, after) ∧
          closure.2.2.2.2.2.2.1.val = recursiveFields.val ++ [handle] ∧
          closure.2.2.2.2.2.2.2.2.2.val = shapes.val ++ [some closed]) := by
  rcases constructor_callback_raw_calls call with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, below, _, _⟩ |
    ⟨level, sorted, positive, opened', shapes', flag', sorting, sortedOk, guard, positivity, positiveOk, allocation,
      _, shapesPush, _, rfl⟩ |
    ⟨level, sorted, positive, family, xs, allocated, cloned, iter, binders, closed, shapes', recursive', opened', flag',
      sorting, sortedOk, guard, positivity, positiveOk, allocation, _, cloning, iterating, looping, binding, shapesPush,
      recursivePush, _, rfl⟩
  · omega
  · refine ⟨level, sorted.2, positive.2, none, after, sorting.trans (congrArg ok (Prod.ext sortedOk rfl)), guard,
      positivity.trans (congrArg ok (Prod.ext positiveOk rfl)), allocation, .inl ⟨rfl, rfl, rfl, ?_⟩⟩
    exact Levels.vec_push_val shapesPush
  · refine ⟨level, sorted.2, positive.2, some (family, xs), allocated,
      sorting.trans (congrArg ok (Prod.ext sortedOk rfl)), guard,
      positivity.trans (congrArg ok (Prod.ext positiveOk rfl)), allocation,
      .inr ⟨family, xs, binders, closed, rfl, ?_, binding, Levels.vec_push_val recursivePush,
        Levels.vec_push_val shapesPush⟩⟩
    have clonedData : cloned.val = opened.val := by
      rw [Reader.vec_clone_result (fun _ => rfl) cloning]
    have iterData : iter.slice.val = xs.val ∧ iter.i = 0 := by
      cases Result.ok_injective iterating
      exact ⟨rfl, rfl⟩
    rw [constructor_callback_binders_loop _ _ _ looping, clonedData, iterData.1, iterData.2, List.drop_zero]

/-- A parameter-position callback returns the supplied parameter after comparing its type with the domain. -/
theorem constructor_callback_parameter_calls {np params opened result inds levels recursiveFields names flag shapes
    before count domain handle after closure back back1 back2 back3}
    (below : count.val < np.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    ∃ type inferred,
      Slice.index_usize params count = ok handle ∧
      check.Checker.infer before handle false = ok (.Ok type, inferred) ∧
      check.Checker.defeq inferred domain type = ok (.Ok true, after) := by
  rcases constructor_callback_raw_calls call with
    ⟨parameter, type, inferred, compared, _, selected, inference, inferredOk, comparison, comparedOk, rfl, rfl, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, field, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, field, _⟩
  · exact ⟨type, inferred.2, selected, inference.trans (congrArg ok (Prod.ext inferredOk rfl)),
      comparison.trans (congrArg ok (Prod.ext comparedOk rfl))⟩
  · exact absurd below field
  · exact absurd below field

end Kernel.Proof.Inductive
