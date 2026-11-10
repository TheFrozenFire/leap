import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Inductive.EvaluatorIssuance
import Proof.Inductive.StoredSyntax
import Proof.Inductive.CheckerSortEval

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Parameter handles read as opened locals of the active checking telescope. -/
def ConstructorParametersRead {names checker} (state : ConstructorState names checker)
    (parameters : alloc.vec.Vec U32) : Prop :=
  ∀ parameter ∈ parameters.val, ∃ binder, OpenedLocal state parameter binder

theorem ConstructorParametersRead.mono {names before after parameters}
    {source : ConstructorState names before} {target : ConstructorState names after}
    (readings : ConstructorParametersRead source parameters)
    (extension : ConstructorStateExtension source target) : ConstructorParametersRead target parameters := by
  intro parameter member
  obtain ⟨binder, opened⟩ := readings parameter member
  exact ⟨binder, opened.extend extension⟩

private def OpeningState {names before} (state : ConstructorState names before)
    (tail : U32) (after : check.Checker) (parameters : alloc.vec.Vec U32) : Prop :=
  ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
    ConstructorParametersRead target parameters ∧ ∃ expression,
      ExprReads after.en.t after.en.env (localTypes target.context) tail expression

private def OpeningResult {names before} (state : ConstructorState names before)
    (out : Sum (Usize × U32 × check.Checker × alloc.vec.Vec U32)
      ((core.result.Result (Usize × U32) error_ast.Error) × check.Checker × alloc.vec.Vec U32)) : Prop :=
  match out with
  | .inl (_, tail, after, parameters) => OpeningState state tail after parameters
  | .inr (.Ok (_, tail), after, parameters) => OpeningState state tail after parameters
  | .inr (.Err _, _, _) => True

private theorem OpeningResult.prepend {names before middle out}
    {source : ConstructorState names before} {current : ConstructorState names middle}
    (extension : ConstructorStateExtension source current)
    (post : OpeningResult current out) : OpeningResult source out := by
  cases out with
  | inl value =>
    obtain ⟨count, tail, after, parameters⟩ := value
    obtain ⟨target, growth, readings, expression, reading⟩ := post
    exact ⟨target, extension.trans growth, readings, expression, reading⟩
  | inr value =>
    obtain ⟨verdict, after, parameters⟩ := value
    cases verdict with
    | Err error => trivial
    | Ok value =>
      obtain ⟨count, tail⟩ := value
      obtain ⟨target, growth, readings, expression, reading⟩ := post
      exact ⟨target, extension.trans growth, readings, expression, reading⟩

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem type_former_telescope_loop_state (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) :
    ∀ before type np first parameters body count out,
      inductive.type_former_telescope_loop before type np first parameters body count = ok out →
      ∀ state : ConstructorState names before,
      ConstructorParametersRead state parameters →
      (∃ expression, ExprReads before.en.t before.en.env (localTypes state.context) body expression) →
      OpeningResult state out := by
  partial_induct inductive.type_former_telescope_loop
  intro rec ih before type np first parameters body count out run state inputs input
  dsimp only at run
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
  obtain ⟨node, indexed, run⟩ := bind_eq_ok run
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed state.store.terms.nodes
  obtain ⟨expression, reading⟩ := input
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node reading
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    repeat' first
      | (guard_cursor_call run check.Checker.local
         obtain ⟨⟨handle, allocated⟩, allocation, run⟩ := bind_eq_ok run)
      | (guard_cursor_call run alloc.vec.Vec.push
         obtain ⟨pushed, push, run⟩ := bind_eq_ok run)
      | (guard_cursor_call run alloc.vec.Vec.index
         obtain ⟨parameter, selection, run⟩ := bind_eq_ok run)
      | (guard_cursor_call run check.Checker.infer
         obtain ⟨⟨verdict, inferred⟩, inference, run⟩ := bind_eq_ok run)
      | (guard_cursor_call run check.Checker.defeq
         obtain ⟨⟨verdict, compared⟩, comparison, run⟩ := bind_eq_ok run)
      | (guard_cursor_call run check.Checker.whnf
         obtain ⟨⟨verdict, normalized⟩, normalization, run⟩ := bind_eq_ok run)
      | dependency_step run
    all_goals first
      | (cases Result.ok_injective run; trivial)
      | (guard_hyp allocation : _
         obtain ⟨allocated, allocationGrowth, _, handleOpened⟩ :=
           constructorState_local_opened gate state domainRead allocation
         obtain ⟨substituted, substitutionGrowth, substitutedRead⟩ :=
           constructorState_subst gate allocated (allocationGrowth.expr bodyRead) handleOpened.1 (by assumption)
         obtain ⟨normalized, normalizationGrowth, resultExpr, resultRead⟩ :=
           constructorState_whnf core readback substituted substitutedRead (by assumption)
         have growth := (allocationGrowth.trans substitutionGrowth).trans normalizationGrowth
         apply OpeningResult.prepend growth
         refine ih _ _ _ _ _ _ _ _ run normalized ?_ ⟨_, resultRead⟩
         first
         | exact inputs.mono growth
         | (intro parameter member
            rw [Levels.vec_push_val push] at member
            rcases List.mem_append.mp member with member | member
            · exact inputs.mono growth parameter member
            · simp only [List.mem_singleton] at member
              subst parameter
              exact ⟨_, handleOpened.extend (substitutionGrowth.trans normalizationGrowth)⟩))
      | (guard_hyp selection : _
         have member : parameter ∈ parameters.val := by
           have selected := selection
           rw [alloc.vec.Vec.index_slice_index] at selected
           unfold alloc.vec.Vec.index_usize at selected
           split at selected
           · simp at selected
           · next found entry =>
             cases Result.ok_injective selected
             exact List.mem_of_getElem? entry
         obtain ⟨parameterBinder, parameterOpened⟩ := inputs _ member
         have parameterRead := parameterOpened.1
         obtain ⟨inferred, inferenceGrowth, typeExpr, typeRead⟩ :=
           constructorState_infer core readback state parameterRead (by assumption)
         obtain ⟨compared, comparisonGrowth⟩ := constructorState_defeq core inferred
           (inferenceGrowth.expr domainRead) typeRead (by assumption)
         have first := inferenceGrowth.trans comparisonGrowth
         obtain ⟨substituted, substitutionGrowth, substitutedRead⟩ :=
           constructorState_subst gate compared (first.expr bodyRead) (first.expr parameterRead) (by assumption)
         obtain ⟨normalized, normalizationGrowth, resultExpr, resultRead⟩ :=
           constructorState_whnf core readback substituted substitutedRead (by assumption)
         have growth := (first.trans substitutionGrowth).trans normalizationGrowth
         apply OpeningResult.prepend growth
         exact ih _ _ _ _ _ _ _ _ run normalized (inputs.mono growth) ⟨_, resultRead⟩)
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    cases Result.ok_injective run
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, inputs, _, reading⟩

/-- Type-former opening preserves the actual readable residual type and every
parameter handle, through local allocation, parameter comparison, substitution
and weak-head exposure. -/
theorem type_former_telescope_state {names before after type np first parameters output count tail expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) type expression)
    (inputs : ConstructorParametersRead state parameters)
    (run : inductive.type_former_telescope before type np first parameters =
      ok (.Ok (count, tail), after, output)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ConstructorParametersRead target output ∧ ∃ expression,
        ExprReads after.en.t after.en.env (localTypes target.context) tail expression := by
  unfold inductive.type_former_telescope at run
  obtain ⟨⟨verdict, normalized⟩, normalization, run⟩ := bind_eq_ok run
  cases verdict with
  | Err error => simp at run
  | Ok result =>
    obtain ⟨current, firstGrowth, resultExpression, resultRead⟩ :=
      constructorState_whnf core readback state reading normalization
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨outcome, loop, run⟩ := bind_eq_ok run
    have post := type_former_telescope_loop_state names core readback gate _ _ _ _ _ _ _ _ loop
      current (inputs.mono firstGrowth) ⟨_, resultRead⟩
    have post := OpeningResult.prepend firstGrowth post
    cases outcome with
    | inl value =>
      obtain ⟨count, tail, after, parameters⟩ := value
      cases Result.ok_injective run
      exact post
    | inr value =>
      obtain ⟨verdict, after, parameters⟩ := value
      cases Result.ok_injective run
      exact post

/-- Sort exposure retains the actual evaluation, sort witness and structural
universe reading with the complete constructor state and its issuance. -/
theorem constructorState_sort_checked {names before after type result expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (gate : Needs.NativeTermsFrame)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) type expression)
    (run : check.Checker.sort before type = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ code level, EvalD target.world target.frame (.mk id []) type code ∧
        WhnfD target.world target.frame code (.sort (fun assignment => level.eval assignment)) ∧
        LevelReads after.en.env.name_keys after.en.t.u.levels result level := by
  obtain ⟨target, extension, _, checked⟩ := constructorState_post state
    (checker_sort_spec core gate run state.invariant (inv_closed state.invariant) state.store.terms
      state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope reading))
  exact ⟨target, extension, checked⟩

private theorem check_type_formers_loop_sources (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (np : Usize) :
    ∀ iter before parameters result after output level,
      inductive.check_type_formers_loop iter before np parameters result = ok (.Ok level, after, output) →
      ∀ state : ConstructorState names before,
      (∃ level, LevelReads before.en.env.name_keys before.en.t.u.levels result level) →
      ConstructorParametersRead state parameters →
      (∀ former ∈ iter.iter.slice.val.drop iter.iter.i, ∃ expression,
        ExprReads before.en.t before.en.env noLocals former.d.ty expression) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ConstructorParametersRead target output ∧
        (∃ sort, LevelReads after.en.env.name_keys after.en.t.u.levels level sort) ∧
        ∀ former ∈ iter.iter.slice.val.drop iter.iter.i,
          Nonempty (CheckedBody target.world state.frame.params former.d.ty) := by
  partial_induct inductive.check_type_formers_loop
  intro rec ih iter before parameters result after output level run state resultReading inputs readings
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  unfold Aeneas.Std.core.iter.adapters.enumerate.IteratorEnumerate.next at step
  obtain ⟨⟨raw, rest⟩, advance, step⟩ := bind_eq_ok step
  have remaining := slice_next_remaining inductive.Ind _ _ _ advance
  cases raw with
  | none =>
    cases Result.ok_injective step
    cases Result.ok_injective run
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, inputs, resultReading, by simp [remaining]⟩
  | some former =>
    dsimp only at remaining
    obtain ⟨_, _, step⟩ := bind_eq_ok step
    cases Result.ok_injective step
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨⟨verdict, inferred⟩, inference, run⟩ := bind_eq_ok run
    cases verdict with
    | Err error => simp at run
    | Ok sort =>
      obtain ⟨expression, reading⟩ := readings former (by rw [remaining]; simp)
      have active : ExprReads before.en.t before.en.env (localTypes state.context) former.d.ty expression :=
        exprReads_assignment_mono reading (by intro index type absent; cases absent)
      obtain ⟨sorted, sortingGrowth, inferredType, sourceLevel, checked, _⟩ :=
        constructorState_infer_sort_checked core gate state active inference
      have source : CheckedBody sorted.world state.frame.params former.d.ty :=
        checkedBody_of_inv sorted.invariant (reading.mono sortingGrowth.reading)
          ⟨sorted.frame, inferredType, sortingGrowth.frame.params, checked⟩
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
      obtain ⟨⟨verdict, opened, params⟩, opening, run⟩ := bind_eq_ok run
      cases verdict with
      | Err error => simp at run
      | Ok value =>
        obtain ⟨count, tail⟩ := value
        obtain ⟨current, openingGrowth, parameterReadings, tailExpr, tailRead⟩ :=
          type_former_telescope_state core readback gate sorted (sortingGrowth.expr active)
            (inputs.mono sortingGrowth) opening
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        repeat' first
          | (guard_cursor_call run check.Checker.sort
             obtain ⟨⟨verdict, exposed⟩, exposure, run⟩ := bind_eq_ok run)
          | dependency_step run
        all_goals try (cases Result.ok_injective run)
        all_goals
          obtain ⟨exposedState, exposureGrowth, code, sortLevel, evaluated, reduced, sortRead⟩ :=
            constructorState_sort_checked core gate current tailRead (by assumption)
          have firstGrowth := (sortingGrowth.trans openingGrowth).trans exposureGrowth
          have laterReadings : ∀ item ∈ rest.slice.val.drop rest.i, ∃ expression,
              ExprReads exposed.en.t exposed.en.env noLocals item.d.ty expression := by
            intro item member
            obtain ⟨expression, reading⟩ := readings item (by rw [remaining]; simp [member])
            exact ⟨expression, reading.mono firstGrowth.reading⟩
          obtain ⟨target, lastGrowth, parametersRead, resultRead, certificates⟩ :=
            ih _ _ _ _ _ _ _ run exposedState (by
              first
              | exact ⟨sortLevel, sortRead⟩
              | (obtain ⟨level, reading⟩ := resultReading
                 exact ⟨level, reading.mono firstGrowth.reading.names firstGrowth.reading.levels⟩))
              (parameterReadings.mono exposureGrowth) laterReadings
          refine ⟨target, firstGrowth.trans lastGrowth, parametersRead, resultRead, ?_⟩
          intro item member
          rw [remaining] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨source.mono ((openingGrowth.trans exposureGrowth).trans lastGrowth).worldReading⟩
          · simpa only [firstGrowth.frame.params] using certificates item member

/-- Actual full type-former checks issue the declaration-type source certificates
and retain the saved parameter telescope and all reused-store bounds required
by constructor checking. -/
theorem check_type_formers_source_certificates {names before after formers np parameters output level}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (inputs : ConstructorParametersRead state parameters)
    (readings : ∀ former ∈ formers.val, ∃ expression,
      ExprReads before.en.t before.en.env noLocals former.d.ty expression)
    (run : inductive.check_type_formers before formers np parameters = ok (.Ok level, after, output)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧ ConstructorParametersRead target output ∧
      (∃ sort, LevelReads after.en.env.name_keys after.en.t.u.levels level sort) ∧
      ∀ former ∈ formers.val, Nonempty (CheckedBody target.world state.frame.params former.d.ty) := by
  unfold inductive.check_type_formers at run
  simp only [Aeneas.Std.core.slice.Slice.iter,
    Aeneas.Std.core.iter.traits.iterator.Iterator.enumerate.trait_default,
    Aeneas.Std.core.iter.traits.iterator.Iterator.enumerate.default, bind_ok] at run
  obtain ⟨target, extension, parametersRead, resultRead, certificates⟩ :=
    check_type_formers_loop_sources names core readback gate np _ _ _ _ _ _ _ run state
      ⟨.zero, state.store.terms.levels.zero_reads⟩ inputs (by simpa using readings)
  exact ⟨target, extension, extension.bounds bounds, parametersRead, resultRead, by simpa using certificates⟩

end Kernel.Proof.Inductive
