import Proof.Inductive.TelescopeState
import Proof.Inductive.CheckerPi
import Proof.Native.Worklist

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- The field-opening callback allocates one readable local and preserves the complete checker state. -/
theorem field_telescope_callback {names} (gate : Needs.NativeTermsFrame) :
    ConstructorTelescopeCallback names
      inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error
      (fun _ _ _ => True) (fun _ _ value => value.isSome = true) := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro next accumulated before position domain raw after next' expression state _ _ reading call
  simp only [inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32ResultOptionU32Error.call_mut] at call
  dsimp! only at call
  obtain ⟨⟨verdict, returned, closure⟩, wrapped, call⟩ := bind_eq_ok call
  obtain ⟨⟨handle, allocated⟩, allocation, wrapped⟩ := bind_eq_ok wrapped
  cases Result.ok_injective wrapped
  cases Result.ok_injective call
  obtain ⟨target, extension, result⟩ := constructorState_local gate state reading allocation
  exact ⟨target, extension, some _, result, rfl, trivial⟩

/-- Field exposure follows the actual telescope and weak-head-normalization loop, preserving every accumulated field reading and the complete checker state. -/
theorem whnf_fields_loop_state {names}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) :
    ∀ before body values environment out rest after source accumulated,
      inductive.whnf_fields_loop before body values environment = ok (.Ok (out, rest), after) →
      ∀ state : ConstructorState names before,
      ExprReads before.en.t before.en.env (localTypes state.context) body source →
      List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) values.val accumulated →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∃ expressions result,
          List.Forall₂ (ExprReads after.en.t after.en.env (localTypes target.context)) out.val expressions ∧
          ExprReads after.en.t after.en.env (localTypes target.context) rest result := by
  partial_induct inductive.whnf_fields_loop
  intro rec ih before body values environment out rest after source accumulated run state reading readings
  dsimp only at run
  obtain ⟨⟨verdict, opened⟩, opening, run⟩ := bind_eq_ok run
  cases verdict with
  | Err error => simp at run
  | Ok pair =>
    rcases pair with ⟨fields, tail⟩
    dsimp! only at run
    obtain ⟨phase, phaseRun, run⟩ := bind_eq_ok run
    obtain ⟨current, openingGrowth, expressions, residual, _, fieldReadings, tailRead⟩ :=
      checker_telescope_state gate (field_telescope_callback gate) state trivial reading opening
    obtain ⟨extended, extension, phaseRun⟩ := bind_eq_ok phaseRun
    obtain ⟨⟨verdict, normalized⟩, normalization, phaseRun⟩ := bind_eq_ok phaseRun
    cases verdict with
    | Err error =>
      dsimp! only at phaseRun
      simp only [bind_ok] at phaseRun
      cases Result.ok_injective phaseRun
      simp at run
    | Ok result =>
      obtain ⟨normalState, normalizationGrowth, resultExpr, resultRead⟩ :=
        constructorState_whnf core readback current tailRead normalization
      have growth := openingGrowth.trans normalizationGrowth
      have fieldsRead : List.Forall₂ (ExprReads normalized.en.t normalized.en.env (localTypes normalState.context))
          extended.val (accumulated ++ expressions) := by
        rw [Native.extend_owned_contents extension]
        exact List.rel_append (readings.imp (fun _ _ reading => growth.expr reading))
          (fieldReadings.imp (fun _ _ reading => normalizationGrowth.expr reading))
      dsimp! only at phaseRun
      obtain ⟨decision, decisionRun, phaseRun⟩ := bind_eq_ok phaseRun
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at decisionRun
      obtain ⟨node, _, decisionRun⟩ := bind_eq_ok decisionRun
      cases node <;> simp only [bind_ok] at decisionRun
      all_goals
        cases Result.ok_injective decisionRun
        cases Result.ok_injective phaseRun
        dsimp! only at run
      case h.Ok.Ok.Pi.refl.refl =>
        obtain ⟨target, tailGrowth, results, finalExpr, outputs, output⟩ :=
          ih _ _ _ _ _ _ _ _ _ run normalState resultRead fieldsRead
        exact ⟨target, growth.trans tailGrowth, results, finalExpr, outputs, output⟩
      all_goals
        cases Result.ok_injective run
        exact ⟨normalState, growth, accumulated ++ expressions, resultExpr, fieldsRead, resultRead⟩

/-- The public field opener establishes the readable field and result checkpoints directly from its input state. -/
theorem whnf_fields_state {names before body fields rest after source}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body source)
    (run : inductive.whnf_fields before body = ok (.Ok (fields, rest), after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ expressions result,
        List.Forall₂ (ExprReads after.en.t after.en.env (localTypes target.context)) fields.val expressions ∧
        ExprReads after.en.t after.en.env (localTypes target.context) rest result :=
  whnf_fields_loop_state core readback gate _ _ _ _ _ _ _ _ [] run state reading (by simp [alloc.vec.Vec.new])

/-- The parameter callback reuses a captured argument or stops at the end of the constructor's parameter slice. Its captured arguments retain readings through every preceding substitution. -/
theorem parameter_telescope_callback {names} :
    ConstructorTelescopeCallback names
      inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32ResultOptionU32Error
      (fun {checker} next _ state => ∀ handle ∈ next.1.val, ∃ expression,
        ExprReads checker.en.t checker.en.env (localTypes state.context) handle expression)
      (fun _ _ _ => True) := by
  refine ⟨?_, ?_⟩
  · intro before after next values source target extension readings handle member
    obtain ⟨expression, reading⟩ := readings handle member
    exact ⟨expression, extension.expr reading⟩
  · intro next accumulated before position domain raw after next' expression state readings _ _ call
    simp only [  inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32ResultOptionU32Error.call_mut] at call
    dsimp! only at call
    obtain ⟨⟨verdict, returned, checker⟩, wrapped, call⟩ := bind_eq_ok call
    obtain ⟨parameters, sliced, wrapped⟩ := bind_eq_ok wrapped
    obtain ⟨selected, selectedCall, wrapped⟩ := bind_eq_ok wrapped
    simp only [core.option.OptionShared0T.copied, bind_ok] at wrapped
    cases Result.ok_injective wrapped
    cases Result.ok_injective call
    have subset : parameters.val ⊆ next.1.val := by
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
        core.slice.index.SliceIndexRangeToUsizeSlice.index] at sliced
      split at sliced
      · cases Result.ok_injective sliced
        intro handle member
        apply List.mem_of_mem_take
        simpa only [Slice.from_val, List.slice, List.drop_zero] using member
      · simp at sliced
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq] at selectedCall
    cases Result.ok_injective selectedCall
    refine ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, TermsWorldExtends.refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, ?_⟩
    cases selectedRead : parameters.val[position.val]? with
    | none => exact ⟨none, trivial, trivial, readings⟩
    | some handle =>
      obtain ⟨value, reading⟩ := readings handle (subset (List.mem_of_getElem? selectedRead))
      exact ⟨some value, reading, trivial, readings⟩

/-- Recursor-prefix opening allocates locals until the captured binder count and then stops without mutating the checker. -/
theorem recursor_telescope_callback {names} (gate : Needs.NativeTermsFrame) :
    ConstructorTelescopeCallback names
      inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error
      (fun _ _ _ => True) (fun _ _ _ => True) := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro next accumulated before position domain raw after next' expression state _ _ reading call
  simp only [inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error.call_mut] at call
  dsimp! only at call
  obtain ⟨⟨verdict, returned, closure⟩, wrapped, call⟩ := bind_eq_ok call
  split at wrapped
  · obtain ⟨⟨handle, allocated⟩, allocation, wrapped⟩ := bind_eq_ok wrapped
    cases Result.ok_injective wrapped
    cases Result.ok_injective call
    obtain ⟨target, extension, result⟩ := constructorState_local gate state reading allocation
    exact ⟨target, extension, some _, result, trivial, trivial⟩
  · cases Result.ok_injective wrapped
    cases Result.ok_injective call
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, TermsWorldExtends.refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, none, trivial, trivial, trivial⟩

/-- Major-premise exposure preserves the readable checker state and exports the actual domain and body readings. -/
theorem constructorState_pi {names before after term domain body expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) term expression)
    (run : check.Checker.pi before term = ok (.Ok (domain, body), after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ a b, ExprReads after.en.t after.en.env (localTypes target.context) domain a ∧
        ExprReads after.en.t after.en.env (localTypes target.context) body b := by
  obtain ⟨target, extension, context, a, b, domainRead, bodyRead, _⟩ := constructorState_post state
    (checker_pi_spec core readback run state.invariant (inv_closed state.invariant) state.ambient state.store.terms
      reading state.telescope state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope reading))
  exact ⟨target, extension, a, b, by simpa only [context] using domainRead,
    by simpa only [context] using bodyRead⟩

end Kernel.Proof.Inductive
