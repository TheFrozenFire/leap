import Proof.Inductive.ConcreteConstructorTelescope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- A telescope callback preserves the readable checker state, its captured invariant and the exact optional result reading. The captured invariant follows syntax and local-context extension. -/
structure ConstructorTelescopeCallback {T : Type} (names : verified_arena.Arena env.NameKey)
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker))
    (valid : ∀ {checker}, T → List ConLeche.Expr → ConstructorState names checker → Prop)
    (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop) : Prop where
  mono : ∀ {before after next values} {source : ConstructorState names before} {target : ConstructorState names after},
    ConstructorStateExtension source target → valid next values source → valid next values target
  call : ∀ {next accumulated before position domain raw after next' expression}
    (state : ConstructorState names before),
    valid next accumulated state → position.val = accumulated.length →
    ExprReads before.en.t before.en.env (localTypes state.context) domain expression →
    callback.call_mut next (before, position, domain) = ok ((.Ok raw, after), next') →
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ value, (match raw, value with
        | none, none => True
        | some handle, some expr => ExprReads after.en.t after.en.env (localTypes target.context) handle expr
        | _, _ => False) ∧ accept accumulated expression value ∧
        valid next' (accumulated ++ value.toList) target

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Generic telescope traversal preserves the complete checker state, including a callback stopping at a Pi binder, and records the exact ordered opening of the source syntax. -/
theorem checker_telescope_loop_state {T : Type} {names}
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker))
    (valid : ∀ {checker}, T → List ConLeche.Expr → ConstructorState names checker → Prop)
    (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop)
    (gate : Needs.NativeTermsFrame) (contract : ConstructorTelescopeCallback names callback valid accept) :
    ∀ before next values body out rest after accumulated source,
      check.Checker.telescope_loop callback before next values body = ok (.Ok (out, rest), after) →
      ∀ state : ConstructorState names before, valid next accumulated state →
      ExprReads before.en.t before.en.env (localTypes state.context) body source →
      List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) values.val accumulated →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∃ suffix result, TelescopeOpened accept accumulated source suffix result ∧
          List.Forall₂ (ExprReads after.en.t after.en.env (localTypes target.context)) out.val (accumulated ++ suffix) ∧
          ExprReads after.en.t after.en.env (localTypes target.context) rest result := by
  partial_induct check.Checker.telescope_loop
  intro rec ih before next values body out rest after accumulated source run state captured input inputs
  have inputs' : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) values.deref.val accumulated := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using inputs
  dsimp only at run
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
  obtain ⟨node, indexed, run⟩ := bind_eq_ok run
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed state.store.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, run⟩ := bind_eq_ok run
    obtain ⟨⟨⟨verdict, middle⟩, next'⟩, call, run⟩ := bind_eq_ok run
    cases verdict with
    | Err error => simp at run
    | Ok raw =>
      obtain ⟨substituted, substitutionGrowth, domainRead'⟩ := constructorState_subst_many gate state domainRead inputs' substitution
      obtain ⟨current, callbackGrowth, value, valueRead, accepted, captured'⟩ := contract.call substituted
        (contract.mono substitutionGrowth captured)
        (by simpa only [alloc.vec.Vec.len_val] using inputs.length_eq) domainRead' call
      have firstGrowth := substitutionGrowth.trans callbackGrowth
      cases raw with
      | none =>
        cases value with
        | some value => contradiction
        | none =>
          obtain ⟨⟨result, finalTerms⟩, finalSubstitution, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          obtain ⟨target, finalGrowth, finalRead⟩ := constructorState_subst_many gate current
            (firstGrowth.expr input) (inputs'.imp (fun _ _ reading => firstGrowth.expr reading)) finalSubstitution
          exact ⟨target, firstGrowth.trans finalGrowth, [], _, .stopped accepted,
            by simpa using inputs.imp (fun _ _ reading => (firstGrowth.trans finalGrowth).expr reading), finalRead⟩
      | some handle =>
        cases value with
        | none => contradiction
        | some value =>
          obtain ⟨pushed, push, run⟩ := bind_eq_ok run
          have valuesRead : List.Forall₂ (ExprReads middle.en.t middle.en.env (localTypes current.context))
              pushed.val (accumulated ++ [value]) := by
            rw [Levels.vec_push_val push]
            exact List.rel_append (inputs.imp (fun _ _ reading => firstGrowth.expr reading)) (.cons valueRead .nil)
          obtain ⟨target, tailGrowth, suffix, result, opened, outputRead, resultRead⟩ :=
            ih _ _ _ _ _ _ _ _ _ run current captured' (firstGrowth.expr bodyRead) valuesRead
          exact ⟨target, firstGrowth.trans tailGrowth, value :: suffix, result, .step accepted opened,
            by simpa only [Option.toList_some, List.append_assoc, List.singleton_append] using outputRead, resultRead⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    obtain ⟨target, growth, resultRead⟩ := constructorState_subst_many gate state input inputs' substitution
    refine ⟨target, growth, [], _, .exhausted ?_, ?_, resultRead⟩
    · intro a b impossible
      cases impossible
    · simpa only [List.append_nil] using inputs.imp (fun _ _ reading => growth.expr reading)

/-- Public generic telescope opening begins with an empty accumulated substitution and retains its actual source syntax and complete final state. -/
theorem checker_telescope_state {T : Type} {names before next body out rest after source}
    {callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker)}
    {valid accept} (gate : Needs.NativeTermsFrame)
    (contract : ConstructorTelescopeCallback names callback valid accept)
    (state : ConstructorState names before) (captured : valid next [] state)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body source)
    (run : check.Checker.telescope callback before body next = ok (.Ok (out, rest), after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ values result, TelescopeOpened accept [] source values result ∧
        List.Forall₂ (ExprReads after.en.t after.en.env (localTypes target.context)) out.val values ∧
        ExprReads after.en.t after.en.env (localTypes target.context) rest result := by
  simpa only [List.nil_append] using checker_telescope_loop_state callback valid accept gate contract
    _ _ _ _ _ _ _ [] source run state captured reading (by simp [alloc.vec.Vec.new])

end Kernel.Proof.Inductive
