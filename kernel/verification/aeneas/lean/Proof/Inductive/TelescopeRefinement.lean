import Proof.Inductive.CheckerLocal
import Proof.Terms.BlockPublic

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Syntactic telescope traversal substitutes the accumulated outermost-first values into each domain. A callback may stop at a Π; exhaustion stops at any other constructor. The residual term receives the complete accumulated substitution. -/
inductive TelescopeOpened (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop) :
    List ConLeche.Expr → ConLeche.Expr → List ConLeche.Expr → ConLeche.Expr → Prop
  | exhausted {accumulated source} : (∀ a b, source ≠ .forallE a b) →
      TelescopeOpened accept accumulated source [] (Terms.instantiateMany accumulated 0 source)
  | stopped {accumulated a b} : accept accumulated (Terms.instantiateMany accumulated 0 a) none →
      TelescopeOpened accept accumulated (.forallE a b) []
        (Terms.instantiateMany accumulated 0 (.forallE a b))
  | step {accumulated a b value suffix rest} : accept accumulated (Terms.instantiateMany accumulated 0 a) (some value) →
      TelescopeOpened accept (accumulated ++ [value]) b suffix rest →
      TelescopeOpened accept accumulated (.forallE a b) (value :: suffix) rest

/-- A telescope callback over extensions of its captured term storage preserves declarations and all term-store invariants, retains existing readings, and supplies an exact mathematical reading and acceptance fact for its optional value. Its closure invariant follows the accumulated values. -/
def TelescopeCallback {T : Type}
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker))
    (valid : T → List ConLeche.Expr → Prop)
    (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop)
    (initialTerms : term.Terms) (environment : env.Environment) (locals : U32 → Option ConLeche.Expr) : Prop :=
  ∀ next accumulated before position domain raw after next' type,
    valid next accumulated → before.en.env = environment → position.val = accumulated.length →
    ReadingExtends initialTerms before.en.t environment environment →
    Terms.StoreInvariant before.en.t environment locals →
    ExprReads before.en.t environment locals domain type →
    callback.call_mut next (before, position, domain) = ok ((.Ok raw, after), next') →
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ value, (match raw, value with
      | none, none => True
      | some handle, some expr => ExprReads after.en.t environment locals handle expr
      | _, _ => False) ∧
      accept accumulated type value ∧ valid next' (accumulated ++ value.toList)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The generic generated telescope loop refines exact simultaneous substitution and ordered callback values while preserving the complete store invariant. The callback contract is only required on successful calls. -/
theorem checker_telescope_loop_refines {T : Type}
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker))
    (valid : T → List ConLeche.Expr → Prop)
    (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop)
    (environment : env.Environment) (locals : U32 → Option ConLeche.Expr)
    {initialTerms : term.Terms}
    (contract : TelescopeCallback callback valid accept initialTerms environment locals) :
    ∀ before next values body out rest after accumulated source,
      before.en.env = environment → valid next accumulated →
      ReadingExtends initialTerms before.en.t environment environment →
      Terms.StoreInvariant before.en.t environment locals →
      ExprReads before.en.t environment locals body source →
      List.Forall₂ (ExprReads before.en.t environment locals) values.val accumulated →
      check.Checker.telescope_loop callback before next values body = ok (.Ok (out, rest), after) →
      after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment ∧
      ∃ suffix result, TelescopeOpened accept accumulated source suffix result ∧
        List.Forall₂ (ExprReads after.en.t environment locals) out.val (accumulated ++ suffix) ∧
        ExprReads after.en.t environment locals rest result := by
  partial_induct check.Checker.telescope_loop
  intro rec ih before next values body out rest after accumulated source envEq nextValid initialGrowth hw input inputs h
  have inputs' : List.Forall₂ (ExprReads before.en.t environment locals) values.deref.val accumulated := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using inputs
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed hw.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, h⟩ := bind_eq_ok h
    obtain ⟨_, growth, domainRead'⟩ := Terms.subst_many_of_memo (values := values.deref) hw.terms hw.scopes.block hw.scopes.subst
      domainRead inputs' substitution
    have hw' := hw.subst_many (values := values.deref) domainRead inputs' substitution
    obtain ⟨⟨⟨verdict, middle⟩, next'⟩, call, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok raw =>
      obtain ⟨envMiddle, invMiddle, callbackGrowth, value, valueRead, accepted, validNext⟩ :=
        contract next accumulated {en := {before.en with t := terms}} (alloc.vec.Vec.len values)
          domain raw middle next' _ nextValid envEq
          (by simpa only [alloc.vec.Vec.len_val] using inputs.length_eq)
          (Terms.readingExtends_trans initialGrowth growth) hw' domainRead' call
      have firstGrowth := Terms.readingExtends_trans growth callbackGrowth
      cases raw with
      | none =>
        cases value with
        | some value => contradiction
        | none =>
          obtain ⟨⟨result, finalTerms⟩, finalSubstitution, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨_, finalGrowth, finalRead⟩ := Terms.subst_many_of_memo (values := values.deref) invMiddle.terms
            invMiddle.scopes.block invMiddle.scopes.subst (input.mono firstGrowth)
            (inputs'.imp (fun _ _ r => r.mono firstGrowth)) finalSubstitution
          exact ⟨envMiddle, invMiddle.subst_many (values := values.deref) (input.mono firstGrowth)
            (inputs'.imp (fun _ _ r => r.mono firstGrowth)) finalSubstitution,
            Terms.readingExtends_trans firstGrowth finalGrowth, [], _, .stopped accepted,
            by simpa using inputs.imp (fun _ _ r => r.mono (Terms.readingExtends_trans firstGrowth finalGrowth)),
            finalRead⟩
      | some valueHandle =>
        cases value with
        | none => contradiction
        | some value =>
          obtain ⟨pushed, push, h⟩ := bind_eq_ok h
          have inputTail := bodyRead.mono firstGrowth
          have valuesRead : List.Forall₂ (ExprReads middle.en.t environment locals)
              pushed.val (accumulated ++ [value]) := by
            rw [Levels.vec_push_val push]
            exact List.rel_append (inputs.imp (fun _ _ r => r.mono firstGrowth)) (.cons valueRead .nil)
          obtain ⟨envAfter, invAfter, tailGrowth, suffix, result, opened, outputRead, resultRead⟩ :=
            ih _ _ _ _ _ _ _ _ _ envMiddle validNext (Terms.readingExtends_trans initialGrowth firstGrowth) invMiddle inputTail valuesRead h
          exact ⟨envAfter, invAfter, Terms.readingExtends_trans firstGrowth tailGrowth,
            value :: suffix, result, .step accepted opened,
            by simpa only [Option.toList_some, List.append_assoc, List.singleton_append] using outputRead, resultRead⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨_, growth, resultRead⟩ := Terms.subst_many_of_memo (values := values.deref) hw.terms hw.scopes.block hw.scopes.subst
      input inputs' substitution
    refine ⟨envEq, hw.subst_many (values := values.deref) input inputs' substitution, growth, [], _, .exhausted ?_,
      by simpa using inputs.imp (fun _ _ r => r.mono growth), resultRead⟩
    intro a b impossible
    cases impossible

/-- Public syntactic telescope opening starts with no substitution values and returns exactly the mathematical callback traversal. -/
theorem checker_telescope_refines {T : Type}
    {callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker)}
    {valid accept environment locals before next body out rest after source}
    (contract : TelescopeCallback callback valid accept before.en.t environment locals)
    (envEq : before.en.env = environment) (nextValid : valid next [])
    (hw : Terms.StoreInvariant before.en.t environment locals)
    (input : ExprReads before.en.t environment locals body source)
    (h : check.Checker.telescope callback before body next = ok (.Ok (out, rest), after)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ values result, TelescopeOpened accept [] source values result ∧
      List.Forall₂ (ExprReads after.en.t environment locals) out.val values ∧
      ExprReads after.en.t environment locals rest result := by
  simpa only [List.nil_append] using checker_telescope_loop_refines callback valid accept environment locals
    contract before next _ body out rest after [] source envEq nextValid ⟨.refl _, .refl _, .refl _⟩ hw input
    (by simp [alloc.vec.Vec.new]) h

end Kernel.Proof.Inductive
