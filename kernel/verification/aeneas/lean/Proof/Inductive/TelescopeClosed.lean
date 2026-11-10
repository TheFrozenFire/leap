import Proof.Inductive.TelescopeRefinement
import Proof.Inductive.FrameAnnotations
import Proof.Terms.BlockClosed

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A telescope callback returns closed arguments and preserves closed local annotations when given a closed domain. The refinement also rules out changes to installed declarations and supplies the actual store extension. -/
structure ClosedTelescopeCallback {T : Type}
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker))
    (valid : T → List ConLeche.Expr → Prop)
    (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop)
    (initialTerms : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Prop where
  refinement : TelescopeCallback callback valid accept initialTerms environment locals
  valueClosed : ∀ {accumulated domain value}, accept accumulated domain (some value) → value.bvarBound = 0
  frame : ∀ {before next position domain raw after next' expression},
    callback.call_mut next (before, position, domain) = ok ((.Ok raw, after), next') →
    FrameAnnotationsClosed before.en.t environment locals before.en.locals.val →
    ExprReads before.en.t environment locals domain expression → expression.bvarBound = 0 →
    ReadingExtends before.en.t after.en.t environment environment →
    FrameAnnotationsClosed after.en.t environment locals after.en.locals.val

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- At each iteration the remaining source has at most as many loose binders as accumulated values. Instantiating the domain removes them all before the callback can allocate a local. The returned frame and residual therefore have closed annotations and syntax. -/
theorem checker_telescope_loop_annotations_closed {T : Type}
    (callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker))
    (valid : T → List ConLeche.Expr → Prop)
    (accept : List ConLeche.Expr → ConLeche.Expr → Option ConLeche.Expr → Prop)
    (environment : env.Environment) (locals : U32 → Option ConLeche.Expr)
    {initialTerms : term.Terms}
    (contract : ClosedTelescopeCallback callback valid accept initialTerms environment locals) :
    ∀ before next values body out rest after accumulated source,
      before.en.env = environment → valid next accumulated →
      ReadingExtends initialTerms before.en.t environment environment →
      Terms.StoreInvariant before.en.t environment locals →
      ExprReads before.en.t environment locals body source →
      List.Forall₂ (ExprReads before.en.t environment locals) values.val accumulated →
      FrameAnnotationsClosed before.en.t environment locals before.en.locals.val →
      source.bvarBound ≤ accumulated.length →
      (∀ value ∈ accumulated, value.bvarBound = 0) →
      check.Checker.telescope_loop callback before next values body = ok (.Ok (out, rest), after) →
      after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
      ReadingExtends before.en.t after.en.t environment environment ∧
      FrameAnnotationsClosed after.en.t environment locals after.en.locals.val ∧
      ∃ result, ExprReads after.en.t environment locals rest result ∧ result.bvarBound = 0 := by
  partial_induct check.Checker.telescope_loop
  intro rec ih before next values body out rest after accumulated source envEq nextValid initialGrowth hw input inputs annotations bounded closed h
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
  | @pi a b A B domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, h⟩ := bind_eq_ok h
    obtain ⟨_, growth, domainRead'⟩ := Terms.subst_many_of_memo (values := values.deref) hw.terms hw.scopes.block hw.scopes.subst
      domainRead inputs' substitution
    have hw' := hw.subst_many (values := values.deref) domainRead inputs' substitution
    have bounds := Nat.max_le.mp bounded
    have domainClosed := Terms.instantiateMany_bvarBound_zero bounds.1 closed
    obtain ⟨⟨⟨verdict, middle⟩, next'⟩, call, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok raw =>
      obtain ⟨envMiddle, invMiddle, callbackGrowth, value, valueRead, accepted, validNext⟩ :=
        contract.refinement next accumulated {en := {before.en with t := terms}} (alloc.vec.Vec.len values)
          domain raw middle next' _ nextValid envEq
          (by simpa only [alloc.vec.Vec.len_val] using inputs.length_eq)
          (Terms.readingExtends_trans initialGrowth growth) hw' domainRead' call
      have middleClosed := contract.frame call (annotations.mono growth) domainRead' domainClosed callbackGrowth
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
            Terms.readingExtends_trans firstGrowth finalGrowth, middleClosed.mono finalGrowth,
            _, finalRead, Terms.instantiateMany_bvarBound_zero bounded closed⟩
      | some valueHandle =>
        cases value with
        | none => contradiction
        | some value =>
          obtain ⟨pushed, push, h⟩ := bind_eq_ok h
          have valuesRead : List.Forall₂ (ExprReads middle.en.t environment locals)
              pushed.val (accumulated ++ [value]) := by
            rw [Levels.vec_push_val push]
            exact List.rel_append (inputs.imp (fun _ _ r => r.mono firstGrowth)) (.cons valueRead .nil)
          have tailBound : B.bvarBound ≤ (accumulated ++ [value]).length := by
            simp only [List.length_append, List.length_singleton]
            omega
          have tailClosed : ∀ v ∈ accumulated ++ [value], v.bvarBound = 0 := by
            intro v member
            rcases List.mem_append.mp member with old | fresh
            · exact closed v old
            · have same := List.mem_singleton.mp fresh
              exact same ▸ contract.valueClosed accepted
          obtain ⟨envAfter, invAfter, tailGrowth, annotationsAfter, result, resultRead, resultClosed⟩ :=
            ih _ _ _ _ _ _ _ _ _ envMiddle validNext (Terms.readingExtends_trans initialGrowth firstGrowth)
              invMiddle (bodyRead.mono firstGrowth) valuesRead middleClosed tailBound tailClosed h
          exact ⟨envAfter, invAfter, Terms.readingExtends_trans firstGrowth tailGrowth,
            annotationsAfter, result, resultRead, resultClosed⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨_, growth, resultRead⟩ := Terms.subst_many_of_memo (values := values.deref) hw.terms hw.scopes.block hw.scopes.subst
      input inputs' substitution
    exact ⟨envEq, hw.subst_many (values := values.deref) input inputs' substitution, growth,
      annotations.mono growth, _, resultRead, Terms.instantiateMany_bvarBound_zero bounded closed⟩

/-- Opening a closed declared type with a closed-frame callback preserves closed annotations. The initial frame can be empty; its closure is then established by `FrameAnnotationsClosed.empty`. -/
theorem checker_telescope_annotations_closed {T : Type}
    {callback : core.ops.function.FnMut T (check.Checker × Usize × U32)
      ((core.result.Result (Option U32) error_ast.Error) × check.Checker)}
    {valid accept environment locals before next body out rest after source}
    (contract : ClosedTelescopeCallback callback valid accept before.en.t environment locals)
    (envEq : before.en.env = environment) (nextValid : valid next [])
    (hw : Terms.StoreInvariant before.en.t environment locals)
    (input : ExprReads before.en.t environment locals body source)
    (annotations : FrameAnnotationsClosed before.en.t environment locals before.en.locals.val)
    (closed : source.bvarBound = 0)
    (h : check.Checker.telescope callback before body next = ok (.Ok (out, rest), after)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment locals ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    FrameAnnotationsClosed after.en.t environment locals after.en.locals.val ∧
    ∃ result, ExprReads after.en.t environment locals rest result ∧ result.bvarBound = 0 := by
  exact checker_telescope_loop_annotations_closed callback valid accept environment locals contract
    before next _ body out rest after [] source envEq nextValid ⟨.refl _, .refl _, .refl _⟩ hw input
    (by simp [alloc.vec.Vec.new]) annotations (by simp [closed]) (by simp) h

end Kernel.Proof.Inductive
