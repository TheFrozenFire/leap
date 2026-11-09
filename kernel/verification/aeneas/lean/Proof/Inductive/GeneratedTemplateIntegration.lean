import Proof.Inductive.SubstitutionInvariant
import Proof.Inductive.TemplateClosure
import Proof.Inductive.TemplateBinderTyping
import Proof.Nbe.ClosedDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Executable single substitution by a closed argument preserves full body typing through SP's named interface. Its input declaration certificates are transported through the actual syntax extension; the output retains both storage invariants and the inferred-type comparison. -/
theorem checker_subst_full_body {W G Δ names} {before : check.Checker}
    {body argument result terms assignment bodyExpr argumentExpr captured argumentType value bodyType}
    (substitution : ∀ world, Needs.TypedTermSubstitution world)
    (successor : ∀ world, NatSuccSignature world)
    (recursors : ∀ world, RecursorRulesTyped world)
    (native : ∀ world, NativeStepsTyped world)
    (quotient : ∀ world, QuotSignatures world)
    (gate : Needs.NativeTermsFrame)
    (invariant : Inv W G Δ names before.en)
    (declarations : CheckedDeclarations W)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body bodyExpr)
    (input : ExprReads before.en.t before.en.env assignment argument argumentExpr)
    (closedArgument : argumentExpr.bvarBound = 0)
    (argumentChecked : InferD W Δ .full captured argument argumentType)
    (argumentEvaluated : EvalD W Δ captured argument value)
    (bodyChecked : InferD W Δ .full (captured.push value) body bodyType)
    (call : term.Terms.subst before.en.t body argument = ok (result, terms)) :
    let target := worldWithTerms W before.en terms
    TermsWorldExtends W target before.en.t terms before.en.env ∧
    Inv target G Δ names {before.en with t := terms} ∧
    Terms.StoreInvariant terms before.en.env assignment ∧
    ∃ resultType, InferD target Δ .full captured result resultType ∧ ConvD target Δ resultType bodyType := by
  obtain ⟨extension, valid, preserved, resultRead⟩ := checker_subst_inv gate invariant store source input call
  obtain ⟨nodes, _, universes⟩ := subst_prefix call
  have growth : ReadingExtends before.en.t terms before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, by rw [universes]; exact .refl _, .refl _⟩
  have worldGrowth : ReadingExtends W.terms (worldWithTerms W before.en terms).terms
      W.environment (worldWithTerms W before.en terms).environment := by
    simpa only [invariant.world.storage, invariant.world.environment, worldWithTerms] using growth
  have retained := declarations.replay worldGrowth rfl extension.toWorldExtends
  have inputWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment argument argumentExpr := by
    simpa only [worldWithTerms, ← invariant.world.environment] using input.mono growth
  have sourceWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment body bodyExpr := by
    simpa only [worldWithTerms, ← invariant.world.environment] using source.mono growth
  have targetWorld : ExprReads (worldWithTerms W before.en terms).terms
      (worldWithTerms W before.en terms).environment assignment result (bodyExpr.instantiate1 argumentExpr) := by
    rw [ConLeche.Expr.instantiate1Lift_eq_instantiate1
      (ConLeche.Expr.looseBVarsBounded_iff.mpr (by omega))] at resultRead
    simpa only [worldWithTerms, ← invariant.world.environment] using resultRead
  refine ⟨extension, valid, preserved, ?_⟩
  exact substitution _ valid.syntaxStored (retained.worldComplete valid.syntaxStored)
    retained.constructorTypesChecked retained.definitionBodiesChecked
      (successor _) (recursors _) (native _) (quotient _) Δ G names _ assignment captured body argument result
      bodyExpr argumentExpr argumentType value bodyType valid sourceWorld inputWorld targetWorld closedArgument
      (extension.toWorldExtends.derives (inv_closed invariant) argumentChecked)
      (extension.toWorldExtends.derives (inv_closed invariant) argumentEvaluated)
      (extension.toWorldExtends.derives (inv_closed invariant) bodyChecked)

/-- Successive actual lambda-closing calls, in their execution order. -/
inductive LambdaClosing : check.Checker → U32 → List (Slice U32) → U32 → check.Checker → Prop
  | nil {checker body} : LambdaClosing checker body [] body checker
  | cons {before middle after body partialBody closed vars rest} :
      check.Checker.bind before vars body true = ok (partialBody, middle) →
      LambdaClosing middle partialBody rest closed after →
      LambdaClosing before body (vars :: rest) closed after

/-- Groups close from the innermost group to the outermost group. -/
def closingBinders (groups : List (List Local)) : List Local := groups.reverse.flatten

private theorem closingBinders_cons (first : List Local) (rest : List (List Local)) :
    closingBinders (first :: rest) = closingBinders rest ++ first := by
  simp [closingBinders]

/-- A sequence of actual closing calls retains its exact combined telescope, source reading and complete term-store invariant through either binder implementation. -/
theorem LambdaClosing.reading {before after body closed groups binders assignment expression}
    (trace : LambdaClosing before body groups closed after)
    (sourceNames : Levels.NamesInjective before.en.env.name_keys)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body expression)
    (bounded : ∀ vars ∈ groups, vars.val.length ≤ U32.max)
    (readings : List.Forall₂
      (fun vars bs => List.Forall₂ (BinderReading before.en.t before.en.env assignment before.en.locals) vars.val bs)
      groups binders) :
    after = {en := {before.en with t := after.en.t}} ∧
    Terms.StoreInvariant after.en.t before.en.env assignment ∧
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    ExprReads after.en.t before.en.env assignment closed (bindLambda (closingBinders binders) expression) := by
  induction trace generalizing binders expression with
  | nil =>
    cases readings
    exact ⟨rfl, store, Terms.readingExtends_refl _ _, source⟩
  | @cons before middle after body partialBody closed vars rest call tail ih =>
    cases readings with
    | @cons _ bs _ remaining groupRead tailRead =>
      let types : Nat → ConLeche.Expr := fun index =>
        ((bs.find? (fun binder => binder.id == index)).map Local.type).getD (.sort .zero)
      have agreement : ∀ binder ∈ bs, types binder.id = binder.type := by
        intro binder member
        obtain ⟨handle, _, reading⟩ := forall₂_mem_right groupRead member
        obtain ⟨var, ty, val, identity, node, assigned, entry, typeRead⟩ := reading
        have all : ∀ other ∈ bs, other.id = binder.id → other.type = binder.type := by
          intro other belongs equal
          obtain ⟨otherHandle, _, otherRead⟩ := forall₂_mem_right groupRead belongs
          obtain ⟨otherVar, _, _, otherIdentity, _, otherAssigned, _⟩ := otherRead
          have varEq : otherVar = var := UScalar.eq_of_val_eq (otherIdentity.symm.trans (equal.trans identity))
          rw [varEq] at otherAssigned
          exact Option.some.inj (otherAssigned.symm.trans assigned)
        have present : (bs.find? (fun other => other.id == binder.id)).isSome = true :=
          List.find?_isSome.mpr ⟨binder, member, by simp⟩
        obtain ⟨selected, found⟩ := Option.isSome_iff_exists.mp present
        have selectedMember := List.mem_of_find?_eq_some found
        have selectedId : selected.id = binder.id := by simpa using List.find?_some found
        simp only [types, found, Option.map_some, Option.getD_some, all selected selectedMember selectedId]
      obtain ⟨shape, nextStore, growth, target⟩ := checker_bind_spec types sourceNames store source
        (bounded vars (by simp)) groupRead agreement call
      have environment : middle.en.env = before.en.env := by
        have equality := congrArg (fun checker : check.Checker => checker.en.env) shape
        exact equality
      have locals : middle.en.locals = before.en.locals := by
        have equality := congrArg (fun checker : check.Checker => checker.en.locals) shape
        exact equality
      have nextRead : List.Forall₂
          (fun vars bs => List.Forall₂ (BinderReading middle.en.t middle.en.env assignment middle.en.locals) vars.val bs)
          rest remaining := by
        rw [environment, locals]
        exact tailRead.imp fun _ _ reading => reading.imp fun _ _ binder => binder.mono growth
      have nextNames : Levels.NamesInjective middle.en.env.name_keys := by simpa only [environment] using sourceNames
      have nextStore' : Terms.StoreInvariant middle.en.t middle.en.env assignment := by simpa only [environment] using nextStore
      have nextSource : ExprReads middle.en.t middle.en.env assignment partialBody (bindLambda bs expression) := by
        simpa only [environment, ↓reduceIte] using target
      obtain ⟨finalShape, finalStore, finalGrowth, finalRead⟩ := ih nextNames nextStore' nextSource
        (by intro vars member; exact bounded vars (by simp [member])) nextRead
      have composed : after = {en := {before.en with t := after.en.t}} := by
        have equality := congrArg (fun checker : check.Checker =>
          ({en := {checker.en with t := after.en.t}} : check.Checker)) shape
        exact finalShape.trans equality
      refine ⟨composed, by simpa only [environment] using finalStore,
        Terms.readingExtends_trans growth (by simpa only [environment] using finalGrowth), ?_⟩
      simpa only [environment, closingBinders_cons, bindLambda, List.foldr_append] using finalRead

/-- The final invariant and SP's independent-ambient abstraction lemma type the entire executed binder sequence at once. Intermediate closing calls need no evaluator invariant or assumed typing certificate. -/
theorem LambdaClosing.template {W G Δ names before after body closed groups binders assignment expression bodyType parameters ambient}
    (trace : LambdaClosing before body groups closed after)
    (abstraction : Needs.TypedLocalAbstraction W)
    (invariant : Inv W G Δ names after.en)
    (complete : WorldComplete W)
    (sourceNames : Levels.NamesInjective before.en.env.name_keys)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (source : ExprReads before.en.t before.en.env assignment body expression)
    (bounded : ∀ vars ∈ groups, vars.val.length ≤ U32.max)
    (readings : List.Forall₂
      (fun vars bs => List.Forall₂ (BinderReading before.en.t before.en.env assignment before.en.locals) vars.val bs)
      groups binders)
    (distinct : (ambient ++ (closingBinders binders).map Local.id).Nodup)
    (independent : TemplateAmbientPrefix ambient (closingBinders binders))
    (ordered : ∀ index binder, (closingBinders binders)[index]? = some binder →
      LocalSupport (ambient ++ ((closingBinders binders).take index).map Local.id) binder.type)
    (annotations : ∀ binder ∈ closingBinders binders, CheckedTemplateBinder W Δ assignment binder)
    (supported : LocalSupport (ambient ++ (closingBinders binders).map Local.id) expression)
    (checked : InferD W Δ .full (.mk id []) body bodyType)
    (universes : Δ.params = parameters) : FullCheckTemplate W parameters closed := by
  obtain ⟨shape, _, growth, target⟩ := trace.reading sourceNames store source bounded readings
  have environment : after.en.env = before.en.env := by rw [shape]
  have sourceWorld : ExprReads W.terms W.environment assignment body expression := by
    simpa only [← environment, invariant.world.storage, invariant.world.environment] using source.mono growth
  have targetWorld : ExprReads W.terms W.environment assignment closed (bindLambda (closingBinders binders) expression) := by
    simpa only [← environment, invariant.world.storage, invariant.world.environment] using target
  exact fullCheckTemplate_of_typedLocalAbstraction abstraction invariant.syntaxStored
    complete invariant distinct independent ordered annotations
    supported sourceWorld targetWorld checked universes

/-- Actual rule construction closes fields, minors, motives and parameters in that order, after applying the selected minor to its fields and generated induction hypotheses. -/
theorem recursor_rule_closing {generator before after ctor fields recursive minor rule}
    (call : inductive.Recursors.rule generator before ctor fields recursive minor = ok (rule, after)) :
    ∃ iter checked hypotheses first firstTerms body bodyTerms,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter recursive = ok iter ∧
      inductive.Recursors.rule_loop generator iter before (alloc.vec.Vec.new U32) = ok (checked, hypotheses) ∧
      term.Terms.apps checked.en.t minor fields = ok (first, firstTerms) ∧
      term.Terms.apps firstTerms first hypotheses.deref = ok (body, bodyTerms) ∧
      LambdaClosing {en := {checked.en with t := bodyTerms}} body
        [fields, generator.minors, generator.motives, generator.params] rule.rhs after ∧
      rule.ctor = ctor ∧ rule.nfields = Slice.len fields := by
  unfold inductive.Recursors.rule at call
  obtain ⟨iter, iteration, call⟩ := bind_eq_ok call
  obtain ⟨⟨checked, hypotheses⟩, recursion, call⟩ := bind_eq_ok call
  obtain ⟨⟨first, firstTerms⟩, firstCall, call⟩ := bind_eq_ok call
  obtain ⟨⟨body, bodyTerms⟩, bodyCall, call⟩ := bind_eq_ok call
  obtain ⟨⟨fieldClosed, fieldChecker⟩, fieldCall, call⟩ := bind_eq_ok call
  obtain ⟨⟨minorClosed, minorChecker⟩, minorCall, call⟩ := bind_eq_ok call
  obtain ⟨⟨motiveClosed, motiveChecker⟩, motiveCall, call⟩ := bind_eq_ok call
  obtain ⟨⟨parameterClosed, parameterChecker⟩, parameterCall, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨iter, checked, hypotheses, first, firstTerms, body, bodyTerms,
    iteration, recursion, firstCall, bodyCall,
    .cons fieldCall (.cons minorCall (.cons motiveCall (.cons parameterCall .nil))), rfl, rfl⟩

end Kernel.Proof.Inductive
