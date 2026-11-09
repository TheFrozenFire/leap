import Proof.Nbe.RecursorRuleTyping
import Proof.Nbe.NativeStepsTyped
import Proof.Nbe.QuotSignatures
import Proof.Nbe.ReductionReads

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Every supplied continuation of a literal's weak-head reduction stays on its exposure path. -/
theorem StringExposurePrefix.whnf {W frame source result}
    (exposure : StringExposurePrefix W frame source) (reduced : WhnfD W frame source result) :
    StringExposurePrefix W frame result := by
  obtain ⟨literal, expansion, expanded, path⟩ := exposure
  exact ⟨literal, expansion, expanded, path.trans reduced⟩

/-- The native and quotient reductions whose typing comes from the validated signatures. The native case retains its actual arithmetic witnesses, so a delta step at the same definition is not treated as a native firing. -/
inductive PrimitiveStep (W : World) (frame : Ctx) : CVal → CVal → Prop
  | native {handle levels left right operation x y result} :
      W.ClassIs handle .Definition → W.natOp handle = some operation → W.authorized handle →
      Derives W frame (.asNat left x) → Derives W frame (.asNat right y) →
      NativeResult W operation x y result →
      PrimitiveStep W frame
        (.neutral (.const handle levels .Definition) [.app left, .app right]) result
  | quotient {handle levels tag eliminations result} :
      (tag = .QuotLift ∨ tag = .QuotInd) →
      Derives W frame (.step (.neutral (.const handle levels tag) eliminations) result) →
      PrimitiveStep W frame (.neutral (.const handle levels tag) eliminations) result

/-- Primitive-step evidence retains the actual reduction derivation. -/
theorem PrimitiveStep.derives {W frame source result}
    (step : PrimitiveStep W frame source result) : Derives W frame (.step source result) := by
  cases step with
  | native tag operation authorized left right result =>
    exact .stepNative tag operation authorized left right result
  | quotient _ reduction => exact reduction

/-- The validated signature contracts discharge their exact executable reduction cases in full value-type preservation. -/
theorem PrimitiveStep.typed {W frame source result expected}
    (step : PrimitiveStep W frame source result)
    (native : NativeStepsTyped W) (quotient : QuotSignatures W)
    (exposure : StringExposurePrefix W frame source)
    (typed : VTypeD W frame .full source expected) :
    FullValueTypeAgreement W frame result expected := by
  cases step with
  | native tag operation authorized left right result =>
    exact native _ _ _ _ _ _ _ _ _ _ exposure tag operation authorized left right result typed
  | quotient tag reduction => exact quotient.steps _ _ _ _ _ _ _ exposure tag reduction typed

/-- The rule selected by an actual iota step retains IND3's original checking source, replacement link and current-world formal application certificate. -/
theorem Derives.recursor_rule_certificate {W frame handle levels eliminations result}
    (typed : RecursorRulesTyped W)
    (reduced : Derives W frame
      (.step (.neutral (.const handle levels .Recursor) eliminations) result)) :
    ∃ declaration np ni nm minors rules k parent rule,
      W.decl handle = some declaration ∧
      declaration.kind = .Recursor np ni nm minors rules k parent ∧
      rules.val.find? (·.ctor = rule.ctor) = some rule ∧
      Nonempty (CheckedRuleTyping W handle declaration rule) := by
  cases reduced with
  | stepIota declared kind arity major kCheck eta exposed literal arguments selected
      constructor constructorKind fields count check evaluated applied rest =>
    have member := List.mem_of_find?_eq_some selected
    have ctor := List.find?_some selected
    simp only [decide_eq_true_eq] at ctor
    refine ⟨_, _, _, _, _, _, _, _, _, declared, kind, ?_,
      typed _ _ _ _ _ _ _ _ _ _ declared kind member⟩
    simpa only [ctor] using selected
  | stepQuot tag => rcases tag with impossible | impossible <;> cases impossible

end Kernel.Proof.Nbe
