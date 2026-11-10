import Proof.Inductive.CheckingCertificates

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The actual inference, declared-type evaluation and accepted comparison of a definition value establish its persistent typed certificate in the returned world. Every derivation uses the same final checking frame. -/
theorem definition_value_calls_certificate {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    {before inferred evaluated after : nbe.Engine}
    {value declaredType valueType declaredCode G Δ locals parameters expression}
    (inference : nbe.Engine.infer_term before true value = ok (.Ok valueType, inferred))
    (evaluation : nbe.Engine.eval_term inferred declaredType = ok (.Ok declaredCode, evaluated))
    (comparison : nbe.Engine.types_agree evaluated valueType declaredCode = ok (.Ok true, after))
    (inv : Inv W G Δ names before) (closed : W.Closed)
    (hw : Terms.TermsWF before.t before.env locals)
    (reading : ExprReads before.t before.env noLocals value expression)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT (.mk id []))
    (scopeValue : Needs.TermScoping W Δ value) (scopeType : Needs.TermScoping W Δ declaredType)
    (params : Δ.params = parameters) :
    CheckerPost W names G Δ before (.Ok (), after) locals
      (fun world _ _ _ _ => Nonempty (CheckedDefinitionValue world parameters value declaredType)) := by
  obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1, G1, Δ1, hg1, hf1, inv1, hx1, output⟩ :=
    checker_infer_term_terms (core W) inference inv hw root (by trivial) scopeValue.bound valueType rfl
  dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
  obtain ⟨x, readX, belowX, usableX, typedX⟩ := output
  have originX := hf1.usable (checker_term_origin inv value)
  have usableValue : G1.UsableVal Δ1 valueType := usableX _ originX
  have inferredType : InferD W1 Δ1 .full (.mk id []) value x :=
    wx1.toWorldExtends.derives closed (typedX.here inv1.current originX)
  have closed1 := wx1.closed closed hw1 inv1.world
  obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2, G2, Δ2, hg2, hf2, inv2, hx2, output⟩ :=
    checker_eval_term_terms (core W1) evaluation inv1 hw1 (root.mono hx1) (by trivial)
      (scopeType.transport wx1.toWorldExtends closed hf1).bound declaredCode rfl
  dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
  obtain ⟨y, readY, belowY, usableY, typedY⟩ := output
  have originY := hf2.usable (checker_term_origin inv1 declaredType)
  have usableDeclared : G2.UsableVal Δ2 declaredCode := usableY _ originY
  have usableValue2 : G2.UsableVal Δ2 valueType := by
    obtain ⟨node, stored⟩ : ∃ node, (Rd.ofEngine names inferred).slotVal valueType = some node := by
      cases readX <;> exact ⟨_, by assumption⟩
    unfold Ghost.UsableVal
    rw [hg2.vals valueType node stored]
    exact hf2.usable usableValue
  have evaluationType : EvalD W2 Δ2 (.mk id []) declaredType y :=
    wx2.toWorldExtends.derives closed1 (typedY.here inv2.current originY)
  have inferredType2 : InferD W2 Δ2 .full (.mk id []) value x :=
    wx2.toWorldExtends.derives closed1 (inferredType.locals_mono hf2.extends_)
  have closed2 := wx2.closed closed1 hw2 inv2.world
  have belowX2 : x.Below Δ2.depth := by rw [hf2.depth]; exact belowX _ (by trivial)
  have belowY2 : y.Below Δ2.depth := belowY _ (by trivial)
  unfold nbe.Engine.types_agree at comparison
  obtain ⟨⟨verdict, compared⟩, convert, comparison⟩ := bind_eq_ok comparison
  obtain ⟨W3, wx3, env3, locals3, nodes3, levels3, carry3, hw3, G3, Δ3, hg3, hf3, inv3, hx3, converted⟩ :=
    Needs.TermsEnginePost.of_verdict inv2 hw2
      (Needs.conv_types (core W2) evaluated valueType declaredCode _ convert G2 Δ2 x y inv2
        (readX.mono hx2) readY belowX2 belowY2 usableValue2 usableDeclared) comparison true rfl
  dsimp only at wx3 env3 locals3 nodes3 levels3 hw3
  have wx2' : TermsWorldExtends W1 W2 inferred.t evaluated.t before.env := by simpa only [env1] using wx2
  have growth2 : ReadingExtends inferred.t evaluated.t before.env before.env :=
    ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, .refl _⟩
  have both := wx1.trans wx2' nodes1 levels1 growth2
  have wx3' : TermsWorldExtends W2 W3 evaluated.t after.t before.env := by simpa only [env2, env1] using wx3
  have growth3 : ReadingExtends evaluated.t after.t before.env before.env :=
    ⟨arenaExtends_of_prefix nodes3, arenaExtends_of_prefix levels3, .refl _⟩
  have finalGrowth : ReadingExtends before.t after.t before.env after.env :=
    ⟨arenaExtends_of_prefix ((nodes1.trans nodes2).trans nodes3),
      arenaExtends_of_prefix ((levels1.trans levels2).trans levels3),
      by rw [env3, env2, env1]; exact .refl _⟩
  have checked : DefinitionValueCheck W3 parameters value declaredType := by
    refine ⟨Δ3, x, y, ((hf3.extends_.params.trans hf2.extends_.params).trans hf1.extends_.params).trans params,
      wx3.toWorldExtends.derives closed2 (inferredType2.locals_mono hf3.extends_),
      wx3.toWorldExtends.derives closed2 (evaluationType.locals_mono hf3.extends_), ?_⟩
    exact ((converted rfl).here inv3.current
      (hf3.usable (LocalOrigin.join_allows usableValue2 usableDeclared))).imp
        (wx3.toWorldExtends.derives closed2) (wx3.toWorldExtends.derives closed2)
  intro result positive
  cases positive
  exact ⟨W3, both.trans wx3' (nodes1.trans nodes2) (levels1.trans levels2) growth3,
    env3.trans (env2.trans env1), locals3.trans (locals2.trans locals1), (nodes1.trans nodes2).trans nodes3,
    (levels1.trans levels2).trans levels3, (carry1.trans carry2 locals1).trans carry3 (locals2.trans locals1), hw3,
    G3, Δ3, (hg1.trans hg2 hx1).trans hg3 (hx1.trans hx2), (hf1.trans hf2).trans hf3, inv3,
    (hx1.trans hx2).trans hx3, ⟨checkedDefinitionValue_of_inv inv3 (reading.mono finalGrowth) checked⟩⟩

/-- Accepted definition checking supplies its exact value certificate, including the conversion to the declared type, from the initial engine invariant and closed source readings. -/
theorem check_typed_value_certificate {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    {before after declaration value G Δ locals parameters expression typeExpression}
    (accepted : check.check_typed before declaration (some value) false = ok (.Ok (), after))
    (inv : Inv W G Δ names before) (closed : W.Closed)
    (hw : Terms.TermsWF before.t before.env locals)
    (reading : ExprReads before.t before.env noLocals value expression)
    (typeReading : ExprReads before.t before.env noLocals declaration.ty typeExpression)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT (.mk id []))
    (params : Δ.params = parameters) :
    CheckerPost W names G Δ before (.Ok (), after) locals
      (fun world _ _ _ _ => Nonempty (CheckedDefinitionValue world parameters value declaration.ty)) := by
  obtain ⟨start, inferred, evaluated, valueType, declaredCode, inference, evaluation, comparison,
    type, typed, level, typeInference, sortInference⟩ := check_typed_value_checked accepted
  have scopeType : Needs.TermScoping W Δ declaration.ty :=
    Needs.TermScoping.of_read (fun _ _ stored => inv.worldNode stored)
      (by intro index type impossible; cases impossible) typeReading
  have scopeValue : Needs.TermScoping W Δ value :=
    Needs.TermScoping.of_read (fun _ _ stored => inv.worldNode stored)
      (by intro index type impossible; cases impossible) reading
  obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1, G1, Δ1, hg1, hf1, inv1, hx1, output⟩ :=
    checker_infer_term_terms (core W) typeInference inv hw root (by trivial) scopeType.bound type rfl
  dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
  obtain ⟨code, codeRead, codeBelow, codeUsable, typing⟩ := output
  have origin := hf1.usable (checker_term_origin inv declaration.ty)
  have usable : G1.UsableVal Δ1 type := codeUsable _ origin
  have closed1 := wx1.closed closed hw1 inv1.world
  unfold nbe.Engine.level_of_sort at sortInference
  obtain ⟨⟨verdict, sorted⟩, sortCall, sortInference⟩ := bind_eq_ok sortInference
  obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2, G2, Δ2, hg2, hf2, inv2, hx2, sortedCode⟩ :=
    Needs.TermsEnginePost.of_verdict inv1 hw1
      (Needs.sort_level (core W1) typed type _ sortCall G1 Δ1 code inv1 codeRead
        (codeBelow _ (by trivial)) usable) sortInference level rfl
  dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
  have wx2' : TermsWorldExtends W1 W2 typed.t start.t before.env := by simpa only [env1] using wx2
  have growth2 : ReadingExtends typed.t start.t before.env before.env :=
    ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, .refl _⟩
  have both := wx1.trans wx2' nodes1 levels1 growth2
  have prefixGrowth : ReadingExtends before.t start.t before.env start.env :=
    ⟨arenaExtends_of_prefix (nodes1.trans nodes2), arenaExtends_of_prefix (levels1.trans levels2),
      by rw [env2, env1]; exact .refl _⟩
  have closed2 := wx2.closed closed1 hw2 inv2.world
  obtain ⟨W3, wx3, env3, locals3, nodes3, levels3, carry3, hw3, G3, Δ3, hg3, hf3, inv3, hx3, certificate⟩ :=
    definition_value_calls_certificate core inference evaluation comparison inv2 closed2 hw2
      (reading.mono prefixGrowth) ((root.mono hx1.toStoreExtends).mono hx2.toStoreExtends)
      (scopeValue.transport both.toWorldExtends closed (hf1.trans hf2))
      (scopeType.transport both.toWorldExtends closed (hf1.trans hf2))
      ((hf2.extends_.params.trans hf1.extends_.params).trans params) () rfl
  dsimp only at wx3 env3 locals3 nodes3 levels3 hw3
  have wx3' : TermsWorldExtends W2 W3 start.t after.t before.env := by simpa only [env2, env1] using wx3
  have growth3 : ReadingExtends start.t after.t before.env before.env :=
    ⟨arenaExtends_of_prefix nodes3, arenaExtends_of_prefix levels3, .refl _⟩
  intro result positive
  cases positive
  exact ⟨W3, both.trans wx3' (nodes1.trans nodes2) (levels1.trans levels2) growth3,
    env3.trans (env2.trans env1), locals3.trans (locals2.trans locals1), (nodes1.trans nodes2).trans nodes3,
    (levels1.trans levels2).trans levels3, (carry1.trans carry2 locals1).trans carry3 (locals2.trans locals1), hw3,
    G3, Δ3, (hg1.trans hg2 hx1).trans hg3 (hx1.trans hx2), (hf1.trans hf2).trans hf3, inv3,
    (hx1.trans hx2).trans hx3, certificate⟩

end Kernel.Proof.Inductive
