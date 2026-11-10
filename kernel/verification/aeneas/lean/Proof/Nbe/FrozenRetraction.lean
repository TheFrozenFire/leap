import Proof.Nbe.FrozenJudgments
import Proof.Nbe.FrozenStatic

open Aeneas Aeneas.Std Result Kernel.Proof.Spec
namespace Kernel.Proof.Nbe

private theorem frozen_neutral {W h es}
    (head : CHead.Frozen W h) (spine : CElim.FrozenAll W es) :
    CVal.Frozen W (.neutral h es) := .neutral head spine

private theorem frozen_source_lam {W e d b σ σ'}
    (inputs : FrozenTerm W e ∧ CEnv.FrozenOn W σ e)
    (node : W.node e = some (.Lam d b)) (agreement : Agree W e σ σ') :
    (CVal.lam d σ' b).Frozen W := by
  have cells := inputs.2.agree agreement
  exact .lam (inputs.1.child node (by simp [nodeChildren]))
    (inputs.1.child node (by simp [nodeChildren]))
    (fun i a occurrence found => cells i a (occurrence.elim (.lamD node) (.lamB node)) found)

syntax "frozen_inputs" : tactic
macro_rules
| `(tactic| frozen_inputs) => `(tactic|
  ((try dsimp only [Form.FrozenInputs, Form.FrozenOutputs]) <;>
   first
   | assumption
   | exact True.intro
   | exact CEnv.frozen_root _ _ _ _
   | exact CVal.Frozen.sort
   | exact CVal.Frozen.nat
   | exact CVal.Frozen.unused
   | (apply CVal.Frozen.str; frozen_inputs)
   | (apply CVal.Frozen.rigidVar; frozen_inputs)
   | exact CHead.Frozen.const
   | (apply CHead.Frozen.rigid; frozen_inputs)
   | exact frozenArgs_nil _
   | exact frozenElims_nil _
   | (with_reducible apply frozenArgs_cons.mpr; apply And.intro <;> frozen_inputs)
   | (with_reducible apply frozenArgs_append.mpr; apply And.intro <;> frozen_inputs)
   | (with_reducible apply frozenElims_app.mpr; apply And.intro <;> frozen_inputs)
   | (with_reducible apply frozenElims_proj.mpr; frozen_inputs)
   | (with_reducible apply frozenElims_append.mpr; apply And.intro <;> frozen_inputs)
   | (with_reducible apply FrozenArgs.take; frozen_inputs)
   | (with_reducible apply FrozenArgs.drop; frozen_inputs)
   | (with_reducible apply FrozenArgs.appElims; frozen_inputs)
   | (with_reducible apply CElim.FrozenAll.leadingRest; frozen_inputs)
   | (apply CVal.Frozen.neutral_app <;> frozen_inputs)
   | (apply CVal.Frozen.neutral_proj <;> frozen_inputs)
   | (apply CVal.Frozen.snocApp <;> frozen_inputs)
   | (apply CVal.Frozen.snocProj <;> frozen_inputs)
   | (apply CVal.Frozen.to_lamType <;> frozen_inputs)
   | (apply frozen_neutral <;> frozen_inputs)
   | (apply And.intro <;> frozen_inputs)
   | solve_by_elim (maxDepth := 7) (newGoals := .nonDependentOnly) (exfalso := false)
       (intro := false) (symm := false) (transparency := .reducible) only [*, CVal.Frozen.rigidVar]
))

open Lean Elab Tactic Meta in
private def evalFrozenTactic (stx : Syntax) : TacticM Unit := do
  let goal ← getMainGoal
  Term.withoutErrToSorry <| withoutRecover <| evalTactic stx
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasSorry then throwError "frozen proof-search introduced a recovered proof hole"

open Lean Elab Tactic Meta in
/-- Replay recursive premises whose observed source inputs have already been established. -/
elab "frozen_ihs " source:term : tactic => do
  let originalTag ← getMainTag
  let mut processed : Std.HashSet FVarId := {}
  let mut inverted : Std.HashSet FVarId := {}
  let mut progress := true
  while progress do
    if (← getGoals).isEmpty then return
    progress := false
    let (nextProcessed, nextInverted, advanced) ← withMainContext do
     let mut processed := processed
     let mut inverted := inverted
     let mut progress := false
     for d in (← getLCtx) do
       if d.isImplementationDetail then continue
       let rawType ← instantiateMVars d.type
       let type ← if rawType.getAppFn.isConstOf ``Form.FrozenOutputs then whnf rawType else pure rawType
       let h ← Term.exprToSyntax d.toExpr
       if !inverted.contains d.fvarId then
         if type.isAppOfArity ``And 2 then
           evalFrozenTactic (← `(tactic| have _frozenLeft := And.left $h; have _frozenRight := And.right $h))
           inverted := inverted.insert d.fvarId
           progress := true
         else if type.getAppFn.isConstOf ``CVal.Frozen then
           let value := type.getAppArgs.back!
           if value.getAppFn.isConstOf ``CVal.neutral then
             evalFrozenTactic (← `(tactic| have _frozenHead := CVal.Frozen.head $h; have _frozenSpine := CVal.Frozen.spine $h; have _frozenLeading := CElim.FrozenAll.leadingArgs (CVal.Frozen.spine $h)))
             inverted := inverted.insert d.fvarId
             progress := true
           else if value.getAppFn.isConstOf ``CVal.str then
             evalFrozenTactic (← `(tactic| have _frozenString := CVal.Frozen.string_term $h))
             inverted := inverted.insert d.fvarId
             progress := true
           else if value.getAppFn.isConstOf ``CVal.lam then
             evalFrozenTactic (← `(tactic| have _frozenDomain := CVal.Frozen.lam_domain $h; have _frozenBody := (CVal.Frozen.lam_body $h CVal.Frozen.unused).1; have _frozenBodyEnv := fun a (ha : CVal.Frozen $source a) => (CVal.Frozen.lam_body $h ha).2))
             inverted := inverted.insert d.fvarId
             progress := true
           else if value.getAppFn.isConstOf ``CVal.pi then
             evalFrozenTactic (← `(tactic| have _frozenDomain := CVal.Frozen.pi_domain $h; have _frozenBody := (CVal.Frozen.pi_body $h CVal.Frozen.unused).1; have _frozenBodyEnv := fun a (ha : CVal.Frozen $source a) => (CVal.Frozen.pi_body $h ha).2))
             inverted := inverted.insert d.fvarId
             progress := true
           else if value.getAppFn.isConstOf ``CVal.lamType then
             evalFrozenTactic (← `(tactic| have _frozenDomain := CVal.Frozen.lamType_domain $h; have _frozenBody := (CVal.Frozen.lamType_body $h CVal.Frozen.unused).1; have _frozenBodyEnv := fun a (ha : CVal.Frozen $source a) => (CVal.Frozen.lamType_body $h ha).2))
             inverted := inverted.insert d.fvarId
             progress := true
         else if type.getAppFn.isConstOf ``CHead.Frozen then
           let head := type.getAppArgs.back!
           if head.getAppFn.isConstOf ``CHead.rigid then
             evalFrozenTactic (← `(tactic| have _frozenType := CHead.Frozen.rigid_type $h))
             inverted := inverted.insert d.fvarId
             progress := true
         else if type.getAppFn.isConstOf ``FrozenArgs || type.getAppFn.isConstOf ``CElim.FrozenAll then
           let args := type.getAppArgs.back!
           let isArgs := type.getAppFn.isConstOf ``FrozenArgs
           let rule := if args.getAppFn.isConstOf ``List.cons then
               if isArgs then ``frozenArgs_cons else
                 if args.getAppArgs[1]!.getAppFn.isConstOf ``CElim.app then ``frozenElims_app else ``frozenElims_proj
             else if args.getAppFn.isConstOf ``HAppend.hAppend || args.getAppFn.isConstOf ``List.append then
               if isArgs then ``frozenArgs_append else ``frozenElims_append
             else Name.anonymous
           if rule != Name.anonymous then
             evalFrozenTactic (← `(tactic| have _frozenParts := $(mkIdent rule) |>.mp $h))
             inverted := inverted.insert d.fvarId
             progress := true
         else if type.isAppOfArity ``Eq 3 && type.getAppArgs[1]!.getAppFn.isConstOf ``appArgs then
           let saved ← saveState
           try
             withSuppressedMessages <| Term.withoutErrToSorry <| withoutRecover <| evalFrozenTactic (← `(tactic| have _frozenAppArgs := CElim.FrozenAll.appArgs (W := $source) (by frozen_inputs) $h))
             inverted := inverted.insert d.fvarId
             progress := true
           catch _ => saved.restore
         else if type.getAppFn.isConstOf ``World.Named then
           evalFrozenTactic (← `(tactic| have _frozenNamed := World.Named.frozen_in $h $source))
           inverted := inverted.insert d.fvarId
           progress := true
       if !inverted.contains d.fvarId then
         let rules := if type.getAppFn.isConstOf ``NativeResult then [``NativeResult.frozen_in]
           else if type.getAppFn.isConstOf ``NatCtor then [``NatCtor.frozen_in]
           else if type.isAppOfArity ``Eq 3 then [``FrozenArgs.get, ``CElim.FrozenAll.get, ``WorldExtends.pred_frozen]
           else []
         for rule in rules do
           let saved ← saveState
           try
             let growth := mkIdent `growth
             let tactic ← if rule == ``WorldExtends.pred_frozen then
               `(tactic| have _frozenLookup := $(mkIdent rule) $growth (by frozen_inputs) $h)
             else if rule == ``NativeResult.frozen_in || rule == ``NatCtor.frozen_in then
               `(tactic| have _frozenLookup := $(mkIdent rule) $h $source)
             else
               `(tactic| have _frozenLookup := $(mkIdent rule) (W := $source) (by assumption) $h)
             withSuppressedMessages <| evalFrozenTactic tactic
             inverted := inverted.insert d.fvarId
             progress := true
             break
           catch _ => saved.restore
       if type.isForall && type.bindingBody!.getAppFn.isConstOf ``Form.FrozenRetraction && !processed.contains d.fvarId then
         let saved ← saveState
         try
           withSuppressedMessages <| Term.withoutErrToSorry <| withoutRecover <| evalFrozenTactic (← `(tactic| have _frozenConditional := $h (by assumption)))
           processed := processed.insert d.fvarId
           progress := true
         catch _ => saved.restore
       if type.getAppFn.isConstOf ``Form.FrozenRetraction && !processed.contains d.fvarId then
         let saved ← saveState
         try
           withSuppressedMessages <| Term.withoutErrToSorry <| withoutRecover <| evalFrozenTactic (← `(tactic| obtain ⟨_frozenResult, _sourceResult⟩ := $h (by frozen_inputs); dsimp only [Form.FrozenOutputs] at _frozenResult))
           processed := processed.insert d.fvarId
           progress := true
         catch _ => saved.restore
     return (processed, inverted, progress)
    processed := nextProcessed
    inverted := nextInverted
    progress := advanced
  unless (← getGoals).isEmpty do (← getMainGoal).setTag originalTag

open Lean Elab Tactic Meta in
elab "frozen_finish" : tactic => withMainContext do
  let tag := (← getMainTag).eraseMacroScopes
  let some last := tag.components.getLast? | throwError "untagged"
  let ctor := ``Derives ++ last
  let growth := mkIdent `growth
  let declarations := mkIdent `declarations
  let matching := mkIdent `matching
  let closed := mkIdent `closed
  let authorization := mkIdent `authorization
  let source := mkIdent `W
  let caseName := last.toString
  let comparisonDirection : Name → TacticM (TSyntax `term) := fun wanted => do
    for declaration in (← getLCtx) do
      if declaration.userName.eraseMacroScopes == wanted then
        return ← Term.exprToSyntax declaration.toExpr
    throwError "missing comparison direction {wanted}"
  let application ← if ["convLam", "congLam", "congPi"].contains caseName then
      `(term| $(mkIdent ctor) (dirD := $(← comparisonDirection `dirD)) (dirB := $(← comparisonDirection `dirB)))
    else if ["convEta", "convEtaR"].contains caseName then
      `(term| $(mkIdent ctor) (dirD := $(← comparisonDirection `dirD)) (dirT := $(← comparisonDirection `dirT)) (dirB := $(← comparisonDirection `dirB)))
    else if ["stringFull", "kCtor", "convArgsCons", "bodiesTyped", "etaConv", "etaConvCons"].contains caseName then
      `(term| $(mkIdent ctor) (dir := $(← comparisonDirection `dir)))
    else `(term| $(mkIdent ctor))
  withSuppressedMessages <| Term.withoutErrToSorry <| withoutRecover <| evalFrozenTactic (← `(tactic| (     refine ⟨by frozen_inputs, ?_⟩; apply $application <;> first       | assumption       | exact WorldExtends.classFits_source $declarations ‹_›       | exact WorldExtends.classIs_source $declarations ‹_›       | (rw [← ($growth).known]; exact WorldExtends.known_source $declarations ‹_›)       | exact WorldExtends.named_source $declarations ‹_›       | exact ($growth).natCtor_source $declarations ‹_›       | exact ($growth).nativeResult_source $declarations ‹_›       | exact WorldExtends.nonrecStructure_source $declarations ‹_›       | exact WorldExtends.projStuck_source $declarations ‹_›       | exact ($growth).agree_source ‹_›       | exact ($growth).sameClosure_source ‹_› ‹_›       | exact ($growth).piUses_source $closed ‹_› ‹_›       | exact ($growth).piAvoids_source $closed ‹_› ‹_›       | exact ($matching).absentArg_source $closed $growth $declarations ‹_›       | exact $authorization _ ‹_›       | (solve | apply ($growth).node_source <;> first | exact FrozenTerm.present ‹_› | assumption) | exact ($growth).args_source (FrozenTerm.const_levels ‹_› ‹_›) ‹_› | (rw [← $declarations]; assumption) | (rw [← ($growth).known]; assumption) | (rw [($growth).natOp _ (WorldExtends.classIs_source $declarations ‹_›)] at *; assumption) | (rw [← ($growth).natPred_eq]; assumption) | (unfold NatZero; rw [← ($growth).known]; assumption) | (unfold SuccLit at *; rw [← ($growth).known]; assumption) | (intro _frozenCondition; frozen_ihs $source; assumption))))

open Lean Elab Tactic Meta in
elab "frozen_prepare" : tactic => do
  let tag := (← getMainTag).eraseMacroScopes
  let some last := tag.components.getLast? | return
  let caseName := last.toString
  let leaves := ["bound", "free", "sort", "const", "nat", "str", "inferBound", "inferFree", "inferSort", "inferConst", "inferNat", "inferStr"]
  let apps := ["app", "appIOUses", "appIOAvoids", "appFullUses", "appFullAvoids"]
  let lams := ["lam", "lamIO", "lamFull"]
  let pis := ["pi", "inferPi"]
  let lets := ["letE", "letIO", "letFull"]
  let projs := ["proj", "inferProj"]
  if !(leaves ++ apps ++ lams ++ pis ++ lets ++ projs).contains caseName then return
  let node := mkIdent `sourceNode
  let growth := mkIdent `growth
  let inputs := mkIdent `inputs
  evalFrozenTactic (← `(tactic| have $node := ($growth).node_source ($inputs).1.present (by assumption)))
  let helper := if apps.contains caseName then ``frozen_app_inputs
    else if lams.contains caseName then ``frozen_lam_inputs
    else if pis.contains caseName then ``frozen_pi_inputs
    else if lets.contains caseName then ``frozen_let_inputs
    else if projs.contains caseName then ``frozen_proj_inputs
    else Name.anonymous
  if helper != Name.anonymous then
    evalFrozenTactic (← `(tactic| have syntaxInputs := $(mkIdent helper) $inputs $node))

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

mutual

/-- A tag variant of a frozen value is frozen: variation keeps the rigid heads'
types, the terms and the shape, and varies captured cells and spine arguments
cell by cell. -/
theorem CVal.Frozen.tagVariant {W : World} {fits : U32 → nbe.Class → Prop} :
    ∀ {c c' : CVal}, CVal.Frozen W c → TagVariant fits c c' → CVal.Frozen W c'
  | _, _, .neutral hh hes, hv => by
    cases hv with
    | neutral hh' hs =>
      refine .neutral (CHead.Frozen.tagVariant hh hh') fun a' ha' => ?_
      obtain ⟨a, ha, hva⟩ := CElim.TagVariants.app_rev hs a' ha'
      exact CVal.Frozen.tagVariant (hes a ha) hva
  | _, _, .lam hd hb hc, hv => by
    cases hv with
    | lam hσ =>
      refine .lam hd hb fun i a' hm ha' => ?_
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact CVal.Frozen.tagVariant (hc i a hm ha) hva
  | _, _, .pi hd hb hc, hv => by
    cases hv with
    | pi hσ =>
      refine .pi hd hb fun i a' hm ha' => ?_
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact CVal.Frozen.tagVariant (hc i a hm ha) hva
  | _, _, .lamType hd hb hc, hv => by
    cases hv with
    | lamType hd' hσ =>
      refine .lamType (CVal.Frozen.tagVariant hd hd') hb fun i a' hm ha' => ?_
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact CVal.Frozen.tagVariant (hc i a hm ha) hva
  | _, _, .sort, hv => by cases hv; exact .sort
  | _, _, .nat, hv => by cases hv; exact .nat
  | _, _, .str he, hv => by cases hv; exact .str he
  | _, _, .unused, hv => by cases hv; exact .unused

theorem CHead.Frozen.tagVariant {W : World} {fits : U32 → nbe.Class → Prop} :
    ∀ {h h' : CHead}, CHead.Frozen W h → CHead.TagVariant fits h h' → CHead.Frozen W h'
  | _, _, .rigid hty, hh => by cases hh; exact .rigid hty
  | _, _, .const, hh => by cases hh; exact .const

end

/-- Supported declaration computations restrict to their stored baseline syntax across scratch rewind. -/
theorem Derives.frozen_retraction {W W' names engine frame form}
    (matching : StructuralWorldMatches W names engine) (stored : W.SyntaxStored)
    (closed : W.Closed) (growth : WorldExtends W W') (declarations : W'.decl = W.decl)
    (authorization : ∀ n, W'.authorized n → W.authorized n)
    (h : Derives W' frame form) : form.FrozenRetraction W frame := by
  induction h <;> intro inputs
  all_goals dsimp only [Form.FrozenInputs] at inputs
  all_goals
    frozen_prepare
  case bound =>
    exact ⟨inputs.2 _ _ (.bound sourceNode) ‹_›, .bound sourceNode ‹_›⟩
  case free => exact False.elim (inputs.1.not_free sourceNode)
  case sort =>
    subst_vars
    exact ⟨.sort, .sort sourceNode (growth.level_source (inputs.1.sort_level sourceNode) ‹_›) rfl⟩
  case const =>
    subst_vars
    exact ⟨CVal.frozen_const _ _ _ _, .const sourceNode
      (growth.args_source (inputs.1.const_levels sourceNode) ‹_›)
      (WorldExtends.classFits_source declarations ‹_›) rfl⟩
  case vtypeVariant variant _ ih =>
    have variant := TagRel.mono (fun _ _ fits => WorldExtends.classFits_source declarations fits) variant
    obtain ⟨output, derived⟩ := ih (CVal.Frozen.tagVariant inputs variant)
    exact ⟨output, .vtypeVariant variant derived⟩
  case convPi Δ x y dx dy k bx by' dirD dirB hx hy domx domy comparisonD comparisonD'
      fx fy fdx fdy instx insty comparisonB comparisonB' ihdx ihdy ihD ihD' ihx ihy ihB ihB' =>
    frozen_ihs W
    refine ⟨by frozen_inputs, .convPi (dirD := dirD) (dirB := dirB) hx hy
      (by assumption) (by assumption) ?_ ?_ fx fy fdx fdy (by assumption) (by assumption) ?_ ?_⟩
    · intro selected
      exact (ihD selected ⟨by frozen_inputs, by frozen_inputs⟩).2
    · intro selected
      exact (ihD' selected ⟨by frozen_inputs, by frozen_inputs⟩).2
    · intro selected
      exact (ihB selected ⟨by frozen_inputs, by frozen_inputs⟩).2
    · intro selected
      exact (ihB' selected ⟨by frozen_inputs, by frozen_inputs⟩).2
  case nat => exact ⟨.nat, .nat sourceNode ‹_›⟩
  case str => exact ⟨.str inputs.1, .str sourceNode⟩
  case lam =>
    have agreement := growth.agree_source ‹_›
    have cells := inputs.2.agree agreement
    exact ⟨.lam (inputs.1.child sourceNode (by simp [nodeChildren]))
      (inputs.1.child sourceNode (by simp [nodeChildren]))
      (fun i a occurrence cell => cells i a (occurrence.elim (.lamD sourceNode) (.lamB sourceNode)) cell),
      .lam sourceNode agreement⟩
  case pi =>
    have agreement := growth.agree_source ‹_›
    have cells := inputs.2.agree agreement
    exact ⟨.pi (inputs.1.child sourceNode (by simp [nodeChildren]))
      (inputs.1.child sourceNode (by simp [nodeChildren]))
      (fun i a occurrence cell => cells i a (occurrence.elim (.piD sourceNode) (.piB sourceNode)) cell),
      .pi sourceNode agreement⟩
  case stepLocal => cases inputs.head
  case headLoc => cases inputs
  case inferBound =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).setTag `inferBound
    have value := inputs.2 _ _ (.bound sourceNode) ‹_›
    frozen_ihs W
    frozen_finish
  case inferFree => exact False.elim (inputs.1.not_free sourceNode)
  case inferSort =>
    subst_vars
    exact ⟨.sort, .inferSort sourceNode (growth.level_source (inputs.1.sort_level sourceNode) ‹_›) ‹_› rfl⟩
  case constType =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).setTag `constType
    have term := (matching.frozen_declaration stored (by rw [← declarations]; assumption)).1
    frozen_ihs W
    frozen_finish
  case stepDelta =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).setTag `stepDelta
    have term := matching.frozen_definition stored ‹_› (by rw [← declarations]; assumption)
    frozen_ihs W
    frozen_finish
  case stepIota =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).setTag `stepIota
    have term := matching.frozen_recursor_rule stored ‹_› (by rw [← declarations]; assumption) (by assumption)
    frozen_ihs W
    frozen_finish
  case lamIO =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).setTag `lamIO
    have lamFrozen := frozen_source_lam inputs sourceNode (growth.agree_source ‹_›)
    frozen_ihs W
    frozen_finish
  case lamFull =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).setTag `lamFull
    have lamFrozen := frozen_source_lam inputs sourceNode (growth.agree_source ‹_›)
    frozen_ihs W
    frozen_finish
  all_goals
    frozen_ihs W
    try frozen_finish


end Kernel.Proof.Nbe
