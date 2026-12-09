import Layered.Stateful.EnginePhysFrame

/-!
# Term handles across the evaluator's mutual fixpoint

The phys frames of `Layered.Stateful.EnginePhysFrame`, carried through the generated mutual
evaluator block by its partial fixpoint induction: each component's body keeps the carriers in
range given that every component it calls does. Callbacks run through `Engine::guarded` and
`Engine::under` are covered by unwinding the callback's body.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms Layered.Check Layered.Stateful

instance : KeepsPhys nbe.Engine.conv_lambdas.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.1⟩
instance : KeepsPhys nbe.Engine.conv_pis.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.1⟩

/-- A guarded callback keeps the evaluator state in range when the callback does. -/
theorem guarded_keeps_phys {α β : Type} [KeepsPhys α] {t : term.Terms}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.guarded f en action = .ok out) (ht : TermsPhysOK t)
    (keep : ∀ (input : nbe.Engine) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsPhys.keeps t input → f.call_once action input = .ok output → KeepsPhys.keeps t output)
    (hen : KeepsPhys.keeps t en) : KeepsPhys.keeps t out := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  obtain ⟨het, hcore⟩ := hen
  split at call
  · obtain ⟨⟨f1, self1⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have := Kernel.nbe.Engine.fail_depth_limit.phys_kept t _ _ failed ht ⟨het, hcore⟩
    exact ⟨trivial, this.2⟩
  · obtain ⟨⟨r, self1⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine (fun h => ⟨h.1, h.2⟩) (keep _ _ ?_ ran)
    exact ⟨het, hcore⟩

/-- A callback run under a fresh binder keeps the evaluator state in range when the callback does. -/
theorem under_keeps_phys {α β : Type} [KeepsPhys α] {t : term.Terms}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {dom : nbe.V} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.under f en dom action = .ok out) (ht : TermsPhysOK t)
    (keep : ∀ (input : nbe.Engine) (x : nbe.V) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsPhys.keeps t input → f.call_once action (input, x) = .ok output → KeepsPhys.keeps t output)
    (hen : KeepsPhys.keeps t en) : KeepsPhys.keeps t out := by
  unfold nbe.Engine.under at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨x, self1⟩, made, call⟩ := bind_eq_ok call
  have h1 := Kernel.nbe.Engine.fresh.phys_kept t _ _ _ _ made ht hen
  obtain ⟨⟨r, self2⟩, ran, call⟩ := bind_eq_ok call
  obtain ⟨het1, hcore1⟩ := h1.2
  have h2 : KeepsPhys.keeps t (r, self2) := keep _ _ _ ?_ ran
  rotate_left
  · exact ⟨het1, hcore1⟩
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  obtain ⟨het2, hcore2⟩ := h2.2
  split at call
  · obtain ⟨⟨u, self3⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have h3 := Kernel.nbe.diagnostic.Engine.binder_failure.phys_kept t _ _ _ failed ht ⟨het2, hcore2⟩
    exact ⟨h2.1, h3.2⟩
  · cases Result.ok_injective call
    exact ⟨h2.1, het2, hcore2⟩

theorem phys_bind {α β : Type} [KeepsPhys α] [KeepsPhys β] {t : term.Terms} {a : Result α}
    {k : α → Result β} {out : β} (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsPhys.keeps t v)
    (then_ : ∀ v, KeepsPhys.keeps t v → k v = .ok out → KeepsPhys.keeps t out) :
    KeepsPhys.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  exact then_ v (bound v h) h'

open Lean Elab Meta Command Tactic

def physCoreComponents : CoreM (Array Name) := do
  let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv) ``Kernel.nbe.reduction.Engine.scoped_whnf
    | throwError "missing evaluator block"
  return info.declNames.map fun orig => `Proof.Core ++ orig.replacePrefix `Kernel.nbe.Engine .anonymous

def physProjection (i count : Nat) (frames : Expr) : Expr :=
  let tail := (List.range i).foldl (fun p _ => mkProj ``And 1 p) frames
  if i + 1 = count then tail else mkProj ``And 0 tail

elab "core_phys_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let fn := mkApp (mkConst getter) fs
    let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
    let pred ← physFrameType fn (Array.replicate arity false)
    let value ← mkLambdaFVars #[fs] pred
    addDecl (.defnDecl {
      «name» := getter ++ `phys_frame
      levelParams := []
      type := ← inferType value
      value := value
      hints := .regular 0
      safety := .safe })

open Lean.Order in
def mkPhysAdm (getter : Name) : TermElabM Expr := do
  let fnType ← withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs =>
    inferType (mkApp (mkConst getter) fs)
  withLocalDeclD `f fnType fun f => do
    let arity ← forallTelescope fnType fun xs _ => pure xs.size
    let frame ← physFrameType f (Array.replicate arity false)
    let pred ← mkLambdaFVars #[f] frame
    let lift := mkApp (mkConst (getter ++ `admissible)) pred
    let admTy ← inferType lift
    let proof ← Term.elabTermEnsuringType (← `(by admissible_call_eq_ok)) admTy.bindingDomain!
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    pure (mkApp lift proof)

-- one elaboration checks the admissibility of every component of the evaluator block
set_option maxHeartbeats 6000000 in
run_cmd do
  liftTermElabM do
    let names ← physCoreComponents
    let proofs ← names.toList.mapM fun getter => mkPhysAdm getter
    let mut some proof := proofs.getLast? | throwError "empty evaluator block"
    for next in proofs.dropLast.reverse do
      let p ← inferType next
      let q ← inferType proof
      proof ← mkAppOptM ``Lean.Order.admissible_and
        #[p.getArg! 0, p.getArg! 1, p.getArg! 2, q.getArg! 2, next, proof]
    let type ← inferType proof
    let predicate := type.getArg! 2
    addDecl (.defnDecl {
      «name» := `CorePhysFrames
      levelParams := []
      type := ← inferType predicate
      value := predicate
      hints := .regular 0
      safety := .safe })
    let lvls : List Level := [Level.one]
    let checked := mkApp3 (mkConst ``Lean.Order.admissible lvls) (type.getArg! 0) (type.getArg! 1)
      (mkConst `CorePhysFrames)
    addDecl (.thmDecl {
      «name» := `CorePhysFrames.admissible
      levelParams := []
      type := checked
      value := proof })

/-- The phys frame of a call inside the evaluator block: the component's frame from `frames`, or a
helper's proved frame. -/
def physCoreFrameOf (core : Array Name) (frames : Expr) (fn : Expr) (args : Array Expr) (t : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if let some n := fn.constName? then
    if let some i := core.idxOf? n then
      return some (physProjection i core.size frames, #[t] ++ args.extract 1 args.size)
  physFrameOf none none fn args t

mutual

/-- Record what the frames of the body's returned calls conclude, including callbacks. -/
partial def physCoreFacts (frames : Expr) (callbacks : Bool) (t ht : Expr) : TacticM Unit := do
  let core ← physCoreComponents
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  for h in hyps do
    let info ← withMainContext do
      let some ld := (← getLCtx).find? h | return none
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return none
      unless rhs.isAppOf ``Result.ok do return none
      return some (lhs.consumeMData, rhs)
    let some (lhs, rhs) := info | continue
    let head := lhs.getAppFn.constName?.getD .anonymous
    if callbacks && (head == ``nbe.Engine.guarded || head == ``nbe.Engine.under) then
      physCallback frames (head == ``nbe.Engine.under) h t ht
      continue
    let frame ← withMainContext do physCoreFrameOf core frames lhs.getAppFn lhs.getAppArgs t
    match frame with
    | some (frame, args) =>
      physAssertFact (mkApp3 (mkAppN frame args) rhs.appArg! (.fvar h) ht)
    | none =>
      unless physFactHeads.contains head do continue
      for lem in physFactLemmas do
        let saved ← saveState
        let applied ← try
            let proof ← withMainContext do mkAppM lem #[t, .fvar h]
            physAssertFact proof
            pure true
          catch _ => saved.restore; pure false
        if applied then break

/-- A callback's result keeps the carriers: unwind its body and close it from its calls' frames. -/
partial def physCallback (frames : Expr) (under : Bool) (h : FVarId) (t ht : Expr) : TacticM Unit := do
  let lem := if under then ``under_keeps_phys else ``guarded_keeps_phys
  let proof ← withMainContext do mkAppM lem #[.fvar h, ht]
  let g ← getMainGoal
  let (newGoal, keep, hen) ← withMainContext do
    let ty ← inferType proof
    let (mvars, _, concl) ← forallMetaTelescope ty
    let factName ← mkFreshUserName `physCallback
    let g' ← g.assert factName concl (mkAppN proof mvars)
    let (_, g'') ← g'.intro1P
    return (g'', mvars[0]!.mvarId!, mvars[1]!.mvarId!)
  setGoals [hen]
  evalTactic (← `(tactic| phys_close))
  setGoals [keep]
  let callback := mkIdent `callback
  if under then
    evalTactic (← `(tactic| intro input x output hin $callback:ident))
  else
    evalTactic (← `(tactic| intro input output hin $callback:ident))
  evalTactic (← `(tactic| core_opaque (try dsimp only at $callback:ident)))
  evalTactic (← `(tactic| unwind $callback:ident))
  let goals ← getGoals
  for goal in goals do
    setGoals [goal]
    finishPhysCore callback frames false
  setGoals [newGoal]

/-- Close one returned case of a component body. -/
partial def finishPhysCore (call : Ident) (frames : Expr) (callbacks : Bool) : TacticM Unit := do
  let impossible ← withMainContext do
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      if rhs.isAppOf ``Result.ok then
        if lhs.isAppOf ``Result.fail then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (vis_not_ok $h:ident).elim))
          return true
        if lhs.isAppOf ``Result.div then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (div_not_ok $h:ident).elim))
          return true
    return false
  if impossible then return
  let (t, ht) ← withMainContext do
    let mut found := none
    for ld in ← getLCtx do
      let ty ← instantiateMVars ld.type
      if ty.isAppOf ``Layered.Stateful.TermsPhysOK then found := some (ty.appArg!, ld.toExpr)
    let some r := found | throwError "no TermsPhysOK hypothesis"
    pure r
  physCoreFacts frames callbacks t ht
  evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))
  let saved ← saveState
  try evalTactic (← `(tactic| phys_close))
  catch _ =>
    saved.restore
    let residue ← physResidue (← getMainGoal)
    throwError "phys goal not closed:{residue}"

end

/-- Walk a component body: a bound branch first shows its value keeps the carriers, then the rest
continues from that fact. -/
partial def runCorePhys (call : Ident) (frames : Expr) (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "phys frame proof did not terminate"
  let next ← withMainContext do
    let decl ← getLocalDeclFromUserName call.getId
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | return false
    let lhs := lhs.consumeMData
    let normalize := fun (e : Expr) =>
      let head := e.getAppFn.consumeMData
      match head with
      | .letE _ _ value body _ => (mkAppN (body.instantiate1 value) e.getAppArgs).headBeta.consumeMData
      | .lam .. => (mkAppN head e.getAppArgs).headBeta.consumeMData
      | _ => e
    let mut lhs' := normalize lhs
    for _ in [:10] do
      let step := normalize lhs'
      if step == lhs' then break
      lhs' := step
    if lhs' != lhs then
      let goal ← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs' rhs)
      replaceMainGoal [goal]
    let lhs := lhs'
    unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do return false
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    if x.isAppOf ``ite || x.isAppOf ``dite || (← isMatcherApp x) then
      evalTactic (← `(tactic| refine phys_bind $call ?_ ?_))
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      runCorePhys call frames (fuel - 1)
      let leftGoals ← getGoals
      setGoals [right]
      let frame := mkIdent (← mkFreshUserName `joinedFrame)
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $call:ident))
      runCorePhys call frames (fuel - 1)
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of phys obligations"
  else
    let reduced ← try
      withMainContext do
        let ty := (← getLocalDeclFromUserName call.getId).type
        let some (_, lhs, _) := ty.eq? | throwError "expected returned-call equation"
        if lhs.isAppOf ``ite || lhs.isAppOf ``dite then
          let proposition ← Term.exprToSyntax (lhs.getArg! 1)
          let test := mkIdent (← mkFreshUserName `branch)
          evalTactic (← `(tactic| by_cases $test:ident : $proposition))
          let [yes, no] ← getGoals | throwError "expected two branches"
          setGoals [yes]
          if lhs.isAppOf ``ite then
            evalTactic (← `(tactic| rw [ite_eq_left $test:ident] at $call:ident))
          else
            evalTactic (← `(tactic| rw [dif_pos $test:ident] at $call:ident))
          let positive ← getGoals
          setGoals [no]
          if lhs.isAppOf ``ite then
            evalTactic (← `(tactic| rw [ite_eq_right $test:ident] at $call:ident))
          else
            evalTactic (← `(tactic| rw [dif_neg $test:ident] at $call:ident))
          setGoals (positive ++ (← getGoals))
        else
          evalTactic (← `(tactic| unwind_step $call:ident))
      pure true
    catch _ => pure false
    if reduced then
      let goals ← getGoals
      let mut remaining := #[]
      for goal in goals do
        setGoals [goal]
        runCorePhys call frames (fuel - 1)
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else
      finishPhysCore call frames true

elab "core_phys_close " call:ident " from " frames:ident : tactic => do
  let framesE ← withMainContext do return (← getLocalDeclFromUserName frames.getId).toExpr
  evalTactic (← `(tactic| core_opaque expose_tuple_aliases))
  -- the walk itself runs with the core block's aliases kept opaque
  withCanUnfoldPred (fun cfg info =>
    if (`Proof.Core).isPrefixOf info.name && info.name != ``Proof.Core.Functions then
      pure false
    else canUnfoldDefault cfg info) (runCorePhys call framesE 500)

-- the generated names extend the extracted closures' names, which repeat `closure`
set_option linter.dupNamespace false in
elab "phys_core_steps " ns:ident* : command => do
  for n in ns do
    let component := n.getId
    let getter := mkIdent component
    elabCommand (← `(command| core_phys_type $getter))
    let body := mkIdent (component ++ `body)
    let eqBody := mkIdent (component ++ `eq_body)
    let frame := mkIdent (component ++ `phys_frame)
    let step := mkIdent (component ++ `phys_step)
    let cpf := mkIdent `CorePhysFrames
    elabWithHeartbeats 30000000 (← `(command|
      theorem $step:ident {fs : Proof.Core.Functions} (frames : $cpf:ident fs) :
          $frame (Proof.Core.body fs) := by
        unfold $frame
        intro t
        intros
        name_phys_call call
        rw [$eqBody:term] at call
        core_opaque dsimp only [$body:term] at call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary,
          scope_backend.PackedNode.impl.kind, core.option.Option.as_mut, core.option.Option.as_ref,
          core.option.Option.take] at call
        core_phys_close call from frames))

phys_core_steps Proof.Core.eval_leaf Proof.Core.eval_compound Proof.Core.eval
