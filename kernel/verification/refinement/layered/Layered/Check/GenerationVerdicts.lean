import LeapRefinement.Fixpoint
import Layered.Nbe.Physical.CoreBodies
import Layered.Nbe.Physical.CoreBodiesA1
import Layered.Nbe.Physical.CoreBodiesB
import Layered.Nbe.Physical.CoreBodiesC1
import Layered.Nbe.Physical.CoreBodiesC2
import Layered.Nbe.Physical.CoreBodiesD
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Check.Unwind

/-! # Verdict-field preservation during inductive checking

The checker bodies used by inductive generation preserve the native verdict
table and its context key. The evaluator induction tracks these fields in
engines, bare stores and captured state. The checker frames apply on both
kernel verdicts.
-/

namespace EngineVerdictProof

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Lean Elab Meta Command Tactic
set_option maxRecDepth 20000

/-- The verdict table and the key identifying its context. -/
abbrev verdictFields (s : nbe.Store) := (s.native, s.verdict_known)

universe u v

class KeepsVerdicts (α : Type u) where
  keeps : nbe.Store → α → Prop

private instance (priority := low) keepsVerdictsUntracked {α : Type u} : KeepsVerdicts α := ⟨fun _ _ => True⟩
instance : KeepsVerdicts nbe.Engine := ⟨fun t e => verdictFields e.s = verdictFields t⟩
instance : KeepsVerdicts check.Checker := ⟨fun t ck => verdictFields ck.en.s = verdictFields t⟩
instance : KeepsVerdicts nbe.Store := ⟨fun t out => verdictFields out = verdictFields t⟩
instance {α : Type u} {β : Type v} [KeepsVerdicts α] [KeepsVerdicts β] : KeepsVerdicts (α × β) :=
  ⟨fun t p => KeepsVerdicts.keeps t p.1 ∧ KeepsVerdicts.keeps t p.2⟩
instance {α : Type u} {β : Type v} [KeepsVerdicts α] [KeepsVerdicts β] : KeepsVerdicts (α ⊕ β) :=
  ⟨fun t => Sum.elim (KeepsVerdicts.keeps t) (KeepsVerdicts.keeps t)⟩

instance {α : Type u} {β : Type v} [KeepsVerdicts α] [KeepsVerdicts β] : KeepsVerdicts (α → β) :=
  ⟨fun t f => ∀ x, KeepsVerdicts.keeps t x → KeepsVerdicts.keeps t (f x)⟩
instance : KeepsVerdicts nbe.Engine.conv_lambdas.closure :=
  ⟨fun t c => verdictFields c.2.2.1.s = verdictFields t⟩
instance : KeepsVerdicts nbe.Engine.conv_pis.closure :=
  ⟨fun t c => verdictFields c.2.2.1.s = verdictFields t⟩

private partial def engineInput (x : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``nbe.Engine then return some x
  else if ty.isConstOf ``check.Checker then return some (← mkAppM ``check.Checker.en #[x])
  else if ty.isAppOfArity ``Prod 2 then
    if let some e ← engineInput (← mkAppM ``Prod.fst #[x]) ty.appFn!.appArg! then return some e
    else engineInput (← mkAppM ``Prod.snd #[x]) ty.appArg!
  else return none

private def frameParameters (fnName : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels fnName
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let fiName := fnName ++ `fixpoint_induct
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) fnName
    | return Array.replicate arity false
  if info.declNames.size != 1 then return Array.replicate arity false
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let all ← forallTelescope (← inferType fn)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fixed ← forallTelescope (← inferType fi) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return all.map (fun x => fixed.contains x)

private def frameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

/-- Check the result shape after unfolding generated type aliases so that
the fallback for ordinary values cannot hide a retained engine or store. -/
private partial def checkVerdictCarriers (ty : Expr) : MetaM Bool := do
  let shape ← whnf ty
  let carriesVerdicts ←
    if shape.isConstOf ``nbe.Engine || shape.isConstOf ``nbe.Store || shape.isConstOf ``check.Checker then
      pure true
    else if shape.isAppOfArity ``Prod 2 || shape.isAppOfArity ``Sum 2 then
      let left ← checkVerdictCarriers shape.appFn!.appArg!
      let right ← checkVerdictCarriers shape.appArg!
      pure (left || right)
    else if shape.isForall then
      let domain ← checkVerdictCarriers shape.bindingDomain!
      let codomain ← withLocalDeclD `x shape.bindingDomain! fun x =>
        checkVerdictCarriers (shape.bindingBody!.instantiate1 x)
      pure (domain || codomain)
    else
      pure ((shape.find? fun e => e.isConstOf ``nbe.Engine || e.isConstOf ``nbe.Store || e.isConstOf ``check.Checker).isSome)
  if carriesVerdicts then
    let inst ← synthInstance (← mkAppM ``KeepsVerdicts #[ty])
    if inst.getAppFn.isConstOf ``keepsVerdictsUntracked then
      throwError "verdict-field frame is missing a carrier in {ty}"
  return carriesVerdicts

private def frameType (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  forallTelescopeReducing (← inferType fn) fun xs result => do
    let mut foundInput := none
    for x in xs do
      if let some found ← engineInput x (← inferType x) then
        foundInput := some found
        break
    -- A helper that receives the engine fields as separate arguments rebuilds
    -- its returned engine from the explicit store.
    let explicitStore ← xs.findM? fun x => return (← whnf (← inferType x)).isConstOf ``nbe.Store
    let t ← match explicitStore with
      | some t => pure t
      | none =>
        let some en := foundInput | throwError "store input not found for {fn}"
        mkAppM ``nbe.Engine.s #[en]
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    discard <| checkVerdictCarriers result.appArg!
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let keeps ← mkAppM ``KeepsVerdicts.keeps #[t, out]
      let implication ← mkArrow eq keeps
      mkForallFVars ((frameArgs xs parameters).push out) implication

elab "core_verdict_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let pred ← frameType (mkApp (mkConst getter) fs) (Array.replicate (← forallTelescope (← inferType (mkApp (mkConst getter) fs)) fun xs _ => pure xs.size) false)
    let declName := getter ++ `verdicts_frame
    let value ← mkLambdaFVars #[fs] pred
    let type ← inferType value
    addDecl (.defnDecl {
      «name» := declName
      levelParams := []
      type := type
      value := value
      hints := .regular 0
      safety := .safe })

open Lean.Order

private theorem admissibleReturn {α : Type} (P : α → Prop) :
    admissible (fun (v : Result α) => ∀ y, v = ok y → P y) := by
  apply admissible_pi
  exact fun y => admissible_eq_ok (P y) y

/-- Lift the return predicate through each ordinary argument using the
component's pointwise order. The projection theorem checks the frame. -/
private partial def pointAdm (ty inst frame : Expr) : MetaM Expr := do
  if ty.isForall then
    let_expr Lean.Order.instCCPOPi dom family instances := inst |
      throwError "expected pointwise order"
    let (p, h) ← withLocalDeclD frame.bindingName! dom fun x => do
      let tail := frame.bindingBody!.instantiate1 x
      let pf ← pointAdm (ty.bindingBody!.instantiate1 x) (instances.beta #[x]) tail
      let pr := (← inferType pf).getArg! 2
      return (← mkLambdaFVars #[x] pr, ← mkLambdaFVars #[x] pf)
    return mkApp5 (mkConst ``Lean.Order.admissible_pi_apply [1,1]) dom family instances p h
  let_expr Result α := ty | throwError "expected a result"
  let p ← withLocalDeclD `out α fun y => do
    let post := frame.bindingBody!.instantiate1 y
    unless post.isForall && !post.bindingBody!.hasLooseBVars do throwError "expected implication"
    mkLambdaFVars #[y] post.bindingBody!
  return mkApp2 (mkConst ``admissibleReturn) α p

private def mkFrameAdm (getter : Name) : MetaM Expr := do
  let fnType ← withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs =>
    inferType (mkApp (mkConst getter) fs)
  withLocalDeclD `f fnType fun f => do
    let frame ← frameType f (Array.replicate (← forallTelescope (← inferType f) fun xs _ => pure xs.size) false)
    let pred ← mkLambdaFVars #[f] frame
    let lift := mkApp (mkConst (getter ++ `admissible)) pred
    let admTy ← inferType lift
    let_expr Lean.Order.admissible ty inst _ := admTy.bindingDomain! | throwError "expected admissibility"
    let proof ← pointAdm ty inst frame
    pure (mkApp lift proof)

-- Assemble admissibility from every component of the generated tuple.
run_cmd do
  liftTermElabM do
    let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) ``Kernel.nbe.reduction.Engine.scoped_whnf
      | throwError "missing evaluator block"
    let proofs ← info.declNames.toList.mapM fun decl => do
      let getter := `Proof.Core ++ decl.replacePrefix `Kernel.nbe.Engine .anonymous
      mkFrameAdm getter
    let mut some proof := proofs.getLast? | throwError "empty evaluator block"
    for next in proofs.dropLast.reverse do
      let p ← inferType next
      let q ← inferType proof
      proof := mkAppN (mkConst ``Lean.Order.admissible_and [1])
        #[p.getArg! 0, p.getArg! 1, p.getArg! 2, q.getArg! 2, next, proof]
    let type ← inferType proof
    let predicate := type.getArg! 2
    let predicateType ← inferType predicate
    addDecl (.defnDecl {
      «name» := `CoreVerdictFrames
      levelParams := []
      type := predicateType
      value := predicate
      hints := .regular 0
      safety := .safe })
    let checked := mkApp3 (mkConst ``Lean.Order.admissible [1]) (type.getArg! 0) (type.getArg! 1)
      (mkConst `CoreVerdictFrames)
    addDecl (.thmDecl {
      «name» := `CoreVerdictFrames.admissible
      levelParams := []
      type := checked
      value := proof })

private def evaluatorComponents : CoreM (Array Name) := do
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) ``Kernel.nbe.reduction.Engine.scoped_whnf
    | throwError "missing evaluator block"
  return info.declNames.map fun orig => `Proof.Core ++ orig.replacePrefix `Kernel.nbe.Engine .anonymous

private def frameProjection (i count : Nat) (frames : Expr) : Expr :=
  let tail := (List.range i).foldl (fun p _ => mkProj ``And 1 p) frames
  if i + 1 = count then tail else mkProj ``And 0 tail

-- Select the frame by the exact function used by the extracted bind.
elab "verdict_name_last_early " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

syntax "finish_atomic_core_verdict_frame " ident ident : tactic
syntax "finish_telescope_callback " ident : tactic

private def collectCallbackFrame (h : LocalDecl) (head : Name) (args : Array Expr) (out : Expr)
    (frames : Ident) : TacticM Ident := do
  let en := args[3]!
  let lhs ← mkAppM ``nbe.Engine.s #[← mkAppM ``Prod.snd #[out]]
  let rhs ← mkAppM ``nbe.Engine.s #[en]
  let statement ← Term.exprToSyntax (← mkEq (← mkAppM ``verdictFields #[lhs]) (← mkAppM ``verdictFields #[rhs]))
  let fresh := mkIdent (← mkFreshUserName `callbackFrame)
  let call := mkIdent h.userName
  let rule := mkIdent (if head == ``nbe.Engine.guarded then `EngineVerdictProof.guarded_keeps_verdicts
    else `EngineVerdictProof.under_keeps_verdicts)
  evalTactic (← `(tactic|
    have $fresh:ident : $statement := by
      refine $rule:ident ?_ $call:ident
      intros
      verdict_name_last_early callback
      core_opaque (try dsimp only at callback)
      unwind callback
      all_goals finish_atomic_core_verdict_frame callback $frames:ident))
  pure fresh

elab "expose_verdict_callback " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected callback equation"
  let lhs' ← whnfR lhs
  let goal ← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs' rhs)
  replaceMainGoal [goal]

private def collectTelescopeFrame (h : LocalDecl) (args : Array Expr) (out : Expr) :
    TacticM Ident := do
  let ck := args[2]!
  let projection := fun checker => do
    let en ← mkAppM ``check.Checker.en #[checker]
    mkAppM ``verdictFields #[← mkAppM ``nbe.Engine.s #[en]]
  let lhs ← projection (← mkAppM ``Prod.snd #[out])
  let rhs ← projection ck
  let statement ← Term.exprToSyntax (← mkEq lhs rhs)
  let fresh := mkIdent (← mkFreshUserName `telescopeFrame)
  let call := mkIdent h.userName
  let rule := mkIdent `EngineVerdictProof.telescope_keeps_verdicts
  evalTactic (← `(tactic|
    have $fresh:ident : $statement := by
      refine $rule:ident ?_ $call:ident
      intro capture ck i dom body out callback
      expose_verdict_callback callback
      unwind callback
      all_goals finish_telescope_callback callback))
  pure fresh

private def helperFrames (frames : Option Ident := none) (callbacks : Bool := true) (localFrames : Array (Ident × Ident) := #[]) : TacticM (Array Ident) := withMainContext do
  let localFrames ← localFrames.mapM fun (f, ih) => do
    pure ((← getLocalDeclFromUserName f.getId).toExpr, (← getLocalDeclFromUserName ih.getId).toExpr)
  let env ← getEnv
  let frameHyp ← frames.mapM fun frameId => return (← getLocalDeclFromUserName frameId.getId).toExpr
  let hyps := (← getLCtx).getFVarIds
  let mut facts := #[]
  for h in hyps do
    let ty ← instantiateMVars (← h.getDecl).type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOf ``Result.ok do continue
    let fn := lhs.consumeMData.getAppFn
    let mut args := lhs.getAppArgs
    if callbacks && fn.constName? == some ``check.Checker.telescope then
      let discovered ← collectTelescopeFrame (← h.getDecl) args rhs.appArg!
      facts := facts.push discovered
      continue
    if let some frameId := if callbacks then frames else none then
      if let some callee := fn.constName? then
        if callee == ``nbe.Engine.guarded || callee == ``nbe.Engine.under then
          let discovered ← collectCallbackFrame (← h.getDecl) callee args rhs.appArg! frameId
          facts := facts.push discovered
          continue
    let frame ← if let some (_, frame) := localFrames.find? fun (f, _) => f == fn then
        pure (some frame)
      else
      match fn.constName? with
      | none => pure none
      | some n =>
        if let some h := frameHyp.filter (fun _ => (`Proof.Core).isPrefixOf n) then
          let some val := (env.find? n).bind (·.value?) | throwError "expected getter {n}"
          let rec liftProj (e : Expr) : MetaM Expr := do
            match e with
            | .proj ``PProd i p => return mkProj ``And i (← liftProj p)
            | .bvar 0 => return h
            | _ => throwError "invalid getter {n}"
          args := args.extract 1 args.size
          pure (some (← liftProj val.bindingBody!))
        else
          let frameName := n ++ `verdicts_kept
          if env.contains frameName then
            args := frameArgs args (← frameParameters n)
            pure (some (mkConst frameName fn.constLevels!))
          else pure none
    let some frame := frame | continue
    let proof := mkApp2 (mkAppN frame args) rhs.appArg! (.fvar h)
    let type ← inferType proof
    let localName ← mkFreshUserName `verdictFrame
    let g ← (← getMainGoal).assert localName type proof
    let (_, g) ← g.intro1P
    replaceMainGoal [g]
    facts := facts.push (mkIdent localName)
  return facts

private theorem keepOutput {α : Type u} [KeepsVerdicts α] {x y : α}
    (t : nbe.Store) (h : ok x = ok y) (hx : KeepsVerdicts.keeps t x) :
    KeepsVerdicts.keeps t y := by
  cases Result.ok_injective h
  exact hx

private def exposeReturn (call : Ident) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := decl.type.eq? | return
  let lhs := lhs.headBeta.consumeMData
  unless lhs.isAppOf ``Result.ok do
    evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))
    return
  let target ← g.getType
  if target.isAppOf ``KeepsVerdicts.keeps && target.appArg! == rhs.appArg! then
    let pf := mkAppN (mkConst ``keepOutput lhs.getAppFn.constLevels!)
      #[target.getArg! 0, target.getArg! 1, lhs.appArg!, rhs.appArg!, target.getArg! 2, decl.toExpr]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! lhs.appArg!)
    g.assign (mkApp pf m)
    replaceMainGoal [m.mvarId!]
  else
    evalTactic (← `(tactic| cases Result.ok_injective $call:ident))

private partial def collectEdges (proof ty : Expr) (out : Array (Expr × Expr × Expr)) :
    MetaM (Array (Expr × Expr × Expr)) := do
  let ty ← whnf ty
  if let some (_, lhs, rhs) := ty.eq? then
    return out.push (lhs, rhs, proof)
  if ty.isAppOf ``And then
    let out ← collectEdges (mkProj ``And 0 proof) ty.appFn!.appArg! out
    collectEdges (mkProj ``And 1 proof) ty.appArg! out
  else return out

/-- A returned engine can pass through several binds. Follow the equalities
between their verdict fields in dataflow order, including joined branches. -/
private partial def solveEdges (target : Expr) (edges : Array (Expr × Expr × Expr)) :
    MetaM (Option Expr) := do
  let ty ← whnf target
  if ty.isConstOf ``True then return some (mkConst ``True.intro)
  if ty.isAppOf ``And then
    let some l ← solveEdges ty.appFn!.appArg! edges | return none
    let some r ← solveEdges ty.appArg! edges | return none
    return some (mkApp4 (mkConst ``And.intro) ty.appFn!.appArg! ty.appArg! l r)
  let some (_, lhs, rhs) := ty.eq? | return none
  let mut cur := lhs
  let mut proof := none
  for _ in [:edges.size + 1] do
    if ← isDefEq cur rhs then
      if let some p := proof then return some p
      return some (← mkEqRefl lhs)
    let some (_, y, h) ← edges.findM? (fun (x, _, _) => isDefEq cur x) | return none
    proof := some (← match proof with
      | none => pure h
      | some p => mkEqTrans p h)
    cur := y
  return none

private def projectJoined (d : LocalDecl) : MetaM (Expr × Expr) := do
  let ty := d.type
  unless ty.isAppOf ``KeepsVerdicts.keeps do return (d.toExpr, ty)
  let v := ty.appArg!
  unless v.isFVar do return (d.toExpr, ty)
  for ld in ← getLCtx do
    let some (_, lhs, rhs) := ld.type.eq? | continue
    let ctor := fun (e : Expr) => e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr
    let (toVal, eq) ← if lhs == v && ctor rhs then pure (rhs, ld.toExpr)
      else if rhs == v && ctor lhs then pure (lhs, ← mkEqSymm ld.toExpr)
      else continue
    let proof ← mkEqMP (← mkCongrArg ty.appFn! eq) d.toExpr
    return (proof, mkApp ty.appFn! toVal)
  return (d.toExpr, ty)

private def closeEdges (facts : Array Ident) : TacticM Bool := withMainContext do
  let mut edges := #[]
  for fact in facts do
    let d ← getLocalDeclFromUserName fact.getId
    let (proof, ty) ← if d.userName.toString.startsWith "joinedFrame" then projectJoined d else pure (d.toExpr, d.type)
    edges ← collectEdges proof ty edges
  let some proof ← solveEdges (← getMainTarget) edges | return false
  (← getMainGoal).assign proof
  replaceMainGoal []
  return true

private def finishVerdictFrames (call : Ident) (frames : Option Ident := none) (callbacks : Bool := true) (localFrames : Array (Ident × Ident) := #[]) : TacticM Unit := do
  let callHead ← withMainContext do
    let ty := (← getLocalDeclFromUserName call.getId).type
    pure (ty.eq?.bind fun (_, lhs, _) => lhs.getAppFn.constName?)
  if callHead == some ``Result.fail then
    evalTactic (← `(tactic| exact (vis_not_ok $call:ident).elim))
    return
  if callHead == some ``Result.div then
    evalTactic (← `(tactic| exact (div_not_ok $call:ident).elim))
    return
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
  let facts ← helperFrames frames callbacks localFrames
  let facts ← withMainContext do
    let mut result := #[]
    for ld in ← getLCtx do
      if ld.userName.toString.startsWith "joinedFrame" then
        result := result.push (mkIdent ld.userName)
    return result ++ facts
  exposeReturn call
  if ← closeEdges facts then return
  let casesAt ← withMainContext do
    let mut casesAt := #[]
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      let constructed (e : Expr) := e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr || e.isAppOf ``Prod.mk
      if constructed rhs && !constructed lhs then
        casesAt := casesAt.push (mkIdent ld.userName)
      else if constructed lhs && !constructed rhs then
        let reversed ← mkAppM ``Eq.symm #[ld.toExpr]
        let n ← mkFreshUserName `constructorAt
        let g ← (← getMainGoal).assert n (← inferType reversed) reversed
        let (_, g) ← g.intro1P
        replaceMainGoal [g]
        casesAt := casesAt.push (mkIdent n)
    pure casesAt
  evalTactic (← `(tactic| simp only [KeepsVerdicts.keeps, true_and, and_true, Sum.elim_inl, Sum.elim_inr,
    Prod.fst, Prod.snd, $[$casesAt:ident],*] at $[$facts]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let mut equalities := #[]
      let mut shapes := #[]
      for f in facts do
        let ld ← getLocalDeclFromUserName f.getId
        if let some (_, lhs, _) := ld.type.eq? then
          if lhs.isAppOf ``verdictFields then
            equalities := equalities.push f
          else
            shapes := shapes.push f
        else
          shapes := shapes.push f
      unless equalities.isEmpty do
        evalTactic (← `(tactic| try simp only [$[$equalities:ident],*] at $[$shapes]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    try
      evalTactic (← `(tactic|
        first
        | assumption
        | (simp only [$[$facts:ident],*] <;> (repeat' constructor) <;> assumption)
        | (repeat' first
             | assumption
             | rfl
             | apply True.intro
             | apply And.intro
             | (rintro ⟨_, _, _, _⟩ held; exact held)
             | intro
           done)
        | (obtain ⟨introKeep, _, _, backKeep⟩ := $(facts.back?.getD (mkIdent `unknown)):ident
           exact backKeep _ introKeep)
        | (simp only [verdictFields, Prod.mk.injEq] at $[$facts]* ⊢
           simp only [$[$facts:ident],*]
           all_goals repeat' first | apply True.intro | apply And.intro | intro)
        | solve_by_elim only [Eq.refl, Eq.trans, True.intro, And.intro, $[$facts:ident],*]))
    catch _ =>
      withMainContext do
        let target ← getMainTarget
        let mut detail := #[]
        for ld in ← getLCtx do
          if casesAt.any (fun n => n.getId == ld.userName) || facts.any (fun n => n.getId == ld.userName) then
            detail := detail.push ld.type
        let callType := (← getLocalDeclFromUserName call.getId).type
        let lhs := (callType.eq?.map fun (_, lhs, _) => lhs.consumeMData).getD callType
        let head := lhs.getAppFn
        let arg := lhs.getAppArgs[lhs.getAppNumArgs - 2]?
        let argHead := arg.map fun x => x.consumeMData.getAppFn
        throwError "verdict frame goal {target}; call head: {head}; bound head: {argHead}; frame facts: {detail}"

elab_rules : tactic
  | `(tactic| finish_telescope_callback $call:ident) =>
    finishVerdictFrames call none false
  | `(tactic| finish_atomic_core_verdict_frame $call:ident $frames:ident) =>
    finishVerdictFrames call (some frames) false

elab "verdict_expose_tuple_aliases" : tactic => withMainContext do
  let locals := (← getLCtx).getFVarIds
  for fvar in locals do
    let decl ← fvar.getDecl
    if let some n := decl.type.getAppFn.constName? then
      if n.toString.endsWith ".closure" || n.toString.contains ".closure_" then
        let type ← whnf decl.type
        if type.isAppOf ``Prod then
          let g ← (← getMainGoal).changeLocalDecl fvar type
          replaceMainGoal [g]

private theorem verdict_bind_eq_ok {α : Type u} {β : Type v} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = ok out) :
    ∃ v, a = ok v ∧ k v = ok out := by
  cases a using Result.cases with
  | ret v => exact ⟨v, rfl, by simpa using call⟩
  | vis i k' => exact (vis_not_ok ((bind_vis i k' k).symm.trans call)).elim
  | div => exact (div_not_ok ((bind_div k).symm.trans call)).elim

private theorem verdict_uncurry_projections {α : Type u} {β : Type v} {γ : Sort _}
    (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p
  rfl

private theorem kept_bind {α β : Type u} [KeepsVerdicts α] [KeepsVerdicts β]
    {t : nbe.Store} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = ok out)
    (bound : ∀ v, a = ok v → KeepsVerdicts.keeps t v)
    (then_ : ∀ v, KeepsVerdicts.keeps t v → k v = ok out → KeepsVerdicts.keeps t out) :
    KeepsVerdicts.keeps t out := by
  obtain ⟨v, h, h'⟩ := verdict_bind_eq_ok call
  exact then_ v (bound v h) h'

private theorem splitReturn {α : Type u} {p : Prop} [Decidable p] {x y : Result α}
    {out : α} (P : Prop) (h : (if p then x else y) = ok out)
    (yes : p → x = ok out → P) (no : ¬p → y = ok out → P) : P := by
  by_cases hp : p
  · exact yes hp ((ite_eq_left hp).symm.trans h)
  · exact no hp ((ite_eq_right hp).symm.trans h)

private theorem splitDepReturn {α : Type u} {p : Prop} [Decidable p]
    {x : p → Result α} {y : ¬p → Result α} {out : α}
    (P : Prop) (h : dite p x y = ok out)
    (yes : ∀ hp, x hp = ok out → P) (no : ∀ hp, y hp = ok out → P) : P := by
  by_cases hp : p
  · exact yes hp ((dite_eq_left hp).symm.trans h)
  · exact no hp ((dite_eq_right hp).symm.trans h)

private def splitReturnGoal (call : Ident) (dep : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName call.getId
  let rule := if dep then ``splitDepReturn else ``splitReturn
  let k ← mkAppM rule #[← g.getType, decl.toExpr]
  let t ← inferType k
  let branches ← #[t.bindingDomain!, t.bindingBody!.bindingDomain!].mapM fun ty => do
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let g ← m.mvarId!.clear decl.fvarId
    let (_, g) ← g.intro1P
    let (_, g) ← g.intro call.getId
    return (m, g)
  g.assign (mkAppN k (branches.map Prod.fst))
  replaceMainGoal (branches.map Prod.snd).toList

private theorem bindStep {α : Type u} {β : Type v} {a : Result α} {k : α → Result β} {out : β}
    (P : Prop) (h : Aeneas.Std.bind a k = ok out)
    (step : ∀ x, a = ok x → k x = ok out → P) : P := by
  obtain ⟨x, hx, hr⟩ := verdict_bind_eq_ok h
  exact step x hx hr

/-- Keep the returned value intact and feed its equation directly to the
continuation. Projecting a tuple avoids rebuilding the context for each field. -/
private def passOpaqueBind (call : Ident) (decl : LocalDecl) : TacticM Unit := do
  let g ← getMainGoal
  let k ← mkAppM ``bindStep #[← g.getType, decl.toExpr]
  let t ← inferType k
  let sub ← mkFreshExprSyntheticOpaqueMVar t.bindingDomain!
  g.assign (mkApp k sub)
  let (_, g) ← sub.mvarId!.introN 2
  let g ← g.clear decl.fvarId
  let (_, g) ← g.intro call.getId
  replaceMainGoal [g]

open Layered.Check in
partial def runCoreVerdictFrame (call : Ident) (frames : Option Ident) (fuel : Nat)
    (localFrames : Array (Ident × Ident) := #[]) : TacticM Unit := do
  if fuel == 0 then throwError "frame proof did not terminate"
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
      evalTactic (← `(tactic| refine kept_bind $call:ident ?_ ?_))
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      runCoreVerdictFrame call frames (fuel - 1) localFrames
      let leftGoals ← getGoals
      setGoals [right]
      let frame := mkIdent (← mkFreshUserName `joinedFrame)
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $call:ident))
      runCoreVerdictFrame call frames (fuel - 1) localFrames
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of frame obligations"
  else
    let saved ← saveState
    let reduced ← try
      withMainContext do
        let ty := (← getLocalDeclFromUserName call.getId).type
        let some (_, lhs, _) := ty.eq? | throwError "expected returned-call equation"
        if lhs.isAppOf ``ite || lhs.isAppOf ``dite then
          splitReturnGoal call (lhs.isAppOf ``dite)
        else if lhs.isAppOf ``Aeneas.Std.uncurry then
          unwindReplace call fun e => do
            let eq ← mkAppM ``verdict_uncurry_projections #[lhs.appFn!.appArg!, lhs.appArg!]
            mkEqTrans (← mkEqSymm eq) e
        else if lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind then
          let x := lhs.appFn!.appArg!.consumeMData
          if x.isAppOf ``Result.ok || x.isLet || x.getAppFn.isLambda || x.isAppOf ``Aeneas.Std.bind || x.isAppOf ``Bind.bind then
            unwindStepCore call #[] ty
          else passOpaqueBind call (← getLocalDeclFromUserName call.getId)
        else
          let unwindSaved ← saveState
          try
            evalTactic (← `(tactic| unwind_step $call:ident))
          catch e =>
            unwindSaved.restore
            unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throw e
            let v := mkIdent (← mkFreshUserName `bound)
            let eq := mkIdent (← mkFreshUserName `boundRun)
            evalTactic (← `(tactic|
              obtain ⟨$v:ident, $eq:ident, $call:ident⟩ := verdict_bind_eq_ok $call:ident))
            Layered.Check.unwindDestruct v
      pure true
    catch _ =>
      saved.restore
      pure false
    if reduced then
      let goals ← getGoals
      let mut remaining := #[]
      for goal in goals do
        setGoals [goal]
        runCoreVerdictFrame call frames (fuel - 1) localFrames
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else
      finishVerdictFrames call frames true localFrames

elab "walk_verdict_frame " call:ident : tactic => runCoreVerdictFrame call none 500
elab "walk_verdict_loop " call:ident loop:ident ih:ident : tactic =>
  runCoreVerdictFrame call none 500 #[(loop, ih)]

elab "joined_verdict_frame " call:ident " from " frames:ident : tactic =>
  runCoreVerdictFrame call (some frames) 500

macro "core_verdict_frame_close " call:ident " from " frames:ident : tactic =>
  `(tactic| (core_opaque (verdict_expose_tuple_aliases; joined_verdict_frame $call:ident from $frames:ident)))

elab "verdict_name_last " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

elab "helper_verdict_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← frameType (mkConst getter (levels.map mkLevelParam)) (← frameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `VerdictsFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

elab "intro_fixed_verdict_frame " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let n := (← frameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN n
  replaceMainGoal [g]

open Layered.Check

/-- Prove the verdict-field frame of a non-mutual helper. A recursive
helper uses its generated partial fixpoint induction. Each frame unwinds one
extracted body. -/
elab "derive_verdicts_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `VerdictsFrame)
  let theoremName := mkIdent (declName ++ `verdicts_kept)
  let recursive ← liftTermElabM do
    let env ← getEnv
    Leap.Refinement.Fixpoint.singletonFixpoint env declName
  elabCommand (← `(command| helper_verdict_frame_type $fn))
  if recursive then
    elabCommand (← `(command|
      theorem $(mkIdent (`_root_ ++ theoremName.getId)):ident : $frameType := by
        unfold $frameType
        intro_fixed_verdict_frame $fn
        partial_induct $fn
        intro loop ih
        intros
        verdict_name_last call
        walk_verdict_loop call loop ih))
  else
    elabCommand (← `(command|
      theorem $(mkIdent (`_root_ ++ theoremName.getId)):ident : $frameType := by
        unfold $frameType
        intros
        verdict_name_last call
        unfold $fn at call
        walk_verdict_frame call))

derive_verdicts_frame Kernel.nbe.Store.record_congruence
derive_verdicts_frame Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_verdicts_frame Kernel.nbe.reduction.ReductionCheckpoint.restore
derive_verdicts_frame Kernel.nbe.Engine.whnf_walk_loop1
derive_verdicts_frame Kernel.nbe.Engine.fail
derive_verdicts_frame Kernel.nbe.Engine.heartbeat
derive_verdicts_frame Kernel.nbe.Engine.charge_probe
derive_verdicts_frame Kernel.nbe.Engine.fail_depth_limit
derive_verdicts_frame Kernel.nbe.Engine.level_eq
derive_verdicts_frame Kernel.nbe.Engine.fail_str
derive_verdicts_frame Kernel.nbe.Engine.push
derive_verdicts_frame Kernel.nbe.Engine.nat
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_head
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_slice
derive_verdicts_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.diagnostic
derive_verdicts_frame Kernel.nbe.Engine.fail_lookup
derive_verdicts_frame Kernel.nbe.Engine.lookup
derive_verdicts_frame Kernel.nbe.Engine.intern_frame_one
derive_verdicts_frame Kernel.nbe.Engine.intern_frame
derive_verdicts_frame Kernel.nbe.Engine.prune_pushed
derive_verdicts_frame Kernel.nbe.Engine.extend_loop
derive_verdicts_frame Kernel.nbe.Engine.extend
derive_verdicts_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_verdicts_frame Kernel.nbe.Engine.prune
derive_verdicts_frame Kernel.nbe.Engine.masked_key
derive_verdicts_frame Kernel.nbe.Engine.exact_vars_loop0
derive_verdicts_frame Kernel.nbe.Engine.exact_vars
derive_verdicts_frame Kernel.nbe.Engine.complete_env_loop0
derive_verdicts_frame Kernel.nbe.Engine.complete_env_loop1
derive_verdicts_frame Kernel.nbe.Engine.complete_env
derive_verdicts_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_verdicts_frame Kernel.nbe.Engine.sparse_key_loop1
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_verdicts_frame Kernel.nbe.Engine.sparse_frame
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse
derive_verdicts_frame Kernel.nbe.Engine.sparse_key
derive_verdicts_frame Kernel.nbe.Engine.fast_key_env_slow
derive_verdicts_frame Kernel.nbe.Engine.fast_key_env_inline
derive_verdicts_frame Kernel.nbe.Engine.neutral_proj
derive_verdicts_frame Kernel.nbe.Engine.unknown_decl
derive_verdicts_frame Kernel.nbe.Engine.decl
derive_verdicts_frame Kernel.nbe.Engine.never_zero
derive_verdicts_frame Kernel.nbe.Engine.projection_error
derive_verdicts_frame Kernel.nbe.Engine.import_level
derive_verdicts_frame Kernel.nbe.Engine.subst_level
derive_verdicts_frame Kernel.nbe.Engine.sort
derive_verdicts_frame Kernel.nbe.Engine.const_levels_loop
derive_verdicts_frame Kernel.nbe.Engine.list
derive_verdicts_frame Kernel.nbe.Engine.const_levels
derive_verdicts_frame Kernel.nbe.Engine.subst_list_loop
derive_verdicts_frame Kernel.nbe.Engine.subst_list
derive_verdicts_frame Kernel.nbe.Engine.check_constant
derive_verdicts_frame Kernel.nbe.Engine.impl.known
derive_verdicts_frame Kernel.nbe.Engine.constant
derive_verdicts_frame Kernel.nbe.Engine.named
derive_verdicts_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_verdicts_frame Kernel.nbe.Engine.string_type
derive_verdicts_frame Kernel.nbe.Engine.fresh
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.binder_failure
derive_verdicts_frame Kernel.nbe.Engine.closed_loop_loop
derive_verdicts_frame Kernel.nbe.Engine.closed_loop
derive_verdicts_frame Kernel.nbe.Engine.closed
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.source_binder
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_verdicts_frame Kernel.nbe.Engine.take_error_if_msg
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_verdicts_frame Kernel.nbe.Engine.binds_unused
derive_verdicts_frame Kernel.nbe.Engine.literal
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_verdicts_frame Kernel.nbe.Engine.conv_loop1
derive_verdicts_frame Kernel.nbe.Engine.same_closure
derive_verdicts_frame Kernel.nbe.Engine.nat_predecessor
derive_verdicts_frame Kernel.nbe.Engine.levels_eq_loop
derive_verdicts_frame Kernel.nbe.Engine.levels_eq
derive_verdicts_frame Kernel.nbe.Engine.same_head
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply
derive_verdicts_frame Kernel.nbe.Engine.nat_constructor
derive_verdicts_frame Kernel.nbe.Engine.value_type_expected
derive_verdicts_frame Kernel.nbe.Engine.subst_root
derive_verdicts_frame Kernel.nbe.Engine.string_parts
derive_verdicts_frame Kernel.nbe.Engine.absent_arguments
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_verdicts_frame Kernel.nbe.Engine.pi_uses_binder
derive_verdicts_frame Kernel.nbe.Engine.eval_const_head
derive_verdicts_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_verdicts_frame Kernel.nbe.Engine.major_function_expected
derive_verdicts_frame Kernel.nbe.Engine.native_count
derive_verdicts_frame Kernel.nbe.Engine.finish_increment_pending_loop
derive_verdicts_frame Kernel.nbe.Engine.finish_increment_pending

private theorem guarded_keeps_verdicts {α β : Type}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail}
    (keep : ∀ (input output : nbe.Engine) result,
      f.call_once action input = ok (result, output) → verdictFields output.s = verdictFields input.s)
    (call : nbe.Engine.guarded f en action = ok (r, out)) : verdictFields out.s = verdictFields en.s := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  split at call
  · obtain ⟨⟨_, _⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [KeepsVerdicts.keeps, true_and] using nbe.Engine.fail_depth_limit.verdicts_kept _ _ failed
  · obtain ⟨⟨_, _⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [] using keep _ _ _ ran

private theorem under_keeps_verdicts {α β : Type}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail} {dom : nbe.V}
    (keep : ∀ (input output : nbe.Engine) arg result,
      f.call_once action (input, arg) = ok (result, output) → verdictFields output.s = verdictFields input.s)
    (call : nbe.Engine.under f en dom action = ok (r, out)) : verdictFields out.s = verdictFields en.s := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨_, fresh⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, ran⟩, evaluated, call⟩ := bind_eq_ok call
  have kept : verdictFields ran.s = verdictFields en.s := (keep _ _ _ _ evaluated).trans ((nbe.Engine.fresh.verdicts_kept _ _ _ _ made).2)
  unwind call
  all_goals first
    | (cases Result.ok_injective call; exact kept)
    | (cases Result.ok_injective call
       refine Eq.trans ?_ kept
       have failed := nbe.diagnostic.Engine.binder_failure.verdicts_kept _ _ _
         ‹nbe.diagnostic.Engine.binder_failure _ _ = ok _›
       simp only [KeepsVerdicts.keeps, true_and] at failed
       exact failed)

/- Read the flattened evaluator bodies from the same fixpoint metadata as
the induction principle, keeping each recursive call opaque. Each step unwinds
a whole component body. -/
run_cmd do
  let components ← liftTermElabM do return ← evaluatorComponents
  for component in components do
    let getter := mkIdent component
    unless (← getEnv).contains (component ++ `body) do
      elabCommand (← `(command| core_component_body $getter))
    elabCommand (← `(command| core_verdict_frame_type $getter))
    let body := mkIdent (component ++ `body)
    let eqBody := mkIdent (component ++ `eq_body)
    let frame := mkIdent (component ++ `verdicts_frame)
    let step := mkIdent (component ++ `verdicts_step)
    elabCommand (← `(command|
      theorem $(mkIdent (`_root_ ++ step.getId)):ident {fs : Proof.Core.Functions} (frames : CoreVerdictFrames fs) :
          $frame (Proof.Core.body fs) := by
        unfold $frame
        intros
        verdict_name_last call
        rw [$eqBody:term] at call
        core_opaque dsimp only [$body:term] at call
        core_verdict_frame_close call from frames))

elab "assemble_verdict_frames " frames:ident : tactic => withMainContext do
  let names ← evaluatorComponents
  let h := (← getLocalDeclFromUserName frames.getId).toExpr
  let fs := (← inferType h).appArg!
  let steps := names.map fun n => mkApp2 (mkConst (n ++ `verdicts_step)) fs h
  let mut proof := steps.back!
  let mut ty ← inferType proof
  for step in steps.pop.reverse do
    let p ← inferType step
    proof := mkApp4 (mkConst ``And.intro) p ty step proof
    ty := mkApp2 (mkConst ``And) p ty
  (← getMainGoal).assign proof
  replaceMainGoal []

-- The induction hypothesis and conclusion are both the full component tuple.
private theorem evaluator_keeps_verdicts : CoreVerdictFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreVerdictFrames CoreVerdictFrames.admissible
  intro fs frames
  assemble_verdict_frames frames

elab "verdict_projection " getter:ident : tactic => withMainContext do
  let names ← evaluatorComponents
  let some i := names.idxOf? getter.getId | throwError "expected evaluator component"
  closeMainGoal `verdict_projection (frameProjection i names.size (mkConst ``evaluator_keeps_verdicts))

elab "derive_evaluator_verdict_frame " fn:ident : command => do
  let source := fn.getId
  let getter := mkIdent (`Proof.Core ++ source.replacePrefix `Kernel.nbe.Engine .anonymous)
  let eq := mkIdent (getter.getId ++ `eq_functions)
  let frame := mkIdent (source ++ `CoreVerdictFrame)
  let thm := mkIdent (`_root_ ++ source ++ `verdicts_kept)
  liftTermElabM do
    let pred ← frameType (mkConst source) (Array.replicate
      (← forallTelescope (← inferType (mkConst source)) fun xs _ => pure xs.size) false)
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := []
      type := mkSort .zero
      value := pred
      hints := .regular 0
      safety := .safe })
  elabCommand (← `(command|
    theorem $thm:ident : $frame := by
      unfold $frame
      rw [← $eq]
      verdict_projection $getter))

elab "walk_mutual_verdicts " h:ident fs:ident* : tactic => do
  let rec pairs : List Ident → TacticM (Array (Ident × Ident))
    | [] => pure #[]
    | fn :: ih :: rest => return #[(fn, ih)] ++ (← pairs rest)
    | _ => throwError "expected a function and its frame"
  runCoreVerdictFrame h none 500 (← pairs fs.toList)

derive_evaluator_verdict_frame Kernel.nbe.Engine.eval
derive_evaluator_verdict_frame Kernel.nbe.Engine.infer
derive_evaluator_verdict_frame Kernel.nbe.Engine.whnf
derive_evaluator_verdict_frame Kernel.nbe.Engine.conv
derive_evaluator_verdict_frame Kernel.nbe.Engine.conv_types
derive_evaluator_verdict_frame Kernel.nbe.Engine.sort_level
derive_evaluator_verdict_frame Kernel.nbe.Engine.apply
derive_evaluator_verdict_frame Kernel.nbe.Engine.instantiate
derive_evaluator_verdict_frame Kernel.nbe.Engine.source_sort_level
derive_evaluator_verdict_frame Kernel.nbe.Engine.ty_value
derive_evaluator_verdict_frame Kernel.nbe.Engine.lam_domain
derive_evaluator_verdict_frame Kernel.nbe.Engine.is_prop_type
derive_evaluator_verdict_frame Kernel.nbe.Engine.type_level
derive_evaluator_verdict_frame Kernel.nbe.Engine.value_type
derive_evaluator_verdict_frame Kernel.nbe.Engine.checked_type
derive_evaluator_verdict_frame Kernel.nbe.Engine.local
derive_verdicts_frame Kernel.nbe.Engine.export_level
derive_verdicts_frame Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0

private abbrev QuoteVerdictOut := core.result.Result U32 nbe.Fail × nbe.Engine
private abbrev QuoteVerdictLoopOut := (nbe.Engine × U32) ⊕ QuoteVerdictOut

theorem _root_.Kernel.nbe.Engine.quote.verdicts_kept :
    ∀ en v out, nbe.Engine.quote en v = .ok out →
      KeepsVerdicts.keeps en.s out := by
  let Q := fun (f : nbe.Engine → nbe.V → Result QuoteVerdictOut) =>
    ∀ en v out, f en v = .ok out → KeepsVerdicts.keeps en.s out
  let C := fun (f : nbe.Engine.quote.closure → nbe.Engine → Result QuoteVerdictOut) =>
    ∀ v en out, f v en = .ok out → KeepsVerdicts.keeps en.s out
  let B := fun (f : nbe.Engine → nbe.V → nbe.V → Result QuoteVerdictOut) =>
    ∀ en v x out, f en v x = .ok out → KeepsVerdicts.keeps en.s out
  let L := fun (f : core.ops.range.Range Usize → nbe.Engine → U32 → U32 → Result QuoteVerdictLoopOut) =>
    ∀ iter en e start out, f iter en e start = .ok out → KeepsVerdicts.keeps en.s out
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h
    obtain ⟨r, output⟩ := out
    refine ⟨trivial, guarded_keeps_verdicts (fun input output result run => ?_) h⟩
    exact (ih v input (result, output) run).2
  · intro quote body loop ihQuote ihBody ihLoop v en out h
    walk_mutual_verdicts h quote ihQuote body ihBody loop ihLoop
  · intro quote ih en v x out h
    walk_mutual_verdicts h quote ih
  · intro quote loop ihQuote ihLoop iter en e start out h
    walk_mutual_verdicts h quote ihQuote loop ihLoop

derive_verdicts_frame Kernel.nbe.Engine.take_failure
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_expr_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_expr
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_term
derive_verdicts_frame Kernel.nbe.diagnostic.build_diagnostic
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.restore_diagnostic_state
derive_verdicts_frame Kernel.nbe.diagnostic.exception_loop0_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.exception_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.exception

derive_verdicts_frame Kernel.nbe.diagnostic.verdict
derive_verdicts_frame Kernel.nbe.Engine.level_of_sort
derive_verdicts_frame Kernel.nbe.Engine.infer_term
derive_verdicts_frame Kernel.nbe.Engine.type_expected
derive_verdicts_frame Kernel.nbe.Engine.push_local
derive_verdicts_frame Kernel.nbe.Engine.types_agree
derive_verdicts_frame Kernel.nbe.Engine.eval_term
derive_verdicts_frame Kernel.nbe.Engine.read_back
derive_verdicts_frame Kernel.nbe.Engine.weak_head
derive_verdicts_frame Kernel.nbe.Engine.is_sort_zero

private abbrev TelescopeFn (T : Type u) := core.ops.function.FnMut T
  (check.Checker × Usize × U32 × U32)
  (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker)

private abbrev TelescopeOut :=
  core.result.Result ((alloc.vec.Vec U32) × U32) (error_ast.Error error.Diagnostic) × check.Checker

private def TelescopeVerdicts {T : Type u} (f : TelescopeFn T) : Prop :=
  ∀ capture (ck : check.Checker) i dom body out,
    f.call_mut capture (ck, i, dom, body) = .ok out →
    verdictFields out.1.2.en.s = verdictFields ck.en.s

private theorem telescope_loop_keeps_verdicts {T : Type u} (f : TelescopeFn T)
    (keep : TelescopeVerdicts f) :
    ∀ (ck : check.Checker) next values body (out : TelescopeOut),
      check.Checker.telescope_loop f ck next values body = .ok out →
      KeepsVerdicts.keeps ck.en.s out := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck next values body out run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨nv, _, run⟩ := bind_eq_ok run
  cases nv <;> simp only at run
  all_goals try
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨trivial, rfl⟩
  obtain ⟨⟨domain, t⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨⟨r, checked⟩, next'⟩, checkedRun, run⟩ := verdict_bind_eq_ok run
  have kept : verdictFields checked.en.s = verdictFields ck.en.s := keep _ _ _ _ _ _ checkedRun
  cases r with
  | Err =>
    cases Result.ok_injective run
    exact ⟨trivial, kept⟩
  | Ok opt =>
    cases opt with
    | none =>
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨trivial, kept⟩
    | some v =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      exact ⟨trivial, (ih _ _ _ _ _ run).2.trans kept⟩

theorem telescope_keeps_verdicts {T : Type u} {f : TelescopeFn T}
    {ck : check.Checker} {body : U32} {next : T} {out : TelescopeOut}
    (keep : TelescopeVerdicts f) (run : check.Checker.telescope f ck body next = .ok out) :
    verdictFields out.2.en.s = verdictFields ck.en.s :=
  (telescope_loop_keeps_verdicts f keep ck next _ body out run).2

derive_verdicts_frame Kernel.check.Checker.infer_sort
derive_verdicts_frame Kernel.check.Checker.bind
derive_verdicts_frame Kernel.check.Checker.local
derive_verdicts_frame Kernel.inductive.unannotated
derive_verdicts_frame Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.check.Checker.defeq
derive_verdicts_frame Kernel.check.Checker.certify
derive_verdicts_frame Kernel.check.Checker.reduce
derive_verdicts_frame Kernel.check.Checker.whnf
theorem _root_.Kernel.inductive.whnf_fields_loop.verdicts_kept :
    ∀ ck body (fields : alloc.vec.Vec U32) ev ctx (out : TelescopeOut),
      inductive.whnf_fields_loop ck body fields ev ctx = .ok out →
      KeepsVerdicts.keeps ck.en.s out := by
  partial_induct inductive.whnf_fields_loop
  intro loop ih ck body fields ev ctx out run
  obtain ⟨⟨r, middle⟩, walked, run⟩ := bind_eq_ok run
  have kept : verdictFields middle.en.s = verdictFields ck.en.s := by
    refine telescope_keeps_verdicts ?_ walked
    intro capture input i dom binder out run
    expose_verdict_callback run
    obtain ⟨⟨status, next, cap⟩, step, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact (inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.verdicts_kept _ _ _ step).2.1
  cases r with
  | Err err =>
    unwind run
    cases Result.ok_injective run
    exact ⟨trivial, kept⟩
  | Ok info =>
    obtain ⟨more, rest⟩ := info
    peel run as ⟨fields', added⟩
    peel run as ⟨reduced, whnf⟩
    obtain ⟨status, endCheck⟩ := reduced
    have post := (check.Checker.whnf.verdicts_kept _ _ _ whnf).2.trans kept
    cases status with
    | Err err =>
      unwind run
      cases Result.ok_injective run
      exact ⟨trivial, post⟩
    | Ok whnfBody =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at run
      peel run as ⟨node, read⟩
      cases node
      all_goals unwind run
      all_goals first
        | contradiction
        | exact ⟨trivial, (ih endCheck whnfBody fields' ev ctx _ run).2.trans post⟩
        | (cases Result.ok_injective run; exact ⟨trivial, post⟩)

derive_verdicts_frame Kernel.inductive.whnf_fields

theorem _root_.Kernel.inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.verdicts_kept (capture : inductive.RecursorApp.check_rule.closure)
    (args : check.Checker × Usize × U32 × U32) (out : _) (run : inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut capture args = ok out) :
    KeepsVerdicts.keeps args.1.en.s out := by
  obtain ⟨s, n⟩ := capture
  obtain ⟨ck, i, a, b⟩ := args
  unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at run
  iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact ⟨trivial, trivial, rfl⟩
derive_verdicts_frame Kernel.inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnOnceTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.check.Checker.infer
derive_verdicts_frame Kernel.inductive.RecursorApp.check_rule
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnOnceTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.check.Checker.pi
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types_loop
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types
derive_verdicts_frame Kernel.inductive.ind_app
derive_verdicts_frame Kernel.check.Checker.checked_local
derive_verdicts_frame Kernel.inductive.param_locals_loop
derive_verdicts_frame Kernel.inductive.param_locals
derive_verdicts_frame Kernel.inductive.recursive_argument_loop
derive_verdicts_frame Kernel.inductive.recursive_argument
derive_verdicts_frame Kernel.inductive.expose_head
derive_verdicts_frame Kernel.inductive.positive_loop
derive_verdicts_frame Kernel.inductive.positive
derive_verdicts_frame Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.check.Checker.telescope01check_ctorclosure_loop
derive_verdicts_frame Kernel.check.Checker.telescope01check_ctorclosure
derive_verdicts_frame Kernel.inductive.check_ctor_loop
derive_verdicts_frame Kernel.inductive.check_ctor
derive_verdicts_frame Kernel.inductive.check_ctors_loop
derive_verdicts_frame Kernel.inductive.check_ctors
derive_verdicts_frame Kernel.inductive.Recursors.rule_loop
derive_verdicts_frame Kernel.inductive.Recursors.rule
derive_verdicts_frame Kernel.inductive.Recursors.rules_loop
derive_verdicts_frame Kernel.inductive.Recursors.rules
derive_verdicts_frame Kernel.inductive.Recursors.declarations_loop
derive_verdicts_frame Kernel.inductive.Recursors.declarations
derive_verdicts_frame Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnOnceTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.ctor_fields
derive_verdicts_frame Kernel.inductive.minor_premise_loop
derive_verdicts_frame Kernel.inductive.minor_premise
derive_verdicts_frame Kernel.inductive.minor_premises_loop
derive_verdicts_frame Kernel.inductive.minor_premises
derive_verdicts_frame Kernel.inductive.index_locals_loop
derive_verdicts_frame Kernel.inductive.index_locals
derive_verdicts_frame Kernel.inductive.instantiate_pis_loop
derive_verdicts_frame Kernel.inductive.instantiate_pis
derive_verdicts_frame Kernel.inductive.motive_info
derive_verdicts_frame Kernel.inductive.motive_infos_loop
derive_verdicts_frame Kernel.inductive.motive_infos
derive_verdicts_frame Kernel.inductive.binder_locals_loop
derive_verdicts_frame Kernel.inductive.binder_locals
derive_verdicts_frame Kernel.inductive.recursor_declarations
derive_verdicts_frame Kernel.check.Checker.is_prop
derive_verdicts_frame Kernel.inductive.has_unfixed_data_field_loop
derive_verdicts_frame Kernel.inductive.has_unfixed_data_field
derive_verdicts_frame Kernel.inductive.eliminates_only_into_prop
derive_verdicts_frame Kernel.inductive.type_former_telescope_loop
derive_verdicts_frame Kernel.inductive.type_former_telescope
derive_verdicts_frame Kernel.check.Checker.ensure_sort
derive_verdicts_frame Kernel.inductive.check_type_formers_loop
derive_verdicts_frame Kernel.inductive.check_type_formers
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnOnceTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains_loop
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains
derive_verdicts_frame Kernel.inductive.check_formers_and_domains
end EngineVerdictProof

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel EngineVerdictProof

/-- Opening parameter locals keeps the checker store's verdict payload and key. -/
theorem param_locals_verdict_fields {ck ck' : check.Checker} {ty : U32} {count : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (run : inductive.param_locals ck ty count = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.param_locals.verdicts_kept ck ty count (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

theorem check_formers_and_domains_verdict_fields {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize}
    {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (run : inductive.check_formers_and_domains ck inds ctors np params = .ok (r, ck', params')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.check_formers_and_domains.verdicts_kept ck inds ctors np params (r, ck', params') run).2.1
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

theorem check_ctors_verdict_fields {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {res : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic)}
    (run : inductive.check_ctors ck ctors inds params levels res names fields = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.check_ctors.verdicts_kept ck ctors inds params levels res names fields (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

theorem eliminates_only_into_prop_verdict_fields {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {res : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (run : inductive.eliminates_only_into_prop ck inds ctors params res = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.eliminates_only_into_prop.verdicts_kept ck inds ctors params res (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

theorem recursor_declarations_verdict_fields {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {isK : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    (run : inductive.recursor_declarations ck inds ctors shapes recnames recps levels isK elim = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.recursor_declarations.verdicts_kept ck inds ctors shapes recnames recps levels isK elim (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

theorem recursor_rules_preserve_types_verdict_fields {ck ck' : check.Checker}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : inductive.recursor_rules_preserve_types ck d = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.recursor_rules_preserve_types.verdicts_kept ck d (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg Prod.snd kept⟩

end Layered.Check
#print axioms Layered.Check.check_formers_and_domains_verdict_fields
#print axioms Layered.Check.check_ctors_verdict_fields
#print axioms Layered.Check.eliminates_only_into_prop_verdict_fields
#print axioms Layered.Check.recursor_declarations_verdict_fields
#print axioms Layered.Check.recursor_rules_preserve_types_verdict_fields
