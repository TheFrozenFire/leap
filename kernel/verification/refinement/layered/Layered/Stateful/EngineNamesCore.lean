import Layered.Stateful.EngineNamesHelpers

/-! Name bounds across the evaluator’s mutual fixpoint. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms Layered.Check Layered.Stateful

derive_names_frame Kernel.nbe.Engine.binds_unused
derive_names_frame Kernel.nbe.Engine.absent_arguments
derive_names_frame Kernel.nbe.Engine.nat_predecessor
derive_names_frame Kernel.nbe.Engine.pi_uses_binder

instance : KeepsNames nbe.Engine.step.closure := ⟨fun c x => KeepsNames.keeps c x.1⟩
instance : KeepsNames nbe.Engine.value_type.closure := ⟨fun c x => KeepsNames.keeps c x.1⟩
instance : KeepsNames nbe.Engine.eval_memo.closure := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.eval_memo.closure_1 := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.eval_memo_keyed.closure := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.reduction.Engine.scoped_eval.closure := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.infer.closure := ⟨fun c x => KeepsNames.keeps c x.2.2⟩
instance : KeepsNames nbe.Engine.infer.closure_1 := ⟨fun c x => KeepsNames.keeps c x.2.2.2⟩
instance : KeepsNames nbe.Engine.infer.closure_2 := ⟨fun c x => KeepsNames.keeps c x.2.2.2⟩

/-- A guarded callback keeps the evaluator state in range when the callback does. -/
theorem guarded_keeps_names {α β : Type} [KeepsNames α] {t : NamesFrameContext}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.guarded f en action = .ok out) (ht : TermsPhysOK t.t) (hk : NamesKeyOK t.rows t.t t.key)
    (keep : ∀ (input : nbe.Engine) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsNames.keeps t input → f.call_once action input = .ok output → KeepsNames.keeps t output)
    (hen : KeepsNames.keeps t en) : KeepsNames.keeps t out := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  obtain ⟨het, hcore⟩ := hen
  split at call
  · obtain ⟨⟨f1, self1⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have := Kernel.nbe.Engine.fail_depth_limit.names_kept t _ _ failed ht hk ⟨het, hcore⟩
    exact ⟨trivial, this.2⟩
  · obtain ⟨⟨r, self1⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine (fun h => ⟨h.1, h.2⟩) (keep _ _ ?_ ran)
    exact ⟨het, hcore⟩

/-- A callback run under a fresh binder keeps the evaluator state in range when the callback does. -/
theorem under_keeps_names {α β : Type} [KeepsNames α] {t : NamesFrameContext}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {dom : nbe.V} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.under f en dom action = .ok out) (ht : TermsPhysOK t.t) (hk : NamesKeyOK t.rows t.t t.key)
    (keep : ∀ (input : nbe.Engine) (x : nbe.V) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsNames.keeps t input → f.call_once action (input, x) = .ok output → KeepsNames.keeps t output)
    (hen : KeepsNames.keeps t en) : KeepsNames.keeps t out := by
  unfold nbe.Engine.under at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨x, self1⟩, made, call⟩ := bind_eq_ok call
  have h1 := Kernel.nbe.Engine.fresh.names_kept t _ _ _ _ made ht hk hen
  obtain ⟨⟨r, self2⟩, ran, call⟩ := bind_eq_ok call
  obtain ⟨het1, hcore1⟩ := h1.2
  have h2 : KeepsNames.keeps t (r, self2) := keep _ _ _ ?_ ran
  rotate_left
  · exact ⟨het1, hcore1⟩
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  obtain ⟨het2, hcore2⟩ := h2.2
  split at call
  · obtain ⟨⟨u, self3⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have h3 := Kernel.nbe.diagnostic.Engine.binder_failure.names_kept t _ _ _ failed ht hk ⟨het2, hcore2⟩
    exact ⟨h2.1, h3.2⟩
  · cases Result.ok_injective call
    exact ⟨h2.1, het2, hcore2⟩

theorem names_bind {α β : Type} [KeepsNames α] [KeepsNames β] {t : NamesFrameContext} {a : Result α}
    {k : α → Result β} {out : β} (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsNames.keeps t v)
    (then_ : ∀ v, KeepsNames.keeps t v → k v = .ok out → KeepsNames.keeps t out) :
    KeepsNames.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  exact then_ v (bound v h) h'

/-- `names_bind` carrying a property `P` every branch of the bound value establishes. -/
theorem names_bind_inv {α β : Type} [KeepsNames α] [KeepsNames β] {t : NamesFrameContext} {a : Result α}
    {k : α → Result β} {out : β} (P : α → Prop) (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsNames.keeps t v ∧ P v)
    (then_ : ∀ v, KeepsNames.keeps t v → P v → k v = .ok out → KeepsNames.keeps t out) :
    KeepsNames.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  obtain ⟨hk, hp⟩ := bound v h
  exact then_ v hk hp h'

open Lean Elab Meta Command Tactic


/-- Select the successful slot update whose writeback appears in the goal. -/
elab "names_slot_write" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOf ``SlotNamesIn do throwError "expected a slot name invariant"
  let writeback := tgt.appArg!.getAppFn
  for ld in ← getLCtx do
    let some (_, lhs, rhs) := ld.type.eq? | continue
    unless lhs.isAppOf ``alloc.vec.Vec.index_mut && rhs.isAppOf ``Result.ok do continue
    let x := rhs.appArg!
    unless x.isAppOf ``Prod.mk && x.appArg! == writeback do continue
    let step ← Term.exprToSyntax ld.toExpr
    evalTactic (← `(tactic| exact SlotNamesIn.update (by assumption) $step (by rfl)))
    return
  throwError "no successful slot writeback"


theorem decl_params_slice_names {N : Nat} {d : env.Decl} (h : DeclNamesIn N d) :
    SliceIn N d.params.deref := by
  intro p hp
  exact h.2.1 p (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hp)

theorem slice_first_name_mem {s : Slice U32} {n : U32}
    (h : core.slice.Slice.first s = .ok (some n)) : n ∈ s.val :=
  List.mem_of_head? (Result.ok_injective h)


theorem slice_first_vec_name_mem {v : alloc.vec.Vec U32} {n : U32}
    (h : core.slice.Slice.first v.deref = .ok (some n)) : n ∈ v.val := by
  simpa [alloc.vec.Vec.deref, Slice.from_val] using slice_first_name_mem h

def namesCoreAddCallFact (call : Expr) (c : Expr) (h : FVarId) : TacticM Unit := do
  namesAddCallFact call c h
  if call.isAppOf ``core.slice.Slice.first then
    let saved ← saveState
    try
      let fact ← withMainContext do
        try mkAppM ``slice_first_vec_name_mem #[.fvar h]
        catch _ => mkAppM ``slice_first_name_mem #[.fvar h]
      namesRecordFact fact fun _ => do
        evalTactic (← `(tactic| assumption))
    catch _ => saved.restore

macro "names_closure_rebuild" : tactic =>
  `(tactic|
    (intro closure kept
     rcases closure with ⟨_, _, _, _⟩
     dsimp only at kept ⊢
     first | exact kept | (casesm* _ ∧ _; repeat' first | assumption | apply And.intro)
     done))



/-- Recover the proposition tested by a successful boolean comparison. -/
elab "names_decide_true" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOf ``Eq do throwError "expected an equality from a boolean test"
  for ld in ← getLCtx do
    let some (_, lhs, rhs) := ld.type.eq? | continue
    unless lhs.isAppOfArity ``decide 2 && rhs.isConstOf ``Bool.true do continue
    let p := lhs.getArg! 0
    unless ← isDefEq p tgt do continue
    closeMainGoal `names_decide_true (mkApp3 (mkConst ``of_decide_eq_true) p lhs.appArg! ld.toExpr)
    return
  throwError "no successful boolean test for the equality"

macro "names_core_close" : tactic =>
  `(tactic| first
    | exact True.intro | assumption | phys_bool_absurd | with_reducible rfl
    | exact decl_params_slice_names (by assumption)
    | names_decide_true
    | (names_normalize; all_goals first | names_slot_write | names_close_leaf | names_closure_rebuild))

def namesCoreAssertFact (proof : Expr) : TacticM Unit :=
  namesRecordFact proof fun ob => do
    let saved ← saveState
    try evalTactic (← `(tactic| names_core_close))
    catch _ =>
      saved.restore
      let shown ← withMainContext do ppExpr (← instantiateMVars (← ob.getType))
      let residue ← namesResidue ob
      let decl ← Term.getDeclName?
      let details ← ob.withContext do
        let target ← instantiateMVars (← ob.getType)
        let xs ← (collectFVars {} target).fvarIds.filterM fun x => do
          return !(← inferType (.fvar x)).isConstOf ``NamesFrameContext
        let mut lines : Array MessageData := #[]
        for ld in ← getLCtx do
          if ld.type.approxDepth.toNat > 28 then continue
          if ld.type.find? (fun e => e.isFVar && xs.contains e.fvarId!) |>.isSome then
            lines := lines.push m!"{ld.userName}: {← ppExpr ld.type}"
        pure (MessageData.joinSep lines.toList m!"\n")
      throwError "[{decl}] name obligation not discharged: {shown}{residue}\n{details}"

/-- For a kept function `f` (a closure rebuilder) and a kept `x`, record that `f x` is kept, for each
application `f x` in the goal. -/
def namesApplyBackFrames : TacticM Unit := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOfArity ``KeepsNames.keeps 4 do continue
    let f := ty.appArg!
    unless f.isFVar do continue
    unless (← whnfR (← inferType f)).isForall do continue
    let found ← IO.mkRef (#[] : Array Expr)
    forEachExpr tgt fun e => do
      if e.isApp && e.appFn! == f then found.modify (·.push e.appArg!)
    for x in ← found.get do
      let hb ← Term.exprToSyntax ld.toExpr
      let xs ← Term.exprToSyntax x
      evalTactic (← `(tactic| try have := $hb $xs (by names_core_close)))

/-- The frame for a component, instantiated at its getter or at the function in the
admissibility motive. The getter selects the handle premises in both places. -/
def coreNamesFrameType (getter : Name) (fn : Expr) : MetaM Expr := do
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let frame ← nameFrameType getter fn (Array.replicate arity false)
  let positions := match getter with
    | `Proof.Core.eval_app_loop0 => [10]
    | `Proof.Core.eval_app_loop2 | `Proof.Core.eval_app_loop3 | `Proof.Core.eval_app_loop4 => [3]
    | `Proof.Core.eval_app_loop5_loop0 => [14]
    | _ => []
  if positions.isEmpty then return frame
  forallTelescope frame fun binders goal => do
    let len := mkApp (mkConst ``NamesFrameContext.count) binders[0]!
    let body ← positions.foldrM (fun i acc => do mkArrow (← physHandlePrem binders[i + 1]! len) acc) goal
    mkForallFVars binders body

elab "core_names_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let fn := mkApp (mkConst getter) fs
    let pred ← coreNamesFrameType getter fn
    let value ← mkLambdaFVars #[fs] pred
    addDecl (.defnDecl {
      «name» := getter ++ `names_frame
      levelParams := []
      type := ← inferType value
      value := value
      hints := .regular 0
      safety := .safe })

open Lean.Order in
def mkNamesAdm (getter : Name) : TermElabM Expr := do
  let fnType ← withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs =>
    inferType (mkApp (mkConst getter) fs)
  withLocalDeclD `f fnType fun f => do
    let frame ← coreNamesFrameType getter f
    let pred ← mkLambdaFVars #[f] frame
    let lift := mkApp (mkConst (getter ++ `admissible)) pred
    let admTy ← inferType lift
    let proof ← Term.elabTermEnsuringType (← `(by admissible_call_eq_ok)) admTy.bindingDomain!
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    pure (mkApp lift proof)

-- one elaboration checks the admissibility of every component of the evaluator block
set_option maxHeartbeats 6000000 in
-- Check admissibility for all components of the mutual evaluator.
run_cmd do
  liftTermElabM do
    let names ← physCoreComponents
    let proofs ← names.toList.mapM fun getter => mkNamesAdm getter
    let mut some proof := proofs.getLast? | throwError "empty evaluator block"
    for next in proofs.dropLast.reverse do
      let p ← inferType next
      let q ← inferType proof
      proof ← mkAppOptM ``Lean.Order.admissible_and
        #[p.getArg! 0, p.getArg! 1, p.getArg! 2, q.getArg! 2, next, proof]
    let type ← inferType proof
    let predicate := type.getArg! 2
    addDecl (.defnDecl {
      «name» := `CoreNamesFrames
      levelParams := []
      type := ← inferType predicate
      value := predicate
      hints := .regular 0
      safety := .safe })
    let lvls : List Level := [Level.one]
    let checked := mkApp3 (mkConst ``Lean.Order.admissible lvls) (type.getArg! 0) (type.getArg! 1)
      (mkConst `CoreNamesFrames)
    addDecl (.thmDecl {
      «name» := `CoreNamesFrames.admissible
      levelParams := []
      type := checked
      value := proof })

/-- The name frame of a call inside the evaluator block: the component's frame from `frames`, or a
helper's proved frame. -/
def namesCoreFrameOf (core : Array Name) (frames : Expr) (fn : Expr) (args : Array Expr) (t : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if let some n := fn.constName? then
    if let some i := core.idxOf? n then
      return some (physProjection i core.size frames, #[t] ++ args.extract 1 args.size)
  namesFrameOf none none fn args t

mutual

/-- Record what the frames of the body's returned calls conclude, including callbacks. -/
partial def namesCoreFacts (frames : Expr) (callbacks : Bool) (t ht hk : Expr) (skip : Array FVarId) :
    TacticM Unit := do
  let core ← physCoreComponents
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  let step : FVarId → TacticM Unit := fun h => do
    let info ← withMainContext do
      let some ld := (← getLCtx).find? h | return none
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return none
      unless rhs.isAppOf ``Result.ok do return none
      return some (lhs.consumeMData, rhs)
    let some (lhs, rhs) := info | return
    let head := lhs.getAppFn.constName?.getD .anonymous
    if callbacks && (head == ``nbe.Engine.guarded || head == ``nbe.Engine.under) then
      namesCallback frames (head == ``nbe.Engine.under) h t ht hk skip
      return
    let frame ← withMainContext do namesCoreFrameOf core frames lhs.getAppFn lhs.getAppArgs t
    if let some (frame, args) := frame then
      namesCoreAssertFact (mkApp4 (mkAppN frame args) rhs.appArg! (.fvar h) ht hk)
    -- a fact lemma adds what the frame does not say: for a call without a frame, or one whose
    -- frame leaves out a handle range it returns
    namesCoreAddCallFact lhs t h
  -- a call's frame may need what a call listed after it in the context concludes (a case split
  -- moves the facts it depends on to the end), so the calls are taken in dependency order: after
  -- each call whose returned variables occur in its arguments
  let pending := hyps.filter (!skip.contains ·)
  let edges ← withMainContext do
    -- Tuple destructuring can introduce fresh names related to a call's result by an
    -- equation. A later call can depend on one of those names instead of the result itself.
    let mut aliases : Array (FVarId × Array FVarId) := #[]
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      if lhs.isFVar && rhs.isAppOfArity ``Prod.mk 4 then
        aliases := aliases.push (lhs.fvarId!, (collectFVars {} rhs).fvarIds)
      else if rhs.isFVar && lhs.isAppOfArity ``Prod.mk 4 then
        aliases := aliases.push (rhs.fvarId!, (collectFVars {} lhs).fvarIds)
    pending.mapM fun h => do
      let some ld := (← getLCtx).find? h | return (h, #[], #[])
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return (h, #[], #[])
      unless rhs.isAppOf ``Result.ok do return (h, #[], #[])
      -- the unwound remainder of the body (a `bind` chain) is no call, and has no order
      if lhs.isAppOf ``Aeneas.Std.bind then return (h, #[], #[])
      let mut defs := (collectFVars {} rhs).fvarIds
      let mut i := 0
      while i < defs.size do
        for (tuple, parts) in aliases do
          if tuple == defs[i]! then
            defs := defs ++ parts.filter (!defs.contains ·)
        i := i + 1
      return (h, (collectFVars {} lhs).fvarIds, defs)
  let mut done : Array FVarId := #[]
  let mut rest := edges
  while !rest.isEmpty do
    let ready := rest.filter fun (h, uses, _) =>
      !(rest.any fun (h', _, defs) => h' != h && uses.any defs.contains)
    let next := if ready.isEmpty then #[rest[0]!] else ready
    for (h, _, _) in next do
      step h
      done := done.push h
    rest := rest.filter fun (h, _, _) => !done.contains h

/-- A callback's result keeps the carriers: unwind its body and close it from its calls' frames. -/
partial def namesCallback (frames : Expr) (under : Bool) (h : FVarId) (_t ht hk : Expr) (_skip : Array FVarId) :
    TacticM Unit := do
  let lem := if under then ``under_keeps_names else ``guarded_keeps_names
  let proof ← withMainContext do mkAppM lem #[.fvar h, ht, hk]
  let g ← getMainGoal
  let (newGoal, keep, hen) ← withMainContext do
    let ty ← inferType proof
    let (mvars, _, concl) ← forallMetaTelescope ty
    let factName ← mkFreshUserName `namesCallback
    let g' ← g.assert factName concl (mkAppN proof mvars)
    let (_, g'') ← g'.intro1P
    return (g'', mvars[0]!.mvarId!, mvars[1]!.mvarId!)
  setGoals [hen]
  evalTactic (← `(tactic| names_core_close))
  setGoals [keep]
  -- the callback's own steps are new; the enclosing body's steps are not its business
  let outer ← keep.withContext do return (← getLCtx).getFVarIds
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
    finishNamesCore callback frames false outer
  setGoals [newGoal]

/-- Close one returned case of a component body. -/
partial def finishNamesCore (call : Ident) (frames : Expr) (callbacks : Bool) (skip : Array FVarId := #[]) :
    TacticM Unit := do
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
  let (t, ht, hk) ← namesFrameContext
  evalTactic (← `(tactic| names_split_pairs))
  namesCoreFacts frames callbacks t ht hk skip
  evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))
  namesApplyBackFrames
  let saved ← saveState
  try evalTactic (← `(tactic| names_core_close))
  catch _ =>
    saved.restore
    let residue ← namesResidue (← getMainGoal)
    let decl ← Term.getDeclName?
    throwError "[{decl}] name goal not closed:{residue}"

end

/-- Walk a component body: a bound branch first shows its value keeps the carriers, then the rest
continues from that fact. -/
partial def runCoreNames (call : Ident) (frames : Expr) (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "name frame proof did not terminate"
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
    let matcher ← isMatcherApp x
    unless x.isAppOf ``ite || x.isAppOf ``dite || matcher do return false
    -- A join with an outstanding branch invariant must establish it in each nested branch.
    unless (← getMainTarget).isAppOf ``KeepsNames.keeps do return false
    let ty ← whnfR (← inferType x)
    unless ty.isAppOfArity ``Result 1 do return false
    let value := ty.appArg!
    -- Unwind control values and evaluator continuation tuples carrying raw term slices.
    -- The branch equations preserve the handle bounds that their types alone do not carry.
    let carriesTermSlice := value.find? fun e =>
      e.isAppOfArity ``Slice 1 &&
        (e.appArg!.isConstOf ``U32 || e.appArg!.isAppOfArity ``UScalar 1 &&
          e.appArg!.appArg!.isConstOf ``UScalarTy.U32)
    let optionHandle ←
      if value.isAppOfArity ``Option 1 then isDefEq value.appArg! (mkConst ``U32)
      else pure false
    let projectionContinuation :=
      (← Term.getDeclName?) == some `Proof.Core.projection_type_loop0_loop0.names_step
    if !projectionContinuation && !carriesTermSlice.isSome && !optionHandle &&
        !(matcher && value.isConstOf ``Bool) then
      match ← physJoinInvariant x with
      | some p =>
        let ps ← Term.exprToSyntax p
        evalTactic (← `(tactic| refine names_bind_inv $ps $call ?_ ?_))
      | none => evalTactic (← `(tactic| refine names_bind $call ?_ ?_))
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      runCoreNames call frames (fuel - 1)
      let leftGoals ← getGoals
      setGoals [right]
      let frame := mkIdent (← mkFreshUserName `joinedFrame)
      -- the join carries its frame, and the invariant of its branches when it has one
      let hasInv ← withMainContext do
        let ty ← whnfR (← getMainTarget)
        let .forallE _ _ b1 _ := ty | return false
        let .forallE _ _ b2 _ := b1 | return false
        let .forallE _ d3 _ _ := b2 | return false
        return !(d3.isAppOf ``Eq)
      if hasInv then
        let inv := mkIdent (← mkFreshUserName `joinedInv)
        evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $inv:ident $call:ident))
      else
        evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $call:ident))
      evalTactic (← `(tactic| try simp only [keeps_names_pair, keeps_names_inl, keeps_names_inr] at $frame:ident))
      evalTactic (← `(tactic| try casesm* KeepsNames.keeps _ _ ∧ _))
      runCoreNames call frames (fuel - 1)
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of name obligations"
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
        runCoreNames call frames (fuel - 1)
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else
      finishNamesCore call frames true

elab "core_names_close " call:ident " from " frames:ident : tactic => do
  let framesE ← withMainContext do return (← getLocalDeclFromUserName frames.getId).toExpr
  evalTactic (← `(tactic| core_opaque expose_tuple_aliases))
  -- the walk itself runs with the core block's aliases kept opaque
  -- and with the helpers that have a frame kept as calls, so that their frames apply
  withCanUnfoldPred (fun cfg info => do
    if (`Proof.Core).isPrefixOf info.name && info.name != ``Proof.Core.Functions then
      return false
    if (← getEnv).contains (info.name ++ `names_kept) then return false
    canUnfoldDefault cfg info) (runCoreNames call framesE 500)

-- the generated names extend the extracted closures' names, which repeat `closure`
set_option linter.dupNamespace false in
elab "names_core_steps " ns:ident* : command => do
  for n in ns do
    let component := n.getId
    let getter := mkIdent component
    elabCommand (← `(command| core_names_type $getter))
    let body := mkIdent (component ++ `body)
    let eqBody := mkIdent (component ++ `eq_body)
    let frame := mkIdent (component ++ `names_frame)
    let step := mkIdent (component ++ `names_step)
    let cpf := mkIdent `CoreNamesFrames
    elabWithHeartbeats 15000000 (← `(command|
      theorem $step:ident {fs : Proof.Core.Functions} (frames : $cpf:ident fs) :
          $frame (Proof.Core.body fs) := by
        unfold $frame
        intro c
        intros
        name_phys_call call
        rw [$eqBody:term] at call
        core_opaque dsimp only [$body:term] at call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary,
          scope_backend.PackedNode.impl.kind, scope_backend.PackedNode.extra_index, names_packed_kind_eq,
          names_packed_kind_ne, bind_ok, bind_tc_ok, decide_eq_true_eq, ne_eq, ite_not, core.option.Option.as_mut, core.option.Option.as_ref,
          core.option.Option.take] at call
        core_names_close call from frames))

/-- Elaborate the step theorems of the `i`-th of `n` slices of the evaluator block. -/
elab "names_core_slice " i:num n:num : command => do
  let comps ← liftCoreM physCoreComponents
  let k := (comps.size + n.getNat - 1) / n.getNat
  for c in comps.extract (i.getNat * k) ((i.getNat + 1) * k) do
    let id := mkIdent c
    elabCommand (← `(command| names_core_steps $id:ident))
