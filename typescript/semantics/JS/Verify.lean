import JS.Import
import JS.Shallow
import JS.Verify.State
import JS.Verify.Lib
import JS.Verify.Display


namespace JS
open Lean Elab Command

syntax "verify_commands" command* "end_verify" : command
syntax "ts_source " str " in\n" command : command

elab_rules : command
  | `(verify_commands $cmds:command* end_verify) => do
    for cmd in cmds do
      elabCommand cmd
  | `(ts_source $pos:str in $cmd:command) => do
    let before := (← getThe Command.State).messages
    modify fun s => { s with messages := {} }
    elabCommand cmd
    let messages := (← getThe Command.State).messages
    modify fun s => { s with messages := before }
    for msg in messages.toList do
      logMessage { msg with data := m!"{pos.getString}: {msg.data}" }

namespace Contract
open Lean Meta Elab

open Command Term in
/-- Proves `type` after introducing its binders, by `tac`, without info trees; `none` when the tactic leaves goals, fails, or produces `sorry`. -/
def attempt (o : Obligation) : CommandElabM (Option Lean.Expr) := withScope (fun _ => o.scope) do
  let messages := (← get).messages
  let result : Except MessageData Lean.Expr ← withEnableInfoTree false <| liftTermElabM <| withCurrHeartbeats do
    let goal ← mkFreshExprMVar o.type .syntheticOpaque
    let (_, g) ← goal.mvarId!.introNP o.arity
    tryCatchRuntimeEx
      (do
        let gs ← withoutErrToSorry <| Tactic.run g (Tactic.evalTactic o.proof)
        let value ← instantiateMVars goal
        return if gs.isEmpty && !value.hasSorry && !value.hasMVar then .ok value
          else .error m!"open goals{gs.foldl (fun m g => m ++ m!"\n\n{g}") m!""}")
      fun e => return .error e.toMessageData
  let logged := (← get).messages.toList.filter (·.severity == .error)
  modify fun s => { s with messages }
  match result with
  | .ok value => return some value
  | .error e =>
    if ts.traceObligations.get (← getOptions) then
      logInfoAt o.ref m!"{o.name}: {e}{logged.foldl (fun m msg => m ++ m!"\n{msg.data}") m!""}"
    return none

def addTheorem (name : Name) (type value : Lean.Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Proves every waiting obligation whose dependencies exist; a proved obligation can complete others. -/
partial def discharge : CommandElabM Unit := do
  let ready ← (obligations.getState (← Lean.getEnv)).filterM fun o => do
    return !o.residual && o.deps.all (← Lean.getEnv).contains
  let some o := ready[0]? | return
  modifyEnv fun env => obligations.modifyState env (·.filter (·.name != o.name))
  match ← attempt o with
  | some value => addTheorem o.name o.type value
  | none =>
    if o.generated then logErrorAt o.ref m!"{o.pos}: cannot prove the generated theorem {o.name}"
    else modifyEnv fun env => obligations.modifyState env (·.push { o with residual := true })
  discharge

open Term in
/-- The statement `∀ binders, concl` and its number of binders. -/
def statement (binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (concl : Term) : CommandElabM (Lean.Expr × Nat) :=
  liftTermElabM do
    let (type, arity) ← elabBinders binders fun xs => do
      let t ← elabType concl
      synthesizeSyntheticMVarsNoPostponing
      return (← mkForallFVars xs (← instantiateMVars t), xs.size)
    let type ← instantiateMVars type
    if type.hasMVar then throwError "contract statement has unresolved parts{indentExpr type}"
    return (type, arity)

/-- A contract obligation: proved by its tactic when its dependencies exist, otherwise or on failure left for a user proof `theorem name := …`. -/
syntax (name := tsObligation) "ts_obligation " ident str str str " [" ident,* "] " bracketedBinder* " : " term " := " "by " Lean.Parser.Tactic.tacticSeq : command

/-- A generated theorem whose proof uses obligations; it is added once they are proved. -/
syntax (name := tsTheorem) "ts_theorem " ident str " [" ident,* "] " bracketedBinder* " : " term " := " "by " Lean.Parser.Tactic.tacticSeq : command

def register (name : Ident) (file pos what : String) (deps : Array Ident) (binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder) (concl : Term) (proof : TSyntax ``Lean.Parser.Tactic.tacticSeq) (generated : Bool) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let (type, arity) ← statement binders concl
  let scope ← getScope
  modifyEnv fun env => obligations.modifyState env (·.push {
    name := ns ++ name.getId, type, arity, file, pos, what, deps := deps.map (ns ++ ·.getId), proof, generated,
    scope, ref := verifyRef.getState env })
  discharge

elab_rules : command
  | `(ts_obligation $name $file $pos $what [$deps,*] $binders* : $concl := by $proof) =>
    register name file.getString pos.getString what.getString deps binders concl proof false
  | `(ts_theorem $name $pos [$deps,*] $binders* : $concl := by $proof) =>
    register name "" pos.getString "" deps binders concl proof true

/-- Proves the open obligation `name` of a `verify_ts` command earlier in this file; its statement is the generated one. -/
syntax (name := tsProof) (docComment)? "theorem " ident " := " term : command

open Command Term in
@[command_elab tsProof] def elabProof : CommandElab := fun stx => do
  let id := stx[2].getId
  let names := (← getCurrNamespace).components.foldl (fun ns c => (ns.head! ++ c) :: ns) [Name.anonymous] |>.map (· ++ id)
  let some o := (obligations.getState (← Lean.getEnv)).find? fun o => !o.generated && names.contains o.name
    | if names.any (← Lean.getEnv).contains then throwError "obligation {id} is already proved; remove this theorem"
      else throwError "no open contract obligation named {id}"
  modifyEnv fun env => obligations.modifyState env (·.filter (·.name != o.name))
  let proof : Term := ⟨stx[4]⟩
  let value ← liftTermElabM do
    let value ← match proof with
      | `(by $tac) => do
        let goal ← mkFreshExprMVar o.type .syntheticOpaque
        let (_, g) ← goal.mvarId!.introNP o.arity
        let gs ← Tactic.run g (Tactic.evalTactic tac)
        unless gs.isEmpty do reportUnsolvedGoals gs
        pure goal
      | _ => do
        let v ← elabTermEnsuringType proof o.type
        synthesizeSyntheticMVarsNoPostponing
        pure v
    instantiateMVars value
  unless value.hasSorry || value.hasMVar do
    addTheorem o.name o.type value
    liftTermElabM <| addDocString' o.name .missing (stx[0].getOptional?.map (⟨·⟩))
    discharge

@[command_elab Lean.Parser.Command.eoi] def elabEoi : CommandElab := fun _ => do
  let env ← Lean.getEnv
  for o in obligations.getState env do
    withScope (fun _ => o.scope) do
      if o.residual then
        logErrorAt o.ref m!"{o.pos}: {o.what} not proved: prove `theorem {o.name} := …` in this file{indentExpr o.type}"
      else if !o.generated then
        logErrorAt o.ref m!"{o.pos}: {o.what} waits for {o.deps.filter (!env.contains ·)}"

/-- Lists the open obligations of the contracts in a TypeScript module verified earlier in this file. -/
elab "#ts_obligations " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file ← IO.FS.realPath (dir / path.getString)
  let env ← Lean.getEnv
  let mut open_ := #[]
  for o in obligations.getState env do
    if o.generated then continue
    if (← IO.FS.realPath o.file) == file then
      open_ := open_.push m!"theorem {o.name} -- {o.pos}: {o.what}{if o.residual then m!"" else m!", waits for {o.deps.filter (!env.contains ·)}"}{indentExpr o.type}"
  logInfo (if open_.isEmpty then m!"no open obligations" else MessageData.joinSep open_.toList "\n\n")

end Contract

private def generatorPath : System.FilePath :=
  System.FilePath.mk frontend_path% / ".." / ".." / "parse" / "verify.ts"

/-- Generates shallow models and kernel-checked links for a TypeScript module. -/
elab "verify_ts " path:str : command => withRef path do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let out ← IO.Process.output { cmd := "node", args := #[generatorPath.toString, file.toString] }
  if out.exitCode != 0 then throwError "{out.stderr.trimAsciiEnd}"
  let header := "import JS.Verify\n\n"
  unless out.stdout.startsWith header do throwError "invalid generated Lean header"
  let commands := (out.stdout.drop header.length).toString
  let stx ← ofExcept (Parser.runParserCategory (← Lean.getEnv) `command commands file.toString)
  let before ← Lean.getEnv
  unless (← getOptions).contains `ts.pp do
    modifyScope fun scope => { scope with opts := scope.opts.setBool `ts.pp true }
  modifyEnv fun env => Contract.verifyRef.setState env path
  withReader (fun ctx => { ctx with fileName := file.toString, fileMap := commands.toFileMap }) do
    elabCommand stx
  liftCoreM (Verify.registerModels before)

end JS

namespace JS
open Lean Meta Elab Tactic

private partial def arithmeticFact (type : Lean.Expr) : MetaM Bool := do
  let type ← instantiateMVars type
  if let .forallE _ p (.const ``False _) _ := type then return ← arithmeticFact p
  let args := type.getAppArgs
  match type.getAppFn.constName? with
  | some ``Eq | some ``Ne => return args.size == 3 && ((← whnf args[0]!).isConstOf ``Nat || (← whnf args[0]!).isConstOf ``Int || (← whnf args[0]!).isConstOf ``Bool)
  | some ``LE.le | some ``LT.lt => return args.size == 4 && ((← whnf args[0]!).isConstOf ``Nat || (← whnf args[0]!).isConstOf ``Int)
  | some ``Nat.le | some ``Nat.lt | some ``Int.le | some ``Int.lt => return true
  | some ``Not => arithmeticFact args[0]!
  | some ``And | some ``Or => return (← arithmeticFact args[0]!) && (← arithmeticFact args[1]!)
  | _ => return type.isConstOf ``False

/-- Numeric side conditions use arithmetic facts without unfolding simulation invariants. -/
elab "ts_omega " pos:str : tactic => do
  try
    evalTactic (← `(tactic| try simp only [JS.Loc, JS.EnvLoc, JS.Logic.Ctx.call_s₀] at *))
    liftMetaFinishingTactic fun goal => do
      let some goal ← goal.falseOrByContra | return ()
      goal.withContext do
        let facts ← (← getLocalHyps).toList.filterM fun h => do arithmeticFact (← inferType h)
        let type ← goal.getType
        let proof ← mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts proof.mvarId! {}
        let lemma ← mkAuxTheorem type (← instantiateMVars proof) (zetaDelta := false)
        goal.assign lemma
  catch e => throwError "{pos.getString}: cannot prove arithmetic obligation: {← e.toMessageData.toString}"

end JS

namespace JS

/-! The lemmas `ts_auto` adds to the default `simp` and `grind` sets. -/

/-- `Option.bind_some` as a rewrite that is not definitional for `simp`: used definitionally, the kernel checks `(some k).bind f` against `f k` by unfolding `f`, which can recurse too deeply. -/
@[ts_model] theorem Shallow.bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a := by
  rw [Option.bind_some]

/-- `Option.map_some` as a rewrite that is not definitional for `simp`, like `bind_some'`. -/
@[ts_model] theorem Shallow.map_some' {α β : Type} (a : α) (f : α → β) : (some a).map f = some (f a) := by
  rw [Option.map_some]

attribute [ts_model] Shallow.SM.seq Shallow.SM.bind Shallow.SM.step Shallow.SM.skip Shallow.SM.ite Shallow.SM.lift
  Shallow.SM.ret Shallow.SM.retWith Shallow.SM.brk Shallow.SM.cont Shallow.runModel Shallow.safe Shallow.iadd
  Shallow.isub Shallow.imul Shallow.isar1 Shallow.ihalf Shallow.idx Shallow.read Shallow.upd Shallow.len
  Shallow.toIntP_floor_half Shallow.lt Shallow.gt Shallow.le Shallow.ge Shallow.eq beq_iff_eq Shallow.arrayOf Shallow.sliceA Shallow.pushA Shallow.slen Shallow.sidx Shallow.headTail Shallow.tmpl List.zip_cons_cons
  List.zip_nil_left List.zip_nil_right JSString.length_append Option.bind_none Option.map_none Option.map_id' Option.map_id
  List.size_toArray List.length_cons List.length_nil Array.size_empty Array.size_push Array.size_append Array.append_empty Array.empty_append Array.extract_size Nat.zero_le
  Int.natAbs_zero Int.natAbs_neg Int.toNat_zero Int.toNat_one Int.toNat_natCast Option.getD_none Option.getD_some reduceIte reduceDIte
  Int.reduceAdd Int.reduceSub Int.reduceMul Int.reduceNeg Int.reduceLE Int.reduceLT Nat.reducePow Nat.reduceLeDiff

@[ts_model] theorem Shallow.toNum_number (n : Number) : Shallow.Numeric.toNum n = n := rfl
@[ts_model] theorem Shallow.toNum_int (i : Int) : Shallow.Numeric.toNum i = Number.ofInt i := rfl
@[ts_model] theorem Shallow.toNum_option (x : Option Number) : Shallow.Numeric.toNum x = Shallow.num x := rfl
@[ts_model] theorem Shallow.natAbs_lit (n : Nat) : Int.natAbs (no_index (OfNat.ofNat n : Int)) = OfNat.ofNat n := rfl
@[ts_model] theorem Shallow.num_some (n : Number) : Shallow.num (some n) = n := rfl
@[ts_model] theorem Shallow.eqU_some (n t : Number) : Shallow.eqU (some n) t = Number.equal n t := rfl
@[ts_model] theorem Shallow.eqU_none (t : Number) : Shallow.eqU none t = false := rfl

/-- The length of a string literal. -/
dsimproc [ts_model] Shallow.reduceLiteralLength (JSString.length (JSString.ofString _)) := fun e => do
  let_expr JSString.length a ← e | return .continue
  let_expr JSString.ofString l ← a | return .continue
  let .lit (.strVal str) := l | return .continue
  return .done (Lean.mkNatLit (JSString.ofString str).length)

theorem Shallow.ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem Shallow.ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]
theorem Shallow.dite_pos {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : c) : dite c a b = a h := by simp [h]
theorem Shallow.dite_neg {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : ¬c) : dite c a b = b h := by simp [h]

open Lean Meta Elab Tactic

/-- `simp` with `ts_model`, deciding the tests of `if`s by a hypothesis or `omega`. -/
syntax "ts_model_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ts_model_simp $[$loc]?) => `(tactic| simp (disch := first | assumption | omega | (simp only [ts_measure, Array.size_extract] at *; omega)) only [ts_model, Shallow.ite_pos,
      Shallow.ite_neg, Shallow.dite_pos, Shallow.dite_neg, decide_eq_true, decide_eq_false, decide_eq_true_eq, decide_eq_false_iff_not, Option.some.injEq, reduceCtorEq,
      Shallow.Res.ok.injEq, Shallow.Res.ret.injEq, Shallow.Res.brk.injEq, and_true, true_and, and_self, not_true_eq_false, not_false_eq_true,
      imp_false, false_implies, implies_true, Bool.true_eq_false, Bool.false_eq_true, exists_eq', exists_eq_left', and_imp,
      forall_eq', forall_apply_eq_imp_iff, id] $[$loc]?)

/-- Whether `e` branches: an `if`, a `decide` or a `match`. -/
def branches (e : Lean.Expr) (env : Environment) : Bool :=
  e.isAppOf ``ite || e.isAppOf ``dite || e.isAppOf ``Decidable.decide || (Meta.isMatcherAppCore? env e).isSome

def simpleTerm (env : Environment) (y : Lean.Expr) : Bool :=
  !y.hasLooseBVars && !y.hasMVar && (y.find? (branches · env)).isNone

def ctorApp (env : Environment) (y : Lean.Expr) : Bool :=
  match y.getAppFn.constName? with
  | some c => (env.find? c).any (·.isCtor)
  | none => false

/-- A smallest subterm of `y` that is a value of type `Option`, `Bool` or `Res` and not a constructor application. -/
partial def smallestValue (env : Environment) (y : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for a in y.getAppArgs do
    if let some z ← smallestValue env a then return some z
  if !simpleTerm env y || ctorApp env y || !y.getAppFn.isConst then return none
  let t ← whnfR (← inferType y)
  return if t.isAppOf ``Option || t.isConstOf ``Bool || t.isAppOf ``Shallow.Res then some y else none

/-- An open test or value that a branch of the term `x` depends on: the test of an `if` or `decide`, or, in a discriminant of a `match`, a smallest value of type `Option`, `Bool` or `Res` that is not a constructor application; neither has branches. `true` for a test. -/
def splitAt (env : Environment) (x : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  let simple := simpleTerm env
  let ctor := ctorApp env
  if (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5) && simple (x.getArg! 1) then return some (x.getArg! 1, true)
  if x.isAppOfArity ``Decidable.decide 2 && simple (x.getArg! 0) then return some (x.getArg! 0, true)
  let some info := Meta.isMatcherAppCore? env x | return none
  for d in x.getAppArgs.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs) do
    if simple d && !ctor d then
      if let some z ← smallestValue env d then return some (z, false)
  return none

/-- The first open test or value of `e`, by `splitAt`. -/
partial def splitCandidate (env : Environment) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  if let some r ← splitAt env e then return some r
  match e with
  | .app f a => return (← splitCandidate env f) <|> (← splitCandidate env a)
  | .lam _ t b _ | .forallE _ t b _ => return (← splitCandidate env t) <|> (← splitCandidate env b)
  | .letE _ t v b _ => return (← splitCandidate env t) <|> (← splitCandidate env v) <|> (← splitCandidate env b)
  | .mdata _ b | .proj _ _ b => splitCandidate env b
  | _ => return none

/-- Side conditions of the facts `ts_exec` applies: a hypothesis, arithmetic with the lengths of permuted lists, or `simp_all`. -/
elab "ts_side" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``List.Perm 3 then
      evalTactic (← `(tactic| have := List.Perm.length_eq $(mkIdent d.userName)))
  let lengths ← `(tactic| (simp only [ts_model, ts_measure, Array.size_extract, Array.length_toList, List.length_append, Array.toList_append] at *; omega))
  evalTactic (← `(tactic| first | assumption | omega | ($lengths:tactic) | (simp_all; done)))

/-- Applies the fact `f`, a theorem `∀ xs, hyps → ∃ r, g xs = some r ∧ post`, to the call `call` of `g`, proving `hyps` by `ts_side`, and rewrites the call to its result everywhere. -/
def useFact (f : Term) (call : Lean.Expr) : TacticM Bool := do
  let s ← saveState
  try
    let fe ← Term.elabTerm f none
    let n := (← inferType fe).getForallArity
    let args := call.getAppArgs
    if n < args.size then throwError "no fact"
    let argStx ← args.mapM fun a => Term.exprToSyntax a
    let sides ← (List.replicate (n - args.size) ()).toArray.mapM fun _ => `(by ts_side)
    let r := mkIdent (← mkFreshUserName `r)
    let hr := mkIdent (← mkFreshUserName `h)
    let hp := mkIdent (← mkFreshUserName `h)
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| obtain ⟨$r, $hr, $hp⟩ := $f $argStx* $sides*))
    let ok ← withMainContext do
      let some d := (← getLCtx).findFromUserName? hr.getId | return false
      let some (_, lhs, _) := (← instantiateMVars d.type).eq? | return false
      isDefEq lhs call
    unless ok do throwError "no fact"
    let others := (← getMainDecl).lctx.foldl (init := #[]) fun hs d =>
      if d.isImplementationDetail || d.userName == hr.getId then hs else hs.push (mkIdent d.userName)
    evalTactic (← `(tactic| simp only [$hr:ident] at $(others.map (⟨·.raw⟩)):term* ⊢))
    return true
  catch _ =>
    s.restore
    return false

/-- One step of `ts_exec` on the main goal: `ts_model_simp` at the goal and the hypotheses, else substituting an equation of a variable or taking apart a conjunction, existential or disjunction, else a case split on an open test or value, which the next steps decide by the new hypothesis. -/
def tsExecStep (facts : Array Term) : TacticM Bool := do
  let attempt (tac : Syntax) : TacticM Bool := do
    let s ← saveState
    if Contract.ts.traceObligations.get (← getOptions) then logInfo m!"ts_exec: {tac}"
    try evalTactic tac; return true catch _ => s.restore; return false
  -- Hypotheses are referred to by name: shadowed and inaccessible ones get unique names first.
  let mut g ← getMainGoal
  let mut seen : NameSet := {}
  for d in (← g.getDecl).lctx.decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    if d.userName.hasMacroScopes || seen.contains d.userName then
      g ← g.rename d.fvarId (← mkFreshUserName d.userName.eraseMacroScopes)
    seen := seen.insert d.userName
  replaceMainGoal [g]
  let hyps := (← getMainDecl).lctx.foldl (init := #[]) fun hs d => if d.isImplementationDetail then hs else hs.push d
  -- `ts_model_simp`, kept only when it changes the goals.
  let simpAt (tac : Syntax) : TacticM Bool := do
    let s ← saveState
    let before ← getGoals
    let types ← before.mapM fun g => do instantiateMVars (← g.getType)
    let hyps ← before.mapM fun g => g.withContext do (← getLCtx).foldlM (init := #[]) fun hs d => do return hs.push (← instantiateMVars d.type)
    unless ← attempt tac do return false
    let after ← getGoals
    if after.length == before.length then
      let types' ← after.mapM fun g => do instantiateMVars (← g.getType)
      let hyps' ← after.mapM fun g => g.withContext do (← getLCtx).foldlM (init := #[]) fun hs d => do return hs.push (← instantiateMVars d.type)
      if types' == types && hyps' == hyps then
        s.restore
        return false
    return true
  -- One pass of `ts_model_simp` over the goal and every hypothesis.
  let mut progress ← simpAt (← `(tactic| ts_model_simp))
  for d in hyps do
    if (← getGoals).isEmpty then return true
    if ((← getMainDecl).lctx.findFromUserName? d.userName).isNone then continue
    if ← simpAt (← `(tactic| ts_model_simp at $(mkIdent d.userName):ident)) then progress := true
  if progress then return true
  for d in hyps do
    let t ← whnfR (← instantiateMVars d.type)
    let h := mkIdent d.userName
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
      let a := mkIdent (← mkFreshUserName `h)
      let b := mkIdent (← mkFreshUserName `h)
      if ← attempt (← `(tactic| obtain ⟨$a, $b⟩ := $h:ident)) then return true
    if let some (_, a, b) := t.eq? then
      if (b.isFVar && !a.containsFVar b.fvarId!) || (a.isFVar && !b.containsFVar a.fvarId!) then
        if ← attempt (← `(tactic| subst $h:ident)) then return true
    if t.isAppOfArity ``Or 2 then
      let a := mkIdent (← mkFreshUserName `h)
      if ← attempt (← `(tactic| rcases $h:ident with $a:ident | $a:ident)) then return true
  let env ← Lean.getEnv
  let types := #[← instantiateMVars (← getMainTarget)] ++ (← hyps.mapM fun d => instantiateMVars d.type)
  let some (x, test) ← withMainContext <| types.findSomeM? (fun e => (splitCandidate env e : MetaM _)) | return false
  if Contract.ts.traceObligations.get (← getOptions) then logInfo m!"ts_exec: split {x}"
  let h := mkIdent (← mkFreshUserName `h)
  if !test && x.getAppFn.isConst then
    for f in facts do
      if ← withMainContext (useFact f x) then return true
  let x ← withMainContext <| Term.exprToSyntax x
  if test then
    attempt (← `(tactic| by_cases $h:ident : $x))
  else
    let y := mkIdent (← mkFreshUserName `y)
    attempt (← `(tactic| (generalize $h:ident : $x = $y at *; cases $y:ident)))

/-- Repeats `tsExecStep` on each goal, at most `fuel` times. -/
partial def tsExec (facts : Array Term) (fuel : Nat) : TacticM Unit := do
  if fuel = 0 then return
  let gs ← getUnsolvedGoals
  let mut out := #[]
  for g in gs do
    setGoals [g]
    if ← tsExecStep facts then
      tsExec facts (fuel - 1)
    out := out ++ (← getUnsolvedGoals)
  setGoals out.toList

/-- Runs a model on a symbolic state: `simp` with `ts_model`, deciding the tests of `if`s by a hypothesis or `omega`, the `facts` at calls, and case splits where a test or a value stays open. -/
elab "ts_exec " "[" facts:term,* "]" : tactic => tsExec facts.getElems 64

open Lean Meta Elab Tactic

/-- The closing stage of a contract obligation's generated proof: `simp_all` with `ts_simp` and the facts, then `omega` or `grind` with the facts, the unfolding equations `eqs` and the lengths of permuted lists, or `grind` alone. -/
syntax "ts_auto " "[" term,* "]" " [" term,* "]" : tactic
macro_rules
  | `(tactic| ts_auto [$facts,*] [$eqs,*]) => do
    let simps ← facts.getElems.mapM fun f => `(Lean.Parser.Tactic.simpLemma| $f:term)
    let simps := #[← `(Lean.Parser.Tactic.simpLemma| ts_simp), ← `(Lean.Parser.Tactic.simpLemma| ts_measure)] ++ simps
    let grinds ← (facts.getElems ++ eqs.getElems).mapM fun f => `(Lean.Parser.Tactic.grindParam| $f:term)
    let grinds := grinds.push (← `(Lean.Parser.Tactic.grindParam| List.Perm.length_eq))
    `(tactic|
      first
        | (simp_all [$simps,*] <;> first | omega | grind [$grinds,*])
        | grind [$grinds,*])

/-- A loop body without `break` statements never leaves by `break`. -/
macro "ts_no_break" : tactic => `(tactic| repeat' (first | apply Shallow.SM.NoBrk.seq | apply Shallow.SM.NoBrk.ite | apply Shallow.SM.NoBrk.whileLoop | apply Shallow.SM.NoBrk.step | apply Shallow.SM.NoBrk.skip | apply Shallow.SM.NoBrk.lift | apply Shallow.SM.NoBrk.ret | apply Shallow.SM.NoBrk.retWith | apply Shallow.SM.NoBrk.cont))

/-- A loop body without `return` statements never leaves by `return`. -/
macro "ts_no_return" : tactic => `(tactic| repeat' (first | apply Shallow.SM.NoRet.seq | apply Shallow.SM.NoRet.ite | apply Shallow.SM.NoRet.whileLoop | apply Shallow.SM.NoRet.step | apply Shallow.SM.NoRet.skip | apply Shallow.SM.NoRet.lift | apply Shallow.SM.NoRet.brk | apply Shallow.SM.NoRet.cont))

/-- Runs the loop with the measure `μ` in the goal or a hypothesis on its state `s`: adds `exit s (by simp only [ts_model, entry, …] at *)`, the loop's outcome from the invariant at its entry, generalizes the outcome to `r` and cases on it. -/
elab "ts_loop " μ:ident " (" exit:term ") " "[" eqs:term,* "]" : tactic => do
  let m ← realizeGlobalConstNoOverloadWithInfo μ
  let loop ← withMainContext do
    let mut types := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do types := types.push (← instantiateMVars d.type)
    let isLoop (e : Lean.Expr) : Bool := !e.hasLooseBVars && (
      (e.isAppOfArity ``Shallow.SM.whileLoop 7 && (e.getArg! 3).isConstOf m) ||
      (e.isAppOfArity ``Shallow.SM.forLoop 8 && (e.getArg! 3).isConstOf m))
    let some loop := types.findSome? (·.find? isLoop) | throwError "no run of the loop with the measure {m} from a known state"
    return loop
  let s ← Term.exprToSyntax loop.appArg!
  let call ← Term.exprToSyntax loop
  let simps ← eqs.getElems.mapM fun f => `(Lean.Parser.Tactic.simpLemma| $f:term)
  let h := mkIdent `hexit
  evalTactic (← `(tactic| have $h := $exit $s (by simp only [ts_model, $simps,*] <;> rfl)))
  evalTactic (← `(tactic| generalize $call = r at *))
  evalTactic (← `(tactic| cases r <;> simp only [Shallow.SM.LoopExit, reduceCtorEq, ne_eq, not_true_eq_false,
    false_and, true_and, and_false, exists_const, exists_false, or_false, Shallow.Res.ok.injEq, forall_eq', forall_const,
    imp_false, not_false_eq_true, false_implies, implies_true, $simps,*] at $h:ident))

/-- Replaces the call of the loop model `loop` in the goal and the hypotheses by the tuple of the loop's final variables `xs`. -/
elab "ts_loop_result " loop:ident " (" xs:ident* ")" : tactic => do
  let c ← realizeGlobalConstNoOverloadWithInfo loop
  let arity := (← getConstInfo c).type.getForallArity
  evalTactic (← `(tactic| try simp only [] at *))
  let call ← withMainContext do
    let mut types := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do types := types.push (← instantiateMVars d.type)
    let some call := types.findSome? (·.find? (·.isAppOfArity c arity)) | throwError "no call of {c}"
    Term.exprToSyntax call
  if h : xs.size = 1 then
    evalTactic (← `(tactic| generalize $call = $(xs[0]) at *))
  else
    evalTactic (← `(tactic| generalize $call = r at *))
    evalTactic (← `(tactic| obtain ⟨$xs,*⟩ := r))
  evalTactic (← `(tactic| try simp only [] at *))

end JS
