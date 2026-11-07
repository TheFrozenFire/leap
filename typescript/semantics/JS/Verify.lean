import JS.Import
import JS.Logic
import JS.Verify.State
import JS.Verify.Display

namespace JS.Logic

theorem generated_beq {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem numbers_valid (xs : Array Number) (s : State) :
    ∀ w ∈ xs.toList.map Value.number, w.Valid s := by
  intro w hw
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hw
  trivial

theorem DenseNumbers.of_obj_eq {s s' : State} {l : Loc} {xs : Array Number}
    (ho : s'.obj? l = s.obj? l) (hi : s'.intrinsics = s.intrinsics)
    (h : DenseNumbers s l xs) : DenseNumbers s' l xs := by
  simp only [DenseNumbers, DenseArray, hi, ho] at *
  exact h

/-- A call returning the exact primitive value while preserving the caller's cells. -/
def ReturnsScalar (s : State) (v : Value) : Post Value :=
  ⟨fun w s' => w = v ∧ World s' ∧ Extends s s', fun _ _ => False⟩

theorem Frame.returnsScalar {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}
    {v w : Value} (hF : Frame c Γ env σ) (h : w = v) :
    (StmtPost.ofCall (ReturnsScalar c.s₀ v)).ret w σ :=
  ⟨h, hF.world, hF.ext⟩

theorem Total.returnsScalar {call : Nat → M Value} {s : State} {v : Value}
    (h : Total call (ReturnsScalar s v) s) :
    ∃ k₀ w s', (∀ k, k₀ ≤ k → run (call k) s = (.ok w, s')) ∧ w = v ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, ⟨r, s'⟩, hk, hq⟩ := h.converges
  rcases r with e | w
  · cases e <;> cases hq
  · exact ⟨k₀, w, s', hk, hq⟩

theorem Total.returnsScalar_frame {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc}
    {σ : State} {call : Nat → M Value} {v : Value} {Q : Post Value}
    (hF : Frame c Γ env σ) (h : Total call (ReturnsScalar σ v) σ)
    (hv : ∀ σ, v.Valid σ)
    (hk : ∀ σ', Frame c Γ env σ' → Kept σ σ' → v.Valid σ' → Q.ok v σ') : Total call Q σ := by
  refine Total.mono h (fun w σ' ⟨hv, hw, hx⟩ => ?_) (fun _ _ h => h.elim)
  subst w
  exact hk σ' (hF.extend hw hx) hx.kept (hv σ')

end JS.Logic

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
/-- Proves `type` after introducing its binders, by `tac`; `none` when the tactic leaves goals, fails, or produces `sorry`. -/
def attempt (o : Obligation) : CommandElabM (Option Lean.Expr) := withScope (fun _ => o.scope) do
  let messages := (← get).messages
  let result ← liftTermElabM <| withCurrHeartbeats do
    let goal ← mkFreshExprMVar o.type .syntheticOpaque
    let (_, g) ← goal.mvarId!.introNP o.arity
    tryCatchRuntimeEx
      (do
        let gs ← withoutErrToSorry <| Tactic.run g (Tactic.evalTactic o.proof)
        let value ← instantiateMVars goal
        return if gs.isEmpty && !value.hasSorry && !value.hasMVar then some value else none)
      fun _ => return none
  modify fun s => { s with messages }
  return result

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

theorem Number.equal_self {x : Number} (h : x.isNaN = false) : equal x x = true := by
  unfold equal
  simp only [h, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i ha hb
    rw [ha] at hb
    cases hb
    simp
  · simp

/-- Equal naturals are equal Numbers, also beyond `2^53`, where `ofNat` rounds. -/
@[grind ←] theorem Number.equal_ofNat_of_eq {a b : Nat} (h : a = b) : equal (ofNat a) (ofNat b) = true :=
  h ▸ equal_self (isNaN_ofNat a)

@[ts_simp] theorem JSString.length_mk (units : List UInt16) : (JSString.mk units).length = units.length := rfl

/-- What `const [head, ...tail] = xs` takes apart, put back together. -/
@[ts_simp] theorem head_append_tail {α : Type} {xs : Array α} (h : xs.size ≠ 0) :
    #[xs[0]] ++ xs.extract 1 xs.size = xs := by
  rcases xs with ⟨_ | ⟨a, l⟩⟩
  · simp at h
  · simp

open Lean Meta Elab Tactic

/-- The closing stage of a contract obligation's generated proof: `simp_all` with `ts_simp` and the facts, then `omega` or `grind` with the facts and the unfolding equations `eqs`, or `grind` alone. -/
syntax "ts_auto " "[" term,* "]" " [" term,* "]" : tactic
macro_rules
  | `(tactic| ts_auto [$facts,*] [$eqs,*]) => do
    let simps ← facts.getElems.mapM fun f => `(Lean.Parser.Tactic.simpLemma| $f:term)
    let simps := #[← `(Lean.Parser.Tactic.simpLemma| ts_simp)] ++ simps
    let grinds ← (facts.getElems ++ eqs.getElems).mapM fun f => `(Lean.Parser.Tactic.grindParam| $f:term)
    `(tactic|
      first
        | (simp_all [$simps,*] <;> first | omega | grind [$grinds,*])
        | grind [$grinds,*])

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
