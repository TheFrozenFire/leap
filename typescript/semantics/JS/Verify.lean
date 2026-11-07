import JS.Import
import JS.Logic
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
