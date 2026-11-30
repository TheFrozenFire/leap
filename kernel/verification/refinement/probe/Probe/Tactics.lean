import Lean
import Aeneas

/-!
# Probe Tactics: Admissibility, Monad-Step, and Store/Engine Preservation

Three lightweight, fast tactics for Aeneas-extracted evaluator proofs:
1. `admissible_spec` / `admissible_struct` — automatic CCPO admissibility over `MutualTuple`.
2. `mstep` / `mstep_ok` / `mstep_skip` / `err_done` — safe `Aeneas.Std.Result` monad stepping
   without `change (do ...)` blocks or higher-order `bind_eq_ok` misfires.
3. Structure-preservation helpers for `EngineExtends` / `StoreInv`.
-/

open Lean Elab Tactic Meta
open Aeneas Aeneas.Std Aeneas.Std.Result

namespace Probe.Tactics

/-! ### 1. Flat-CPO admissibility lemmas & tactics -/

unseal Result in
theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    change Aeneas.Std.bind (Result.vis i k) f = Result.ok y at h
    exact (vis_not_ok ((bind_vis i k f).symm.trans h)).elim
  | div =>
    change Aeneas.Std.bind Result.div f = Result.ok y at h
    exact (div_not_ok ((bind_div f).symm.trans h)).elim

section
unseal Result
theorem admissible_result_ok {α : Type _} (P : α → Prop) :
    @Lean.Order.admissible (Result α) inferInstance
      (fun r => ∀ a, r = Result.ok a → P a) := by
  intro c hchain hmem a ha
  exact hmem (Result.ok a) (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain ha) a rfl

theorem admissible_result_eq {α : Type _} (a : α) (P : Prop) :
    @Lean.Order.admissible (Result α) inferInstance
      (fun r => r = Result.ok a → P) := by
  intro c hchain hmem ha
  exact hmem (Result.ok a) (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain ha) rfl
end

theorem admissible_pi_prop {α : Type _} {β : Type _} {iβ : Lean.Order.CCPO β}
    {P : α → β → Prop}
    (h : ∀ a, @Lean.Order.admissible β iβ (P a)) :
    @Lean.Order.admissible β iβ (fun x => ∀ a, P a x) := by
  intro c hc hmem a
  exact h a c hc (fun x hx => hmem x hx a)

theorem admissible_imp_const {β : Type _} {iβ : Lean.Order.CCPO β}
    {Q : Prop} {P : β → Prop}
    (h : Q → @Lean.Order.admissible β iβ P) :
    @Lean.Order.admissible β iβ (fun x => Q → P x) := by
  intro c hc hmem hq
  exact h hq c hc (fun x hx => hmem x hx hq)

theorem admissible_and {β : Type _} [Lean.Order.CCPO β]
    {P Q : β → Prop}
    (hP : @Lean.Order.admissible β _ P)
    (hQ : @Lean.Order.admissible β _ Q) :
    @Lean.Order.admissible β _ (fun x => P x ∧ Q x) := by
  intro c hc hmem
  exact ⟨hP c hc (fun x hx => (hmem x hx).1), hQ c hc (fun x hx => (hmem x hx).2)⟩

theorem admissible_apply_arg {A : Type} {B : Type} {iB : Lean.Order.CCPO B}
    (a : A) {P : B → Prop} (h : @Lean.Order.admissible B iB P) :
    @Lean.Order.admissible (A → B) (@Lean.Order.instCCPOPi A (fun _ => B) (fun _ => iB))
      (fun fn => P (fn a)) :=
  @Lean.Order.admissible_apply A (fun _ => B) (fun _ => iB) (fun _ b => P b) a h

/-- Automatically prove `@Lean.Order.admissible β iβ P` for any Aeneas function spec
    `fun fn => ∀ a₁ ..., H₁ → ... → ∀ r₁ ..., fn a₁ ... = Result.ok (r₁, ...) → Post ...`. -/
elab "admissible_spec" : tactic => do
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "admissible_spec: out of fuel"
    | fuel + 1 => do
    let g ← getMainGoal
    let action ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let args := ty.getAppArgs
      if args.size < 3 then throwError "admissible_spec: expected Lean.Order.admissible, got {ty}"
      let pExpr := args[2]!
      let bTy := args[0]!
      let pLam ← do
        let p' ← whnf pExpr
        if p'.isLambda then pure p'
        else
          withLocalDeclD `fn bTy fun fn => do
            let body ← whnf (mkApp pExpr fn)
            mkLambdaFVars #[fn] body
      let .lam fnName fnTy body _ := pLam | throwError "admissible_spec: expected lambda {pLam}"
      let body' ← withLocalDeclD fnName fnTy fun fn => do
        let b := body.instantiate1 fn
        let b' ← whnf b
        mkLambdaFVars #[fn] b'
      let .lam _ _ body'' _ := body' | unreachable!
      if !body''.isForall then
        throwError "admissible_spec: cannot handle body {body''}"
      let dom := body''.bindingDomain!
      let isDomProp ← withLocalDeclD fnName fnTy fun fn => isProp (dom.instantiate1 fn)
      if isDomProp then
        if dom.hasLooseBVar 0 then
          let eqArgs := dom.getAppArgs
          if eqArgs.size == 3 then
            return Sum.inr eqArgs[1]!.getAppArgs
          else
            throwError "admissible_spec: unexpected dependent Prop binder {dom}"
        else
          return Sum.inl true
      else
        return Sum.inl false
    match action with
    | Sum.inl true =>
      evalTactic (← `(tactic| refine Probe.Tactics.admissible_imp_const fun _ => ?_))
      loop fuel
    | Sum.inl false =>
      evalTactic (← `(tactic| refine Probe.Tactics.admissible_pi_prop fun _ => ?_))
      loop fuel
    | Sum.inr fnArgs =>
      for arg in fnArgs do
        liftMetaTactic fun g => do
          let ty ← instantiateMVars (← g.getType)
          let gArgs := ty.getAppArgs
          let fnTy := gArgs[0]!
          let pExpr := gArgs[2]!
          let .forallE _ aTy bTy _ := fnTy | throwError "admissible_spec: expected arrow type {fnTy}"
          let pNew ← withLocalDeclD `y bTy fun y => do
            let pBody ← whnf pExpr
            let .lam fnN _ body _ := pBody | throwError "admissible_spec: expected lam {pBody}"
            withLocalDeclD fnN fnTy fun fn => do
              let inst := body.instantiate1 fn
              let target := mkApp fn arg
              let replaced := inst.replace fun e => if e == target then some y else none
              mkLambdaFVars #[y] replaced
          let iFn ← whnfCore gArgs[1]!
          let iB ← do
            if iFn.isAppOf ``Lean.Order.instCCPOPi && iFn.getAppNumArgs >= 3 then
              whnfCore (mkApp (iFn.getAppArgs[2]!) arg)
            else
              synthInstance (← mkAppM ``Lean.Order.CCPO #[bTy])
          let app := mkAppN (mkConst ``Probe.Tactics.admissible_apply_arg) #[aTy, bTy, iB, arg, pNew]
          g.apply app
      evalTactic (← `(tactic| exact Probe.Tactics.admissible_result_eq _ _))
  loop 32

/-- Automatically prove `@Lean.Order.admissible MutualTuple instCCPO_mutual (S ...)` for any
    structure `S` whose field names `<f>` correspond to `Probe.Mutual.admissible_proj_<f>`. -/
elab "admissible_struct" : tactic => do
  evalTactic (← `(tactic| intro c hc hmem))
  let g ← getMainGoal
  let structName ← g.withContext do
    let ty ← whnf (← g.getType)
    let some sn := ty.getAppFn.constName? | throwError "admissible_struct: goal is not a structure: {ty}"
    pure sn
  let env ← getEnv
  let some info := getStructureInfo? env structName
    | throwError "admissible_struct: {structName} is not a structure"
  evalTactic (← `(tactic| constructor))
  for fieldName in info.fieldNames do
    let admName := Name.mkStr2 "Probe" "Mutual" |>.str ("admissible_proj_" ++ fieldName.toString)
    let admId := mkIdent admName
    let fieldId := mkIdent fieldName
    evalTactic (← `(tactic|
      exact $admId _ (by admissible_spec) c hc (fun x hx => (hmem x hx).$fieldId)))

/-! ### 2. Safe monad-step tactics for `Aeneas.Std.Result` -/

/-- Lightly normalize the LHS of `h : lhs = Result.ok rhs`:
    reduces `let`, `match` on constructors, `if true/false`, and `Result.ok a >>= f`
    without unfolding user definitions. -/
def normResultHyp (hName : Name) : TacticM Unit := do
  let hId := mkIdent hName
  evalTactic (← `(tactic|
    try simp only [Aeneas.Std.lift, Aeneas.Std.Result.bind_ok, Bool.false_eq_true,
      not_false_eq_true, not_true_eq_false, ↓reduceIte] at $hId:ident))

/-- Check whether `h : lhs = Result.ok rhs` has a syntactic `Bind.bind` / `Result.bind` at the
    head of `lhs` (after reducible zeta/match normalization), and zeta-reduce leading `let`s if needed. -/
def prepareHeadBind (hName : Name) : TacticM Unit := do
  normResultHyp hName
  let g ← getMainGoal
  let needsDsimp ← g.withContext do
    let some ldecl := (← getLCtx).findFromUserName? hName
      | throwError "mstep: hypothesis `{hName}` not found"
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | throwError "mstep: `{hName}` is not an equality: {ty}"
    let fn := lhs.getAppFn
    if fn.isConstOf `Bind.bind || fn.isConstOf `Aeneas.Std.Result.bind then
      return false
    let lhs' ← withTransparency .reducible (whnfCore lhs)
    let fn' := lhs'.getAppFn
    if !(fn'.isConstOf `Bind.bind || fn'.isConstOf `Aeneas.Std.Result.bind) then
      throwError "mstep: LHS of `{hName}` is not a bind (head is `{fn'}`): {lhs'}"
    return true
  if needsDsimp then
    let hId := mkIdent hName
    evalTactic (← `(tactic| dsimp only at $hId:ident))
    normResultHyp hName

/-- `mstep h => pat, hstep`: safely peel one monadic bind from `h : (do let x ← m; f x) = ok r`,
    normalizing leading `let`/`if`/`lift`/`ok >>=`, binding `pat` and `hstep : m = ok pat`, and
    updating `h` to `f pat = ok r`. Never misfires via higher-order unification! -/
syntax "mstep " ident " => " rcasesPat ", " ident : tactic
elab_rules : tactic
  | `(tactic| mstep $h => $pat, $hstep) => do
    prepareHeadBind h.getId
    evalTactic (← `(tactic| obtain ⟨$pat, $hstep, $h⟩ := Probe.Tactics.bind_eq_ok $h))

/-- `mstep_skip h` / `mstep_skip n h`: peel `n` unused bind steps from `h`. -/
syntax "mstep_skip " ident : tactic
syntax "mstep_skip " num ident : tactic
elab_rules : tactic
  | `(tactic| mstep_skip $h:ident) => do
    prepareHeadBind h.getId
    evalTactic (← `(tactic| obtain ⟨_, _, $h⟩ := Probe.Tactics.bind_eq_ok $h))
  | `(tactic| mstep_skip $n:num $h:ident) => do
    for _ in [:n.getNat] do
      prepareHeadBind h.getId
      evalTactic (← `(tactic| obtain ⟨_, _, $h⟩ := Probe.Tactics.bind_eq_ok $h))

/-- `mstep_ok h`: close `h : Result.ok a = Result.ok b` by `ok_injective`, splitting constructors/tuples and
    substituting into the goal (using a fresh internal name to avoid shadowing resurrection). -/
macro "mstep_ok " h:ident : tactic =>
  `(tactic| (
    try simp only [Aeneas.Std.lift, Aeneas.Std.Result.bind_ok, Bool.false_eq_true,
      not_false_eq_true, not_true_eq_false, ↓reduceIte] at $h:ident
    have h_ok_inj__ := Aeneas.Std.Result.ok_injective $h
    first
    | cases h_ok_inj__
    | obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h_ok_inj__
    | obtain ⟨rfl, rfl, rfl, rfl⟩ := h_ok_inj__
    | obtain ⟨rfl, rfl, rfl⟩ := h_ok_inj__
    | obtain ⟨rfl, rfl⟩ := h_ok_inj__
    | (simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq] at h_ok_inj__;
       try obtain ⟨rfl, rfl, rfl⟩ := h_ok_inj__;
       try obtain ⟨rfl, rfl⟩ := h_ok_inj__)))

/-- `mstep_ok_none h`: discharge an impossible `Result.ok a = Result.ok b` (e.g. `none = some _`). -/
macro "mstep_contra " h:ident : tactic =>
  `(tactic| (
    try simp only [Aeneas.Std.lift, Aeneas.Std.Result.bind_ok, Bool.false_eq_true,
      not_false_eq_true, not_true_eq_false, ↓reduceIte] at $h:ident
    cases Aeneas.Std.Result.ok_injective $h))

/-- `err_done he hwf h`: close an `Err` branch of a `Result.ok (core.result.Result.Err _, en) = Result.ok (res, en')` goal. -/
macro "err_done " he:term:arg hwf:term:arg h:ident : tactic =>
  `(tactic| (
    mstep_ok $h
    exact ⟨$he, $hwf, fun _ hc => by cases hc⟩))

/-- `engine_ext_refl hsext`: prove `EngineExtends en { en with s := ... }` from `hsext : StoreExtends en.s ...`. -/
macro "engine_ext_refl " hsext:term : tactic =>
  `(tactic| exact {
    store := $hsext, tEq := rfl, nodesEq := rfl, metaEq := rfl, envEq := rfl,
    localsEq := rfl, paramsEq := rfl, scopeEq := rfl, unsafeEq := rfl, firstTrialEq := rfl, dEq := rfl })

end Probe.Tactics
