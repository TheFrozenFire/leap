module

public import Proof.Native.FixedSharing
import all Lean.Meta.Tactic.Cbv.Main

public meta section

open Lean Meta Elab

namespace Kernel.Proof.Native

initialize scalarNormalForms : EnvExtension (Std.HashMap Expr Expr) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Canonicalize scalar values with short portable bounds before passing
closed data to the next parser action. The replacement is definitionally
equal to the original scalar, including its proof-irrelevant bound field. -/
partial def canonicalizeFixedScalars (e : Expr) : MetaM Expr := do
  if let some result := scalarNormalForms.getState (← getEnv) |>.get? e then
    return result
  if e.hasLooseBVars || e.hasFVar || e.hasMVar || (← isProof e) then return e
  let .const head levels := e.getAppFn | return e
  let args := e.getAppArgs
  if head == ``Aeneas.Std.UScalar.ofNatCore && args.size == 3 then
    let value ← withTransparency .all <| whnf args[1]!
    let maximum ← withTransparency .all <| whnf
      (mkApp (mkConst ``Aeneas.Std.UScalar.cMax) args[0]!)
    if let some n := Lean.Meta.Sym.getNatValue? value then
      if let some limit := Lean.Meta.Sym.getNatValue? maximum then
        if n ≤ limit then
          let bound ← mkDecideProof (← mkAppM ``LE.le #[value, maximum])
          let portable := mkApp3 (mkConst ``Aeneas.Std.UScalar.bound_suffices) args[0]! value bound
          let result := mkApp3 (mkConst head levels) args[0]! value portable
          modifyEnv fun env => scalarNormalForms.modifyState env (·.insert e result)
          return result
    return e
  let info ← getConstInfo head
  let constructor := match info with | .ctorInfo _ => true | _ => false
  unless constructor || head ∈ [``Aeneas.Std.alloc.vec.Vec.from, ``Aeneas.Std.Slice.from,
      ``Aeneas.Std.Array.make, ``Aeneas.Std.Array.from] do return e
  let mut normalized := #[]
  for arg in args do
    normalized := normalized.push (← canonicalizeFixedScalars arg)
  let result := mkAppN (mkConst head levels) normalized
  modifyEnv fun env => scalarNormalForms.modifyState env (·.insert e result)
  return result

/-- Keep tuple and result constructors visible when immutable state fields
are represented by checked named definitions. -/
partial def exposeFixedControl (e : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  if ty.isAppOfArity ``Prod 2 then
    let pair ← withTransparency .all <| whnf e
    unless pair.isAppOfArity ``Prod.mk 4 do
      throwError "fixed tuple has no visible constructor"
    let args := pair.getAppArgs
    return mkAppN pair.getAppFn #[args[0]!, args[1]!,
      ← exposeFixedControl args[2]!, ← exposeFixedControl args[3]!]
  if e.isAppOf ``Aeneas.Std.Result.ok || e.isAppOf ``Option.some ||
      e.isAppOf ``Aeneas.Std.core.result.Result.Ok then
    return e.setArg (e.getAppNumArgs - 1) (← exposeFixedControl e.appArg!)
  return e

/-- Reserve a namespace for checked data definitions across tactic backtracking. -/
def freshFixedDataName (hint : Name) : MetaM Name := do
  let mut declName ← mkAuxDeclName hint
  while (← getEnv).contains declName do
    declName ← mkAuxDeclName hint
  addDecl (.defnDecl ⟨⟨declName, [], mkConst ``Unit⟩, mkConst ``Unit.unit,
    .abbrev, .safe, [declName]⟩)
  return declName

open Lean.Meta.Sym Lean.Meta.Sym.Simp in
def checkedCbvShared (e : Lean.Expr) : MetaM Lean.Meta.Sym.Simp.Result := do
  let simprocs ← Lean.Meta.Tactic.Cbv.getCbvSimprocs
  let simprocs := simprocs.erase `Kernel.Proof.Native.FixedEval.resultBind
  let base := Lean.Meta.Tactic.Cbv.mkCbvMethods simprocs
  let methods : Lean.Meta.Sym.Simp.Methods :=
    {base with
      pre := fun e => do
        match ← sharedProjection e with
        | .rfl false _ => base.pre e
        | result => pure result
      post := fun e => do
        let r ← base.post e
        unless r.isRfl do return r
        unless e.isAppOfArity ``Aeneas.Std.Result.ok 2 do return r
        if e.hasFVar || e.hasLooseBVars || e.hasMVar then return r
        let dataName ← freshFixedDataName `_cbvState
        let value ← exposeFixedControl (← (shareFixedData dataName e).run' 0)
        if value == e then return r
        return .step (← Sym.shareCommon value) (← Sym.mkEqRefl e) (done := true)}
  let config : Lean.Meta.Sym.Simp.Config :=
    {maxSteps := Lean.Meta.Tactic.Cbv.cbv.maxSteps.get (← getOptions)}
  let e ← Lean.Meta.Sym.unfoldReducible e
  Lean.Meta.Sym.SymM.run do
    Lean.Meta.Sym.withoutShareCommonChecks do
      let e ← Lean.Meta.Sym.shareCommon e
      Lean.Meta.Sym.Simp.SimpM.run' (Lean.Meta.Sym.Simp.simp e)
        (methods := methods) (config := config)

end Kernel.Proof.Native
