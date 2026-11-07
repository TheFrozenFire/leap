module

public import Aeneas
import all Lean.Meta.Tactic.Cbv.Main

public meta section

open Lean Meta Elab

namespace Kernel.Proof.Native

initialize sharedData : EnvExtension (Std.HashMap Expr Name) ←
  registerEnvExtension (pure {})

def isSharedName : Name → Bool
  | .num (.str _ "_data") _ => true
  | _ => false

/-- Name closed structure values so the fixed-data evaluator can retain an
unchanged state field without normalizing all of its allocation history.
Each definition is an ordinary kernel-checked definition of the exact value.
Scalar constructors stay visible because the parser matches their literal values. -/
partial def shareFixedData (dataName : Name) (e : Expr) : StateT Nat MetaM Expr := do
  if let some declId := sharedData.getState (← getEnv) |>.get? e then
    return mkConst declId
  if e.hasLooseBVars || e.hasFVar || (← isProof e) then return e
  let .const head levels := e.getAppFn | return e
  let info ← getConstInfo head
  let isScalar := head == ``Aeneas.Std.UScalar.ofNatCore || head == ``Aeneas.Std.UScalar.mk ||
    head == ``Aeneas.Std.IScalar.ofIntCore || head == ``Aeneas.Std.IScalar.mk
  if isScalar then return e
  let isPacked := head ∈ [``Aeneas.Std.alloc.vec.Vec.from, ``Aeneas.Std.Slice.from,
    ``Aeneas.Std.Array.make, ``Aeneas.Std.Array.from]
  let env ← getEnv
  let structureCtor := match info with
    | .ctorInfo ci => (getStructureInfo? env ci.induct).isSome
    | _ => false
  let mut args := #[]
  for arg in e.getAppArgs do
    args := args.push (← shareFixedData dataName arg)
  let rebuilt := mkAppN (mkConst head levels) args
  if !structureCtor && !isPacked then return rebuilt
  if let some declId := sharedData.getState (← getEnv) |>.get? rebuilt then
    return mkConst declId
  let index ← get
  modify (· + 1)
  let declId := dataName ++ Name.num `_data index
  let type ← inferType rebuilt
  addDecl (.defnDecl ⟨⟨declId, [], type⟩, rebuilt, .regular 0, .safe, [declId]⟩)
  modifyEnv fun env => Lean.addNoncomputable env declId
  Lean.Meta.Tactic.Cbv.cbvOpaqueExt.add declId .global
  modifyEnv fun env => sharedData.modifyState env (·.insert e declId |>.insert rebuilt declId)
  return mkConst declId

open Lean.Meta.Sym Lean.Meta.Sym.Simp in
def sharedProjection : Simproc := fun e => do
  if e.isProj && e.projExpr!.getAppFn.isConst &&
      e.projExpr!.getAppFn.constName! == ``Aeneas.Std.UScalar.ofNatCore then
    let reduced ← withTransparency .all <| whnf e
    return .step (← Sym.shareCommon reduced) (← Sym.mkEqRefl reduced)
  if e.isProj && e.projExpr!.isConst then
    let declId := e.projExpr!.constName!
    let index := e.projIdx!
    if isSharedName declId then
      let info ← getConstInfo declId
      let raw ← withTransparency .all <| whnf info.value!
      let .ctorInfo ci ← getConstInfo raw.getAppFn.constName! | return .rfl
      let field := raw.getAppArgs[ci.numParams + index]!
      return .step field (← Sym.mkEqRefl field)
  let fn := e.getAppFn.constName?.getD .anonymous
  if fn ∈ [``Aeneas.Std.UScalar.val, ``Aeneas.Std.IScalar.val,
      ``Aeneas.Std.alloc.vec.Vec.val, ``Aeneas.Std.Slice.val, ``Aeneas.Std.Array.val] then
    if let .const declId _ := e.appArg! then
      if isSharedName declId then
        let reduced ← withTransparency .all <| whnf e
        unless reduced == e do
          return .step reduced (← Sym.mkEqRefl reduced)
  return .rfl

/-- Proof-producing fixed evaluation with projection of named exact state
fields. Every shortcut returns a reflexivity proof; the resulting certificate
is checked by Lean's kernel just like the ordinary `cbv` result. -/
def checkedCbv (e : Expr) : MetaM Lean.Meta.Sym.Simp.Result := do
  let simprocs ← Lean.Meta.Tactic.Cbv.getCbvSimprocs
  let base := Lean.Meta.Tactic.Cbv.mkCbvMethods simprocs
  let methods : Lean.Meta.Sym.Simp.Methods :=
    {base with pre := fun e => do
      match ← sharedProjection e with
      | .rfl false _ => base.pre e
      | result => pure result}
  let config : Lean.Meta.Sym.Simp.Config :=
    {maxSteps := Lean.Meta.Tactic.Cbv.cbv.maxSteps.get (← getOptions)}
  let e ← Lean.Meta.Sym.unfoldReducible e
  Lean.Meta.Sym.SymM.run do
    Lean.Meta.Sym.withoutShareCommonChecks do
      let e ← Lean.Meta.Sym.shareCommon e
      Lean.Meta.Sym.Simp.SimpM.run' (Lean.Meta.Sym.Simp.simp e)
        (methods := methods) (config := config)

end Kernel.Proof.Native
