import Proof.Native.ExactDeclarationJson
import Proof.Native.FixedParserReduction
import Proof.Native.FixedLoaderComputation
import Lean.Elab.Tactic

open Lean Meta Elab Term Tactic

namespace Kernel.Proof.Native.FixedProof

/-- JSON item lookup is the vector entry at the value's U32 source index. -/
theorem json_item_eval (v : Kernel.json.Value) :
    Kernel.json.Value.item v =
      match v.doc.items.val[v.index.val]? with
      | some item => Aeneas.Std.Result.ok item
      | none => Aeneas.Std.Result.fail .arrayOutOfBounds := by
  simp only [Kernel.json.Value.item, Aeneas.Std.lift, Aeneas.Std.bind_ok,
    Aeneas.Std.alloc.vec.Vec.index_slice_index, Aeneas.Std.alloc.vec.Vec.index_usize,
    Aeneas.Std.U32.cast_Usize_val_eq, Aeneas.Std.alloc.vec.Vec.getElem?_Nat_eq]
  cases h : v.doc.items.val[v.index.val]? <;> simp [h]

open Lean.Meta.Sym Lean.Meta.Sym.Simp in
/-- Select a fixed JSON item with the proved vector-lookup equation. The
candidate entry and its index are checked by kernel reduction. -/
cbv_simproc ↓ jsonItem (Kernel.json.Value.item _) := fun e => do
  let v := e.appArg!
  let doc ← mkAppM ``Kernel.json.Value.doc #[v]
  let vector ← mkAppM ``Kernel.json.Document.items #[doc]
  let items ← mkAppM ``Aeneas.Std.alloc.vec.Vec.val #[vector]
  let rawIndex ← mkAppM ``Kernel.json.Value.index #[v]
  let index ← mkAppM ``Aeneas.Std.UScalar.val #[rawIndex]
  let lookup ← mkAppM ``getElem? #[items, index]
  let found ← withTransparency .all <| whnf lookup
  unless found.isAppOfArity ``Option.some 2 do return .rfl
  let result ← mkAppM ``Aeneas.Std.Result.ok #[found.appArg!]
  let proof ← mkAppM ``json_item_eval #[v]
  return .step (← Sym.shareCommon result) (Lean.Meta.mkExpectedPropHint proof (← Lean.Meta.mkEq e result))

initialize expandedDataCache : EnvExtension (Std.HashMap Name Lean.Expr) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Expand named closed data while preserving sharing of repeated fields.
This exposes fixed JSON structures to the reducer without unfolding functions. -/
partial def expandData (e : Lean.Expr) : StateT (Std.HashMap Name Lean.Expr) MetaM Lean.Expr := do
  if ← isProof e then return e
  match e with
  | .const id _ =>
    if let some value := (← get).get? id then return value
    let info ← getConstInfo id
    if let .defnInfo info := info then
      let ty ← whnf info.type
      if !ty.isForall && !ty.isSort && !(← isProp ty) then
        let value ← expandData info.value
        modify (·.insert id value)
        return value
    return e
  | .app fn arg => return mkApp (← expandData fn) (← expandData arg)
  | .mdata _ value => expandData value
  | .proj type index value =>
    let reduced ← withTransparency .all <| whnf (.proj type index (← expandData value))
    return reduced
  | _ => return e

/-- Normalize a closed fixed computation and retain its kernel-checked equality. -/
def evaluate (call : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (exposed, cache) ← (expandData call.consumeMData.headBeta).run
    (expandedDataCache.getState (← getEnv))
  modifyEnv fun env => expandedDataCache.setState env cache
  let result ← checkedCbvShared exposed
  let proof ← match result with
    | .rfl .. => mkEqRefl exposed
    | .step _ proof .. => pure proof
  let rawValue := (result.getResultExpr exposed).consumeMData
  let mut declName ← mkAuxDeclName (Name.str .anonymous "fixedJson")
  while (← getEnv).contains declName do
    declName ← mkAuxDeclName (Name.str .anonymous "fixedJson")
  -- Reserve the namespace in the environment: tactic backtracking can restore
  -- the auxiliary-name counter while retaining checked helper declarations.
  addDecl (.defnDecl ⟨⟨declName, [], mkConst ``Unit⟩, mkConst ``Unit.unit,
    .abbrev, .safe, [declName]⟩)
  let value ← exposeFixedControl (← (shareLoaderData declName rawValue).run' 0)
  return (value, Lean.Meta.mkExpectedPropHint proof (← mkEq call value))

/-- Extract the successful payload of a fixed model computation. -/
def success (call : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (value, proof) ← evaluate call
  unless value.isAppOfArity ``Aeneas.Std.Result.ok 2 do
    throwError "fixed computation did not return ok: {value}"
  return (value.appArg!, proof)

/-- Extract the successful parser payload, retaining the complete decoder equation. -/
def parserSuccess (call : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (value, proof) ← success call
  let value ← whnf value
  unless value.getAppFn.constName? == some ``Aeneas.Std.core.result.Result.Ok do
    throwError "fixed parser did not return Ok: {value}"
  return (value.appArg!, proof)

/-- A fixed source-table lookup and its exact syntax, without interpreting
or expanding the syntax stored in the table. -/
def tableLookup (table : Lean.Expr) (index : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let call := mkApp table index
  let value ← withTransparency .all <| whnf call
  unless value.isAppOfArity ``Option.some 2 do
    throwError "fixed source-table lookup failed: {call}"
  return (value.appArg!, ← mkEqRefl call)

/-- Every fixed index in the pinned exports fits the Small representation. -/
def indexCertificate (index : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let index ← whnf index
  unless index.getAppFn.constName? == some ``Kernel.ingest.Index.Small do
    throwError "expected a fixed Small source index: {index}"
  let scalar := index.appArg!
  let value ← withTransparency .all <| whnf (← mkAppM ``Aeneas.Std.UScalar.val #[scalar])
  let proof ← mkAppOptM ``Spec.IndexValue.small #[some scalar]
  return (value, proof)

/-- Construct a checked source-name decoder certificate from the actual JSON accessor. -/
def sourceName (tables value : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (index, decoded) ← parserSuccess (← mkAppM ``Kernel.ingest.index #[value])
  let (sourceIndex, hv) ← indexCertificate index
  let names ← mkAppM ``Spec.RecordTables.names #[tables]
  let (source, hs) ← tableLookup names sourceIndex
  let proof ← mkAppOptM ``JsonNameResolved.mk
    #[some tables, some value, some source, some index, some sourceIndex,
      some decoded, some hv, some hs]
  return (source, proof)

/-- Construct a checked source-expression decoder certificate. -/
def expr (tables value : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (index, decoded) ← parserSuccess (← mkAppM ``Kernel.ingest.index #[value])
  let (sourceIndex, hv) ← indexCertificate index
  let exprs ← mkAppM ``Spec.RecordTables.exprs #[tables]
  let (source, hs) ← tableLookup exprs sourceIndex
  let proof ← mkAppOptM ``JsonExprResolved.mk
    #[some tables, some value, some source, some index, some sourceIndex,
      some decoded, some hv, some hs]
  return (source, proof)

/-- Certify every concrete JSON iterator transition, including exhaustion. -/
partial def namesLoop (tables iter : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (out, hn) ← success (← mkAppM ``Kernel.json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.next #[iter])
  let out ← whnf out
  let item := out.getAppArgs[2]!
  let next := out.getAppArgs[3]!
  let item ← whnf item
  if item.isAppOfArity ``Option.none 1 then
    let empty ← mkListLit (mkConst ``ConLeche.Name) []
    let proof ← mkAppOptM ``JsonNamesResolved.nil #[some tables, some iter, some next, some hn]
    return (empty, proof)
  unless item.isAppOfArity ``Option.some 2 do throwError "invalid fixed iterator result"
  let value := item.appArg!
  let (head, hh) ← sourceName tables value
  let (tail, ht) ← namesLoop tables next
  let sources ← mkAppM ``List.cons #[head, tail]
  let proof ← mkAppOptM ``JsonNamesResolved.cons
    #[some tables, some iter, some next, some value, some head, some tail, some hn, some hh, some ht]
  return (sources, proof)

/-- Certify the complete ordered name list in a fixed JSON array. -/
def names (tables value : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (iter, he) ← parserSuccess (← mkAppM ``Kernel.json.Value.elements #[value])
  let (sources, hs) ← namesLoop tables iter
  let proof ← mkAppOptM ``JsonNameArrayResolved.mk
    #[some tables, some value, some sources, some iter, some he, some hs]
  return (sources, proof)

/-- Check one fixed JSON signature field against the actual generated accessor. -/
def field (value : Lean.Expr) (key : String) : MetaM (Lean.Expr × Lean.Expr) := do
  let key ← mkAppM ``Aeneas.Std.toStr #[mkStrLit key]
  parserSuccess (← mkAppM ``Kernel.json.Value.field #[value, key])

/-- Certify a fixed native declaration's name, universe binders and type. -/
def signature (tables value : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let (params, hp) ← field value "levelParams"
  let (paramsSource, paramsRead) ← names tables params
  let (nm, hn) ← field value "name"
  let (nameSource, nameRead) ← sourceName tables nm
  let (ty, ht) ← field value "type"
  let (typeSource, typeRead) ← expr tables ty
  let cv ← mkAppM ``ConLeche.ConstantVal.mk #[nameSource, paramsSource, typeSource]
  let proof ← mkAppOptM ``JsonSignatureResolved.mk
    #[some tables, some value, some cv, some params, some hp, some paramsRead,
      some nm, some hn, some nameRead, some ty, some ht, some typeRead]
  return (cv, proof)

/-- Discharge a fixed computation equality using proof-producing reduction. -/
elab "fixed_reduce" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let some (_, lhs, rhs) := target.eq? | throwError "expected equality"
  let (result, proof) ← evaluate lhs
  unless ← isDefEq result rhs do
    throwError "fixed reduction has a different result: {result}, expected {rhs}"
  goal.assign proof
  replaceMainGoal []

end Kernel.Proof.Native.FixedProof
