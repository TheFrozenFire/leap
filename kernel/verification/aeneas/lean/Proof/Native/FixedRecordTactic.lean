import Proof.Native.FixedDeclarationSteps
import Proof.Native.ExactTermRecords
import Lean.Elab.Tactic

open Lean Meta Elab Tactic Term
namespace Kernel.Proof.Native.FixedProof

/-- Add a checked local certificate without hiding any of its data witnesses. -/
def remember (label : Name) (proof : Lean.Expr) : TacticM (TSyntax `ident) := do
  let label ← getUnusedUserName label
  let (_, goal) ← (← getMainGoal).note label proof
  replaceMainGoal [goal]
  return mkIdent label

/-- Synthesize a structural reading using the exact raw operands in context. -/
def synthesize (target : Lean.Expr) (script : TSyntax `tactic) : TacticM Lean.Expr := do
  let saved ← getGoals
  let goal ← mkFreshExprMVar target
  setGoals [goal.mvarId!]
  evalTactic script
  unless (← getGoals).isEmpty do throwError "unsolved fixed reading: {target}"
  setGoals saved
  instantiateMVars goal

/-- Recover the next generated call without unfolding its symbolic state. -/
def nextCall (h : TSyntax `ident) : TacticM Lean.Expr := do
  let eq ← inferType (mkFVar (← getFVarId h))
  let some (_, lhs, _) := eq.eq? | throwError "expected a successful record equation"
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do
    throwError "expected a monadic record continuation"
  let args := lhs.getAppArgs
  return args[args.size - 2]!

/-- Reduce the exposed let or tuple match without traversing unused record
branches or the incoming symbolic state. -/
elab "fixed_control_head " h:ident : tactic => withMainContext do
  let id ← getFVarId h
  let type ← inferType (mkFVar id)
  let some (_, lhs, rhs) := type.eq? | throwError "expected a record equation"
  let lhs := lhs.consumeMData
  let beta := match lhs with
    | .letE _ _ value body _ => body.instantiate1 value
    | _ => lhs.headBeta
  let reduced ← if beta != lhs then pure beta else do
    let some value ← withTransparency .all <| reduceRecMatcher? lhs | throwError "no exposed control redex"
    pure value
  if reduced == lhs then throwError "unchanged control head"
  let goal ← (← getMainGoal).changeLocalDecl id (← mkEq reduced rhs)
  replaceMainGoal [goal]

/-- Normalize only a closed next action. The equality is produced by checked
reduction; open reader and map states are handled by refinement theorems. -/
elab "fixed_closed_step " h:ident : tactic => withMainContext do
  let call ← nextCall h
  if call.hasFVar || call.hasMVar then throwError "symbolic call"
  if call.getAppFn.constName? ∈ [some ``Aeneas.Std.Result.ok, some ``Aeneas.Std.bind,
      some ``Bind.bind] then throwError "expose fixed control flow"
  let (_, proof) ← success call
  let equalityId ← remember `fixedCall proof
  evalTactic (← `(tactic| rw [$equalityId:ident] at $h:ident))

/-- Record the exact structural meaning of a parsed declaration kind. -/
def kindReading (input cv kind : Lean.Expr) : TacticM Lean.Expr := do
  let t ← mkAppM ``Kernel.parse.Input.t #[input]
  let e ← mkAppM ``Kernel.parse.Input.env #[input]
  let ci ← mkFreshExprMVar (mkConst ``ConLeche.ConstantInfo)
  let target ← mkAppM ``Spec.KindReads #[t, e, cv, kind, ci]
  synthesize target (← `(tactic| first
    | exact .axiomK
    | exact .opaqueK
    | exact .quot
    | exact .constructorK
    | exact .definition (by assumption)
    | exact .inductiveK (by assumption) (by assumption)
    | (apply Spec.KindReads.recursor
       simp only [Aeneas.Std.alloc.vec.Vec.from_val]
       repeat' first
       | exact List.Forall₂.nil
       | (apply List.Forall₂.cons)
       | exact .rule (by assumption) (by assumption))))

/-- Resolve a fixed JSON parser call with exact source syntax. -/
elab "fixed_parser_step " h:ident ht:ident : tactic => withMainContext do
  let call ← nextCall h
  let some fn := call.getAppFn.constName? | throwError "not a fixed parser call"
  let args := call.getAppArgs
  unless fn ∈ [``Kernel.parse.Input.name, ``Kernel.parse.Input.expr,
      ``Kernel.parse.Input.impl.names, ``Kernel.parse.Input.base_decl] do
    throwError "not a fixed JSON resolution call"
  let input := args[0]!
  let value := args[1]!
  let invariant := mkFVar (← getFVarId ht)
  let tableRead ← mkAppM ``LoaderStateReads.tablesRead #[invariant]
  let tables := (← inferType tableRead).getAppArgs[1]!
  let (_, cert) ← if fn == ``Kernel.parse.Input.name then sourceName tables value
    else if fn == ``Kernel.parse.Input.expr then expr tables value
    else if fn == ``Kernel.parse.Input.impl.names then names tables value
    else signature tables value
  let certId ← remember `jsonSource cert
  let mut kindId := mkIdent `unused
  if fn == ``Kernel.parse.Input.base_decl then
    let cv := (← inferType cert).getAppArgs[2]!
    kindId ← remember `fixedKind (← kindReading input cv args[2]!)
  let finish ← if fn == ``Kernel.parse.Input.name then
    `(tactic| have nameReading := ExactTablesRead.name_json ($ht).tablesRead $certId hparse)
    else if fn == ``Kernel.parse.Input.expr then
    `(tactic| have exprReading := ExactTablesRead.expr_json ($ht).tablesRead $certId hparse)
    else if fn == ``Kernel.parse.Input.impl.names then
    `(tactic| have namesReading := ExactTablesRead.names_json ($ht).tablesRead $certId hparse)
    else
    `(tactic| (have declarationReading := exact_base_decl ($ht).tablesRead $certId $kindId hparse
               have nameReading := declarationReading.name))
  evalTactic (← `(tactic|
    (obtain ⟨status, hparse, $h⟩ := Proof.Fixpoint.bind_eq_ok $h
     try dsimp! only at $h:ident
     obtain ⟨result, hunwrap, $h⟩ := Proof.Fixpoint.bind_eq_ok $h
     have statusEq := parser_unwrap_success hunwrap
     rw [statusEq] at hparse
     $finish)))

/-- Find a complete declaration-map reading for the next insertion. -/
def declarationMapReading (input map : Lean.Expr) : TacticM Lean.Expr := do
  let t ← mkAppM ``Kernel.parse.Input.t #[input]
  let e ← mkAppM ``Kernel.parse.Input.env #[input]
  let contents ← mkAppM ``std.collections.hash.map.HashMap.contents #[map]
  let cs ← mkFreshExprMVar (mkApp (mkConst ``List [.zero]) (mkConst ``ConLeche.ConstantInfo))
  let target ← mkAppM ``DeclarationMapReads #[t, e, contents, cs]
  synthesize target (← `(tactic| assumption))

/-- A concrete package vector retains all structural member readings. -/
def memberReading (input members : Lean.Expr) : TacticM Lean.Expr := do
  let e ← mkAppM ``Kernel.parse.Input.env #[input]
  let rel ← mkAppM ``Spec.CNameReads #[e]
  let values ← mkAppM ``Aeneas.Std.alloc.vec.Vec.val #[members]
  let ns ← mkFreshExprMVar (mkApp (mkConst ``List [.zero]) (mkConst ``ConLeche.Name))
  let target ← mkAppM ``List.Forall₂ #[rel, values, ns]
  synthesize target (← `(tactic| first | assumption | exact .nil))

/-- Preserve complete private declaration-map readings at generated insertions. -/
elab "fixed_insertion_step " h:ident ht:ident : tactic => withMainContext do
  let call ← nextCall h
  unless call.isAppOf ``std.collections.hash.map.HashMap.insert do
    throwError "not a private insertion"
  let args := call.getAppArgs
  let map := args[args.size - 3]!
  let decl := args[args.size - 1]!
  unless ← isDefEq (← inferType decl) (mkConst ``Kernel.env.Decl) do
    throwError "not a declaration insertion"
  let invariant := mkFVar (← getFVarId ht)
  let input ← mkAppM ``Kernel.native.Reference.input #[
    (← inferType invariant).getAppArgs[0]!]
  let mapRead ← remember `incomingMap (← declarationMapReading input map)
  evalTactic (← `(tactic|
    (obtain ⟨⟨old, updated⟩, hinsert, $h⟩ := Proof.Fixpoint.bind_eq_ok $h
     have declarationMapReading := DeclarationMapReads.insert $mapRead ($ht).coherent
       (by assumption) hinsert)))

/-- Preserve the complete ordered structural package vector at generated pushes. -/
elab "fixed_member_step " h:ident ht:ident : tactic => withMainContext do
  let call ← nextCall h
  unless call.isAppOf ``Aeneas.Std.alloc.vec.Vec.push do throwError "not a vector push"
  let args := call.getAppArgs
  let members := args[args.size - 2]!
  let id := args[args.size - 1]!
  unless ← isDefEq (← inferType id) (mkConst ``Aeneas.Std.U32) do throwError "not a name push"
  let invariant := mkFVar (← getFVarId ht)
  let input ← mkAppM ``Kernel.native.Reference.input #[
    (← inferType invariant).getAppArgs[0]!]
  let membersRead ← remember `incomingMembers (← memberReading input members)
  evalTactic (← `(tactic|
    (obtain ⟨pushed, hpush, $h⟩ := Proof.Fixpoint.bind_eq_ok $h
     have packageMembers := package_member_push $membersRead (by assumption) hpush)))

/-- The generated group loop uses its whole package vector. -/
elab "fixed_groups_step " h:ident ht:ident : tactic => withMainContext do
  let call ← nextCall h
  unless call.isAppOf ``Kernel.native.Reference.record_loop3 do throwError "not the group loop"
  let args := call.getAppArgs
  let invariant := mkFVar (← getFVarId ht)
  let input ← mkAppM ``Kernel.native.Reference.input #[
    (← inferType invariant).getAppArgs[0]!]
  let membersRead ← remember `allMembers (← memberReading input args[2]!)
  evalTactic (← `(tactic|
    (obtain ⟨updated, hgroups, $h⟩ := Proof.Fixpoint.bind_eq_ok $h
     have packageGroups := package_group_reads ($ht).coherent ($ht).groupsRead $membersRead
       (by assumption) hgroups)))

/-- Expose one generated function body while retaining symbolic allocations. -/
elab "fixed_unfold_step " h:ident : tactic => withMainContext do
  let call ← nextCall h
  let some fn := call.getAppFn.constName? | throwError "not a generated call"
  if fn ∈ [``Aeneas.Std.Result.ok, ``Aeneas.Std.bind, ``Bind.bind] then
    throwError "expose monadic control flow"
  unless (← getConstInfo fn).isDefinition do throwError "not a generated definition"
  let fn := mkIdent fn
  evalTactic (← `(tactic| rw [$fn:ident] at $h:ident))

/-- A concrete rule-list spine satisfies the portable vector capacity bound,
independently of the symbolic handles stored in its elements. -/
elab "fixed_capacity_step " h:ident : tactic => withMainContext do
  let call ← nextCall h
  unless call.isAppOf ``dite do throwError "not a fixed capacity test"
  let condition := call.getAppArgs[1]!
  let bound ← synthesize condition (← `(tactic|
    (simp only [List.length_reverse, List.length_nil, List.length_cons]
     scalar_tac)))
  let boundId ← remember `fixedCapacity bound
  evalTactic (← `(tactic| rw [dite_eq_left $boundId:ident] at $h:ident))

/-- Simplify only the exposed monadic control flow, requiring actual progress. -/
elab "fixed_simplify " h:ident : tactic => withMainContext do
  let before ← inferType (mkFVar (← getFVarId h))
  evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc,
      Aeneas.Std.core.result.Result.unwrap, Aeneas.Std.core.result.Result.expect,
      Aeneas.Std.core.option.Option.unwrap, Aeneas.Std.core.option.Option.is_some, Option.isSome,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons] at $h:ident))
  withMainContext do
    let after ← inferType (mkFVar (← getFVarId h))
    if before == after then throwError "record control flow is unchanged"

macro "fixed_record_step " h:ident ht:ident : tactic => `(tactic|
  first
  | fixed_control_head $h
  | (rw [Aeneas.Std.bind_ok] at $h:ident)
  | fixed_closed_step $h
  | fixed_parser_step $h $ht
  | fixed_insertion_step $h $ht
  | fixed_member_step $h $ht
  | fixed_groups_step $h $ht
  | (guard_cursor_call $h SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
     obtain ⟨iter, hiter, $h⟩ := Proof.Fixpoint.bind_eq_ok $h)
  | (rw [Aeneas.Std.bind_assoc] at $h:ident)
  | fixed_simplify $h
  | (simp only [reduceCtorEq] at $h:ident; done)
  | fixed_capacity_step $h
  | (fail_if_no_progress dsimp only [StdModel.mapIterator,
      json.Elements.Insts.CoreIterTraitsIteratorIteratorValue,
      native.Reference.record.closure.Insts.CoreOpsFunctionFnMutTupleValueRule] at $h:ident)
  | fixed_unfold_step $h
  | split at $h:ident)

/-- Present a decoded nonterm record with its visible constructor boundary. -/
theorem visible_other_decode {line value doc}
    (h : Kernel.ingest.decode FixedData.document line =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (.Other value), doc)) :
    Kernel.ingest.decode FixedData.document line =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (.Other value), doc) := h

/-- Kernel-checked symbolic execution of one fixed nonterm record. Exact JSON
computations are reduced; symbolic parser indices and private insertions use
proved refinement lemmas. Every successful branch retains both complete maps. -/
elab "fixed_other_record " decoded:term : tactic => do
  withMainContext do
    let proof ← Tactic.elabTerm decoded none
    let visible ← mkAppM ``visible_other_decode #[proof]
    let decodedId ← remember `decodedOther visible
    let invariant := mkIdent (← getUnusedUserName `loaderInvariant)
    let run := mkIdent (← getUnusedUserName `loaderRun)
    evalTactic (← `(tactic|
      (intro before after doc constants groups $invariant:ident $run:ident
       have initialDeclarations := ($invariant).declarations
       have initialGroups := ($invariant).groupsRead
       unfold Kernel.native.Reference.record at $run:ident
       simp only [$decodedId:ident, Aeneas.Std.bind_ok, Kernel.parse.Input.commit_term] at $run:ident
       dsimp! (config := {zeta := true, iota := true, proj := true}) only at $run:ident
       skip)))
    for _ in [:10000] do
      try
        evalTactic (← `(tactic| fixed_record_step $run $invariant))
      catch _ => break
    evalTactic (← `(tactic|
      all_goals
        cases Aeneas.Std.Result.ok_injective $run
        exact ⟨($invariant).tablesRead, ($invariant).coherent, ($invariant).universes,
          by assumption, by assumption⟩))

end Kernel.Proof.Native.FixedProof
