import Lean
import Kernel

/-!
# Modular Fixed-Point Induction Infrastructure for the 178-Definition Evaluator Block

Lean 4.36 compiles the 178-definition `mutual ... partial_fixpoint ... end` block into a single
`Lean.Order.fix` over a 178-component right-nested `PProd` (`Kernel.nbe.reduction.Engine.scoped_whnf.mutual`).
Auto-generating `fixpoint_induct` hits `maxRecDepth` trying to curry all 178 motives at once.

This module extracts:
- `MutualTuple`, `instCCPO_mutual`, `stepFn_all` directly from `scoped_whnf.mutual`;
- named projections `proj_<name>`, standalone per-function step definitions `step_<name>`,
  exact definitional equations `proj_<name>_step : proj_<name> (stepFn_all x) = step_<name> x`,
  fixpoint equalities `proj_<name>_mutual : proj_<name> scoped_whnf.mutual = Kernel.<fn>`,
  and projection admissibility lemmas `admissible_proj_<name>` for each component in the cut;
- the master induction combinator `eval_mutual_induct` from `Lean.Order.fix_induct`.

Each component step can then be proved in its own independent Lean file without ever elaborating
the other 177 function bodies.
-/

namespace Probe.Mutual

open Lean Elab Command

private def mkProjExpr (k : Nat) (x : Expr) : Expr :=
  let rec go (n : Nat) (e : Expr) : Expr :=
    match n with
    | 0 => Expr.proj `PProd 0 e
    | m + 1 => go m (Expr.proj `PProd 1 e)
  go k x

private def extractMutualComponents : TermElabM (Array (Expr × Expr × Expr)) := do
  -- Returns for each component k in 0..177: (compType, compInstCCPO, compBody)
  let env ← getEnv
  let some info := env.find? `Kernel.nbe.reduction.Engine.scoped_whnf.mutual
    | throwError "missing scoped_whnf.mutual"
  let args := info.value!.getAppArgs
  let mut curTy := args[0]!
  let mut curInst := args[1]!
  let .lam _ _ body0 _ := args[2]! | throwError "stepFn not lam"
  let mut curBody := body0
  let mut out : Array (Expr × Expr × Expr) := #[]
  for _ in [:177] do
    let tyArgs := curTy.getAppArgs
    let instArgs := curInst.getAppArgs
    let bodyArgs := curBody.getAppArgs
    -- PProd α β ; instCCPOPProd α β iα iβ ; PProd.mk α β fst snd
    out := out.push (tyArgs[0]!, instArgs[2]!, bodyArgs[2]!)
    curTy := tyArgs[1]!
    curInst := instArgs[3]!
    curBody := bodyArgs[3]!
  out := out.push (curTy, curInst, curBody)
  return out

private def mkAdmissibleProjProof (ty inst : Expr) (k : Nat) (P hP : Expr) : TermElabM Expr := do
  -- Build proof of `@Order.admissible ty inst (fun x => P (proj_k x))`
  -- by induction on k using `admissible_pprod_snd` and `admissible_pprod_fst`.
  let rec go (n : Nat) (curTy curInst : Expr) : TermElabM Expr := do
    let tyArgs := curTy.getAppArgs
    let instArgs := curInst.getAppArgs
    let α := tyArgs[0]!
    let β := tyArgs[1]!
    let iα := instArgs[2]!
    let iβ := instArgs[3]!
    match n with
    | 0 =>
      -- @Order.admissible_pprod_fst.{1, 1} α β iα iβ P hP
      return mkApp6 (mkConst `Lean.Order.admissible_pprod_fst [Level.one, Level.one]) α β iα iβ P hP
    | m + 1 =>
      let innerProof ← go m β iβ
      -- Q : β → Prop := fun y => P (proj_m y)
      let Q := Expr.lam `y β (mkApp (P.liftLooseBVars 0 1) (mkProjExpr m (mkBVar 0))) .default
      return mkApp6 (mkConst `Lean.Order.admissible_pprod_snd [Level.one, Level.one]) α β iα iβ Q innerProof
  go k ty inst

elab "#gen_eval_mutual" : command => liftTermElabM do
  let env ← getEnv
  let some info := env.find? `Kernel.nbe.reduction.Engine.scoped_whnf.mutual
    | throwError "missing scoped_whnf.mutual"
  let val := info.value!
  let args := val.getAppArgs
  let ty := args[0]!
  let inst := args[1]!
  let stepFn := args[2]!
  let hmono := args[3]!
  let .lam xName _ _ xBi := stepFn | throwError "stepFn not lam"

  addDecl (.defnDecl (mkDefinitionValEx `Probe.Mutual.MutualTuple [] (mkSort Level.one) ty .abbrev .safe []))
  addDecl (.defnDecl (mkDefinitionValEx `Probe.Mutual.instCCPO_mutual []
    (mkApp (mkConst `Lean.Order.CCPO [Level.one]) (mkConst `Probe.Mutual.MutualTuple)) inst .abbrev .safe []))
  addDecl (.defnDecl (mkDefinitionValEx `Probe.Mutual.stepFn_all []
    (mkForall `x .default (mkConst `Probe.Mutual.MutualTuple) (mkConst `Probe.Mutual.MutualTuple))
    stepFn (.regular 0) .safe []))
  let monoTy ← Meta.inferType hmono
  addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk `Probe.Mutual.stepFn_all_mono [] monoTy) hmono []))

  let comps ← extractMutualComponents

  let selected : List (Nat × String × Name) := [
    (1,   "whnf_walk",         `Kernel.nbe.Engine.whnf_walk),
    (2,   "whnf_walk_loop0",   `Kernel.nbe.Engine.whnf_walk_loop0),
    (3,   "step",              `Kernel.nbe.Engine.step),
    (4,   "step_c",            `Kernel.nbe.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFailure.call_once),
    (56,  "head_type",         `Kernel.nbe.Engine.head_type),
    (9,   "eval",              `Kernel.nbe.Engine.eval),
    (10,  "eval_leaf",         `Kernel.nbe.Engine.eval_leaf),
    (13,  "eval_memo",         `Kernel.nbe.Engine.eval_memo),
    (14,  "eval_memo_c2",      `Kernel.nbe.Engine.eval_memo.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once),
    (15,  "eval_compound",     `Kernel.nbe.Engine.eval_compound),
    (20,  "instantiate",       `Kernel.nbe.Engine.instantiate),
    (21,  "infer",             `Kernel.nbe.Engine.infer),
    (22,  "infer_c1",          `Kernel.nbe.Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once),
    (23,  "infer_compound",    `Kernel.nbe.Engine.infer_compound),
    (24,  "infer_compound_c4", `Kernel.nbe.Engine.infer_compound.closure_4.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once),
    (25,  "source_sort_level", `Kernel.nbe.Engine.source_sort_level),
    (26,  "sort_level",        `Kernel.nbe.Engine.sort_level),
    (27,  "whnf",              `Kernel.nbe.Engine.whnf),
    (29,  "infer_compound_c2", `Kernel.nbe.Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once),
    (32,  "conv_types",        `Kernel.nbe.Engine.conv_types),
    (33,  "conv",              `Kernel.nbe.Engine.conv),
    (34,  "conv_loop0",        `Kernel.nbe.Engine.conv_loop0),
    (35,  "conv_c",            `Kernel.nbe.Engine.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once),
    (36,  "conv_step",         `Kernel.nbe.Engine.conv_step),
    (39,  "value_type",        `Kernel.nbe.Engine.value_type),
    (43,  "lam_domain",        `Kernel.nbe.Engine.lam_domain),
    (61,  "value_type_c",      `Kernel.nbe.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once),
    (95,  "conv_pis",          `Kernel.nbe.Engine.conv_pis),
    (96,  "conv_pis_c",        `Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut),
    (97,  "conv_pis_loop",     `Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFailure.call_mut_loop),
    (99,  "infer_compound_c",  `Kernel.nbe.Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once),
    (100, "infer_c2",          `Kernel.nbe.Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once),
    (101, "infer_c",           `Kernel.nbe.Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once),
    (154, "eval_memo_c1",      `Kernel.nbe.Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once),
    (155, "eval_memo_c",       `Kernel.nbe.Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once)
  ]

  let mutTyC := mkConst `Probe.Mutual.MutualTuple
  let stepAllC := mkConst `Probe.Mutual.stepFn_all
  let mutC := mkConst `Kernel.nbe.reduction.Engine.scoped_whnf.mutual

  for (k, short, origName) in selected do
    let (compTy, compInst, compBody) := comps[k]!
    let projName := Name.mkStr2 "Probe" "Mutual" |>.str ("proj_" ++ short)
    let stepName := Name.mkStr2 "Probe" "Mutual" |>.str ("step_" ++ short)
    let stepEqName := Name.mkStr2 "Probe" "Mutual" |>.str ("proj_" ++ short ++ "_step_eq")
    let mutEqName := Name.mkStr2 "Probe" "Mutual" |>.str ("proj_" ++ short ++ "_mutual")
    let admName := Name.mkStr2 "Probe" "Mutual" |>.str ("admissible_proj_" ++ short)

    -- proj_<short> : MutualTuple → compTy
    let projVal := Expr.lam `x mutTyC (mkProjExpr k (mkBVar 0)) .default
    addDecl (.defnDecl (mkDefinitionValEx projName [] (mkForall `x .default mutTyC compTy) projVal .abbrev .safe []))

    -- step_<short> : MutualTuple → compTy
    let stepVal := Expr.lam xName mutTyC compBody xBi
    addDecl (.defnDecl (mkDefinitionValEx stepName [] (mkForall `x .default mutTyC compTy) stepVal (.regular 0) .safe []))

    -- proj_<short>_step : ∀ x, proj_<short> (stepFn_all x) = step_<short> x := fun x => rfl
    let stepEqTy := mkForall `x .default mutTyC
      (mkApp3 (mkConst `Eq [Level.one]) compTy
        (mkApp (mkConst projName) (mkApp stepAllC (mkBVar 0)))
        (mkApp (mkConst stepName) (mkBVar 0)))
    let stepEqVal := Expr.lam `x mutTyC (mkApp2 (mkConst `Eq.refl [Level.one]) compTy (mkApp (mkConst stepName) (mkBVar 0))) .default
    addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk stepEqName [] stepEqTy) stepEqVal []))

    -- proj_<short>_mutual : proj_<short> scoped_whnf.mutual = origName := rfl
    let mutEqTy := mkApp3 (mkConst `Eq [Level.one]) compTy
      (mkApp (mkConst projName) mutC) (mkConst origName)
    let mutEqVal := mkApp2 (mkConst `Eq.refl [Level.one]) compTy (mkConst origName)
    addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk mutEqName [] mutEqTy) mutEqVal []))

    -- admissible_proj_<short> : ∀ (P : compTy → Prop), @Order.admissible compTy compInst P → @Order.admissible MutualTuple instCCPO_mutual (fun x => P (proj_<short> x))
    let pTy := mkForall `_ .default compTy (mkSort Level.zero)
    let admCompTy := mkApp3 (mkConst `Lean.Order.admissible [Level.one]) compTy compInst (mkBVar 0)
    let liftedP := Expr.lam `x mutTyC (mkApp (mkBVar 2) (mkApp (mkConst projName) (mkBVar 0))) .default
    let admMutTy := mkApp3 (mkConst `Lean.Order.admissible [Level.one]) mutTyC (mkConst `Probe.Mutual.instCCPO_mutual) liftedP
    let admThmTy := mkForall `P .default pTy (mkForall `hP .default admCompTy admMutTy)
    let proofBody ← mkAdmissibleProjProof ty inst k (mkBVar 1) (mkBVar 0)
    let admThmVal := Expr.lam `P pTy (Expr.lam `hP admCompTy proofBody .default) .default
    addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk admName [] admThmTy) admThmVal []))

#gen_eval_mutual

theorem eval_mutual_induct (P : MutualTuple → Prop)
    (hadm : @Lean.Order.admissible MutualTuple instCCPO_mutual P)
    (hstep : ∀ x, P x → P (stepFn_all x)) :
    P Kernel.nbe.reduction.Engine.scoped_whnf.mutual :=
  @Lean.Order.fix_induct MutualTuple instCCPO_mutual stepFn_all
    stepFn_all_mono
    P hadm hstep

end Probe.Mutual
