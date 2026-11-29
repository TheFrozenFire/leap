/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

import Cli
import Metalean.Checker.Slow.Loader
import Metalean.Checker.Fast.Loader
import Metalean.Checker.Value.RawSound
import Metalean.Export.Driver

/-! # Main
This is the entry point, as the name suggests
-/

open Metalean
open Cli

def options (p : Parsed) : Export.Options where
  input := p.positionalArg! "input" |>.as! String
  verbose := p.hasFlag "verbose"
  jobs := p.flag? "jobs" |>.map (·.as! Nat) |>.getD 8

def runFast (p : Parsed) : IO UInt32 :=
  Export.run (options p) (discard ∘ Checker.Fast.check (p.hasFlag "lean-elim"))

def runSlow (p : Parsed) : IO UInt32 :=
  Export.run (options p) fun ds => do
    let mut st := Checker.Slow.State.initial (p.hasFlag "lean-elim")
    for d in ds do
      let start ← IO.monoNanosNow
      st ← d.check (.ofExcept (Checker.Slow.step st d.decl))
      ds.log d start

def fastCmd : Cmd := `[Cli|
  fast VIA runFast;
  "Check a lean4export NDJSON file with the fast checker."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it, as each check completes."
    "lean-elim"; "Use more conservative large elimination criteria implemented by Lean"
    j, jobs : Nat; "The number of worker threads checking declarations (default 8)."

  ARGS:
    input : String; "The NDJSON export to check."
]

def slowCmd : Cmd := `[Cli|
  slow VIA runSlow;
  "Check a lean4export NDJSON file with the slow checker."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it."
    "lean-elim"; "Use more conservative large elimination criteria implemented by Lean"

  ARGS:
    input : String; "The NDJSON export to check."
]

def runValue (p : Parsed) : IO UInt32 :=
  let fuel := p.flag? "fuel" |>.map (·.as! Nat) |>.getD 10000
  Export.run (options p) (Checker.Value.checkRawStream fuel)

/-- Unverified coverage-only helper (outside the proved `value` / `checkRawStream` path):
install a listed declaration with its type checked in the value kernel and its value taken on trust. -/
private def stepTrustedCoverage (st : Checker.Value.RawState) (d : Export.Decl) :
    Except Frontend.Failure Checker.Value.RawState :=
  open Checker.Value in
  match d with
  | .«theorem» c _ => do
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table (c.name :: List.nil)
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let ρ := VEnv.mk (Checker.Fast.FLevel.params c.levelParams.length) List.nil
    match inferM st.kE st.ka c.levelParams.length st.fuel VCtx.empty kty ρ Store.empty with
    | .error hf => throw (ofStoreErr (.reject .shape) hf)
    | .ok (tTy, st1) =>
      match whnfM st.kE st.ka c.levelParams.length st.fuel true VCtx.empty tTy st1 with
      | .ok (.sort u, _) =>
        unless kLevelEq c.levelParams.length u .zero do throw (.reject .nonPropTheorem)
        let pos := st.kE.size
        pure { st with
          kE := st.kE.push (KEntry.theorem c.levelParams.length kty)
          table := st.table.insert c.name (.const pos c.levelParams.length)
          posNames := st.posNames.push c.name }
      | .ok (_, s2) => throw (ofStoreErr (.reject .notSort) s2.hitFuel)
      | .error hf => throw (ofStoreErr (.reject .notSort) hf)
  | .«opaque» c _ isUnsafe => do
    if isUnsafe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table (c.name :: List.nil)
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let ρ := VEnv.mk (Checker.Fast.FLevel.params c.levelParams.length) List.nil
    match inferM st.kE st.ka c.levelParams.length st.fuel VCtx.empty kty ρ Store.empty with
    | .error hf => throw (ofStoreErr (.reject .shape) hf)
    | .ok (tTy, st1) =>
      match whnfM st.kE st.ka c.levelParams.length st.fuel true VCtx.empty tTy st1 with
      | .ok (.sort _, _) =>
        let pos := st.kE.size
        pure { st with
          kE := st.kE.push (KEntry.opaque c.levelParams.length kty)
          table := st.table.insert c.name (.const pos c.levelParams.length)
          posNames := st.posNames.push c.name }
      | .ok (_, s2) => throw (ofStoreErr (.reject .notSort) s2.hitFuel)
      | .error hf => throw (ofStoreErr (.reject .notSort) hf)
  | .«def» c value safety hints => do
    if safety != .safe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table (c.name :: List.nil)
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let ρ := VEnv.mk (Checker.Fast.FLevel.params c.levelParams.length) List.nil
    match inferM st.kE st.ka c.levelParams.length st.fuel VCtx.empty kty ρ Store.empty with
    | .error hf => throw (ofStoreErr (.reject .shape) hf)
    | .ok (tTy, st1) =>
      match whnfM st.kE st.ka c.levelParams.length st.fuel true VCtx.empty tTy st1 with
      | .ok (.sort _, _) =>
        let pos := st.kE.size
        let st' := { st with
          kE := st.kE.push (KEntry.def c.levelParams.length kty kval (hintsToHeight hints))
          table := st.table.insert c.name (.const pos c.levelParams.length)
          defBodies := st.defBodies.insert c.name (c.levelParams, value)
          posNames := st.posNames.push c.name }
        pure (updateDefAccelMeta st' c.name pos)
      | .ok (_, s2) => throw (ofStoreErr (.reject .notSort) s2.hitFuel)
      | .error hf => throw (ofStoreErr (.reject .notSort) hf)
  | _ => Checker.Value.stepRawDecl st d

private def loadTrustFile (path : String) : IO (Std.HashSet String) := do
  let contents ← IO.FS.readFile path
  let mut s : Std.HashSet String := ∅
  for line in contents.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty && !trimmed.startsWith "#" then
      s := s.insert trimmed
  pure s

private def trustableDeclName? : Export.Decl → Option Lean.Name
  | .«theorem» c _ | .«opaque» c _ _ | .«def» c _ _ _ => some c.name
  | _ => none

/-! ### Inductives-only acceptance experiment helpers (strictly outside proved `value` path) -/

private partial def fmtExportLevel : Export.Level → String
  | .zero => "0"
  | .succ l => s!"succ({fmtExportLevel l})"
  | .max a b => s!"max({fmtExportLevel a}, {fmtExportLevel b})"
  | .imax a b => s!"imax({fmtExportLevel a}, {fmtExportLevel b})"
  | .param n => n.toString

private partial def fmtExportExpr (depth : Nat := 5) : Export.Expr → String
  | e =>
    if depth == 0 then "..."
    else
      let d := depth - 1
      match e with
      | .bvar i => s!"#{i}"
      | .sort l => s!"Sort({fmtExportLevel l})"
      | .const nm ls =>
        if ls.isEmpty then nm.toString
        else s!"{nm}.{"{"}{String.intercalate "," (ls.map fmtExportLevel)}{"}"}"
      | .app f a => s!"({fmtExportExpr d f} {fmtExportExpr d a})"
      | .lam t b => s!"(λ : {fmtExportExpr d t}, {fmtExportExpr d b})"
      | .forallE t b => s!"(Π : {fmtExportExpr d t}, {fmtExportExpr d b})"
      | .letE t v b => s!"(let : {fmtExportExpr d t} := {fmtExportExpr d v}; {fmtExportExpr d b})"
      | .proj tn idx s => s!"({fmtExportExpr d s}).{tn}.{idx}"
      | .natLit n => s!"{n}"
      | .stringLit s => reprStr s

private partial def fmtFLevel : Checker.Fast.FLevel → String
  | .zero => "0"
  | .succ l => s!"succ({fmtFLevel l})"
  | .max a b => s!"max({fmtFLevel a}, {fmtFLevel b})"
  | .imax a b => s!"imax({fmtFLevel a}, {fmtFLevel b})"
  | .param i => s!"u{i}"

private partial def fmtKExpr (posNames : Array Lean.Name) (depth : Nat := 5) : Checker.Value.KExpr → String
  | e =>
    if depth == 0 then "..."
    else
      let d := depth - 1
      let pnm (p : Nat) := match posNames[p]? with | some n => n.toString | none => s!"@{p}"
      match e with
      | .bvar i => s!"#{i}"
      | .sort l => s!"Sort({fmtFLevel l})"
      | .const p ls =>
        if ls.isEmpty then pnm p
        else s!"{pnm p}.{"{"}{String.intercalate "," (ls.toList.map fmtFLevel)}{"}"}"
      | .app f a => s!"({fmtKExpr posNames d f} {fmtKExpr posNames d a})"
      | .lam t b => s!"(λ : {fmtKExpr posNames d t}, {fmtKExpr posNames d b})"
      | .forallE t b => s!"(Π : {fmtKExpr posNames d t}, {fmtKExpr posNames d b})"
      | .letE t v b => s!"(let : {fmtKExpr posNames d t} := {fmtKExpr posNames d v}; {fmtKExpr posNames d b})"
      | .proj _ p s fi x => s!"({fmtKExpr posNames d x}).proj({pnm p},{s},{fi})"
      | .ind p s _ ps is => s!"ind({pnm p}.{s}, ps={ps.size}, is={is.size})"
      | .ctor p s c _ ps fds rfds => s!"ctor({pnm p}.{s}.{c}, ps={ps.size}, fds={fds.size}, rec={rfds.size})"
      | .recr p s _ _ ps ms mins is maj =>
        s!"recr({pnm p}.{reprStr s}, ps={ps.size}, ms={ms.size}, mins={mins.size}, is={is.size}, maj={fmtKExpr posNames d maj})"
      | .head h =>
        match h with
        | .ind p s _ => s!"head.ind({pnm p}.{s})"
        | .ctor p s c _ => s!"head.ctor({pnm p}.{s}.{c})"
        | .recr p s _ _ => s!"head.recr({pnm p}.{reprStr s})"
        | .quot p k _ =>
          let ks := match k with | .type => "type" | .mk => "mk" | .lift => "lift" | .ind => "ind"
          s!"head.quot({pnm p}.{ks})"
      | .natLit _ n => s!"{n}"
      | .strLit _ s => reprStr s
      | .quot p _ α r => s!"Quot({pnm p}, {fmtKExpr posNames d α}, {fmtKExpr posNames d r})"
      | .quotMk p _ _ _ a => s!"Quot.mk({pnm p}, {fmtKExpr posNames d a})"
      | .quotLift p _ _ _ _ _ f _ a => s!"Quot.lift({pnm p}, {fmtKExpr posNames d f}, {fmtKExpr posNames d a})"
      | .quotInd p _ _ _ _ f a => s!"Quot.ind({pnm p}, {fmtKExpr posNames d f}, {fmtKExpr posNames d a})"

/-- Find the first differing subterm under positional universe comparison (`eqProjExpr`). -/
private partial def firstDiffExportPos (lps₁ lps₂ : List Lean.Name) (path : String)
    (e₁ e₂ : Export.Expr) : Option (String × Export.Expr × Export.Expr) :=
  open Checker.Value in
  if eqProjExpr lps₁ lps₂ e₁ e₂ then none
  else
    match e₁, e₂ with
    | .app f₁ a₁, .app f₂ a₂ =>
      match firstDiffExportPos lps₁ lps₂ (path ++ ".fn") f₁ f₂ with
      | some d => some d
      | none => firstDiffExportPos lps₁ lps₂ (path ++ ".arg") a₁ a₂
    | .lam t₁ b₁, .lam t₂ b₂ =>
      match firstDiffExportPos lps₁ lps₂ (path ++ ".lamDom") t₁ t₂ with
      | some d => some d
      | none => firstDiffExportPos lps₁ lps₂ (path ++ ".lamBody") b₁ b₂
    | .forallE t₁ b₁, .forallE t₂ b₂ =>
      match firstDiffExportPos lps₁ lps₂ (path ++ ".piDom") t₁ t₂ with
      | some d => some d
      | none => firstDiffExportPos lps₁ lps₂ (path ++ ".piBody") b₁ b₂
    | .letE t₁ v₁ b₁, .letE t₂ v₂ b₂ =>
      match firstDiffExportPos lps₁ lps₂ (path ++ ".letTy") t₁ t₂ with
      | some d => some d
      | none =>
        match firstDiffExportPos lps₁ lps₂ (path ++ ".letVal") v₁ v₂ with
        | some d => some d
        | none => firstDiffExportPos lps₁ lps₂ (path ++ ".letBody") b₁ b₂
    | .proj n₁ i₁ s₁, .proj n₂ i₂ s₂ =>
      if n₁ == n₂ && i₁ == i₂ then
        firstDiffExportPos lps₁ lps₂ (path ++ ".proj") s₁ s₂
      else some (path, e₁, e₂)
    | _, _ => some (path, e₁, e₂)

private partial def firstDiffKExpr (path : String)
    (e₁ e₂ : Checker.Value.KExpr) : Option (String × Checker.Value.KExpr × Checker.Value.KExpr) :=
  if e₁ == e₂ then none
  else
    match e₁, e₂ with
    | .app f₁ a₁, .app f₂ a₂ =>
      match firstDiffKExpr (path ++ ".fn") f₁ f₂ with
      | some d => some d
      | none => firstDiffKExpr (path ++ ".arg") a₁ a₂
    | .lam t₁ b₁, .lam t₂ b₂ =>
      match firstDiffKExpr (path ++ ".lamDom") t₁ t₂ with
      | some d => some d
      | none => firstDiffKExpr (path ++ ".lamBody") b₁ b₂
    | .forallE t₁ b₁, .forallE t₂ b₂ =>
      match firstDiffKExpr (path ++ ".piDom") t₁ t₂ with
      | some d => some d
      | none => firstDiffKExpr (path ++ ".piBody") b₁ b₂
    | .letE t₁ v₁ b₁, .letE t₂ v₂ b₂ =>
      match firstDiffKExpr (path ++ ".letTy") t₁ t₂ with
      | some d => some d
      | none =>
        match firstDiffKExpr (path ++ ".letVal") v₁ v₂ with
        | some d => some d
        | none => firstDiffKExpr (path ++ ".letBody") b₁ b₂
    | _, _ => some (path, e₁, e₂)

private def fmtDiffExport (lps₁ lps₂ : List Lean.Name) (lbl₁ lbl₂ : String)
    (e₁ e₂ : Export.Expr) : String :=
  match firstDiffExportPos lps₁ lps₂ "$" e₁ e₂ with
  | none => "equal"
  | some (p, s₁, s₂) =>
    s!"diff@{p}: {lbl₁}={fmtExportExpr 6 s₁} VS {lbl₂}={fmtExportExpr 6 s₂}"

private def fmtDiffKExpr (posNames : Array Lean.Name) (lbl₁ lbl₂ : String)
    (e₁ e₂ : Checker.Value.KExpr) : String :=
  match firstDiffKExpr "$" e₁ e₂ with
  | none => "syntactically equal (conversion failed)"
  | some (p, s₁, s₂) =>
    s!"diff@{p}: {lbl₁}={fmtKExpr posNames 6 s₁} VS {lbl₂}={fmtKExpr posNames 6 s₂}"

private partial def collectExprFailedDeps (failed : Std.HashSet Lean.Name) :
    Export.Expr → Option Lean.Name
  | .const nm _ => if failed.contains nm then some nm else none
  | .app f a => collectExprFailedDeps failed f <|> collectExprFailedDeps failed a
  | .lam t b | .forallE t b => collectExprFailedDeps failed t <|> collectExprFailedDeps failed b
  | .letE t v b =>
    collectExprFailedDeps failed t <|> collectExprFailedDeps failed v <|> collectExprFailedDeps failed b
  | .proj tn _ s => if failed.contains tn then some tn else collectExprFailedDeps failed s
  | _ => none

private def collectDeclFailedDep (failed : Std.HashSet Lean.Name) : Export.Decl → Option Lean.Name
  | .«inductive» types ctors recs =>
    (types.findSome? fun t => collectExprFailedDeps failed t.type) <|>
    (ctors.findSome? fun c => collectExprFailedDeps failed c.type) <|>
    (recs.findSome? fun r =>
      collectExprFailedDeps failed r.type <|>
      r.rules.findSome? fun rl => collectExprFailedDeps failed rl.rhs)
  | .quot c _ => collectExprFailedDeps failed c.type
  | _ => none

/-- Step-by-step diagnostic replay when `stepRawDecl` fails on an `.inductive` or `.quot` block.
Never affects acceptance (only called AFTER the proved `stepRawDecl` returned `.error`). -/
private def diagnoseIndOrQuotFailure (st : Checker.Value.RawState) (d : Export.Decl)
    (origErr : Frontend.Failure) : String × String :=
  open Checker.Value in
  match d with
  | .quot c kind =>
    match checkReservedDecl d with
    | .error e => ("quot:step13_reserved", s!"err={reprStr e}")
    | .ok () =>
      if c.name != expectedQuotName kind then
        ("quot:name", s!"got={c.name} expected={expectedQuotName kind}")
      else
        match checkLevelParamsUnique c.levelParams with
        | .error e => ("quot:levelParamsUnique", s!"err={reprStr e}")
        | .ok () =>
          let expectedNl := match kind with | .lift => 2 | _ => 1
          if c.levelParams.length != expectedNl then
            ("quot:levelArity", s!"got={c.levelParams.length} expected={expectedNl}")
          else
            match checkFreshNames st.table (c.name :: List.nil) with
            | .error e => ("quot:freshName", s!"err={reprStr e}")
            | .ok () =>
              match translateExportExpr st c.levelParams List.nil false none 0 c.type with
              | .error e => ("quot:translateType", s!"err={reprStr e}")
              | .ok _ =>
                match expectedQuotType kind c.levelParams with
                | .error e => ("quot:expectedTypeErr", s!"err={reprStr e}")
                | .ok expTy =>
                  if c.type != expTy then
                    ("quot:expectedType", fmtDiffExport c.levelParams c.levelParams "supplied" "expected" c.type expTy)
                  else
                    ("quot:kernelCheck", s!"kind={reprStr kind} err={reprStr origErr}")
  | .«inductive» types ctors recs =>
    match checkStep1IndPre types ctors recs with
    | .error e => ("step1_pre", s!"err={reprStr e}")
    | .ok first =>
      let sortNames := types.map (·.name)
      match extractFirstParams st sortNames first with
      | .error e => ("step2_extractFirstParams", s!"err={reprStr e}")
      | .ok kParams =>
        match checkStep2CtorParams st sortNames first.levelParams first.numParams kParams ctors with
        | .error e =>
          let detail := Id.run do
            for ctor in ctors do
              match checkStep2CtorParams st sortNames first.levelParams first.numParams kParams (ctor :: List.nil) with
              | .ok () => continue
              | .error e1 =>
                match takeForallsDirect first.numParams ctor.type with
                | .error _ => return s!"ctor={ctor.name} takeForallsDirect failed ({reprStr e1})"
                | .ok (cParamExprs, _) =>
                  match translateParamsInE st first.levelParams none 0 cParamExprs.toList with
                  | .error et => return s!"ctor={ctor.name} translateParams failed ({reprStr et})"
                  | .ok cParamsList =>
                    let cArr := cParamsList.toArray
                    for i in [:min cArr.size kParams.size] do
                      if cArr[i]! != kParams[i]! then
                        return s!"ctor={ctor.name} param[{i}] {fmtDiffKExpr st.posNames "ctor" "former" cArr[i]! kParams[i]!}"
                    return s!"ctor={ctor.name} err={reprStr e1}"
            return s!"err={reprStr e}"
          ("step2_ctorParams", detail)
        | .ok () =>
          match checkStep3Uniformity sortNames first.levelParams first.numParams ctors with
          | .error e =>
            let bad := ctors.find? fun c => !checkUniform sortNames first.levelParams first.numParams 0 c.type
            ("step3_uniformity", s!"ctor={bad.map (·.name)} err={reprStr e}")
          | .ok () =>
            match checkStep4CtorShapes sortNames first.levelParams first.numParams types ctors with
            | .error e => ("step4_ctorShapes", s!"err={reprStr e}")
            | .ok () =>
              match checkReservedDecl d with
              | .error e => ("step13_reservedDecl", s!"err={reprStr e}")
              | .ok () =>
                match runNestedDiscovery st first.levelParams sortNames first.numParams types ctors with
                | .error e => ("step6_nestedDiscovery", s!"err={reprStr e}")
                | .ok disc =>
                  match checkStep7NestedGuards disc.groups disc.auxReplaced with
                  | .error e => ("step7_nestedGuards", s!"auxGroups={disc.groups.size} err={reprStr e}")
                  | .ok () =>
                    match peelAllFormersInE st first kParams types with
                    | .error e => ("step2_peelFormers", s!"err={reprStr e}")
                    | .ok (kIndices, blockLevel, pVsE, pCtxE, inferSt0) =>
                      match buildFTempEnv st first kParams kIndices blockLevel types disc.auxQueue with
                      | .error e => ("step6_buildFTemp", s!"err={reprStr e}")
                      | .ok (stFPrimary, stFtemp, auxKSpecs) =>
                        match checkCtorsInF stFPrimary first.levelParams.length ctors with
                        | .error e => ("step2_ctorsInF", s!"err={reprStr e}")
                        | .ok () =>
                          match pushAllCtorsInC stFPrimary ctors first.levelParams.length 0 types
                              stFPrimary.kE stFPrimary.table ∅ with
                          | .error e => ("step6_pushCtorsInC", s!"err={reprStr e}")
                          | .ok (kEC, tabC, ctorFlatPos) =>
                            let stC : RawState := { stFPrimary with kE := kEC, table := tabC }
                            match checkStep5Positivity st stFtemp first kParams kIndices pVsE pCtxE inferSt0
                                types ctors disc auxKSpecs with
                            | .error e => ("step5_positivity", s!"err={reprStr e}")
                            | .ok (kCtors, metaOrders, auxSorts) =>
                              if auxSorts.size != disc.auxQueue.size then
                                ("step5_auxSize", s!"auxSorts={auxSorts.size} auxQueue={disc.auxQueue.size}")
                              else
                                let (computedIsRec, computedIsReflexive) :=
                                  computeIndFlags sortNames disc.primReplaced disc.auxReplaced
                                match assembleKInductive first kParams kIndices blockLevel kCtors auxSorts
                                    computedIsRec computedIsReflexive types recs with
                                | .error e =>
                                  ("step9_assembleFlags",
                                    s!"isRec(got={first.isRec},comp={computedIsRec}) isRefl(got={first.isReflexive},comp={computedIsReflexive}) err={reprStr e}")
                                | .ok (kI, boundRecs) =>
                                  match checkStep1IndPost st.table first kI types recs boundRecs with
                                  | .error e => ("step1_post", s!"err={reprStr e}")
                                  | .ok () =>
                                    match checkReservedRecNames (genRecNames types kI.auxSorts.size) with
                                    | .error e => ("step13_reservedRecs", s!"err={reprStr e}")
                                    | .ok () =>
                                      match checkStep8Universes st stFtemp first kI disc recs with
                                      | .error e =>
                                        ("step8_universes",
                                          s!"level={fmtFLevel kI.level} largeElim={kI.largeElim} isK={kI.isK} aux={kI.auxSorts.size} err={reprStr e}")
                                      | .ok () =>
                                        if kI.auxSorts.size > 0 && !kLevelLe kI.nlevels (.succ .zero) kI.level then
                                          ("step8_propNestedDecline", s!"level={fmtFLevel kI.level} aux={kI.auxSorts.size}")
                                        else
                                          match generateBlockRecs st first kI metaOrders types ctors disc auxKSpecs with
                                          | .error e => ("step10_generateBlockRecs", s!"err={reprStr e}")
                                          | .ok genPkg =>
                                            let expNl := if kI.largeElim then first.levelParams.length + 1 else first.levelParams.length
                                            match checkGenRecsInCR0 stC expNl (types.length + disc.auxQueue.size) genPkg with
                                            | .error e => ("step10_checkGenRecsInCR0", s!"err={reprStr e}")
                                            | .ok _ =>
                                              let pos := st.kE.size
                                              match checkDeclRes st.fuel st.kE (KDecl.inductive kI) st.ka with
                                              | .error hf =>
                                                let detail :=
                                                  if kI.auxSorts.isEmpty then
                                                    s!"ordinaryInd hitFuel={hf}"
                                                  else
                                                    match checkGeneralInductiveRes st.fuel st.kE kI st.ka with
                                                    | .error ghf =>
                                                      -- Pinpoint which M1..M8 subcheck failed inside checkGeneralInductiveRes
                                                      let fls := Checker.Fast.FLevel.params kI.nlevels
                                                      let selfPos := st.kE.size
                                                      let auxDiag : String := Id.run do
                                                        for a in [:kI.auxSorts.size] do
                                                          let some kaux := kI.auxSorts[a]? | continue
                                                          let some (.«inductive» kIa) := st.kE[kaux.containerPos]?
                                                            | return s!"aux[{a}] missing container@{kaux.containerPos}"
                                                          let some idxTeleA := kIa.indices[kaux.sort]? | return s!"aux[{a}] bad sort"
                                                          let some csA := kIa.ctors[kaux.sort]? | return s!"aux[{a}] bad ctors"
                                                          if !(kaux.nindices == idxTeleA.size && kaux.ctors.size == csA.size &&
                                                              kaux.levels.size == kIa.nlevels && checkLevelsValid kI.nlevels kaux.levels &&
                                                              kaux.params.size == kIa.params.size) then
                                                            return s!"aux[{a}] header mismatch"
                                                          if kaux.ctors.size > 0 && !kLevelLe kI.nlevels kI.level (.imax kI.level (kIa.level.inst kaux.levels)) then
                                                            return s!"aux[{a}] M6 relevance"
                                                          if !kaux.params.all (·.noSelfCtorRecr selfPos) then
                                                            return s!"aux[{a}] M7 noSelfCtorRecr"
                                                          if !noRecCheckTeleArgs st.kE kI kI.nlevels st.fuel kI.params kaux.levels #[] kIa.params kaux.params then
                                                            return s!"aux[{a}] M7 noRecCheckTeleArgs (container={st.posNames[kaux.containerPos]?.getD .anonymous})"
                                                          for c in [:kaux.ctors.size] do
                                                            let some kac := kaux.ctors[c]? | continue
                                                            let some auxFieldTele := buildAuxFieldTele st.kE kaux c
                                                              | return s!"aux[{a}].ctor[{c}] buildAuxFieldTele none"
                                                            let ctxF := kI.params ++ auxFieldTele
                                                            let nTot := kac.ctorNfields + kac.ctorNrecFields
                                                            for f in [:kac.ihFieldPos.size] do
                                                              let some j := kac.ihFieldPos[f]? | continue
                                                              let some tgt := kac.ihTarget[f]? | continue
                                                              let some ihTele := kac.ihTele[f]? | continue
                                                              let some ihIdx := kac.ihIndices[f]? | continue
                                                              if !ihTele.all (·.noSelfCtorRecr selfPos) then
                                                                return s!"aux[{a}].c[{c}].ih[{f}] M8a noSelfCtorRecr"
                                                              if !noRecCheckTele st.kE kI kI.nlevels st.fuel ctxF ihTele then
                                                                return s!"aux[{a}].c[{c}].ih[{f}] M8a noRecCheckTele"
                                                              if !ihIdx.all (·.noSelfCtorRecr selfPos) then
                                                                return s!"aux[{a}].c[{c}].ih[{f}] M8b noSelfCtorRecr"
                                                              let some (tLs, tPs, tIdxTele) := getTargetIndexSpec st.kE kI tgt (nTot + ihTele.size)
                                                                | return s!"aux[{a}].c[{c}].ih[{f}] M8b getTargetIndexSpec none"
                                                              if !noRecCheckTeleArgs st.kE kI kI.nlevels st.fuel (ctxF ++ ihTele) tLs tPs tIdxTele ihIdx then
                                                                return s!"aux[{a}].c[{c}].ih[{f}] M8b noRecCheckTeleArgs"
                                                              let some fieldTy := ctxLookupType ctxF (nTot - 1 - j)
                                                                | return s!"aux[{a}].c[{c}].ih[{f}] M8c ctxLookupType none"
                                                              let some sortExpr := buildSortTypeExpr st.kE kI tgt (nTot + ihTele.size) ihIdx
                                                                | return s!"aux[{a}].c[{c}].ih[{f}] M8c buildSortTypeExpr none"
                                                              let rhsTy := mkPiFromTele ihTele sortExpr
                                                              if !noRecConvType st.kE kI kI.nlevels st.fuel ctxF fieldTy rhsTy then
                                                                return s!"aux[{a}].c[{c}].ih[{f}] M8c noRecConvType (container={st.posNames[kaux.containerPos]?.getD .anonymous}, fieldTy={fmtKExpr st.posNames 5 fieldTy}, rhsTy={fmtKExpr st.posNames 5 rhsTy})"
                                                        let _ := fls
                                                        return "primary M1-M5 or M4b failed"
                                                      s!"generalInd hitFuel={ghf}: {auxDiag}"
                                                    | .ok () =>
                                                      s!"checkNestedConsistency=false (aux={kI.auxSorts.size}, level={fmtFLevel kI.level})"
                                                ("core_checkDeclInductive", detail)
                                              | .ok kE' =>
                                                let stTypes : RawState := {
                                                  st with kE := kE', table := insertIndTypeBindings st.table pos types
                                                }
                                                let stTypesCtors0 : RawState := {
                                                  st with kE := kE', table := insertIndTypeCtorTable st.table pos types metaOrders
                                                }
                                                let suppliedRecNames := recs.map (·.name)
                                                let omittedRecs := (genRecNames types kI.auxSorts.size).filter fun rn => !suppliedRecNames.contains rn
                                                let (table, ctorOrders, ctorNames) :=
                                                  insertIndBindings st.table st.ctorOrders st.ctorNames pos types metaOrders boundRecs omittedRecs
                                                let indSources := st.indSources.insert pos (buildStoredIndSource first kI.auxSorts.size types ctors)
                                                let stMid : RawState := {
                                                  st with
                                                  kE := kE'
                                                  table := table
                                                  ctorOrders := ctorOrders
                                                  ctorNames := ctorNames
                                                  indSources := indSources
                                                  posNames := st.posNames.push first.name
                                                }
                                                match checkIndShapePost stMid pos kI first kParams types ctors recs boundRecs with
                                                | .error e => ("step9_shapePost", s!"err={reprStr e}")
                                                | .ok () =>
                                                  match checkIndTypesPost st stMid pos kI 0 types with
                                                  | .error e =>
                                                    let detail := Id.run do
                                                      for (ty, s) in types.zipIdx do
                                                        if let some kIdxs := kI.indices[s]? then
                                                          if let .ok kty := translateExportExpr st ty.levelParams List.nil false none 0 ty.type then
                                                            let expTy := kPiTele kI.params (kPiTele kIdxs (.sort kI.level))
                                                            if !(checkKTypeEq st.fuel st.kE st.ka kI.nlevels kty expTy) then
                                                              return s!"former={ty.name} {fmtDiffKExpr st.posNames "supplied" "expected" kty expTy}"
                                                      return s!"err={reprStr e}"
                                                    ("step2_typesPost", detail)
                                                  | .ok () =>
                                                    match checkIndCtorsPost stTypes stMid pos kI.nlevels ctors with
                                                    | .error e => ("step2_ctorsPost", s!"err={reprStr e}")
                                                    | .ok () =>
                                                      let recPairs := recs.zip (boundRecs.map Prod.snd)
                                                      match checkRecsInC stC kE' st.ctorOrders pos types.length ctorFlatPos kI metaOrders recPairs with
                                                      | .error e => ("step10_recsInC", s!"err={reprStr e}")
                                                      | .ok () =>
                                                        let stAcc := updateIndAccelMetaList stMid pos 0 types
                                                        let stTypesCtors : RawState := { stTypesCtors0 with ka := stAcc.ka }
                                                        match checkIndRecsPost stTypesCtors stAcc pos kI types recs with
                                                        | .error e => ("step10_recsPost", s!"err={reprStr e}")
                                                        | .ok () =>
                                                          match checkSuppliedRecsMatchGen types.length genPkg recPairs with
                                                          | .error e =>
                                                            let detail := Id.run do
                                                              for (recDecl, sNat) in recPairs do
                                                                let j := match sNat with | .inl s => s | .inr a => types.length + a
                                                                let some genRec := genPkg.recs[j]?
                                                                  | return s!"rec={recDecl.name} missing genRec[{j}]"
                                                                if recDecl.name != genRec.name then
                                                                  return s!"recName got={recDecl.name} gen={genRec.name}"
                                                                if recDecl.levelParams.length != genPkg.elimLvls.length then
                                                                  return s!"rec={recDecl.name} lvlLen got={recDecl.levelParams.length} gen={genPkg.elimLvls.length}"
                                                                if !eqProjExpr recDecl.levelParams genPkg.elimLvls recDecl.type genRec.type then
                                                                  return s!"rec={recDecl.name} TYPE {fmtDiffExport recDecl.levelParams genPkg.elimLvls "supplied" "generated" recDecl.type genRec.type}"
                                                                if recDecl.rules.length != genRec.rules.size then
                                                                  return s!"rec={recDecl.name} ruleCount got={recDecl.rules.length} gen={genRec.rules.size}"
                                                                for (rule, gr) in recDecl.rules.zip genRec.rules.toList do
                                                                  if rule.ctor != gr.ctor || rule.nfields != gr.nfields then
                                                                    return s!"rec={recDecl.name} ruleHdr got=({rule.ctor},{rule.nfields}) gen=({gr.ctor},{gr.nfields})"
                                                                  if !eqProjExpr recDecl.levelParams genPkg.elimLvls rule.rhs gr.rhs then
                                                                    return s!"rec={recDecl.name} RULE({rule.ctor}) {fmtDiffExport recDecl.levelParams genPkg.elimLvls "supplied" "generated" rule.rhs gr.rhs}"
                                                              return s!"err={reprStr e}"
                                                            ("step10_suppliedRecsMatchGen", detail)
                                                          | .ok () => ("unknown", s!"err={reprStr origErr}")
  | _ => ("non_ind_or_quot", s!"err={reprStr origErr}")

/-- Unchecked fast installation of non-inductive, non-quotient declarations for `--inductives-only`
coverage experiments (strictly outside the proved `value` path). Types are translated (NOT kernel-checked);
theorem/opaque/unsafe bodies are NOT translated or checked; safe `def` bodies are translated and installed
so inductive formers/constructors can unfold them. -/
private def stepTrustNonInd (st : Checker.Value.RawState) (d : Export.Decl) :
    Checker.Value.RawState × Option (Lean.Name × Frontend.Failure) :=
  open Checker.Value in
  let installFallbackAx (st : RawState) (nm : Lean.Name) (nl : Nat) : RawState :=
    let pos := st.kE.size
    { st with
      kE := st.kE.push (KEntry.axiom nl (.sort .zero))
      table := st.table.insert nm (.const pos nl)
      posNames := st.posNames.push nm }
  match d with
  | .«axiom» c _ =>
    match translateExportExpr st c.levelParams List.nil false none 0 c.type with
    | .ok kty =>
      let pos := st.kE.size
      ({ st with
          kE := st.kE.push (KEntry.axiom c.levelParams.length kty)
          table := st.table.insert c.name (.const pos c.levelParams.length)
          posNames := st.posNames.push c.name }, none)
    | .error e => (installFallbackAx st c.name c.levelParams.length, some (c.name, e))
  | .«theorem» c _ =>
    match translateExportExpr st c.levelParams List.nil false none 0 c.type with
    | .ok kty =>
      let pos := st.kE.size
      ({ st with
          kE := st.kE.push (KEntry.theorem c.levelParams.length kty)
          table := st.table.insert c.name (.const pos c.levelParams.length)
          posNames := st.posNames.push c.name }, none)
    | .error e => (installFallbackAx st c.name c.levelParams.length, some (c.name, e))
  | .«opaque» c _ _ =>
    match translateExportExpr st c.levelParams List.nil false none 0 c.type with
    | .ok kty =>
      let pos := st.kE.size
      ({ st with
          kE := st.kE.push (KEntry.opaque c.levelParams.length kty)
          table := st.table.insert c.name (.const pos c.levelParams.length)
          posNames := st.posNames.push c.name }, none)
    | .error e => (installFallbackAx st c.name c.levelParams.length, some (c.name, e))
  | .«def» c value safety hints =>
    if safety != .safe then
      match translateExportExpr st c.levelParams List.nil false none 0 c.type with
      | .ok kty =>
        let pos := st.kE.size
        ({ st with
            kE := st.kE.push (KEntry.opaque c.levelParams.length kty)
            table := st.table.insert c.name (.const pos c.levelParams.length)
            posNames := st.posNames.push c.name }, none)
      | .error e => (installFallbackAx st c.name c.levelParams.length, some (c.name, e))
    else
      match translateExportExpr st c.levelParams List.nil false none 0 c.type,
            translateExportExpr st c.levelParams List.nil false none 0 value with
      | .ok kty, .ok kval =>
        let pos := st.kE.size
        -- Only retain raw `defBodies` for type-returning defs (`∀ ..., Sort _`) that `exposeHead`
        -- can unfold on a constructor field type; dropping value/proof `Export.Expr` bodies lets
        -- the streaming driver reclaim the export DAG on large corpora (CompStark, Mathlib).
        let keepDefBody := match (peelForallsDirect c.type).2 with
          | .sort _ => true
          | _ => false
        let st' : RawState := {
          st with
          kE := st.kE.push (KEntry.def c.levelParams.length kty kval (hintsToHeight hints))
          table := st.table.insert c.name (.const pos c.levelParams.length)
          defBodies := if keepDefBody then st.defBodies.insert c.name (c.levelParams, value) else st.defBodies
          posNames := st.posNames.push c.name
        }
        (updateDefAccelMeta st' c.name pos, none)
      | .error e, _ => (installFallbackAx st c.name c.levelParams.length, some (c.name, e))
      | _, .error e => (installFallbackAx st c.name c.levelParams.length, some (c.name, e))
  | _ => (st, none)

/-- Fallback placeholder installation after a non-accepted inductive or quotient block so subsequent
blocks in the export can still be tested (and any downstream cascade is tagged via `failedNames`). -/
private def installFailedBlockFallback (st : Checker.Value.RawState) (d : Export.Decl) :
    Checker.Value.RawState × List Lean.Name :=
  open Checker.Value in
  let addAx (st : RawState) (nm : Lean.Name) (lps : List Lean.Name) (ty : Export.Expr) : RawState :=
    let kty := match translateExportExpr st lps List.nil false none 0 ty with
      | .ok k => k
      | .error _ => .sort .zero
    let pos := st.kE.size
    { st with
      kE := st.kE.push (KEntry.axiom lps.length kty)
      table := st.table.insert nm (.const pos lps.length)
      posNames := st.posNames.push nm }
  match d with
  | .«inductive» types ctors recs => Id.run do
    let mut cur := st
    let mut nms : List Lean.Name := List.nil
    for t in types do
      cur := addAx cur t.name t.levelParams t.type
      nms := t.name :: nms
    for c in ctors do
      cur := addAx cur c.name c.levelParams c.type
      nms := c.name :: nms
    for r in recs do
      cur := addAx cur r.name r.levelParams r.type
      nms := r.name :: nms
    return (cur, nms)
  | .quot c _ => (addAx st c.name c.levelParams c.type, (c.name :: List.nil))
  | _ => (st, List.nil)

private def declineClassName : Frontend.Decline → String
  | .unreducedOccurrence => "unreducedOccurrence"
  | .unsupported => "unsupported"
  | .nested => "nested"
  | .nestedLimit => "nestedLimit"
  | .«unsafe» => "unsafe"
  | .literal => "literal"
  | .unchecked => "unchecked"

private def runInductivesOnlyCoverage (p : Parsed) (fuel : Nat) : IO UInt32 := do
  let skipSet ← match p.flag? "skip" with
    | some f => loadTrustFile (f.as! String)
    | none => pure (∅ : Std.HashSet String)
  IO.println "coverage --inductives-only: non-inductive/non-quotient declarations installed on trust (types translated, NOT checked; theorem/opaque/unsafe bodies NOT checked). Full proved stepRawDecl runs on every inductive and quot."
  (← IO.getStdout).flush
  Export.run (options p) fun ds => do
    let mut st := Checker.Value.RawState.initial fuel
    let mut blocksAccepted : Nat := 0
    let mut blocksRejected : Nat := 0
    let mut blocksInternal : Nat := 0
    let mut blocksSkipped : Nat := 0
    let mut declinesByClass : Std.HashMap String Nat := ∅
    let mut trustedNonInd : Nat := 0
    let mut trustFallbacks : Nat := 0
    let mut failedNames : Std.HashSet Lean.Name := ∅
    let mut declCount : Nat := 0
    for d in ds do
      declCount := declCount + 1
      match d.decl with
      | .«inductive» _ _ _ | .quot _ _ =>
        if skipSet.contains d.decl.name.toString then
          blocksSkipped := blocksSkipped + 1
          IO.println s!"SKIPPED [{d.index}/{ds.total}] {d.decl.name} | skipped (stall)"
          (← IO.getStdout).flush
          let (stNext, nms) := installFailedBlockFallback st d.decl
          st := stNext
          for nm in nms do
            failedNames := failedNames.insert nm
        else
          if ds.verbose then
            IO.eprintln s!"[start-ind] {d.index}/{ds.total} {d.decl.name}"
            (← IO.getStderr).flush
          let start ← IO.monoNanosNow
          match Checker.Value.stepRawDecl st d.decl with
          | .ok st' =>
            st := st'
            blocksAccepted := blocksAccepted + 1
            if ds.verbose then ds.log d start
          | .error f =>
            match f with
            | .reject _ => blocksRejected := blocksRejected + 1
            | .decline dc =>
              let k := declineClassName dc
              declinesByClass := declinesByClass.insert k ((declinesByClass.getD k 0) + 1)
            | .internal => blocksInternal := blocksInternal + 1
            let (stepNm, detail) := diagnoseIndOrQuotFailure st d.decl f
            let depTag := match collectDeclFailedDep failedNames d.decl with
              | some depNm => s!" | after_failed_dep={depNm}"
              | none => ""
            IO.println s!"NON-ACCEPTED [{d.index}/{ds.total}] {d.decl.name} | outcome={reprStr f} | step={stepNm} | {detail}{depTag}"
            (← IO.getStdout).flush
            let (stNext, nms) := installFailedBlockFallback st d.decl
            st := stNext
            for nm in nms do
              failedNames := failedNames.insert nm
      | _ =>
        let (st', err?) := stepTrustNonInd st d.decl
        st := st'
        trustedNonInd := trustedNonInd + 1
        if let some (nm, e) := err? then
          trustFallbacks := trustFallbacks + 1
          failedNames := failedNames.insert nm
          if ds.verbose then
            IO.eprintln s!"[trust-fallback] {nm}: {reprStr e}"
      if ds.verbose && declCount % 5000 == 0 then
        IO.eprintln s!"[progress] {declCount}/{ds.total} {d.decl.name} blocks_accepted={blocksAccepted} rejected={blocksRejected} skipped={blocksSkipped} trust_fallbacks={trustFallbacks}"
        (← IO.getStderr).flush
    let declineSummary :=
      if declinesByClass.isEmpty then "none"
      else String.intercalate ", " (declinesByClass.toList.map fun (k, v) => s!"{k}={v}")
    let totalDeclined := declinesByClass.toList.foldl (fun acc (_, v) => acc + v) 0
    IO.println s!"inductives-only summary: blocks_accepted={blocksAccepted} blocks_declined={totalDeclined} ({declineSummary}) blocks_rejected={blocksRejected} blocks_skipped={blocksSkipped} blocks_internal={blocksInternal} trusted_non_ind={trustedNonInd} trust_fallbacks={trustFallbacks} (trusted types NOT checked)"
    (← IO.getStdout).flush

def runCoverage (p : Parsed) : IO UInt32 := do
  let fuel := p.flag? "fuel" |>.map (·.as! Nat) |>.getD 10000
  if p.hasFlag "inductives-only" then
    return ← runInductivesOnlyCoverage p fuel
  let trustSet ← match p.flag? "trust" with
    | some f => loadTrustFile (f.as! String)
    | none => pure (∅ : Std.HashSet String)
  Export.run (options p) fun ds => do
    let mut st := Checker.Value.RawState.initial fuel
    let mut checked : Nat := 0
    let mut trusted : Nat := 0
    let mut rejected : Nat := 0
    for d in ds do
      let start ← IO.monoNanosNow
      let trustedNm? := (trustableDeclName? d.decl).filter fun nm => trustSet.contains nm.toString
      let res := match trustedNm? with
        | some _ => stepTrustedCoverage st d.decl
        | none => Checker.Value.stepRawDecl st d.decl
      match res with
      | .ok st' =>
        st := st'
        match trustedNm? with
        | some nm =>
          trusted := trusted + 1
          IO.println s!"{nm} trusted (not checked)"
        | none =>
          checked := checked + 1
          ds.log d start
      | .error f =>
        rejected := rejected + 1
        IO.println s!"coverage summary: checked={checked} trusted={trusted} rejected={rejected}"
        let _ : Unit ← d.check (.ofExcept (.error f))
    IO.println s!"coverage summary: checked={checked} trusted={trusted} rejected={rejected}"

def valueCmd : Cmd := `[Cli|
  value VIA runValue;
  "Check a lean4export NDJSON file with the value-based kernel."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it, as each check completes."
    fuel : Nat; "Recursion-depth fuel per check (default 10000)."

  ARGS:
    input : String; "The NDJSON export to check."
]

def coverageCmd : Cmd := `[Cli|
  coverage VIA runCoverage;
  "Coverage-only runner (outside the proved path): trust listed declaration values while checking their types."

  FLAGS:
    v, verbose; "Print scanning progress, then each declaration's number out of total, name and time
      taken to check it, as each check completes."
    fuel : Nat; "Recursion-depth fuel per check (default 10000)."
    trust : String; "Path to a file of declaration names (one per line) whose values are trusted without checking."
    skip : String; "Path to a file of inductive/quot block names (one per line) to skip unchecked in --inductives-only mode."
    "inductives-only"; "Install non-inductive/non-quotient declarations on trust (types translated, not checked; bodies not checked) and run full proved admission on every inductive and quot block."

  ARGS:
    input : String; "The NDJSON export to check."
]

def mainCmd : Cmd := `[Cli|
  metalean NOOP;
  "Verified typechecker"

  SUBCOMMANDS:
    fastCmd;
    slowCmd;
    valueCmd;
    coverageCmd
]

public def main : List String → IO UInt32 :=
  mainCmd.validate
