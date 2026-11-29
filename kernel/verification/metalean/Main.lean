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

def runCoverage (p : Parsed) : IO UInt32 := do
  let fuel := p.flag? "fuel" |>.map (·.as! Nat) |>.getD 10000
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
