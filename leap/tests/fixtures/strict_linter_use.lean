import Aeneas

open Lean Elab Command

-- Abandoned theorem whose kernel check fails on references to it.
theorem badType : Nat := 7

-- Valid def followed by another def (overlaps with the first def's kernel check).
def earlierDecl : Nat := 1

def laterDecl : Nat := 2

-- Kernel-refused def followed by another def (overlaps with its kernel check).
def refusedDef : badType = badType := rfl

def afterLaterDecl : Nat := 3

-- Must flush `afterLaterDecl` first and count `refusedDef` in the error bucket exactly once.
run_cmd do
  let (ok, err) ← lintCounts.get
  logInfo m!"COUNTS ok={ok} err={err}"

-- Stateful linter history across deferred commands and `#guard_msgs`.
def beforeGuard : Nat := 4

#guard_msgs in
def insideGuard : Nat := 5

def checkHist : Nat := 6

-- `Elab.async false` with a macro mixing sync and async declarations.
universe u
theorem levelsBad : True := (fun (_ : Type u) => True.intro) (ULift.{u} Unit)

set_option Elab.async false

macro "mixedAsync" : command => `(
  set_option Elab.async true in
  theorem asyncBad1 : True := levelsBad
  set_option Elab.async true in
  theorem asyncBad2 : True ∧ True := ⟨levelsBad, by sorry⟩
  def syncChecked : True := trivial
)

mixedAsync

def syncRefused : badType = badType := rfl

-- Final count check after sync refused command.
run_cmd do
  let (ok, err) ← lintCounts.get
  logInfo m!"FINAL_COUNTS ok={ok} err={err}"
