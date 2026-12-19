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

-- Must flush `afterLaterDecl` first, count `refusedDef` in the error bucket exactly once,
-- and preserve the parent `auxDeclNGen` advance from deferred async linters.
run_cmd do
  let (ok, err) ← lintCounts.get
  let idx := (← getDeclNGen).idx
  logInfo m!"COUNTS ok={ok} err={err} idx={idx}"

-- Stateful linter history across deferred commands and `#guard_msgs`.
def beforeGuard : Nat := 4

#guard_msgs in
def insideGuard : Nat := 5

def checkHist : Nat := 6

-- Snapshot preorder under outer `Elab.async true`: `asyncBad1`'s kernel refusal must precede
-- `asyncBad2`'s `sorry` warning, followed by `asyncBad2`'s refusal, then linters.
universe u
theorem levelsBad : True := (fun (_ : Type u) => True.intro) (ULift.{u} Unit)

macro "mixedAsync" : command => `(
  set_option Elab.async true in
  theorem asyncBad1 : True := levelsBad
  set_option Elab.async true in
  theorem asyncBad2 : True ∧ True := ⟨levelsBad, by sorry⟩
  def syncChecked : True := trivial
)

mixedAsync

-- Same macro under outer `Elab.async false`: linters run in place before async proof tasks/refusals.
set_option Elab.async false

mixedAsync

def syncRefused : badType = badType := rfl

-- Final count check after sync refused command.
run_cmd do
  let (ok, err) ← lintCounts.get
  logInfo m!"FINAL_COUNTS ok={ok} err={err}"
