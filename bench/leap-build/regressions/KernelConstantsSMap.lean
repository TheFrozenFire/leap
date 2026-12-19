import Lean.Class
import Lean.Elab.Command

open Lean

/-! With `Lean.Class` imported, Lean's `SMap` lookups on `Name` keys reuse the specializations of `isClass`'s class map,
which then also read the kernel environment's constant map. -/

def kernelContains (env : Kernel.Environment) (n : Name) : Bool :=
  env.constants.contains n

def kernelFind (env : Kernel.Environment) (n : Name) : Bool :=
  (env.constants.find? n).isSome

def kernelInsertContains (env : Kernel.Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  (env.constants.insert n ci).contains n

run_meta do
  let env := (← getEnv).toKernelEnv
  unless kernelContains env ``Nat.add do throwError "contains: Nat.add missing"
  if kernelContains env `noSuchConstant do throwError "contains: noSuchConstant present"
  unless kernelFind env ``Nat.add do throwError "find?: Nat.add missing"
  if kernelFind env `noSuchConstant do throwError "find?: noSuchConstant present"
  let some ci := (← getEnv).find? ``Nat.add | throwError "no Nat.add"
  unless kernelInsertContains env `kernelConstantsSMapCopy ci do throwError "insert: copy missing"

/-- `SMap.contains` partially applied, a closure over its `._boxed` variant. -/
@[noinline] def kernelContainsFn (env : Kernel.Environment) : Name → Bool :=
  env.constants.contains

def kernelContainsAll (env : Kernel.Environment) (ns : List Name) : Bool :=
  let f := kernelContainsFn env
  ns.all f

run_meta do
  let env := (← getEnv).toKernelEnv
  unless kernelContainsAll env [``Nat.add, ``Nat.mul] do throwError "contains (boxed): Nat.add or Nat.mul missing"
  if kernelContainsAll env [``Nat.add, `noSuchConstant] do throwError "contains (boxed): noSuchConstant present"
