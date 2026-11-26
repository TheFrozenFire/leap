module
public meta import Lean.Elab.Command
public section

open Lean

structure WideProjectionPair where
  first : Nat
  second : Nat

run_meta do
  let env ← getEnv
  let pair := mkApp2 (mkConst ``WideProjectionPair.mk) (mkRawNatLit 7) (mkRawNatLit 9)
  for index in [0, 1] do
    let .ok type := Kernel.check env {} (mkProj ``WideProjectionPair index pair)
      | throwError "kernel refused field index {index}"
    unless type == mkConst ``Nat do
      throwError "unexpected type of field index {index}"
  for index in [4294967296, 4294967297, 18446744073709551616] do
    if let .ok _ := Kernel.check env {} (mkProj ``WideProjectionPair index pair) then
      throwError "kernel accepted out-of-range field index {index}"
