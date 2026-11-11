module
public import Mathlib.Data.List.Basic
@[expose] public section
namespace EquationContextFixture
def ignoreProof : (n : Nat) → (h : 0 < n) → Nat
  | n, _ => n + 1
def readIndex : (a : List Nat) → (i : USize) → (h : i.toNat < a.length) → Nat
  | a, i, _ => a.getD i.toNat 0
def choose (o : Option Nat) : Nat :=
  match o with
  | none => 0
  | some n => n + 1
end EquationContextFixture
