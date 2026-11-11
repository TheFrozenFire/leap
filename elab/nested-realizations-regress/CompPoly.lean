module
public import Mathlib.Data.List.Basic
namespace NestedRealizationFixture
@[expose] public def exposed (rate : Nat) (hr : 0 < rate) : List Nat → Nat
  | [] => 0
  | x :: xs => exposed rate hr ((x :: xs).drop rate) + x
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega
public def hidden : Nat → Nat
  | 0 => 0
  | n + 1 => hidden ((n + 1) / 2) + n
decreasing_by omega
