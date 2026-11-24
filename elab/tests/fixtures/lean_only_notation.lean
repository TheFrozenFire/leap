import Lean.Elab.Command

/-! A project module that imports only Lean: Mathlib's notations, unexpanders and parser tokens, which other modules
of its project import, are not in force here. -/

#check fun (n : Nat) => match n with
  | 0 => 0
  | n + 1 => n

#check fun (z : Int) (l : List Int) => z :: l

#check fun (ℕ ℤ : Nat) => ℕ + ℤ

#check fun (s : List Nat) => s.foldr (· + ·) 0
