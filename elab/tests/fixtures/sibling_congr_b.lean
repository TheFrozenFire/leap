module
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Simps.Basic
public section

/-! A module that does not import its sibling realizes the same congruence theorem again from Lean code (`simps`
generating `SiblingEquiv.ofInvolutive_toEquiv`), with its own argument kinds entry, whatever the sibling built before it
in the same process realized. -/

structure SiblingEquiv (α : Type) extends α ≃ α

@[expose, simps toEquiv]
def SiblingEquiv.ofInvolutive {α : Type} (f : α → α) (hf : Function.Involutive f) : SiblingEquiv α where
  toEquiv := hf.toPerm
