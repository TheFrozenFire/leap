module
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Coe
public section

/-! `convert`'s term elaboration resumes the elaborators it postponed: `(↑)` in a named argument, whose expected
type is a function type from a metavariable there, elaborates to `Subtype.val` once a later argument assigns it
(`Mathlib.LinearAlgebra.LinearIndependent.Basic`'s `linearIndepOn_union_iff`). -/

def convPre {α β : Type} (f : α → β) (s : β → Prop) : α → Prop := fun a => s (f a)
def ConvQ {α : Type} (_ : α → Prop) (_ : α → Nat) : Prop := True
theorem ConvQ.mk {α : Type} {u : α → Prop} (f : α → Nat) : ConvQ u f := trivial

example (s : Nat → Prop) : ConvQ (convPre (Subtype.val : {x // s x} → Nat) s) (fun x => x.1) := by
  convert ConvQ.mk (u := convPre (↑) s) (fun x : {x // s x} => x.1)
