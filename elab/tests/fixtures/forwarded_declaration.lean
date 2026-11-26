import Lean.Elab.Declaration

open Lean Elab Command

elab "direct_decl " c:command : command => elabDeclaration c

def forwardedValue : Nat := 5

namespace DirectDecls
def forwardedValue : Nat := 9
end DirectDecls

direct_decl def DirectDecls.value : Nat := forwardedValue
example : DirectDecls.value = 5 := rfl

direct_decl axiom assumed : True
direct_decl theorem forwardedTheorem : True := assumed
direct_decl abbrev ForwardedNat := Nat
direct_decl opaque forwardedOpaque : ForwardedNat := 1
direct_decl inductive ForwardedInductive where
  | zero
  deriving Inhabited
direct_decl structure ForwardedStructure where
  value : ForwardedInductive := default
direct_decl class inductive ForwardedClass where
  | mk
direct_decl instance : ForwardedClass := .mk
direct_decl coinductive ForwardedPredicate : Prop where
  | intro
direct_decl example : ForwardedClass := inferInstance

elab "direct_axiom " name:ident : command => do
  elabDeclaration (← `(axiom $name : True))

direct_axiom forwardedQuoted
example : True := forwardedQuoted

elab "catch_decl " c:command : command => do
  try elabDeclaration c
  catch _ => logInfo "caught the declaration error"

/-- info: caught the declaration error -/
#guard_msgs in
catch_decl #check True

elab "discard_decl " c:command : command =>
  withoutModifyingEnv <| elabDeclaration c

discard_decl def discardedDeclaration : Nat := 1

run_cmd do
  if (← getEnv).contains `discardedDeclaration then
    throwError "discarded declaration remained visible"
