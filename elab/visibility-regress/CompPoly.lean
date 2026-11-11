module

public import Mathlib.Data.ENat.Basic

namespace LeapVisibilityRegress
open Lean

syntax (name := hiddenParser) "hiddenSyntax%" : term
@[expose] syntax (name := exposedParser) "exposedSyntax%" : term
macro (name := hiddenMacro) "hiddenMacro%" : term => `(0)
@[expose] macro (name := exposedMacro) "exposedMacro%" : term => `(0)

syntax (name := exposedRules) "exposedRules%" : term
@[expose] macro_rules | `(exposedRules%) => `(0)

private inductive HiddenTree where
  | leaf
  | node (next : HiddenTree)

private structure HiddenShape where
  size : Nat

public theorem originalProof : 1 = 1 := rfl

@[expose] public section
meta def hiddenMetaDefinition : Nat := 0
def exposedDefinition : Nat := 0
macro (name := sectionMacro) "sectionMacro%" : term => `(0)
@[no_expose] macro (name := hiddenSectionMacro) "hiddenSectionMacro%" : term => `(0)
syntax (name := hiddenRules) "hiddenRules%" : term
@[no_expose] macro_rules | `(hiddenRules%) => `(0)
end

@[expose] public meta section
macro (name := metaSectionMacro) "metaSectionMacro%" : term => `(0)
@[no_expose] macro (name := hiddenMetaSectionMacro) "hiddenMetaSectionMacro%" : term => `(0)
syntax (name := metaHiddenRules) "metaHiddenRules%" : term
@[no_expose] macro_rules | `(metaHiddenRules%) => `(0)
end

end LeapVisibilityRegress
