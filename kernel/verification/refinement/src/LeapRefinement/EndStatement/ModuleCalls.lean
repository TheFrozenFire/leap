module

public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.EndStatement.ModuleWire

/-! # Module operations at the kernel ABI -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std
open ModuleWire (Digest Provenance WireBytes)

structure ModuleArg where
  index : U32
  «name» : String
  toolchain : Digest
  imports : List (U32 × Digest)
  partialAxioms : List (U32 × U32)

inductive ModuleOp : Type → Type where
  | newRoot (threads : NonZeroUsize) : ModuleOp InputId
  | nameNative (input : InputId) (index : U32) («name» : String) :
      ModuleOp (core.result.Result Unit KernelError)
  | enterRootView (input : InputId) (index : U32) («name» : String) (parents : List U32)
      (mask : List (U32 × U32)) : ModuleOp (core.result.Result Unit KernelError)
  | beginArtifact (input : InputId) (arg : ModuleArg) :
      ModuleOp (core.result.Result TokenId KernelError)
  | commitArtifact (input : InputId) (pair : TokenId) (arg : ModuleArg) (provenance : Provenance) :
      ModuleOp (core.result.Result (WireBytes × Digest) KernelError)
  | rollbackArtifact (input : InputId) (pair : TokenId) :
      ModuleOp (core.result.Result Unit KernelError)
  | importArtifact (input : InputId) (arg : ModuleArg) (bytes : WireBytes) (hash : Digest) :
      ModuleOp (core.result.Result Provenance KernelError)

def ModuleOp.entry {α : Type} : ModuleOp α → AbiEntry
  | .newRoot _ => .inputNewRoot
  | .nameNative .. => .nameNativeModule
  | .enterRootView .. => .enterRootView
  | .beginArtifact .. => .beginModuleArtifact
  | .commitArtifact .. => .commitModuleArtifact
  | .rollbackArtifact .. => .rollbackModuleArtifact
  | .importArtifact .. => .importModuleArtifact

def ModuleOp.receiver {α : Type} : ModuleOp α → Option InputId
  | .newRoot _ => none
  | .nameNative i .. | .enterRootView i .. | .beginArtifact i .. | .commitArtifact i ..
  | .rollbackArtifact i .. | .importArtifact i .. => some i

/-- The wrapper consumes its caller-owned compound handle on either verdict. -/
def ModuleOp.consumedPair {α : Type} : ModuleOp α → Option TokenId
  | .commitArtifact _ pair .. | .rollbackArtifact _ pair => some pair
  | _ => none

end Leap.EndStatement
