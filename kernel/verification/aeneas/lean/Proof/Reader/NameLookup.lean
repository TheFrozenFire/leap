module

public import Proof.Spec.Storage

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader
open Spec

noncomputable section

/-- Structural name lookup through the frozen base and private overlay. -/
def nameLookup (e : env.Environment) (key : env.NameKey) : Result (Option U32) :=
  storage.Map.get env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreHashHash
    env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket env.NameKey) e.name_intern key

/-- Display lookup selects one owner when rendered names collide. -/
def displayLookup (e : env.Environment) (text : alloc.sync.Arc Str) : Result (Option U32) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) e.name_map text

/-- Borrowing an Arc string and querying it by value use the same display lookup. -/
theorem displayLookup_borrowed (e : env.Environment) (text : Str) :
    displayLookup e text = storage.Map.get
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
      (core.borrow.BorrowArc Str) e.name_map text := by
  have stable : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash =
      Str.Insts.Leap_kernelStorageStableHash := by
    unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.Leap_kernelStorageStableHash
    congr 1
    funext key
    simp only [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash,
      alloc.sync.Arc.deref, lift, bind_ok]
  unfold displayLookup
  rw [stable]
  rfl

end
end Kernel.Proof.Reader
