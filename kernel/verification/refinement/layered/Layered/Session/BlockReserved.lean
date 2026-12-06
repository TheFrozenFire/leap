import Layered.Session.BlockOk

/-!
# Reserved names of an accepted inductive block

`builtins::validate` (`builtins.rs:68-77`) refuses a row with a reserved name that is unsafe or partial, and
`inductive::validate_all` (`inductive.rs:820-836`) runs it on every name the block wrote. So in a run that returns
`.Ok ()`, no member of the block has a reserved name and an unsafe flag: the rows the block writes at its members'
names carry the members' flags, and validation reads them.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- `generate_nested` on acceptance leaves, at each member's name, only a row with that member's `unsafe_` flag:
the obligation the refusal of unsafe reserved members takes. -/
def GenerateNestedFlags : Prop :=
  ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (i4 o : parse.Input) recn v,
    inductive.generate_nested i4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recn .Generated =
      Result.ok (.Ok v, o) →
    (∀ i ∈ inds.val, ∀ d, lookupDeclInMap o.env.decls i.d.name = Result.ok (some d) → d.unsafe_ = i.d.unsafe_) ∧
    ∀ c ∈ ctors.val, ∀ d, lookupDeclInMap o.env.decls c.d.name = Result.ok (some d) → d.unsafe_ = c.d.unsafe_

end Layered.Session
