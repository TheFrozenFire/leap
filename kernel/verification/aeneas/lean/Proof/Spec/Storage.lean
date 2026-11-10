module

public import Kernel.Shell

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

/-- The logical contents of a frozen base: ordinary values or the immutable
packed sequence followed by its frozen append suffix. -/
def baseData (base : storage.Base α) : List α :=
  match base.flat with
  | none => base.values.val
  | some flat => (show List α from flat.pages) ++ flat.tail.val

/-- The logical contents of an arena, independent of freezing and private suffixes. -/
def arenaData (a : verified_arena.Arena α) : List α :=
  baseData (alloc.sync.Arc.deref a.base) ++ a.tail.val

/-- The physical base represents its logical contents: the stored length agrees
with the sequence, and a packed base has no ordinary prefix and has exactly
`prefix_len` decoded page values. -/
structure BaseWF (base : storage.Base α) : Prop where
  length : base.len.val = (baseData base).length
  layout : match base.flat with
    | none => True
    | some flat => base.values.val = [] ∧
        flat.prefix_len.val = (show List α from flat.pages).length

/-- The contents supplied by a trusted snapshot loader. This is a premise at
that boundary: the opaque loader must supply this representation and the
specified logical input. It asserts no theorem about file parsing. -/
structure LoadedBase (base : storage.Base α) (input : List α) : Prop where
  representation : BaseWF base
  contents : baseData base = input

/-- Base representation validity and the combined address-space bound for an
arena's frozen base and private append suffix. -/
structure ArenaWF (a : verified_arena.Arena α) : Prop where
  base : BaseWF (alloc.sync.Arc.deref a.base)
  bounded : (arenaData a).length ≤ Usize.max + 1

end Kernel.Proof.Spec
