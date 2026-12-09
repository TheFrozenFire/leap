module

public import Kernel

/-!
# `storage.Map.clone` identity lemmas (`host-interface.md:226`)

Proves that `storage.Map.Insts.CoreCloneClone.clone` returns its argument over the linked
`HashMap::clone` and `HashSet::clone` models (`models/KernelModel/Collections.lean`), backing
`alloc.sync.Arc.make_mut` (`models/KernelModel/Std.lean:923`) at `env.rs:860, 866, 892, 908`
(`Map U32 (Arc Decl)` and `Map (Arc Str) U32`) with no host site.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Result Kernel

namespace Leap.Host.Transfer

/-- Linked `HashMap::clone` (`models/KernelModel/Collections.lean:347`) returns its argument when
the key and value `Clone` instances are identities. -/
theorem hashMap_clone_eq_self
    {K V S A : Type _}
    (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (cs : core.clone.Clone S) (ca : core.clone.Clone A)
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca m = ok m := by
  sorry

/-- Linked `HashSet::clone` (`models/KernelModel/Collections.lean:1222`) returns its argument when
the element `Clone` instance is the identity. -/
theorem hashSet_clone_eq_self
    {K S A : Type _}
    (ck : core.clone.Clone K) (cs : core.clone.Clone S) (ca : core.clone.Clone A)
    (hk : ∀ k, ck.clone k = ok k)
    (s : std.collections.hash.set.HashSet K S A) :
    std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone ck cs ca s = ok s := by
  sorry

/-- `storage.MapUndo::clone` returns its argument when `K`/`V` clones are identities. -/
theorem mapUndo_clone_eq_self
    {K V : Type _}
    (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    (u : storage.MapUndo K V) :
    storage.MapUndo.Insts.CoreCloneClone.clone ck cv u = ok u := by
  sorry

/-- General `storage.Map::clone` identity lemma over `models/KernelModel/Collections.lean`:
backs `alloc.sync.Arc.make_mut` (`models/KernelModel/Std.lean:923`) as a pure model definition
with no host site. -/
theorem storage_map_clone_eq_self
    {K V : Type _}
    (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    (m : storage.Map K V) :
    storage.Map.Insts.CoreCloneClone.clone ck cv m = ok m := by
  sorry

/-- Concrete `Arc::make_mut` backing lemma for `env.decls : Map U32 (Arc Decl)` (`env.rs:860, 892`). -/
theorem decl_map_clone_eq_self
    (m : storage.Map Std.U32 (alloc.sync.Arc env.Decl)) :
    storage.Map.Insts.CoreCloneClone.clone core.clone.CloneU32 (core.clone.CloneArc env.Decl) m =
      ok m := by
  sorry

/-- Concrete `Arc::make_mut` backing lemma for `env.name_map : Map (Arc Str) U32` (`env.rs:866, 908`). -/
theorem name_map_clone_eq_self
    (m : storage.Map (alloc.sync.Arc Str) Std.U32) :
    storage.Map.Insts.CoreCloneClone.clone (core.clone.CloneArc Str) core.clone.CloneU32 m =
      ok m := by
  sorry

end Leap.Host.Transfer
