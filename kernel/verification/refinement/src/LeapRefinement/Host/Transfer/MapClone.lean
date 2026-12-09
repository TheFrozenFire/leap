module

public import LeapRefinement.Image.FreezeThaw

/-!
# `storage.Map.clone` returns its argument at the `Arc::make_mut` instances (`host-interface.md:226`)

`alloc.sync.Arc.make_mut` (`models/KernelModel/Std.lean:923`) at `env.rs:860, 866, 892, 908` is no
host site: its reply is a function of the value, and the clone it may take is `Map::clone` on
`Map U32 (Arc Decl)` or `Map (Arc Str) U32`, which returns its argument over the linked
`HashMap::clone` and `HashSet::clone` models (`models/KernelModel/Collections.lean`). The general
identity lemmas are `Leap.Image.hashMap_clone_eq`, `Leap.Image.hashSet_clone_eq` and
`Leap.Image.map_clone_eq`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel

namespace Leap.Host.Transfer

/-- `Arc::make_mut` backing lemma for `env.decls : Map U32 (Arc Decl)` (`env.rs:860, 892`). -/
theorem decl_map_clone_eq_self
    (m : storage.Map Std.U32 (alloc.sync.Arc env.Decl)) :
    storage.Map.Insts.CoreCloneClone.clone core.clone.CloneU32 (core.clone.CloneArc env.Decl) m =
      Result.ok m :=
  Leap.Image.map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl) m

/-- `Arc::make_mut` backing lemma for `env.name_map : Map (Arc Str) U32` (`env.rs:866, 908`). -/
theorem name_map_clone_eq_self
    (m : storage.Map (alloc.sync.Arc Str) Std.U32) :
    storage.Map.Insts.CoreCloneClone.clone (core.clone.CloneArc Str) core.clone.CloneU32 m =
      Result.ok m :=
  Leap.Image.map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl) m

end Leap.Host.Transfer
