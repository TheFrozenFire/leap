module

public import LeapRefinement.Image.FreezeThaw

/-!
# `Map.clone` returns its argument (`host-interface.md`, `Arc::make_mut` row of the site table)

`Arc::make_mut` on the environment's declaration map (`Map<Name, Arc<Decl>>`, `env.rs:860, 866`)
and name map (`Map<Arc<str>, Name>`, `env.rs:892, 908`) is no host site: its reply is a function of
the value, and the clone it may take is `Map::clone` at the instances below, which returns its
argument over the models of `HashMap::clone` and `HashSet::clone` (`map_clone_eq`).
-/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Kernel

/-- `Map::clone` on the name map, at the clone `Arc::make_mut` takes in `name_map_mut`. -/
theorem nameMap_clone (m : storage.Map (alloc.sync.Arc Str) Std.U32) :
    storage.Map.Insts.CoreCloneClone.clone (core.clone.CloneArc Str) core.clone.CloneU32 m =
      Result.ok m :=
  Leap.Image.map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl) m

/-- `Map::clone` on the declaration map, at the clone `Arc::make_mut` takes in `decls_mut`. -/
theorem declMap_clone (m : storage.Map Std.U32 (alloc.sync.Arc env.Decl)) :
    storage.Map.Insts.CoreCloneClone.clone core.clone.CloneU32 (core.clone.CloneArc env.Decl) m =
      Result.ok m :=
  Leap.Image.map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl) m

end Leap.Host.Transfer
