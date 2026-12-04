import LeapRefinement.EndStatement.Calls

namespace ReleaseAudit
open Aeneas Aeneas.Std Leap.EndStatement

/-- One inhabitant of each call constructor. Only its ABI entry is used. -/
private def representativeCalls : List Call :=
  [.newInput (.mkUsize ⟨1#usize, by decide⟩),
   .strName 0 0#u32 "", .numName 0 0#u32 ⟨0⟩, .level 0 .Zero, .node 0 (.Bound 0#u32),
   .declare 0 (.Axiom ⟨0#u32, listToVec [] (Nat.zero_le _), 0#u32⟩ false),
   .flush 0, .checkpoint 0, .commitCp 0 (0, 0), .rollbackCp 0 (0, 0),
   .whnfUnder 0 [] 0#u32 0#usize, .inferUnder 0 [] 0#u32 0#usize,
   .defEqUnder 0 [] 0#u32 0#u32 0#usize]

def modeledEntries : List AbiEntry := representativeCalls.map Call.entry

private theorem entry_mem (c : Call) : c.entry ∈ modeledEntries := by
  cases c <;> simp only [Call.entry] <;> decide

/-- The check spans both complete inventories and uses actual call constructors as witnesses. -/
theorem inventoryModeled_iff (b : BuildIdentity) :
    InventoryModeled b ↔ (b.elaborator.inventory ++ b.cli.inventory).all (modeledEntries.contains ·) = true := by
  simp only [List.all_eq_true, List.mem_append, List.contains_iff_mem]
  constructor
  · intro h e he
    obtain ⟨c, rfl⟩ := h e he
    exact entry_mem c
  · intro h e he
    obtain ⟨c, _, hc⟩ := List.mem_map.mp (h e he)
    exact ⟨c, hc⟩

end ReleaseAudit
