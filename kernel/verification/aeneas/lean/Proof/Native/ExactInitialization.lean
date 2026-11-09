import Proof.Native.ExactTables

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Native
open Spec Reader

private theorem zero_index_binding {map : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (ingest.Index × U32) 1#usize)
      (Array.make 1#usize [(.Small 0#u64, 0#u32)]) = ok map)
    {n id} (hi : IndexResolves map n id) : n = 0 ∧ id = 0#u32 := by
  obtain ⟨hd, hs⟩ := index_zero_result h
  obtain ⟨ix, hv, hg⟩ := hi
  rw [index_get_eq] at hg
  cases ix with
  | Small k =>
    cases hv
    simp only [indexLookup, hd, Model.FiniteMap.lookup, hs, List.find?_nil,
      Option.map_none, Option.or_none, Result.ok.injEq] at hg
    cases hk : k.val with
    | zero => exact ⟨rfl, by simpa [hk] using hg.symm⟩
    | succ k => simp [hk] at hg
  | Big b => simp [indexLookup, Model.FiniteMap.lookup, hs] at hg

/-- Every successful generated initializer has the exact fixed root and zero
readings and an empty expression table. Future source entries impose no
extra initialization-success or allocation hypothesis. -/
theorem exact_tables_initial {threads initial} {tables : RecordTables}
    (hn : tables.names 0 = some .anonymous) (hl : tables.levels 0 = some .zero)
    (h : parse.Input.new threads = ok initial) : ExactTablesRead initial tables := by
  unfold parse.Input.new at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨zero, hz, h⟩ := bind_eq_ok h
  obtain ⟨empty, hempty, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨?_, ?_, ?_⟩
  · intro n id hi
    obtain ⟨rfl, rfl⟩ := zero_index_binding hz hi
    exact ⟨.anonymous, hn, environment_new_root he⟩
  · intro n id hi
    obtain ⟨rfl, rfl⟩ := zero_index_binding hz hi
    exact ⟨.zero, hl, terms_new_zero ht⟩
  · intro n id hi
    obtain ⟨ix, _, hg⟩ := hi
    obtain ⟨hd, hs⟩ := index_default_result hempty
    cases ix <;> simp [index_get_eq, indexLookup, hd, Model.FiniteMap.lookup, hs] at hg

end Kernel.Proof.Native
