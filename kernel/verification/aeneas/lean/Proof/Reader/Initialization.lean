import Proof.Reader.IndexUpdates
import Proof.Levels.Initialization

open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 1000000

/-- The default export map contains neither dense nor sparse bindings. -/
theorem index_default_result {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = ok m) :
    m.dense.val = [] ∧ m.sparse.contents.entries = [] ∧ m.undo = none := by
  simp [parse.IndexMap.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default] at h
  cases h
  simp [Model.FiniteMap.empty]

/-- The distinguished zero export map contains exactly the zero handle. -/
theorem index_zero_result {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (ingest.Index × U32) 1#usize)
      (Array.make 1#usize [(.Small 0#u64, 0#u32)]) = ok m) :
    m.dense.val = [0#u32] ∧ m.sparse.contents.entries = [] := by
  unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at h
  obtain ⟨initial, hi, h⟩ := bind_eq_ok h
  obtain ⟨hd, hs, hu⟩ := index_default_result hi
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok] at h
  rw [parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop] at h
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.arrayIterator, StdModel.arrayNext, Array.make, Array.from_val, bind_ok] at h
  obtain ⟨inserted, hins, h⟩ := bind_eq_ok h
  have hcast : UScalar.cast .Usize 0#u64 = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  unfold parse.IndexMap.insert at hins
  simp [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar, hcast, alloc.vec.Vec.len, hd,
    show (0#usize : Usize) = Usize.ofNatCore 0 (by scalar_tac) from UScalar.eq_of_val_eq rfl,
    std.collections.hash.map.HashMap.remove, Model.FiniteMap.search, hs, hu] at hins
  obtain ⟨dense, hp, hins⟩ := bind_eq_ok hins
  cases Result.ok_injective hins
  rw [parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop] at h
  simp only [StdModel.arrayNext, bind_ok] at h
  cases Result.ok_injective h
  exact ⟨by simpa [hd] using Levels.vec_push_val hp, hs⟩

/-- The environment constructor creates the anonymous structural name at handle zero. -/
theorem environment_new_root {e : env.Environment}
    (h : env.Environment.new = ok e) :
    CNameReads e 0#u32 (ConLeche.Name.ofLeanName .anonymous) := by
  unfold env.Environment.new at h
  obtain ⟨initial, hi, h⟩ := bind_eq_ok h
  obtain ⟨text, _, h⟩ := bind_eq_ok h
  obtain ⟨names, _, h⟩ := bind_eq_ok h
  obtain ⟨keys, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hempty : arenaData initial.name_keys = [] := by
    unfold env.Environment.Insts.CoreDefaultDefault.default at hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    obtain ⟨keys, hkeys, hi⟩ := bind_eq_ok hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases Result.ok_injective hi
    exact Levels.arena_default_empty hkeys
  refine ⟨.anonymous, .root ?_, rfl⟩
  simp [Levels.arena_push hk, hempty]

/-- New term stores satisfy the universe arena invariant for every name arena. -/
theorem terms_new_universes_wf {t : term.Terms} {names : verified_arena.Arena env.NameKey}
    (h : term.Terms.new = ok t) : Levels.UniversesWF names t.u := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact Levels.universes_default_wf hu

/-- New term stores have the distinguished zero universe at handle zero. -/
theorem terms_new_zero {t : term.Terms} {names : verified_arena.Arena env.NameKey}
    (h : term.Terms.new = ok t) : LevelReads names t.u.levels 0#u32 .zero :=
  (terms_new_universes_wf h).zero_reads

/-- Reading the initial generated input gives precisely the distinguished empty source tables, including complete handle coverage. -/
theorem input_new_tables {threads initial}
    (h : parse.Input.new threads = ok initial) :
    RecordTablesRead initial RecordTables.empty := by
  unfold parse.Input.new at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨zero, hz, h⟩ := bind_eq_ok h
  obtain ⟨empty, hempty, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hzd, hzs⟩ := index_zero_result hz
  obtain ⟨hed, hes, _⟩ := index_default_result hempty
  have hroot := environment_new_root he
  have hlevel := terms_new_zero (names := e.name_keys) ht
  have hzero : ∀ n id, IndexResolves zero n id ↔ n = 0 ∧ id = 0#u32 := by
    intro n id
    constructor
    · rintro ⟨ix, hv, hg⟩
      rw [index_get_eq] at hg
      cases ix with
      | Small k =>
        cases hv
        simp only [indexLookup, hzd, Model.FiniteMap.lookup, hzs, List.find?_nil,
          Option.map_none, Option.or_none, Result.ok.injEq] at hg
        cases hk : k.val with
        | zero => simpa [hk] using hg.symm
        | succ k => simp [hk] at hg
      | Big b => simp [indexLookup, Model.FiniteMap.lookup, hzs] at hg
    · rintro ⟨rfl, rfl⟩
      exact ⟨.Small 0#u64, .small, by
        simp [index_get_eq, indexLookup, hzd]⟩
  have hnone : ∀ n id, ¬ IndexResolves empty n id := by
    rintro n id ⟨ix, _, hg⟩
    cases ix <;> simp [index_get_eq, indexLookup, hed, Model.FiniteMap.lookup, hes] at hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n value
    constructor
    · intro hn
      simp only [RecordTables.empty] at hn
      split at hn
      · rename_i hn0
        subst n
        cases Option.some.inj hn
        exact ⟨0#u32, (hzero _ _).mpr ⟨rfl, rfl⟩, hroot⟩
      · simp at hn
    · rintro ⟨id, hi, hr⟩
      obtain ⟨rfl, rfl⟩ := (hzero _ _).mp hi
      have hv := hroot.functional hr
      simp [RecordTables.empty, hv]
  · intro n u hu
    simp only [RecordTables.empty] at hu
    split at hu
    · rename_i hn
      subst n
      cases Option.some.inj hu
      exact ⟨0#u32, .zero, (hzero _ _).mpr ⟨rfl, rfl⟩, hlevel, fun _ => rfl⟩
    · simp at hu
  · intro n expr hexpr
    simp [RecordTables.empty] at hexpr
  · intro n id hi
    obtain ⟨rfl, rfl⟩ := (hzero _ _).mp hi
    exact ⟨.zero, .zero, by simp [RecordTables.empty], hlevel, fun _ => rfl⟩
  · intro n id hi
    exact (hnone _ _ hi).elim
  · intro n id hi
    obtain ⟨rfl, rfl⟩ := (hzero _ _).mp hi
    exact ⟨_, by simp [RecordTables.empty], hroot⟩

/-- Input initialization establishes the universe invariant needed by record construction. -/
theorem input_new_universes_wf {threads initial}
    (h : parse.Input.new threads = ok initial) :
    Levels.UniversesWF initial.env.name_keys initial.t.u := by
  unfold parse.Input.new at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact terms_new_universes_wf ht

end

end Kernel.Proof.Reader
