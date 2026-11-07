import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The observed keys of a declaration-parameter membership set. -/
def setKeys (s : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    List U32 := s.map.contents.entries.map Prod.fst

private theorem search_u32 (xs : List (U32 × α)) (q : U32) :
    Model.FiniteMap.search ⟨fun x => ok x⟩ core.cmp.EqU32 q xs =
      ok (xs.find? (fun p => decide (p.1 = q))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Model.FiniteMap.search, core.cmp.EqU32, core.cmp.PartialEqU32,
      core.cmp.impls.PartialEqU32.eq, bind_ok, liftFun2]
    by_cases heq : x.1 = q <;> simp [heq, ih]

private theorem with_contents {m : std.collections.hash.map.HashMap K V S A}
    {c : Model.FiniteMap K V} {m'} (h : Model.withContents m c = ok m') : m'.contents = c := by
  unfold Model.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · simp at h

/-- Set insertion decides whether a parameter is fresh and records that parameter. -/
theorem set_insert_spec {seen n fresh seen'}
    (h : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen n = ok (fresh, seen')) :
    (fresh = true ↔ n ∉ setKeys seen) ∧
      ∀ p, p ∈ setKeys seen' ↔ p = n ∨ p ∈ setKeys seen := by
  unfold std.collections.hash.set.HashSet.insert std.collections.hash.map.HashMap.insert at h
  simp only [search_u32, bind_ok, Aeneas.Std.bind_assoc] at h
  let found := seen.map.contents.entries.find? (fun p => decide (p.1 = n))
  have hfound : found = none ↔ n ∉ setKeys seen := by
    unfold found
    rw [List.find?_eq_none]
    constructor
    · intro hall hmem
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
      exact hall x hx (by simpa using heq)
    · intro hnot x hx heq
      apply hnot
      exact List.mem_map.mpr ⟨x, hx, by simpa using heq⟩
  have hkey : @std.collections.hash.map.HashMap.insert.match_1 U32 Unit
      (fun _ => U32) found (fun _ => n) (fun p => p.1) = n := by
    cases hf : seen.map.contents.entries.find? (fun p => decide (p.1 = n)) with
    | none => simp only [found, hf]
    | some p =>
      have hp := List.find?_some hf
      simpa only [found, hf, std.collections.hash.map.HashMap.insert.match_1, decide_eq_true_eq] using hp
  unfold found at hkey
  erw [hkey] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hm' := with_contents hm
  refine ⟨?_, ?_⟩
  · simpa only [Option.isNone_map, Option.isNone_iff_eq_none] using hfound
  · intro p
    simp only [setKeys, hm', Model.FiniteMap.put, Model.FiniteMap.erase, List.map_cons,
      List.mem_cons, List.mem_map, List.mem_filter]
    constructor
    · rintro (he | ⟨⟨k, v⟩, ⟨hmem, _⟩, he⟩)
      · exact Or.inl he
      · exact Or.inr ⟨(k, v), hmem, he⟩
    · rintro (rfl | ⟨⟨k, v⟩, hmem, he⟩)
      · exact Or.inl rfl
      · by_cases hkn : k = n
        · exact Or.inl (he.symm.trans hkn)
        · exact Or.inr ⟨(k, v), ⟨hmem, by simpa using hkn⟩, he⟩

/-- A successful declaration-parameter scan rejects no duplicates precisely when its remaining list is duplicate-free and disjoint from the parameters already seen. -/
theorem has_duplicates_loop_spec :
    ∀ iter seen out, parse.has_duplicates_loop iter seen = ok out →
      (out = false ↔ (iter.slice.val.drop iter.i).Nodup ∧
        ∀ p ∈ iter.slice.val.drop iter.i, p ∉ setKeys seen) := by
  partial_induct parse.has_duplicates_loop
  intro f ih iter seen out h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    change (do
      let (b, seen') ← std.collections.hash.set.HashSet.insert core.cmp.EqU32
        U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        seen iter.slice.val[iter.i]
      if b then f { iter with i := iter.i + 1 } seen' else ok true) = ok out at h
    obtain ⟨⟨b, seen'⟩, hs, h⟩ := bind_eq_ok h
    have hs' := set_insert_spec hs
    rw [List.drop_eq_getElem_cons hbound]
    cases b
    · cases Result.ok_injective h
      have hp : iter.slice.val[iter.i] ∈ setKeys seen := by simpa using hs'.1
      simp only [Bool.true_eq_false, false_iff]
      rintro ⟨_, hall⟩
      have hnot := hall iter.slice.val[iter.i] List.mem_cons_self
      exact hnot hp
    · have hi := ih _ _ out h
      simp only [true_iff] at hs'
      rw [hi]
      simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hn, hdis⟩
        refine ⟨⟨?_, hn⟩, hs'.1, ?_⟩
        · intro hp
          exact (hdis _ hp) ((hs'.2 _).mpr (.inl rfl))
        · intro p hp hseen
          exact (hdis p hp) ((hs'.2 _).mpr (.inr hseen))
      · rintro ⟨⟨hnot, hn⟩, hseen, hdis⟩
        refine ⟨hn, ?_⟩
        intro p hp hmem
        rcases (hs'.2 p).mp hmem with rfl | hmem
        · exact hnot hp
        · exact hdis p hp hmem
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

/-- The declaration parser's parameter scan decides absence of duplicate handles. -/
theorem has_duplicates_spec {ps out}
    (h : parse.has_duplicates ps = ok out) : out = false ↔ ps.val.Nodup := by
  unfold parse.has_duplicates at h
  simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at h
  have hh := has_duplicates_loop_spec _ _ out h
  simpa [setKeys, Model.FiniteMap.empty] using hh

/-- Canonical names turn the parser's duplicate-handle test into absence of duplicate structural universe parameters. -/
theorem ParamsRead.nodup {names ps ks}
    (hinj : NamesInjective names) (hp : ParamsRead names ps ks) (hn : ps.Nodup) : ks.Nodup := by
  induction hp with
  | nil => simp
  | @cons p k ps ks hk hps ih =>
    rw [List.nodup_cons] at hn ⊢
    refine ⟨?_, ih hn.2⟩
    intro hmem
    obtain ⟨q, hq, hqk⟩ := forall₂_mem_right hps hmem
    obtain ⟨np, hnp, rfl⟩ := hk
    obtain ⟨nq, hnq, heq⟩ := hqk
    have he : q = p := hinj q p nq np hnq hnp heq.symm
    exact hn.1 (he ▸ hq)

/-- Accepted declaration parameters have pairwise distinct structural names. -/
theorem declaration_params_nodup {names ps ks}
    (hinj : NamesInjective names) (hp : ParamsRead names ps.val ks)
    (h : parse.has_duplicates ps = ok false) : ks.Nodup :=
  hp.nodup hinj ((has_duplicates_spec h).mp rfl)

end Kernel.Proof.Levels
