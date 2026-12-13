import Layered.Check.EnvInsert

/-! # Declaration map cardinality -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

theorem finiteMap_erase_length_of_none {K V : Type} (m : KernelModel.FiniteMap K V)
    (k : K) (h : m.lookup k = none) :
    (m.erase k).entries.length = m.entries.length := by
  classical
  have hkeep : m.entries.filter (fun p => decide (p.1 ≠ k)) = m.entries := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [decide_eq_true_eq, ne_eq]
    intro hpk
    unfold KernelModel.FiniteMap.lookup at h
    rw [Option.map_eq_none_iff] at h
    have := List.find?_eq_none.mp h p hp
    simp [hpk] at this
  exact congrArg List.length hkeep

theorem finiteMap_put_length_of_none {K V : Type} (m : KernelModel.FiniteMap K V)
    (k : K) (v : V) (h : m.lookup k = none) :
    (m.put k v).entries.length = m.entries.length + 1 := by
  have he := finiteMap_erase_length_of_none m k h
  simp only [KernelModel.FiniteMap.put, List.length_cons, he]

private abbrev DeclMap := storage.Map U32 (alloc.sync.Arc env.Decl)

private noncomputable abbrev declMapLen (map : DeclMap) : Result Usize :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash map

private noncomputable abbrev declMapInsert :=
  storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev declMapInsertIfAbsent :=
  storage.Map.insert_if_absent U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private noncomputable abbrev declMapContains :=
  storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private theorem decl_map_contents_absent {before : DeclMap} {key : U32}
    (absent : lookupDeclInMap before key = .ok none) :
    before.local.contents.lookup key = none := by
  unfold lookupDeclInMap storage.Map.get at absent
  have read :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 before.local key =
      .ok (before.local.contents.lookup key) :=
    Leap.Refinement.Models.hashMap_get_spec _ _ _ Leap.Refinement.Models.eqSpec_u32 _ _
  rw [read, bind_ok] at absent
  cases eq : before.local.contents.lookup key with
  | none => rfl
  | some value =>
    rw [eq] at absent
    cases Result.ok_injective absent

private theorem decl_map_local_count {before after : DeclMap} {key : U32} {row : alloc.sync.Arc env.Decl}
    {size : Usize} (oldSize : declMapLen before = .ok size)
    (base : before.flat = none) (nextBase : after.flat = none)
    (absent : before.local.contents.lookup key = none)
    (next : after.local.contents = before.local.contents.put key row) :
    ∃ size', declMapLen after = .ok size' ∧ size'.val = size.val + 1 := by
  unfold declMapLen storage.Map.impl.len at oldSize ⊢
  simp only [base, nextBase, core.option.Option.is_none, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len] at oldSize ⊢
  refine ⟨_, rfl, ?_⟩
  rw [← Result.ok_injective oldSize]
  change after.local.contents.entries.length = before.local.contents.entries.length + 1
  rw [next, finiteMap_put_length_of_none before.local.contents key row absent]

private theorem declMap_insert_absent_count {before after : DeclMap} {key : U32}
    {row : alloc.sync.Arc env.Decl} {size : Usize}
    (absent : lookupDeclInMap before key = .ok none)
    (oldSize : declMapLen before = .ok size)
    (room : size.val < Usize.max) (call : declMapInsert before key row = .ok after) :
    ∃ size', declMapLen after = .ok size' ∧ size'.val = size.val + 1 := by
  have missing : declMapContains before key = .ok false := by
    unfold declMapContains storage.Map.contains_key
    change (do let item ← lookupDeclInMap before key; .ok (core.option.Option.is_some item)) = _
    rw [absent]
    simp only [bind_tc_ok]
    rfl
  have localAbsent := decl_map_contents_absent absent
  unfold declMapInsert storage.Map.insert at call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inr out =>
    simp only at call
    cases Result.ok_injective call
    split at routed
    · rename_i flatNone
      dsimp only at routed
      split at routed
      · obtain ⟨⟨old, updatedLocal⟩, wrote, routed⟩ := bind_eq_ok routed
        cases Result.ok_injective routed
        have plain : before.flat = none := by
          cases hf : before.flat <;> simp_all [core.option.Option.is_none]
        exact decl_map_local_count oldSize plain plain localAbsent
          (Layered.Check.hashmap_insert _ _ _ lawfulEq_u32 wrote)
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed
  | inl _ =>
    simp only at call
    obtain ⟨len, lenRun, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨undo, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨old, updatedLocal⟩, wrote, call⟩ := bind_eq_ok call
    have result : after.flat = before.flat ∧ after.len = len ∧ after.local = updatedLocal := by
      cases undo with
      | none => cases Result.ok_injective call; exact ⟨rfl, rfl, rfl⟩
      | some _ =>
        iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨rfl, rfl, rfl⟩
    cases mapped : before.flat with
    | none =>
      exact decl_map_local_count oldSize mapped (result.1.trans mapped) localAbsent (by
        rw [result.2.2]
        exact Layered.Check.hashmap_insert _ _ _ lawfulEq_u32 wrote)
    | some fa =>
      have old : before.len = size := by
        simpa [declMapLen, storage.Map.impl.len, mapped, core.option.Option.is_none] using oldSize
      have lenAt : before.len.wrapping_add 1#usize = len := by
        simpa [mapped, missing, declMapContains, core.option.Option.is_some, bind_ok] using lenRun
      refine ⟨len, ?_, ?_⟩
      · simp [declMapLen, storage.Map.impl.len, result.1, mapped, result.2.1, core.option.Option.is_none]
      · rw [← lenAt, old, Leap.Refinement.Models.usize_wrapping_add_val]
        · rfl
        · change size.val + 1 ≤ Usize.max
          omega

private theorem declMap_insertIfAbsent_count {before after : DeclMap} {key : U32}
    {row : alloc.sync.Arc env.Decl} {size : Usize}
    (absent : lookupDeclInMap before key = .ok none)
    (oldSize : declMapLen before = .ok size)
    (room : size.val < Usize.max) (call : declMapInsertIfAbsent before key row = .ok (true, after)) :
    ∃ size', declMapLen after = .ok size' ∧ size'.val = size.val + 1 := by
  classical
  unfold declMapInsertIfAbsent storage.Map.insert_if_absent at call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inl _ =>
    simp only at call
    obtain ⟨taken, _, call⟩ := bind_eq_ok call
    cases taken with
    | true => cases (Prod.mk.inj (Result.ok_injective call)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨updated, wrote, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact declMap_insert_absent_count absent oldSize room wrote
  | inr out =>
    simp only at call
    cases Result.ok_injective call
    split at routed
    · rename_i flatNone
      dsimp only at routed
      split at routed
      · have plain : before.flat = none := by
          cases hf : before.flat <;> simp_all [core.option.Option.is_none]
        have localAbsent := decl_map_contents_absent absent
        have find := localAbsent
        simp only [FiniteMap.lookup, Option.map_eq_none_iff] at find
        have search := KernelModel.search_identity core.cmp.EqU32 Leap.Refinement.Models.eqSpec_u32
          before.local.contents key
        rw [find] at search
        have fit : before.local.contents.entries.length + 1 ≤ Usize.max := by
          have sizeAt := congrArg UScalar.val (Result.ok_injective (show
              std.collections.hash.map.HashMap.len before.local = .ok size by
                simpa [declMapLen, storage.Map.impl.len, plain, core.option.Option.is_none] using oldSize))
          change before.local.contents.entries.length = size.val at sizeAt
          omega
        simp only [std.collections.hash.map.HashMap.entry, search, bind_ok, fit,
          ↓reduceDIte, std.collections.hash.map.VacantEntry.insert] at routed
        cases Result.ok_injective routed
        exact decl_map_local_count oldSize plain plain localAbsent rfl
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed

private theorem decls_mut_count {ev : env.Environment} {map out : DeclMap}
    {back : DeclMap → env.Environment} {d : env.Decl} {size : Usize}
    (before : declMapLen ev.decls = .ok size)
    (fresh : lookupDeclInMap ev.decls d.name = .ok none) (room : size.val < Usize.max)
    (opened : ev.decls_mut = .ok (map, back))
    (written : declMapInsert map d.name d = .ok out) :
    ∃ size', declMapLen (back out).decls = .ok size' ∧ size'.val = size.val + 1 := by
  obtain ⟨rfl, decls, _, _, _, _, _⟩ := decls_mut_back opened out
  rw [decls]
  exact declMap_insert_absent_count fresh before room written

private theorem env_put_count {ev ev' : env.Environment} {d : env.Decl} {size : Usize}
    (before : declMapLen ev.decls = .ok size)
    (fresh : lookupDeclInMap ev.decls d.name = .ok none) (room : size.val < Usize.max)
    (put : ev.put d = .ok ev') :
    ∃ size', declMapLen ev'.decls = .ok size' ∧ size'.val = size.val + 1 := by
  unfold env.Environment.put at put
  cases log : ev.written with
  | none =>
    simp only [log] at put
    obtain ⟨⟨m, back⟩, opened, put⟩ := bind_eq_ok put
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨next, written, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact decls_mut_count before fresh room opened written
  | some log =>
    simp only [log, lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨log', _, put⟩ := bind_eq_ok put
    obtain ⟨⟨m, back⟩, opened, put⟩ := bind_eq_ok put
    obtain ⟨next, written, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact decls_mut_count (ev := { ev with written := some log' }) before fresh room opened written

theorem env_insert_count {ev ev' : env.Environment} {d : env.Decl}
    {size : Usize} (before : declMapLen ev.decls = .ok size)
    (fresh : lookupDeclInMap ev.decls d.name = .ok none) (room : size.val < Usize.max)
    (call : ev.insert d = .ok (.Ok (), ev')) :
    ∃ size', declMapLen ev'.decls = .ok size' ∧ size'.val = size.val + 1 := by
  unfold env.Environment.insert env.Environment.insert_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  simp only [anon, ↓reduceIte] at call
  obtain ⟨held, _, call⟩ := bind_eq_ok call
  obtain ⟨step, choose, call⟩ := bind_eq_ok call
  have keep : match step with
      | .inl out => out = ev
      | .inr out => out.1 = .Ok () → ∃ size', declMapLen out.2.decls = .ok size' ∧ size'.val = size.val + 1 := by
    cases held with
    | true => simp only [↓reduceIte] at choose; cases Result.ok_injective choose; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, selectPath, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => out.1 = .Ok () → ∃ size', declMapLen out.2.decls = .ok size' ∧ size'.val = size.val + 1 := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at selectPath
          obtain ⟨⟨opened, back⟩, borrow, selectPath⟩ := bind_eq_ok selectPath
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective selectPath
            exact restore
          · obtain ⟨⟨added, m⟩, insert, selectPath⟩ := bind_eq_ok selectPath
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, selectPath⟩ := bind_eq_ok selectPath
              cases Result.ok_injective selectPath
              intro _
              simp only [restore]
              exact declMap_insertIfAbsent_count fresh before room insert
            | false =>
              iterate 6 obtain ⟨_, _, selectPath⟩ := bind_eq_ok selectPath
              cases Result.ok_injective selectPath
              intro impossible
              cases impossible
        · rw [ite_eq_right noWrites] at selectPath
          cases Result.ok_injective selectPath
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at call
    peel call as ⟨present, found⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at call
      unwind call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      peel call as ⟨out, put⟩
      cases Result.ok_injective call
      exact env_put_count before fresh room put
  | inr out =>
    cases Result.ok_injective call
    exact keep rfl

end Layered.Check
