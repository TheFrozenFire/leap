import Layered.Stateful.Module
import Layered.Check.ModuleTableDecode
import Layered.Check.Unwind

/-!
# Milestone 6 artifact reader simulation statements (`Layered.Stateful.ModuleImport`)

Artifact reader lemmas R2–R9, `import_open_module_artifact_sim`, `import_hashed_artifact_sim`,
`import_realizes`, and `import_module_artifact_sim` (`stateful-layer-m6.md` §5.2 R), complementing
the four signed reader leaves (`import_manifest_read_sim`, `import_check_relocation_sim`,
`import_read_level_sim`, `import_read_child_sim`) in `Layered.Stateful.Module`.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms
open Layered.Sim Layered.Check Layered.Session

/-! ### Reader helpers R2–R8 (`manifest`, `arena`, `decls`) -/

/-- Model-level open-import invariant for `openModuleArtifactDraw` → `replay` → `rollback_module_artifact`:
`k` is obtained from a valid (`KM.Inv`) pre-open state `k₀` (which may be either a regular session
input or an import root, since `open_module_artifact` does not call `ensure_publishes`) by flushing
`k₀`, pushing the paired `(modInner, modOuter)` checkpoints, and entering `M`'s module view.
Holding `KM.Inv` on `k₀` rather than `k` avoids `KM.Inv.rootNoModMarks` on root importers. -/
def OpenImportInv (k₀ k : Model.KM) (M : Model.ModuleArg) : Prop :=
  Model.KM.Inv k₀ ∧
  k₀.failed = false ∧ k₀.view = none ∧ Model.NoUnowned k₀ ∧
  k₀.nativeNameOf M.index = some M.name ∧ k₀.artifactOf M.index = none ∧
  k₀.toK.FlushOK ∧
  k = { k₀.flushed with
    view := some ⟨M.index, Model.closureOf k₀ M, false⟩
    masked := Model.maskOf k₀.flushed M.partialAxioms
    marks :=
      { len := k₀.entries.length, kind := .modInner, view := k₀.view, masked := k₀.masked } ::
      { len := k₀.entries.length, kind := .modOuter, view := k₀.view, masked := k₀.masked } ::
      k₀.marks }

/-- Reader helper R2 (`manifest.read_references`, `artifact/manifest.rs:85-130`): consumes the sparse
referenced-module vector (`ModuleWire.readVec 36 ModuleWire.readDependency`), verifying distinctness
(`Nodup`), closure membership (`closureOf' k (M.imports.map Prod.fst)`), and matching installed
name, toolchain, and hash (`RefsInstalled`). Takes `OpenImportInv k₀ k M` (valid on both session
and root importers, supplying `KM.Inv k₀` and `M`'s open view/closure). -/
theorem import_manifest_references_sim {s : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd rd' : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (hcall : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, rd')) :
    ∃ sparse,
      ModuleWire.readVec 36 ModuleWire.readDependency (bytesOfU8List rd.remaining.val) =
        some (sparse, bytesOfU8List rd'.remaining.val) ∧
      (sparse.map Prod.fst).Nodup ∧
      List.Forall₂
        (fun art pair =>
          ∃ (idx32 : U32) (idx : Model.ModIdx) (mArt : Model.Installed),
            UInt32.ofNat idx32.val = idx ∧
            lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
            idx ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
            k.artifactOf idx = some mArt ∧
            strToUTF8? art.«name» = some pair.1 ∧
            digestOfArray art.hash = pair.2 ∧
            mArt.name = pair.1 ∧ mArt.hash = pair.2 ∧ mArt.toolchain = M.toolchain)
        refs.val sparse := by
  sorry

section
open Classical KernelModel
open Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

/-! #### Packed backing across structural table reads -/

private theorem FlatMapOK.of_write {K V : Type} {P : storage.PageRecord (K × V)}
    {lookup : storage.Map K V → K → Result (Option V)} {before after : storage.Map K V}
    {unique : Bool} {keyOK : K → Prop}
    (prior : FlatMapOK P lookup before unique keyOK)
    (flat : after.flat = before.flat)
    (unshadowed : ∀ q, after.local.contents.lookup q = none → after.removed.map.contents.lookup q = none →
      before.local.contents.lookup q = none ∧ before.removed.map.contents.lookup q = none ∧
        lookup after q = lookup before q)
    (total : ∀ q, keyOK q → lookup after q = lookup before q ∨ ∃ v, lookup after q = .ok (some v)) :
    FlatMapOK P lookup after unique keyOK := by
  refine ⟨?_, ?_⟩
  · intro fa hfa
    obtain ⟨backing, entries, length, read, nodup, positive, absent⟩ :=
      prior.flatOK fa (flat.symm.trans hfa)
    refine ⟨backing, entries, length, read, nodup, ?_, ?_⟩
    · intro i hi first localRead removedRead
      obtain ⟨oldLocal, oldRemoved, same⟩ := unshadowed _ localRead removedRead
      exact same.trans (positive i hi first oldLocal oldRemoved)
    · intro q good missing localRead removedRead
      obtain ⟨oldLocal, oldRemoved, same⟩ := unshadowed q localRead removedRead
      exact same.trans (absent q good missing oldLocal oldRemoved)
  · intro q good
    rcases total q good with same | ⟨v, eq⟩
    · rw [same]
      exact prior.total q good
    · exact ⟨some v, eq⟩

private theorem mapInsertCells {K V : Type} [DecidableEq K] {P : storage.PageRecord (K × V)}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} (law : LawfulEq E)
    {before after : storage.Map K V} {key : K} {value : V}
    (call : storage.Map.insert H E S C P before key value = .ok after) :
    after.local.contents = before.local.contents.put key value ∧
    ∀ q, q ≠ key → after.removed.map.contents.lookup q = before.removed.map.contents.lookup q := by
  unfold storage.Map.insert at call
  obtain ⟨branch, selected, call⟩ := bind_eq_ok call
  cases branch with
  | inl branchUnit =>
    cases branchUnit
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨journal, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, removed⟩, remove, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, localMap⟩, insert, call⟩ := bind_eq_ok call
    have locals := hashmap_insert _ E H law insert
    have removedAt (q : K) (different : q ≠ key) :
        removed.map.contents.lookup q = before.removed.map.contents.lookup q := by
      unfold FiniteMap.lookup
      have preserved := hashset_remove _ E H law id remove q different
      simp only [id_eq] at preserved
      have equal (pair : K × Unit) :
          @decide (pair.1 = q) (Classical.propDecidable _) = decide (pair.1 = q) := by
        by_cases hit : pair.1 = q <;> simp [hit]
      simp only [equal, preserved]
    cases journal with
    | none =>
      cases Result.ok_injective call
      exact ⟨locals, removedAt⟩
    | some _ =>
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨locals, removedAt⟩
  | inr m =>
    cases Result.ok_injective call
    cases flat : before.flat with
    | some fl =>
      simp only [flat, core.option.Option.is_none] at selected
      cases Result.ok_injective selected
    | none =>
      cases undo : before.undo with
      | some ledger =>
        simp only [flat, undo, core.option.Option.is_none] at selected
        cases Result.ok_injective selected
      | none =>
        simp only [flat, undo, core.option.Option.is_none] at selected
        obtain ⟨⟨_, _⟩, insert, selected⟩ := bind_eq_ok selected
        cases Sum.inr.inj (Result.ok_injective selected)
        exact ⟨hashmap_insert _ E H law insert, fun _ _ => rfl⟩

private theorem FlatMapOK.insert {K V : Type} [DecidableEq K] {P : storage.PageRecord (K × V)}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {Hq : core.hash.Hash K} {Eq : core.cmp.Eq K}
    {Sq : storage.StableHash K} {B : core.borrow.Borrow K K}
    (law : LawfulEq E) (lawQ : LawfulEq Eq) (borrow : ∀ k, B.borrow k = .ok k)
    {before after : storage.Map K V} {key : K} {value : V} {unique : Bool} {keyOK : K → Prop}
    (prior : FlatMapOK P (storage.Map.get H E S Hq Eq Sq B P)
      before unique keyOK)
    (call : storage.Map.insert H E S C P before key value = .ok after) :
    FlatMapOK P (storage.Map.get H E S Hq Eq Sq B P) after unique keyOK := by
  obtain ⟨hl, hr⟩ := mapInsertCells law call
  have lookup := map_get_insert H E S Hq Eq Sq P C law
    (B := B) (f := id) borrow lawQ call
  refine prior.of_write (map_insert_flat call) ?_ ?_
  · intro q localRead removedRead
    have neq : q ≠ key := by
      intro eq
      subst q
      rw [hl, FiniteMap.lookup_put_same] at localRead
      cases localRead
    rw [hl, FiniteMap.lookup_put_other _ _ _ _ neq] at localRead
    rw [hr q neq] at removedRead
    exact ⟨localRead, removedRead, by simpa only [id_eq, neq, ↓reduceIte] using lookup q⟩
  · intro q _
    by_cases same : q = key
    · exact .inr ⟨value, by simpa only [id_eq, same, ↓reduceIte] using lookup q⟩
    · exact .inl (by simpa only [id_eq, same, ↓reduceIte] using lookup q)


private theorem lawfulEq_universe : LawfulEq level_ast.Univ.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq, level_ast.Univ.read_discriminant,
      lift, core.cmp.impls.PartialEqU32.eq]
  all_goals split <;> simp_all

private theorem internerInsertBase {K V : Type} {P : storage.PageRecord (K × V)}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {before after : verified_interner.Interner K V} {key : K} {value : V}
    (call : verified_interner.Interner.insert H E S C P before key value = .ok after) :
    after.base = before.base ∨ storage.Map.insert H E S C P before.base key value = .ok after.base := by
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .inl rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .inl rfl
      · obtain ⟨⟨_, back⟩, baseRun, call⟩ := bind_eq_ok call
        obtain ⟨rfl, equal⟩ := arc_exclusive_mut_eq baseRun
        obtain ⟨_, insert, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .inr (by simpa only [equal] using insert)
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .inl rfl

private theorem levelInternWrites {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    m' = m ∨ ∃ key : U32,
      o = some key ∧ verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
        level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
        m n key = .ok m' := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s, hs, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a ∧ p.2.2 = m := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨rfl, rfl⟩
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact .inl rfl
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact .inl rfl
        · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          exact .inr ⟨_, rfl, hm1⟩
    | inr p =>
      obtain ⟨hp1, hp2⟩ := hsEq p rfl
      cases Result.ok_injective h
      simp only at hp1 hp2
      subst hp1 hp2
      exact .inl rfl
  · cases Result.ok_injective h; exact .inl rfl

private theorem levelInternFlat {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {key : U32}
    (prior : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m.base false (fun _ => True))
    (valid : ∀ u id, lookupLevelMap m.base u = .ok (some id) →
      id.val < arenaLen a ∧ arenaCell a id.val = some u)
    (wf : Leap.Refinement.Levels.LevelArenaWF a)
    (call : verified_level_store.intern a m n = .ok (some key, a', m')) :
    m'.base.flat = m.base.flat ∧
    FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m'.base false (fun _ => True) ∧
    ∀ u id, lookupLevelMap m'.base u = .ok (some id) → id.val < arenaLen a' ∧ arenaCell a' id.val = some u := by
  obtain ⟨wf', grows, cell⟩ := Leap.Refinement.Levels.intern_spec wf call
  have preserve u id (hit : lookupLevelMap m.base u = .ok (some id)) :
      id.val < arenaLen a' ∧ arenaCell a' id.val = some u := by
    have old := grows _ _ (valid u id hit).2
    exact ⟨wf'.mem.some_lt old, old⟩
  have same (eq : m'.base = m.base) : m'.base.flat = m.base.flat ∧
      FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m'.base false (fun _ => True) ∧
      ∀ u id, lookupLevelMap m'.base u = .ok (some id) → id.val < arenaLen a' ∧ arenaCell a' id.val = some u := by
    refine ⟨congrArg storage.Map.flat eq, eq.symm ▸ prior, ?_⟩
    intro u id hit
    exact preserve u id (eq ▸ hit)
  rcases levelInternWrites call with rfl | ⟨found, eq, insert⟩
  · exact same rfl
  cases Option.some.inj eq
  rcases internerInsertBase insert with eq | put
  · exact same eq
  · refine ⟨map_insert_flat put, prior.insert lawfulEq_universe lawfulEq_universe (fun _ => rfl) put, ?_⟩
    intro u id hit
    change storage.Map.get _ _ _ _ _ _ _ _ _ u = _ at hit
    rw [map_get_insert _ _ _ _ _ _ _ _ lawfulEq_universe (f := fun x => x) (fun _ => rfl) lawfulEq_universe put u] at hit
    by_cases eq : u = n
    · subst u
      simp only [↓reduceIte] at hit
      cases Option.some.inj (Result.ok_injective hit)
      exact ⟨wf'.mem.some_lt cell, cell⟩
    · apply preserve
      simpa only [lookupLevelMap, eq, ↓reduceIte] using hit


private theorem FlatMapOK.of_unmapped {K V : Type} [DecidableEq K] {P : storage.PageRecord (K × V)}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {Hq : core.hash.Hash K} {Eq : core.cmp.Eq K} {Sq : storage.StableHash K} {B : core.borrow.Borrow K K}
    (lawQ : LawfulEq Eq) (borrow : ∀ k, B.borrow k = .ok k)
    {m : storage.Map K V} {unique : Bool} {keyOK : K → Prop}
    (flat : m.flat = none) :
    FlatMapOK P (storage.Map.get H E S Hq Eq Sq B P) m unique keyOK := by
  refine ⟨?_, ?_⟩
  · intro fa hfa
    rw [flat] at hfa
    cases hfa
  · intro key _
    unfold storage.Map.get
    rw [hashmap_get _ E H (B := B) (f := fun k => k) borrow Hq lawQ, bind_ok]
    split
    · rw [flat]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private theorem FlatMapOK.insertIfAbsent_mapped {K V : Type} [DecidableEq K]
    {P : storage.PageRecord (K × V)}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {Hq : core.hash.Hash K} {Eq : core.cmp.Eq K}
    {Sq : storage.StableHash K} {B : core.borrow.Borrow K K}
    (law : LawfulEq E) (lawQ : LawfulEq Eq) (borrow : ∀ k, B.borrow k = .ok k)
    {before after : storage.Map K V} {key : K} {value : V} {unique : Bool} {keyOK : K → Prop}
    {found : Bool} {backing : alloc.sync.Arc (storage.FlatMap K V)}
    (prior : FlatMapOK P (storage.Map.get H E S Hq Eq Sq B P) before unique keyOK)
    (flat : before.flat = some backing)
    (call : storage.Map.insert_if_absent H E S C P before key value = .ok (found, after)) :
    FlatMapOK P (storage.Map.get H E S Hq Eq Sq B P) after unique keyOK := by
  unfold storage.Map.insert_if_absent at call
  simp only [flat, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_ok] at call
  change (do
    let present ← storage.Map.contains_key H E S H E S (core.borrow.Borrow.Blanket K) P before key
    if present then .ok (false, before) else
      let out ← storage.Map.insert H E S C P before key value
      .ok (true, out)) = .ok (found, after) at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact prior
  · obtain ⟨_, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact prior.insert law lawQ borrow put

private theorem recordNameFlatMap {ev ev' : env.Environment} {key : env.NameKey}
    {n n' : U32} {display : alloc.sync.Arc Str}
    (prior : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev.name_map false (fun _ => True))
    (call : env.Environment.record_new_name ev n key display true = .ok (n', ev')) :
    FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev'.name_map false (fun _ => True) := by
  cases mapped : ev.name_map.flat with
  | none =>
    obtain ⟨_, _, m, _, _, shape, _, _, _, _, flat, _⟩ := record_new_name_frame call
    rw [shape]
    exact FlatMapOK.of_unmapped lawfulEq_str (fun _ => rfl) (flat.trans mapped)
  | some fa =>
    unfold env.Environment.record_new_name at call
    simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.clone, alloc.sync.Arc.deref] at call
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
        exact prior
      · obtain ⟨⟨_, back⟩, mutate, call⟩ := bind_eq_ok call
        obtain ⟨_, put, call⟩ := bind_eq_ok call
        obtain ⟨same, lowered⟩ := name_map_mut_eq mutate
        cases Result.ok_injective call
        rw [(lowered _).1]
        rw [same] at put
        exact prior.insert lawfulEq_arcStr lawfulEq_str (fun _ => rfl) put
    · obtain ⟨⟨option, back⟩, got, call⟩ := bind_eq_ok call
      rw [alloc.sync.Arc.get_mut.eq_source] at got
      simp only [alloc.sync.Arc.get_mut.source] at got
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective got)
      obtain ⟨⟨flag, mapOut⟩, inserted, call⟩ := bind_eq_ok call
      have kept := prior.insertIfAbsent_mapped lawfulEq_arcStr lawfulEq_str (fun _ => rfl) mapped inserted
      cases flag with
      | false =>
        cases Result.ok_injective call
        exact kept
      | true =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact kept

private theorem internEntryOccupied {before : storage.Map env.NameKey U32}
    {key : env.NameKey} {found : U32} {back : storage.Entry env.NameKey U32 → storage.Map env.NameKey U32}
    {fa : alloc.sync.Arc (storage.FlatMap env.NameKey U32)} (flat : before.flat = some fa)
    (entry : storage.Map.entry env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord before key = .ok (.Occupied found, back)) :
    back (.Occupied found) = before := by
  unfold storage.Map.entry at entry
  simp only [flat, core.option.Option.is_none] at entry
  unfold storage.Map.overlay_entry at entry
  obtain ⟨hit, _, entry⟩ := bind_eq_ok entry
  cases hit with
  | none => cases (Prod.mk.inj (Result.ok_injective entry)).1
  | some _ =>
    obtain ⟨_, _, entry⟩ := bind_eq_ok entry
    cases (Prod.mk.inj (Result.ok_injective entry)).2
    rfl

private theorem internEntryVacant {before : storage.Map env.NameKey U32}
    {key key' : env.NameKey} {n : U32}
    {ve ve' ve'' : storage.VacantEntry env.NameKey U32}
    {back : storage.Entry env.NameKey U32 → storage.Map env.NameKey U32}
    {backKey : storage.VacantEntry env.NameKey U32 → storage.VacantEntry env.NameKey U32}
    {fa : alloc.sync.Arc (storage.FlatMap env.NameKey U32)} (flat : before.flat = some fa)
    (entry : storage.Map.entry env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord before key = .ok (.Vacant ve, back))
    (withKey : storage.VacantEntry.with_key env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone ve =
        .ok ((key', ve'), backKey))
    (put : storage.VacantEntry.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord ve' n = .ok ve'') :
    storage.Map.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord before key n =
        .ok (back (.Vacant (backKey ve''))) := by
  unfold storage.Map.entry at entry
  simp only [flat, core.option.Option.is_none] at entry
  unfold storage.Map.overlay_entry at entry
  obtain ⟨hit, _, entry⟩ := bind_eq_ok entry
  cases hit with
  | some _ =>
    obtain ⟨_, _, entry⟩ := bind_eq_ok entry
    cases (Prod.mk.inj (Result.ok_injective entry)).1
  | none =>
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective entry)
    cases same
    unfold storage.VacantEntry.with_key at withKey
    obtain ⟨_, _, withKey⟩ := bind_eq_ok withKey
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective withKey)
    cases same
    unfold storage.VacantEntry.insert at put
    obtain ⟨_, inserted, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact inserted

set_option maxHeartbeats 800000 in
private theorem internNameFlatMaps {ev ev' : env.Environment} {key : env.NameKey}
    {n : U32} {buf buf' : String} (nonroot : key ≠ .Root)
    (display : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev.name_map false (fun _ => True))
    (structural : FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap
      ev.name_intern true NameKeyHashable)
    (call : env.Environment.intern_name_in ev key buf true = .ok (n, ev', buf')) :
    FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev'.name_map false (fun _ => True) ∧
    FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap ev'.name_intern true NameKeyHashable := by
  have displayPost (x : env.Environment) (same : x.name_map = ev.name_map) :
      FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 x.name_map false (fun _ => True) := by
    rwa [same]
  have structuralPost (x : env.Environment) {map : storage.Map env.NameKey U32} (same : x.name_intern = map)
      (stable : map.flat = ev.name_intern.flat)
      (written : ∀ fa, ev.name_intern.flat = some fa →
        FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap map true NameKeyHashable) :
      FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap x.name_intern true NameKeyHashable := by
    rw [same]
    cases flat : ev.name_intern.flat with
    | none => exact FlatMapOK.of_unmapped lawfulEq_nameKey (fun _ => rfl) (stable.trans flat)
    | some fa => exact written fa flat
  unfold env.Environment.intern_name_in at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨entry, back⟩, probe, call⟩ := bind_eq_ok call
  cases entry with
  | Occupied found =>
    cases Result.ok_injective call
    exact ⟨displayPost _ rfl, structuralPost _ rfl (map_entry_occupied_flat probe)
      (fun _ flat => by rwa [internEntryOccupied flat probe])⟩
  | Vacant vacancy =>
    obtain ⟨⟨⟨actualKey, opened⟩, backKey⟩, destruct, call⟩ := bind_eq_ok call
    have same := map_entry_with_key (hC := nameKey_clone) (he := probe) (hwk := destruct)
    obtain ⟨branch, formatted, call⟩ := bind_eq_ok call
    cases branch with
    | inr impossible =>
      exfalso
      cases actualKey
      · exact nonroot same.symm
      · obtain ⟨_, _, formatted⟩ := bind_eq_ok formatted
        cases Result.ok_injective formatted
      · obtain ⟨_, _, formatted⟩ := bind_eq_ok formatted
        cases Result.ok_injective formatted
    | inl fields =>
      obtain ⟨_, _, pretty⟩ := fields
      simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, inserted, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, recorded, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨_, _, _, _, _, shape, _, _, _, _, _, _⟩ := record_new_name_frame recorded
      refine ⟨recordNameFlatMap (call := recorded) (by exact display), structuralPost _ (by rw [shape])
        (map_entry_vacant_flat probe destruct inserted) ?_⟩
      intro fa flat
      exact structural.insert lawfulEq_nameKey lawfulEq_nameKey (fun _ => rfl)
        (internEntryVacant flat probe destruct inserted)


open Layered.Sim Layered.Terms Leap.Refinement.Levels

private theorem levelArenaStep {s : parse.Input} {u : term.Universes}
    (wf : LevelArenaWF s.t.u.levels) (wf' : LevelArenaWF u.levels)
    (grow : ArenaExtends s.t.u.levels u.levels) :
    ArenasExtend s { s with t := { s.t with u := u } } := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, arenaVals_prefix_of_extends wf.mem wf'.mem grow⟩, ?_,
    TermArenasExtend.refl _, grow, ArenaExtends.refl _, ArenaExtends.refl _⟩
  all_goals first | exact List.prefix_rfl | exact ⟨List.prefix_rfl, List.prefix_rfl⟩

private theorem formatStrDisplay_utf8 {ev : env.Environment} {pre : U32}
    {part : alloc.sync.Arc Str} {out : alloc.sync.Arc Str} {buf buf' : String}
    (utf : (strToUTF8? part).isSome)
    (call : env.format_str_display ev.names pre part buf = .ok (out, buf')) :
    (strToUTF8? out).isSome := by
  unfold env.format_str_display at call
  simp only [lift, bind_ok, alloc.sync.Arc.deref, alloc.sync.Arc.clone,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at call
  split at call
  · peel call as ⟨escaped, escapedCall⟩
    split at call
    · iterate 4 obtain ⟨_, -, call⟩ := bind_eq_ok call
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
    · cases Result.ok_injective call
      exact utf
  · iterate 5 obtain ⟨_, -, call⟩ := bind_eq_ok call
    split at call
    · iterate 3 obtain ⟨_, -, call⟩ := bind_eq_ok call
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
    · peel call as ⟨suffix, suffixCall⟩
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩

private theorem formatNumDisplay_utf8 {ev : env.Environment} {pre : U32}
    {part : num_bigint.biguint.BigUint} {out : alloc.sync.Arc Str} {buf buf' : String}
    (call : env.format_num_display ev.names pre part buf = .ok (out, buf')) :
    (strToUTF8? out).isSome := by
  unfold env.format_num_display at call
  simp only [lift, bind_ok, alloc.sync.Arc.deref,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at call
  peel call as ⟨scratch, scratchCall⟩
  split at call
  · iterate 5 obtain ⟨_, -, call⟩ := bind_eq_ok call
    peel call as ⟨display, converted⟩
    cases Result.ok_injective call
    exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
  · iterate 2 obtain ⟨_, -, call⟩ := bind_eq_ok call
    peel call as ⟨display, converted⟩
    cases Result.ok_injective call
    exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩

private theorem packedNameKeys_of_keys {ev : env.Environment} (keys : NameKeysOK ev) :
    PackedNameKeysOK ev := by
  refine ⟨keys, ?_⟩
  intro i display cell
  by_cases root : i = 0
  · subst i
    rw [keys.tables.2.2.2.2.1] at cell
    cases Option.some.inj cell
    exact Option.isSome_iff_exists.mpr ⟨"", strToUTF8_of_bytes (by rw [bv, toStr_ascii (lit_fits _ (by decide)) (by simp), sbv_empty]; rfl)⟩
  · have inside := keys.tables.1.some_lt cell
    obtain ⟨key, atKey⟩ := keys.tables.2.1.cells i (keys.tables.2.2.1 ▸ inside)
    obtain ⟨expect, built, eq⟩ := keys.tables.2.2.2.2.2.2.2.2 i key (Nat.pos_of_ne_zero root) atKey
    rw [cell] at eq
    cases Option.some.inj eq
    cases key with
    | Root => cases Result.ok_injective built
    | Str pre part =>
      obtain ⟨⟨text, _⟩, formatted, rest⟩ := bind_eq_ok built
      cases Option.some.inj (Result.ok_injective rest)
      exact formatStrDisplay_utf8 (Option.isSome_iff_exists.mpr (keys.utf8 _ _ _ atKey)) formatted
    | Num pre part =>
      obtain ⟨⟨text, _⟩, formatted, rest⟩ := bind_eq_ok built
      cases Option.some.inj (Result.ok_injective rest)
      exact formatNumDisplay_utf8 formatted

private theorem tableBaseCoherence {s s' : parse.Input} {img : Option (alloc.sync.Arc flat.Image)}
    (prior : SingleBaseImage s img) (witness : ∀ i, img = some i → ExtendingBaseOK s i)
    (scope : s'.t.scope = s.t.scope) (decls : s'.env.decls = s.env.decls)
    (nameBase : s'.env.names.base = s.env.names.base)
    (keyBase : s'.env.name_keys.base = s.env.name_keys.base)
    (levelBase : s'.t.u.levels.base = s.t.u.levels.base)
    (display : s'.env.name_map.flat = s.env.name_map.flat)
    (keyMap : s'.env.name_intern.flat = s.env.name_intern.flat)
    (levelMap : s'.t.u.map.base.flat = s.t.u.map.base.flat)
    (grow : ArenasExtend s s')
    (namesLe : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levelsLe : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    SingleBaseImage s' img ∧ ∀ i, img = some i → ExtendingBaseOK s' i := by
  refine ⟨?_, ?_⟩
  · simpa only [SingleBaseImage, scope, decls, nameBase, keyBase, levelBase, display, keyMap,
      levelMap] using prior
  · intro i eq
    obtain ⟨w⟩ := witness i eq
    refine ⟨{
      all := w.all
      baseFmt := w.baseFmt
      baseDir := w.baseDir
      baseV := w.baseV
      loaded := w.loaded
      decoded := w.decoded
      derived := w.derived
      tables := w.tables
      packedLe := by rw [scope]; exact w.packedLe
      extraLe := by rw [scope]; exact w.extraLe
      levelArgsLe := by rw [scope]; exact w.levelArgsLe
      wideMasksLe := by rw [scope]; exact w.wideMasksLe
      natsLe := by rw [scope]; exact w.natsLe
      strsLe := by rw [scope]; exact w.strsLe
      namesLe := w.namesLe.trans namesLe
      levelsLe := w.levelsLe.trans levelsLe
      prefixKeys := ?_
      prefixDisplay := ?_
      prefixLevels := ?_
      prefixNodes := by rw [scope]; exact w.prefixNodes
      prefixPacked := by rw [scope]; exact w.prefixPacked
      prefixExtra := by rw [scope]; exact w.prefixExtra
      prefixLevelArgs := by rw [scope]; exact w.prefixLevelArgs
      prefixWideMasks := by rw [scope]; exact w.prefixWideMasks
      prefixNats := by rw [scope]; exact w.prefixNats
      prefixStrs := by rw [scope]; exact w.prefixStrs
      declsFlat := by rw [decls]; exact w.declsFlat }⟩
    · intro j hj
      obtain ⟨key, read, dec⟩ := Option.bind_eq_some_iff.mp (w.prefixKeys j hj)
      rw [grow.2.2.2.2.2 _ _ read]
      exact dec
    · intro j hj
      obtain ⟨key, read, dec⟩ := Option.bind_eq_some_iff.mp (w.prefixDisplay j hj)
      rw [grow.2.2.2.2.1 _ _ read]
      exact dec
    · intro j hj
      obtain ⟨level, read, dec⟩ := Option.map_eq_some_iff.mp (w.prefixLevels j hj)
      rw [grow.2.2.2.1 _ _ read, Option.map_some, dec]

private theorem tableNamePacked {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {key : env.NameKey} {used : U32} {buf buf' : String}
    (prior : RepPacked s rows) (keys : NameKeysOK ev)
    (grow : ArenasExtend s { s with env := ev }) (nonroot : key ≠ .Root)
    (call : env.Environment.intern_name_in s.env key buf true = .ok (used, ev, buf')) :
    ev.decls = s.env.decls ∧ RepPacked { s with env := ev } rows := by
  obtain ⟨_, _, _, _, _, _, _, rfl, cache, nameLease, nameBase, keyLease, keyBase,
    nameFlat, keyFlat, holders⟩ := intern_name_in_frame nonroot call
  obtain ⟨displayMap, keyMap⟩ := internNameFlatMaps nonroot prior.nameMapFlat prior.nameInternFlat call
  have namesLe := arenaLen_le_of_extends prior.keys.keys.tables.1 keys.tables.1 grow.2.2.2.2.1
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  refine ⟨rfl, { prior with
    envRows := prior.envRows.of_declsKept ⟨rfl, cache⟩
    keys := packedNameKeys_of_keys keys
    bounded := { prior.bounded with names := keys.tables.1.bounded, nameKeys := keys.tables.2.1.bounded }
    termNames := termNamesIn_mono_names prior.keys.keys.tables.1 keys.tables.1 prior.termNames grow.2.1
    envNames := envNamesIn_mono_names prior.keys.keys.tables.1 keys.tables.1 prior.envNames grow.2.1
    unleased := prior.unleased.of_backing
      ⟨rfl, holders, nameLease, keyLease, congrArg (fun b => b.flat.isNone) nameBase,
        congrArg (fun b => b.flat.isNone) keyBase, congrArg Option.isNone nameFlat,
        congrArg Option.isNone keyFlat, rfl, rfl, rfl, rfl⟩
      (by unfold TermsBackingKept; repeat' constructor)
    compactNone := prior.compactNone
    namesBase := nameBase.symm ▸ prior.namesBase
    nameKeysBase := keyBase.symm ▸ prior.nameKeysBase
    nameMapFlat := displayMap
    nameInternFlat := keyMap
    baseCoherence := ⟨img, tableBaseCoherence paired base rfl rfl nameBase keyBase rfl nameFlat
      keyFlat rfl grow namesLe le_rfl⟩
    hintsOK := fun hi has => by
      obtain ⟨n, names, count⟩ := prior.hintsOK hi has
      exact ⟨n, names.trans namesLe, count⟩ }⟩

private theorem tableLevelPacked {s : parse.Input} {u : term.Universes}
    {node : level_ast.Univ} {key : U32} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (names : UnivNamesIn (arenaLen s.env.names) node)
    (call : verified_level_store.intern s.t.u.levels s.t.u.map node = .ok (some key, u.levels, u.map)) :
    RepPacked { s with t := { s.t with u := u } } rows := by
  have termsCall : term.Terms.level s.t node = .ok (key, { s.t with u := u }) := by
    unfold term.Terms.level term.Universes.level
    cases u
    simp [call, core.option.Option.expect]
  obtain ⟨phys, termNames, pref, _⟩ := terms_level_phys_frame prior.terms.phys prior.termNames names termsCall
  obtain ⟨_, termLease⟩ := terms_level_backing termsCall
  obtain ⟨_, levelBase, _, _⟩ := level_intern_backing call
  obtain ⟨mapFlat, mapPost, mapValid⟩ :=
    levelInternFlat prior.levelMapFlat prior.terms.levelMapOK prior.terms.phys.levels call
  obtain ⟨_, levelGrowth, _⟩ := Leap.Refinement.Levels.intern_spec prior.terms.phys.levels call
  have grow := levelArenaStep prior.terms.phys.levels phys.levels levelGrowth
  have levelsLe := arenaLen_le_of_extends prior.terms.phys.levels.mem phys.levels.mem levelGrowth
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  exact { prior with
    bounded := { prior.bounded with levels := phys.levels.mem.bounded }
    terms := ⟨phys, mapValid, prior.terms.strsUtf8⟩
    termNames := termNames
    envHandles := envHandlesIn_mono_terms prior.terms.phys.store.terms.store phys.store.terms.store
      prior.terms.phys.levels.mem phys.levels.mem prior.envHandles pref
    unleased := prior.unleased.of_backing (by unfold EnvBackingKept; repeat' constructor) termLease
    levelsBase := levelBase.symm ▸ prior.levelsBase
    levelMapFlat := mapPost
    baseCoherence := ⟨img, tableBaseCoherence paired base rfl rfl rfl rfl levelBase rfl rfl mapFlat
      grow le_rfl levelsLe⟩ }


/-! #### Views across structural table reads -/

private theorem artifactMatches_grow {s s' : parse.Input} {raw : parse.artifact.Installed}
    {art : Model.Installed} (h : InstalledArtifactMatches s raw art) (grow : ArenasExtend s s')
    (views : s'.views = s.views)
    (names : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levels : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    InstalledArtifactMatches s' raw art := by
  obtain ⟨hn, hh, ht, hp, hd, ⟨cnt, hcnt, n, forward, backward, named, leveled⟩,
    bs, ns, ls, ts, rows, payload, decoded, rowCount, rowAt, closed⟩ := h
  refine ⟨hn, hh, ht, hp, hd, ⟨cnt, hcnt, n, ?_, ?_,
    fun i h get => (named i h get).trans_le names, fun i h p get => (leveled i h p get).trans_le levels⟩,
    bs, ns, ls, ts, rows, payload, decodeArtifactTables_mono names decoded, rowCount, ?_, ?_⟩
  · intro j nm inside row
    obtain ⟨h, atRow, dn⟩ := forward j nm inside row
    exact ⟨h, atRow, dn.mono grow⟩
  · intro j h atRow
    obtain ⟨nm, row, dn, inside⟩ := backward j h atRow
    exact ⟨nm, row, dn.mono grow, inside.trans_le names⟩
  · rw [views]; exact rowAt
  · intro e mem zero
    obtain ⟨l, hl, hclosed⟩ := closed e mem zero
    exact ⟨l, hl, hclosed.mono grow.2.2.2.1⟩

private theorem RepViews.tables_grow {s s' : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} (h : RepViews s k rows) (grow : ArenasExtend s s')
    (views : s'.views = s.views) (root : s'.root = s.root) (decls : s'.env.decls = s.env.decls)
    (rowNames : ∀ h raw, rows h = some raw → raw.«name» = h)
    (names : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levels : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    RepViews s' k rows := by
  have nameBefore : ∀ h nm, (rows h).isSome → DenotesName s' h nm → DenotesName s h nm := by
    intro hKey nm present denotes
    obtain ⟨raw, atRow⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨model, _, den⟩ := h.effectiveBackward hKey raw atRow
    have old : DenotesName s hKey model.name := rowNames hKey raw atRow ▸ den.name
    have eq := (old.mono grow).functional denotes
    exact eq ▸ old
  refine {
    rootEq := root.trans h.rootEq
    nativesByIdx := ?_
    nativesByName := ?_
    artifactsMatch := ?_
    registryMatch := ?_
    ownersMatch := ?_
    viewMatch := ?_
    displayRouting := ?_
    quotientDisplay := ?_
    effectiveForward := ?_
    effectiveBackward := ?_
    maskedExact := ?_
    maskOwners := h.maskOwners
    fixedUnrelocated := h.fixedUnrelocated
    writerDisplay := ?_
  }
  · intro idx
    simpa only [parse.views.Input.native_module_name, views] using h.nativesByIdx idx
  · intro raw nm showNm
    simpa only [parse.views.Input.native_module_index, views] using h.nativesByName raw nm showNm
  · intro idx
    obtain ⟨entry, get, existsIff, coupled⟩ := h.artifactsMatch idx
    refine ⟨entry, by rwa [views], existsIff, ?_⟩
    intro raw art got matched
    exact artifactMatches_grow (coupled raw art got matched) grow views names levels
  · rw [views]
    exact h.registryMatch
  · refine ⟨?_, ?_⟩
    · simpa only [parse.views.Input.has_unowned_declarations, env.Environment.impl.decls, decls,
        views] using h.ownersMatch.1
    · intro hd raw r row dr
      obtain ⟨r₀, _, d₀⟩ := h.effectiveBackward hd raw row
      have namesEq := (d₀.name.mono grow).functional dr.name
      rw [views, ← namesEq]
      exact h.ownersMatch.2 _ _ _ row d₀
  · rw [views]
    refine ⟨h.viewMatch.1, h.viewMatch.2.1, ?_, ?_⟩
    · intro v current
      obtain ⟨ord, idx, atOrd, isIdx, atIdx, closure, imports, reached, blocks⟩ :=
        h.viewMatch.2.2.1 v current
      refine ⟨ord, idx, atOrd, isIdx, atIdx, closure, imports, reached, ?_⟩
      intro native
      obtain ⟨lens, den⟩ := blocks native
      exact ⟨lens, den.imp (fun _ _ block => block.imp (fun _ _ dn => dn.mono grow))⟩
    · intro x nm row dn
      exact h.viewMatch.2.2.2 x nm row (nameBefore x nm row dn)
  · rw [views]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c disp get
      obtain ⟨hc, hd, cn, dn, n1, n2, place⟩ := h.displayRouting.1 c disp get
      exact ⟨hc.trans_le names, hd.trans_le names, cn, dn, n1.mono grow, n2.mono grow, place⟩
    · intro d actual get
      obtain ⟨ha, r, vis⟩ := h.displayRouting.2.1 d actual get
      exact ⟨ha.trans_le names, r, vis⟩
    · intro c disp get
      obtain ⟨hc, hd, cn, dn, n1, n2, place⟩ := h.displayRouting.2.2.1 c disp get
      exact ⟨hc.trans_le names, hd.trans_le names, cn, dn, n1.mono grow, n2.mono grow, place⟩
    · intro disp cs get c member
      obtain ⟨inside, route⟩ := h.displayRouting.2.2.2 disp cs get c member
      exact ⟨inside.trans_le names, route⟩
  · intro x raw r q fam eqNm row dr kind notType
    obtain ⟨r₀, _, d₀⟩ := h.effectiveBackward x raw row
    have rawQuot : ∃ tag, raw.kind = .Quot tag ∧ quotKindOfStr? tag = some q := by
      have hd := dr.kind
      rw [kind] at hd
      cases hk : raw.kind <;> rw [hk] at hd <;> try contradiction
      exact ⟨_, rfl, hd⟩
    obtain ⟨tag, tagEq, named⟩ := rawQuot
    have oldQuot : ∃ fam' eq', r₀.kind = .quotient q fam' eq' := by
      have hd := d₀.kind
      rw [tagEq] at hd
      cases hk : r₀.kind <;> rw [hk] at hd <;> try contradiction
      have qeq := Option.some.inj (named.symm.trans hd)
      cases qeq
      exact ⟨_, _, rfl⟩
    obtain ⟨fam', eq', k₀⟩ := oldQuot
    rw [views]
    rcases h.quotientDisplay x raw r₀ q fam' eq' row d₀ k₀ notType with dn | ⟨disp, cs, dn, got, member⟩
    · exact .inl (dn.mono grow)
    · exact .inr ⟨disp, cs, dn.mono grow, got, member⟩
  · intro r hr
    obtain ⟨n, raw, hn, dr⟩ := h.effectiveForward r hr
    exact ⟨n, raw, hn, dr.mono grow⟩
  · intro n raw hr
    obtain ⟨r, mem, dr⟩ := h.effectiveBackward n raw hr
    exact ⟨r, mem, dr.mono grow⟩
  · rw [views]
    exact h.maskedExact.imp (fun _ _ ⟨dr, d', atRow, dn, kind, unsafeEq⟩ =>
      ⟨dr.mono grow, d', atRow, dn.mono grow, kind, unsafeEq⟩)
  · intro v present native x raw nm atRow dn owned fn fixed copy
    obtain ⟨d, dAt, display⟩ := h.writerDisplay v present native x raw nm atRow
      (nameBefore x nm (by simp [atRow]) dn) owned fn fixed copy
    exact ⟨d, by rwa [views], display.mono grow⟩


/-! #### Denotation of decoded structural records -/

private theorem selfSlot_of_lookupSelf {α : Type} {xs : Array α}
    {ref : parse.artifact.wire.Row} {value : α}
    (read : Model.lookupSelf xs (wireRow ref) = some value) :
    ref.slot = parse.artifact.wire.SELF_SLOT ∧ xs.toList[ref.index.val]? = some value := by
  unfold Model.lookupSelf at read
  split at read
  · rename_i same
    have same := beq_iff_eq.mp same
    have index : (wireRow ref).index.toNat = ref.index.val := by
      change ref.index.val % (2 ^ 32) = ref.index.val
      apply Nat.mod_eq_of_lt
      scalar_tac
    refine ⟨?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      have val := congrArg UInt32.toNat same
      change ref.slot.val % (2 ^ 32) = 4294967295 at val
      have bound : ref.slot.val < 2 ^ 32 := by scalar_tac
      rw [Nat.mod_eq_of_lt bound] at val
      simpa [parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax] using val
    · simpa only [index, Array.getElem?_toList] using read
  · cases read

private theorem tableDenotes {α : Type} {keys : List U32} {values : Array α} {R : U32 → α → Prop}
    (prior : List.Forall₂ R keys values.toList)
    {i : Nat} {n : U32} {v : α} (hk : keys[i]? = some n)
    (hv : values.toList[i]? = some v) : R n v := by
  obtain ⟨hi, hki⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hj, hvj⟩ := List.getElem?_eq_some_iff.mp hv
  rw [← hki, ← hvj]
  exact (List.forall₂_iff_get.mp prior).2 i hi hj

private theorem localNameDenotes {s : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row}
    {names : Array Model.Name} {key : U32} {nm : Model.Name}
    (prior : List.Forall₂ (DenotesName s) rows.names.val names.toList)
    (resolved : parse.artifact.arena.resolve ref rows imports .Names = .ok (.Ok key))
    (decoded : Model.lookupSelf names (wireRow ref) = some nm) : DenotesName s key nm := by
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decoded
  rcases resolve_fields resolved with ⟨_, localRows, table, atKey⟩ | ⟨other, _⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    exact tableDenotes prior (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey) atModel
  · exact (other self).elim

private theorem localLevelSlot {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row}
    {level : U32} {flag : Bool} (self : ref.slot = parse.artifact.wire.SELF_SLOT)
    (resolved : LevelRowAt rows imports ref level flag) :
    rows.levels.val[ref.index.val]? = some level ∧
    rows.level_parameters.val[ref.index.val]? = some flag := by
  simp only [LevelRowAt, self, ↓reduceIte] at resolved
  unfold parse.artifact.arena.Rows.level at resolved
  obtain ⟨hit, atLevel, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok resolved
  obtain ⟨levelFound, rfl⟩ : ∃ key, hit = some key := by
    cases hit with
    | none => cases Result.ok_injective call
    | some key => exact ⟨key, rfl⟩
  obtain ⟨hitFlag, atFlag, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨f, rfl⟩ : ∃ f, hitFlag = some f := by
    cases hitFlag with
    | none => cases Result.ok_injective call
    | some f => exact ⟨f, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective call))
  have pos : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
  simp only [Leap.Refinement.Models.slice_get_usize_spec, alloc.vec.Vec.deref,
    Slice.from_val, pos] at atLevel atFlag
  exact ⟨Result.ok_injective atLevel, Result.ok_injective atFlag⟩

private theorem localLevelDenotes {s : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row}
    {levels : Array Model.ULevel} {key : U32} {flag : Bool} {u : Model.ULevel}
    (prior : List.Forall₂ (DenotesLevel s) rows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels rows)
    (resolved : LevelRowAt rows imports ref key flag)
    (decoded : Model.lookupSelf levels (wireRow ref) = some u) :
    DenotesLevel s key u ∧ UniverseRowOK s.t.u.levels key flag := by
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decoded
  obtain ⟨slot, poly⟩ := localLevelSlot self resolved
  exact ⟨tableDenotes prior slot atModel, flags.2 _ _ _ slot poly⟩

private def decodeLevelRecord (names : Array Model.Name) (levels : Array Model.ULevel)
    (rec : ModuleWire.LevelRec) : Option Model.ULevel :=
  match rec with
  | .zero => some .zero
  | .param n => do
      let nm ← Model.lookupSelf names n
      some (.param nm)
  | .succ u => do
      let u' ← Model.lookupSelf levels u
      some (.succ u')
  | .max u v => do
      let u' ← Model.lookupSelf levels u
      let v' ← Model.lookupSelf levels v
      some (.max u' v')
  | .imax u v => do
      let u' ← Model.lookupSelf levels u
      let v' ← Model.lookupSelf levels v
      some (.imax u' v')

private theorem levelRecord_consistent {s : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : ModuleWire.LevelRec} {node : level_ast.Univ}
    {names : Array Model.Name} {levels : Array Model.ULevel} {key : U32} {flag : Bool} {u : Model.ULevel}
    (hnames : List.Forall₂ (DenotesName s) rows.names.val names.toList)
    (hlevels : List.Forall₂ (DenotesLevel s) rows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels rows)
    (wf : LevelArenaWF s.t.u.levels)
    (hrec : LevelRecordAt rows imports flag rec node)
    (decoded : decodeLevelRecord names levels rec = some u)
    (cell : arenaCell s.t.u.levels key.val = some node) :
    DenotesLevel s key u ∧ UniverseRowOK s.t.u.levels key flag := by
  have inside := wf.mem.some_lt cell
  cases rec <;> cases node <;> try exact hrec.elim
  case zero.Zero =>
    cases Option.some.inj decoded
    exact ⟨.zero cell, inside, fun _ => .zero cell⟩
  case param.Param =>
    obtain ⟨rfl, ref, rfl, selected⟩ := hrec
    obtain ⟨nm, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    exact ⟨.param cell (localNameDenotes hnames selected read), inside, fun h => by cases h⟩
  case succ.Succ =>
    obtain ⟨ref, rfl, selected⟩ := hrec
    obtain ⟨v, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    obtain ⟨den, justified⟩ := localLevelDenotes hlevels flags selected read
    exact ⟨.succ cell den, inside, fun nonpoly => .succ cell (justified.2 nonpoly)⟩
  case max.Max =>
    obtain ⟨ra, rb, fa, fb, rfl, rfl, rfl, ha, hb⟩ := hrec
    obtain ⟨a, readA, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨b, readB, hu⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj hu
    obtain ⟨da, ca⟩ := localLevelDenotes hlevels flags ha readA
    obtain ⟨db, cb⟩ := localLevelDenotes hlevels flags hb readB
    exact ⟨.max cell da db, inside, fun closed =>
      .max cell (ca.2 (Bool.or_eq_false_iff.mp closed).1) (cb.2 (Bool.or_eq_false_iff.mp closed).2)⟩
  case imax.IMax =>
    obtain ⟨ra, rb, fa, fb, rfl, rfl, rfl, ha, hb⟩ := hrec
    obtain ⟨a, readA, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨b, readB, hu⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj hu
    obtain ⟨da, ca⟩ := localLevelDenotes hlevels flags ha readA
    obtain ⟨db, cb⟩ := localLevelDenotes hlevels flags hb readB
    exact ⟨.imax cell da db, inside, fun closed =>
      .imax cell (ca.2 (Bool.or_eq_false_iff.mp closed).1) (cb.2 (Bool.or_eq_false_iff.mp closed).2)⟩

private def decodeLevelsFrom (names : Array Model.Name) (prior : Array Model.ULevel)
    (recs : List ModuleWire.LevelRec) : Option (Array Model.ULevel) :=
  recs.foldlM (init := prior) fun levels rec => do
    let u ← decodeLevelRecord names levels rec
    some (levels.push u)

private theorem decodeLevelsFrom_step (names : Array Model.Name) (recs : List ModuleWire.LevelRec)
    (accumulated : Array Model.ULevel) :
    decodeLevelsFrom names accumulated recs = recs.foldlM (init := accumulated) (fun acc rec =>
      match rec with
      | .zero => some (acc.push .zero)
      | .param n => do let nm ← Model.lookupSelf names n; some (acc.push (.param nm))
      | .succ u => do let ul ← Model.lookupSelf acc u; some (acc.push (.succ ul))
      | .max u v => do
          let ul ← Model.lookupSelf acc u
          let vl ← Model.lookupSelf acc v
          some (acc.push (.max ul vl))
      | .imax u v => do
          let ul ← Model.lookupSelf acc u
          let vl ← Model.lookupSelf acc v
          some (acc.push (.imax ul vl))) := by
  unfold decodeLevelsFrom
  congr 1
  funext acc rec
  cases rec <;> simp [decodeLevelRecord, Bind.bind, Option.bind_assoc]


private theorem denotedNameIn {s : parse.Input} {key : U32} {nm : Model.Name}
    (keys : NameKeysOK s.env) (den : DenotesName s key nm) :
    key.val < arenaLen s.env.names := by
  obtain ⟨raw, cell⟩ : ∃ raw, arenaCell s.env.name_keys key.val = some raw := by
    cases den <;> exact ⟨_, ‹_›⟩
  rw [keys.tables.2.2.1]
  exact keys.tables.2.1.some_lt cell

private theorem namesArenaStep {s : parse.Input} {ev : env.Environment}
    (keys : NameKeysOK s.env) (keys' : NameKeysOK ev)
    (names : ArenaExtends s.env.names ev.names)
    (structural : ArenaExtends s.env.name_keys ev.name_keys) : ArenasExtend s { s with env := ev } :=
  ⟨Layered.Check.TermsPrefix.refl _, ⟨arenaVals_prefix_of_extends keys.tables.1 keys'.tables.1 names,
    arenaVals_prefix_of_extends keys.tables.2.1 keys'.tables.2.1 structural⟩,
    TermArenasExtend.refl _, ArenaExtends.refl _, names, structural⟩

private def decodeNameRecord (names : Array Model.Name) (rec : ModuleWire.NameRec) : Option Model.Name :=
  match rec with
  | .root => some .anonymous
  | .str parent suffix => do
      let p ← Model.lookupSelf names parent
      some (.str p suffix)
  | .num parent limbs => do
      let p ← Model.lookupSelf names parent
      some (.num p (Model.bigUintVal limbs))

private theorem nameRecord_consistent {s s' : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : ModuleWire.NameRec}
    {prior : Array Model.Name} {key : U32} {nm : Model.Name}
    (hnames : List.Forall₂ (DenotesName s) rows.names.val prior.toList)
    (keys : NameKeysOK s.env) (compact : s.env.compact_name_intern = none)
    (hrec : NameRecordAt rows imports s s' key rec)
    (decoded : decodeNameRecord prior rec = some nm) :
    NameKeysOK s'.env ∧ s'.env.compact_name_intern = none ∧
    ArenasExtend s s' ∧ DenotesName s' key nm := by
  cases rec with
  | root =>
    obtain ⟨rfl, rfl⟩ := hrec
    cases Option.some.inj decoded
    exact ⟨keys, compact, .refl _, .root keys.tables.2.2.2.1⟩
  | str parent suffix =>
    obtain ⟨ref, pre, raw, ev, rfl, selected, utf8, call, rfl⟩ := hrec
    obtain ⟨p, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    have den := localNameDenotes hnames selected read
    obtain ⟨keys', names, structural, cell, _, _⟩ :=
      str_name_keys keys compact (denotedNameIn keys den) ⟨_, utf8⟩ call
    have grow := namesArenaStep keys keys' names structural
    exact ⟨keys', str_name_compact compact call, grow, .str cell utf8 (den.mono grow)⟩
  | num parent words =>
    obtain ⟨ref, pre, limbs, num, ev, rfl, selected, rfl, made, call, rfl⟩ := hrec
    obtain ⟨p, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    have den := localNameDenotes hnames selected read
    obtain ⟨keys', names, structural, cell, _, _⟩ :=
      num_name_keys keys compact (denotedNameIn keys den) call
    have grow := namesArenaStep keys keys' names structural
    have value : num.val = Model.bigUintVal (limbs.val.map UScalar.val) := by
      rw [num_bigint.biguint.BigUint.new_spec] at made
      have exactValue := congrArg num_bigint.biguint.BigUint.val (Result.ok_injective made).symm
      suffices radix : ∀ ds : List U32, num_bigint.biguint.BigUint.digitsValue ds =
          Model.bigUintVal (ds.map UScalar.val) by
        exact exactValue.trans (radix _)
      intro ds
      induction ds with
      | nil => rfl
      | cons digit rest ih =>
        simp only [num_bigint.biguint.BigUint.digitsValue_cons, Model.bigUintVal, List.map_cons,
          List.foldr_cons]
        exact congrArg (fun x => digit.val + 4294967296 * x) ih
    rw [← value]
    exact ⟨keys', num_name_compact compact call, grow, .num cell (den.mono grow)⟩

private def decodeNamesFrom (prior : Array Model.Name) (recs : List ModuleWire.NameRec) :
    Option (Array Model.Name) :=
  recs.foldlM (init := prior) fun names rec => do
    let nm ← decodeNameRecord names rec
    some (names.push nm)

private theorem decodeNamesFrom_empty (recs : List ModuleWire.NameRec) :
    decodeNamesFrom #[] recs = Model.decodeNameTable recs := by
  unfold Model.decodeNameTable decodeNamesFrom
  congr 1
  funext acc rec
  cases rec <;> simp [decodeNameRecord, Bind.bind, Option.bind_assoc]


private theorem numNameInternForTable {ev ev' : env.Environment} {pre n : U32}
    {part : num_bigint.biguint.BigUint} (hc : ev.compact_name_intern = none)
    (call : ev.num_name pre part = .ok (n, ev')) :
    ∃ buf buf', ev.intern_name_in (.Num pre part) buf true = .ok (n, ev', buf') := by
  unfold env.Environment.num_name env.Environment.num_name_in at call
  obtain ⟨buf, _, call⟩ := bind_eq_ok call
  have evEq : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  simp only [hc, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair, evEq] at call
  obtain ⟨⟨_, _, out⟩, intern, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨buf, out, intern⟩

private theorem nameRecord_packed {s s' : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rows : U32 → Option env.Decl}
    {key : U32} {rec : ModuleWire.NameRec}
    (prior : RepPacked s rows) (keys : NameKeysOK s'.env) (grow : ArenasExtend s s')
    (record : NameRecordAt arows imports s s' key rec) : s'.env.decls = s.env.decls ∧ RepPacked s' rows := by
  cases rec with
  | root =>
    obtain ⟨rfl, rfl⟩ := record
    exact ⟨rfl, prior⟩
  | str pre part =>
    obtain ⟨_, _, _, _, _, _, _, call, rfl⟩ := record
    obtain ⟨_, _, intern⟩ := str_name_intern_local prior.compactNone call
    exact tableNamePacked prior keys grow (by intro eq; cases eq) intern
  | num pre part =>
    obtain ⟨_, _, _, _, _, _, _, _, _, call, rfl⟩ := record
    obtain ⟨_, _, intern⟩ := numNameInternForTable prior.compactNone call
    exact tableNamePacked prior keys grow (by intro eq; cases eq) intern


private theorem NameRowReads.denotes {imports input reader rows keys output tail result}
    (trace : NameRowReads imports input reader rows keys output tail result)
    {acc final : Array Model.Name} {recs : List ModuleWire.NameRec}
    (wire : ModuleWire.readMany keys.length ModuleWire.readName (remainingBytes reader) =
      some (recs, remainingBytes tail))
    (decoded : decodeNamesFrom acc recs = some final)
    (hnames : List.Forall₂ (DenotesName input) rows.names.val acc.toList)
    {decls : U32 → Option env.Decl} (rep : RepPacked input decls) :
    output.env.decls = input.env.decls ∧ RepPacked output decls ∧
    ArenasExtend input output ∧ List.Forall₂ (DenotesName output) result.names.val final.toList := by
  induction trace generalizing acc final recs with
  | nil =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    cases Option.some.inj decoded
    exact ⟨rfl, rep, .refl _, hnames⟩
  | @cons input reader rows entries output tail result tag start appended id after nameRows
      tagAt fields pushed trace ih =>
    obtain ⟨record, hrecord, readRecord⟩ := fields.decoded tagAt
    obtain ⟨records, readTail, _⟩ := trace.decoded
    simp only [ModuleWire.reads] at readRecord readTail
    simp only [List.length_cons, ModuleWire.readMany, Bind.bind, StateT.bind,
      readRecord, readTail, Option.bind_some, Pure.pure, StateT.pure] at wire
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    simp only [decodeNamesFrom, List.foldlM_cons, Bind.bind, Option.bind_assoc] at decoded
    obtain ⟨nm, hdecode, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    simp only [Option.bind_some] at decoded
    obtain ⟨keys', _, grow, new⟩ :=
      nameRecord_consistent hnames rep.keys.keys rep.compactNone hrecord hdecode
    obtain ⟨declsKept, rep'⟩ := nameRecord_packed rep keys' grow hrecord
    have hnext : List.Forall₂ (DenotesName appended) nameRows.val (acc.push nm).toList := by
      rw [Leap.Refinement.Models.vec_push_val pushed, Array.toList_push]
      exact Layered.Check.forall₂_snoc_intro new (hnames.imp (fun _ _ h => h.mono grow))
    obtain ⟨laterKept, repOut, full, den⟩ := ih readTail decoded hnext rep'
    exact ⟨laterKept.trans declsKept, repOut, grow.trans full, den⟩


private theorem LevelRowReads.denotes {imports input reader rows entries output tail result}
    (trace : LevelRowReads imports input reader rows entries output tail result)
    {names : Array Model.Name} {acc final : Array Model.ULevel} {recs : List ModuleWire.LevelRec}
    (wire : ModuleWire.readMany entries.length ModuleWire.readLevel (remainingBytes reader) =
      some (recs, remainingBytes tail))
    (decoded : decodeLevelsFrom names acc recs = some final)
    (hnames : List.Forall₂ (DenotesName input) rows.names.val names.toList)
    (hlevels : List.Forall₂ (DenotesLevel input) rows.levels.val acc.toList)
    {decls : U32 → Option env.Decl} (rep : RepPacked input decls)
    (flags : LocalUniversesOK input.t.u.levels rows) :
    RepPacked output decls ∧ ArenasExtend input output ∧
    List.Forall₂ (DenotesLevel output) result.levels.val final.toList ∧
    LocalUniversesOK output.t.u.levels result := by
  induction trace generalizing acc final recs with
  | nil =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    cases Option.some.inj decoded
    exact ⟨rep, .refl _, hlevels, flags⟩
  | @cons input reader rows entries output tail result tag start node poly after key arena map
      levelRows flagRows tagRead fields intern levelPush flagPush trace ih =>
    obtain ⟨record, hrecord, readRecord⟩ := fields.decoded tagRead
    obtain ⟨records, readTail, _⟩ := trace.decoded
    simp only [ModuleWire.reads] at readRecord readTail
    simp only [List.length_cons, ModuleWire.readMany, Bind.bind, StateT.bind,
      readRecord, readTail, Option.bind_some, Pure.pure, StateT.pure] at wire
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    simp only [decodeLevelsFrom, List.foldlM_cons, Bind.bind, Option.bind_assoc] at decoded
    obtain ⟨l, hdecode, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    simp only [Option.bind_some] at decoded
    have wf := rep.terms.phys.levels
    obtain ⟨wf', grow, cell⟩ := intern_spec wf intern
    let s' : parse.Input := { input with t := { input.t with u := ⟨arena, map⟩ } }
    have ext : ArenasExtend input s' := levelArenaStep wf wf' grow
    have names' := hnames.imp (fun _ _ h => h.mono ext)
    have levels' := hlevels.imp (fun _ _ h => h.mono ext)
    have flags' : LocalUniversesOK s'.t.u.levels rows :=
      ⟨flags.1, fun _ _ _ a b => (flags.2 _ _ _ a b).mono grow wf wf'⟩
    obtain ⟨new, justified⟩ := levelRecord_consistent names' levels' flags' wf' hrecord hdecode cell
    have hnext : List.Forall₂ (DenotesLevel s') levelRows.val (acc.push l).toList := by
      rw [Leap.Refinement.Models.vec_push_val levelPush, Array.toList_push]
      exact Layered.Check.forall₂_snoc_intro new levels'
    have live : UnivNamesIn (arenaLen input.env.names) node := by
      cases node
      case Param p =>
        cases new with
        | zero h => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | succ h _ => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | max h _ _ => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | imax h _ _ => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | param h nd =>
          rw [cell] at h
          cases Option.some.inj h
          exact denotedNameIn rep.keys.keys nd
      all_goals trivial
    have rep' : RepPacked s' decls := tableLevelPacked (u := ⟨arena, map⟩) rep live intern
    obtain ⟨repOut, full, den, flagsFinal⟩ :=
      ih readTail decoded names' hnext rep'
        (flags'.append (Leap.Refinement.Models.vec_push_val levelPush)
          (Leap.Refinement.Models.vec_push_val flagPush) justified)
    exact ⟨repOut, ext.trans full, den, flagsFinal⟩


private theorem NameRowReads.tableFrame {imports input reader rows keys output tail result}
    (walk : NameRowReads imports input reader rows keys output tail result) :
    output.views = input.views ∧ output.root = input.root ∧
    result.declarations = rows.declarations ∧ result.terms = rows.terms := by
  induction walk with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ fields _ _ ih => cases fields <;> exact ih

private theorem LevelRowReads.tableFrame {imports input reader rows keys output tail result}
    (walk : LevelRowReads imports input reader rows keys output tail result) :
    output.env = input.env ∧ output.views = input.views ∧ output.root = input.root ∧
    result.names = rows.names ∧ result.declarations = rows.declarations ∧ result.terms = rows.terms := by
  induction walk with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih


/-- Reader helper R3 (`tables_read`, `arena.read_tables`, `artifact/arena.rs:444-508`): on fresh
empty `arows` tables over a writer-shaped wire prefix (`decodeNameTable = some decNames` and
`decodeLevelTable = some decLevels`, which pin all table references to `SELF_SLOT`), consumes the
name and level tables from `rd` and interns them into `s`, preserving `ArenasExtend` and
`RepPacked` with in-bounds handles denoting `decNames` and `decLevels`. -/
theorem import_read_tables_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {nRecs : List ModuleWire.NameRec} {lRecs : List ModuleWire.LevelRec}
    {rest : List UInt8}
    {decNames : Array Model.Name} {decLevels : Array Model.ULevel}
    (hp : RepPacked s rows)
    (hempty : arows.names.val = [] ∧ arows.levels.val = [] ∧ arows.level_parameters.val = [])
    (hwire : (do
      let (ns, rest₁) ← ModuleWire.readVec 1 ModuleWire.readName (bytesOfU8List rd.remaining.val)
      let (ls, rest₂) ← ModuleWire.readVec 1 ModuleWire.readLevel rest₁
      pure ((ns, ls), rest₂)) = some ((nRecs, lRecs), rest))
    (hdecN : Model.decodeNameTable nRecs = some decNames)
    (hdecL : Model.decodeLevelTable decNames lRecs = some decLevels)
    (hcall : parse.artifact.arena.read_tables s rd imported arows = .ok (.Ok (), s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    (∀ k : Model.KM, RepViews s k rows → RepViews s' k rows) ∧
    s'.views = s.views ∧
    arows'.declarations = arows.declarations ∧ arows'.terms = arows.terms ∧
    bytesOfU8List rd'.remaining.val = rest ∧
    List.Forall₂ (DenotesName s') arows'.names.val decNames.toList ∧
    List.Forall₂ (DenotesLevel s') arows'.levels.val decLevels.toList ∧
    (∀ h ∈ arows'.names.val, h.val < arenaLen s'.env.names) ∧
    (∀ h ∈ arows'.levels.val, h.val < arenaLen s'.t.u.levels) ∧
    Layered.Check.ModuleCodec.LocalUniversesOK s'.t.u.levels arows' := by
  obtain ⟨nc, nameStart, ids, namedInput, middle, namedRows, lc, levelStart, entries, countN,
    lenN, nameRead, countL, lenL, levelRead⟩ := read_tables_rows hcall
  obtain ⟨ns, nameWire, _⟩ := nameRead.decoded
  obtain ⟨ls, levelWire, _⟩ := levelRead.decoded
  have nCount := reader_count_fields (by decide : 0 < (1#usize).val) countN
  have lCount := reader_count_fields (by decide : 0 < (1#usize).val) countL
  change ModuleWire.readCount 1 (bytesOfU8List rd.remaining.val) =
    some (nc.val, remainingBytes nameStart) at nCount
  change ModuleWire.readCount 1 (remainingBytes middle) =
    some (lc.val, remainingBytes levelStart) at lCount
  simp only [ModuleWire.reads, lenN] at nameWire
  simp only [ModuleWire.reads, lenL] at levelWire
  simp only [ModuleWire.readVec, Bind.bind, StateT.bind, Option.bind_some, Pure.pure, nCount,
    nameWire, lCount, levelWire] at hwire
  obtain ⟨hTables, tail⟩ := Prod.mk.inj (Option.some.inj hwire)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hTables
  have preNames : List.Forall₂ (DenotesName s) arows.names.val (#[] : Array Model.Name).toList := by
    rw [hempty.1]
    exact .nil
  obtain ⟨kept, hpNamed, growNames, denNames⟩ := NameRowReads.denotes nameRead
    (by simpa only [lenN] using nameWire) (by rwa [decodeNamesFrom_empty]) preNames hp
  obtain ⟨_, levelsSame, flagsSame⟩ := nameRead.level_frame
  have emptyLevels : namedRows.levels.val = [] := by simpa only [levelsSame] using hempty.2.1
  have emptyFlags : namedRows.level_parameters.val = [] := by simpa only [flagsSame] using hempty.2.2
  have nilFlags : LocalUniversesOK namedInput.t.u.levels namedRows := by
    refine ⟨by simp only [emptyLevels, emptyFlags, List.length_nil], ?_⟩
    intro i key flag found
    simp [emptyLevels] at found
  have hdecL' : decodeLevelsFrom decNames #[] ls = some decLevels := by
    rw [decodeLevelsFrom_step]
    exact hdecL
  obtain ⟨hp', growLevels, denLevels, flags⟩ := LevelRowReads.denotes levelRead
    (by simpa only [lenL] using levelWire) hdecL' denNames
    (by simp [emptyLevels]) hpNamed nilFlags
  obtain ⟨nameView, nameRoot, nameDecls, nameTerms⟩ := NameRowReads.tableFrame nameRead
  obtain ⟨levelEnv, levelView, levelRoot, levelNames, levelDecls, levelTerms⟩ := LevelRowReads.tableFrame levelRead
  have grow := growNames.trans growLevels
  have sameViews := levelView.trans nameView
  have outNames : List.Forall₂ (DenotesName s') arows'.names.val decNames.toList := by
    rw [levelNames]
    exact denNames.imp (fun _ _ h => h.mono growLevels)
  refine ⟨grow, hp', ?_, sameViews, levelDecls.trans nameDecls, levelTerms.trans nameTerms,
    tail, outNames, denLevels, forall₂_left (fun _ _ h => denotedNameIn hp'.keys.keys h) outNames,
    forall₂_left ?_ denLevels, flags⟩
  · intro k hv
    exact hv.tables_grow grow sameViews (levelRoot.trans nameRoot) (by rw [levelEnv, kept])
      hp.envRows.names
      (arenaLen_le_of_extends hp.keys.keys.tables.1 hp'.keys.keys.tables.1 grow.2.2.2.2.1)
      (arenaLen_le_of_extends hp.terms.phys.levels.mem hp'.terms.phys.levels.mem grow.2.2.2.1)
  · intro h lv den
    cases den <;> exact hp'.terms.phys.levels.mem.some_lt ‹_›

end

/-- The tag consumed by Group.read for each wire directory group. -/
def directoryGroup : ModuleWire.BlockGroup → parse.artifact.decls.Group
  | .single => .Single
  | .inductive => .Inductive
  | .unsafe => .Unsafe
  | .partial => .Partial
  | .bootstrapInductive => .BootstrapInductive

/-- Block addresses pair the wire digest with a zero-based index local to that block. -/
def BlockAddressesAt (addresses : List (Array Std.U8 32#usize × U32)) (off : Nat)
    (blk : ModuleWire.DirBlock) : Prop :=
  ∀ j < blk.members.length, ∃ hash i, addresses[off + j]? = some (hash, i) ∧
    digestOfArray hash = blk.digest ∧ i.val = j

/-- The entries appended by one successful directory read. Display rows use the same local
name table and imported tables as the physical reader. -/
def DirectoryBlockAt (dir : parse.artifact.decls.Directory) (groupIdx off blockNo : Nat)
    (arows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (blk : ModuleWire.DirBlock) : Prop :=
  dir.groups.val[groupIdx]? = some (directoryGroup blk.group) ∧
  BlockAddressesAt dir.addresses.val off blk ∧
  ∀ j dm, blk.members[j]? = some dm →
    ∃ (wr : parse.artifact.wire.Row) (h b : U32) (a : Usize),
      wr.slot.val = dm.display.slot.toNat ∧ wr.index.val = dm.display.index.toNat ∧
      parse.artifact.arena.resolve wr arows imported .Names = .ok (.Ok h) ∧
      dir.display.val[off + j]? = some h ∧ dir.generated.val[off + j]? = some dm.parent.isSome ∧
      dir.blocks.val[off + j]? = some b ∧ b.val = blockNo ∧
      dir.arities.val[off + j]? = some a ∧ a.val = dm.arity

/-- Reader helper R4b (`Directory.read_block`, `artifact/decls.rs:299-362`): consumes one
`ModuleWire.readDirBlock` from `rd`, appending one group/size entry to `dir` and
`blk.members.length` fresh, duplicate-free, in-bounds handles to `arows.declarations` (extending
the existing prefix), preserving `ArenasExtend` and `RepPacked`. -/
theorem import_directory_read_block_sim {dir dir' : parse.artifact.decls.Directory}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {res res' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {blkIdx : U32} {prov : parse.artifact.manifest.Provenance}
    (hp : RepPacked s rows)
    (hdirAlign : dir.display.val.length = arows.declarations.val.length ∧
      dir.generated.val.length = arows.declarations.val.length ∧
      dir.blocks.val.length = arows.declarations.val.length ∧
      dir.arities.val.length = arows.declarations.val.length ∧
      dir.addresses.val.length = arows.declarations.val.length)
    (hlocal : ∀ n h, lookupModU32 s.views.«local» n = .ok (some h) →
      n.val < arenaLen s.env.names ∧ h.val < arenaLen s.env.names ∧
      ∀ dn, DenotesName s n dn → ∃ hn, DenotesName s h hn ∧ ViewNamePlacement dn hn)
    (hminted : ∀ c disp, lookupModU32 s.views.minted c = .ok (some disp) →
      c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
      ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn)
    (hcall : parse.artifact.decls.Directory.read_block dir s rd imported arows res blkIdx prov =
      .ok (.Ok (), dir', s', rd', arows', res')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    ∃ blk : ModuleWire.DirBlock,
      ModuleWire.readDirBlock (wireProvenanceOfRaw prov) (bytesOfU8List rd.remaining.val) =
        some (blk, bytesOfU8List rd'.remaining.val) ∧
      DirectoryBlockAt dir' dir.groups.val.length arows.declarations.val.length blkIdx.val arows imported blk ∧
      dir'.groups.val.take dir.groups.val.length = dir.groups.val ∧
      dir'.groups.val.length = dir.groups.val.length + 1 ∧
      dir'.sizes.val.take dir.sizes.val.length = dir.sizes.val ∧
      dir'.sizes.val.length = dir.sizes.val.length + 1 ∧
      (∃ sz, dir'.sizes.val.getLast? = some sz ∧ sz.val = blk.members.length) ∧
      dir'.addresses.val.take dir.addresses.val.length = dir.addresses.val ∧
      dir'.addresses.val.length = dir.addresses.val.length + blk.members.length ∧
      dir'.display.val.take dir.display.val.length = dir.display.val ∧
      dir'.display.val.length = dir.display.val.length + blk.members.length ∧
      dir'.generated.val.take dir.generated.val.length = dir.generated.val ∧
      dir'.generated.val.length = dir.generated.val.length + blk.members.length ∧
      dir'.blocks.val.take dir.blocks.val.length = dir.blocks.val ∧
      dir'.blocks.val.length = dir.blocks.val.length + blk.members.length ∧
      dir'.arities.val.take dir.arities.val.length = dir.arities.val ∧
      dir'.arities.val.length = dir.arities.val.length + blk.members.length ∧
      arows'.declarations.val.take arows.declarations.val.length = arows.declarations.val ∧
      arows'.declarations.val.length = arows.declarations.val.length + blk.members.length ∧
      (arows'.declarations.val.drop arows.declarations.val.length).Nodup ∧
      (∀ h ∈ arows'.declarations.val.drop arows.declarations.val.length,
        h.val < arenaLen s'.env.names ∧ rows h = none) ∧
      arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
      arows'.level_parameters = arows.level_parameters ∧ arows'.terms = arows.terms ∧
      (∀ n h, lookupModU32 s'.views.«local» n = .ok (some h) →
        n.val < arenaLen s'.env.names ∧ h.val < arenaLen s'.env.names ∧
        ∀ dn, DenotesName s' n dn → ∃ hn, DenotesName s' h hn ∧ ViewNamePlacement dn hn) ∧
      (∀ c disp, lookupModU32 s'.views.minted c = .ok (some disp) →
        c.val < arenaLen s'.env.names ∧ disp.val < arenaLen s'.env.names ∧
        ∃ cn dn, DenotesName s' c cn ∧ DenotesName s' disp dn ∧ ViewNamePlacement dn cn) ∧
      (∀ h, Layered.Check.SetMem res' h ↔ Layered.Check.SetMem res h ∨
        h ∈ arows'.declarations.val.drop arows.declarations.val.length) ∧
      (∀ h ∈ arows'.declarations.val.drop arows.declarations.val.length,
        ¬ Layered.Check.SetMem res h) ∧
      (∀ (decNames : Array Model.Name),
        List.Forall₂ (DenotesName s) arows.names.val decNames.toList →
        (∀ dm ∈ blk.members, (Model.lookupSelf decNames dm.display).isSome) →
        let off := arows.declarations.val.length
        ∀ (j : Nat) (dm : ModuleWire.DirMember) (disp : Model.Name),
          blk.members[j]? = some dm →
          Model.lookupSelf decNames dm.display = some disp →
          ∃ h actual,
            arows'.declarations.val[off + j]? = some h ∧
            DenotesName s' h actual ∧
            ViewNamePlacement disp actual ∧
            (∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn actual) ∧
            ((disp ∈ Model.fixedNames → actual = disp) ∧
             (disp ∉ Model.fixedNames → actual ∉ Model.fixedNames)) ∧
            ∀ p, dm.parent = some p →
              p < j ∧
              ∃ (pm : ModuleWire.DirMember) (pdisp pactual : Model.Name) (ph : U32) (suffix : String),
                blk.members[p]? = some pm ∧
                Model.lookupSelf decNames pm.display = some pdisp ∧
                arows'.declarations.val[off + p]? = some ph ∧
                DenotesName s' ph pactual ∧
                disp = .str pdisp suffix ∧
                actual = .str pactual suffix) := by
  sorry

/-- Reader helper R4 (`directory_read`, `decls.read_directory`, `artifact/decls.rs:265-296`):
on empty `arows.declarations`, consumes `ModuleWire.readVec 37 (ModuleWire.readDirBlock tag)` from
`rd`, populating `dir` (`groups`/`sizes`/`addresses` matching `dirBlocks`) and allocating fresh,
duplicate-free, in-bounds declaration handles in `arows'.declarations` whose denoted names `ν`
satisfy `FixedPreserving`, `RecSuffixPreserving`, and non-copy of `fixedNames` whenever all
directory display references resolve in `decNames` (`SELF_SLOT`). -/
theorem import_read_directory_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {k₀ k : Model.KM} {M : Model.ModuleArg}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows} {prov : parse.artifact.manifest.Provenance}
    {dir : parse.artifact.decls.Directory} {decNames : Array Model.Name}
    (hp : RepPacked s rows) (hviews : RepViews s k rows) (hinv : OpenImportInv k₀ k M)
    (hempty : arows.declarations.val = [])
    (hnames : List.Forall₂ (DenotesName s) arows.names.val decNames.toList)
    (hcall : parse.artifact.decls.read_directory s rd imported arows prov =
      .ok (.Ok dir, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.terms = arows.terms ∧
    ∃ dirBlocks : List ModuleWire.DirBlock,
      ModuleWire.readVec 37 (ModuleWire.readDirBlock (wireProvenanceOfRaw prov))
        (bytesOfU8List rd.remaining.val) =
        some (dirBlocks, bytesOfU8List rd'.remaining.val) ∧
      (∀ b blk, dirBlocks[b]? = some blk →
        DirectoryBlockAt dir b ((dirBlocks.take b).map (·.members.length)).sum (b + 1)
          arows imported blk) ∧
      dir.display.val.length = arows'.declarations.val.length ∧
      dir.generated.val.length = arows'.declarations.val.length ∧
      dir.blocks.val.length = arows'.declarations.val.length ∧
      dir.arities.val.length = arows'.declarations.val.length ∧
      dir.groups.val.length = dirBlocks.length ∧
      dir.sizes.val.length = dirBlocks.length ∧
      List.Forall₂ (fun sz blk => sz.val = blk.members.length) dir.sizes.val dirBlocks ∧
      dir.addresses.val.length = arows'.declarations.val.length ∧
      arows'.declarations.val.length = (dirBlocks.map (·.members.length)).sum ∧
      arows'.declarations.val.Nodup ∧
      (∀ h ∈ arows'.declarations.val, h.val < arenaLen s'.env.names ∧ rows h = none) ∧
      ∃ ν : Nat → Model.Name,
        (∀ i h, arows'.declarations.val[i]? = some h → DenotesName s' h (ν i)) ∧
        (∀ i j, i < arows'.declarations.val.length → j < arows'.declarations.val.length →
          ν i = ν j → i = j) ∧
        (∀ i, i < arows'.declarations.val.length →
          ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn (ν i)) ∧
        ((∀ blk ∈ dirBlocks, ∀ dm ∈ blk.members, (Model.lookupSelf decNames dm.display).isSome) →
          ∀ (bIdx : Nat) (blk : ModuleWire.DirBlock), dirBlocks[bIdx]? = some blk →
            let off := ((dirBlocks.take bIdx).map (·.members.length)).sum
            ∀ (j : Nat) (dm : ModuleWire.DirMember) (disp : Model.Name),
              blk.members[j]? = some dm →
              Model.lookupSelf decNames dm.display = some disp →
              ((disp ∈ Model.fixedNames → ν (off + j) = disp) ∧
               (disp ∉ Model.fixedNames → ν (off + j) ∉ Model.fixedNames)) ∧
              ∀ p, dm.parent = some p →
                p < j ∧
                ∃ (pm : ModuleWire.DirMember) (pdisp : Model.Name) (suffix : String),
                  blk.members[p]? = some pm ∧
                  Model.lookupSelf decNames pm.display = some pdisp ∧
                  disp = .str pdisp suffix ∧
                  ν (off + j) = .str (ν (off + p)) suffix) := by
  sorry

/-- Reader helper R5 (`terms_read`, `arena.read_terms`, `artifact/arena.rs:552-645`): on empty
`arows.terms` over a writer-shaped wire table (`decodeTermTable decLevels tRecs = some decTerms`,
pinning level and child references to `SELF_SLOT`), consumes `ModuleWire.readVec 1 readTerm` from
`rd` and builds `arows'.terms` with in-bounds handles denoting `decTerms` instantiated at
`(ν, deps)`, preserving `ArenasExtend` and `RepPacked`. -/
theorem import_read_terms_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {declBlocks : Slice U32} {declArities : Slice Usize}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs}
    {tRecs : List ModuleWire.TermRec} {rest : List UInt8}
    {decLevels : Array Model.ULevel} {decTerms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hp : RepPacked s rows)
    (hempty : arows.terms.val = [])
    (hlevels : List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList)
    (hlocU : Layered.Check.ModuleCodec.LocalUniversesOK s.t.u.levels arows)
    (hdecls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (hwire : ModuleWire.readVec 1 ModuleWire.readTerm (bytesOfU8List rd.remaining.val) =
      some (tRecs, rest))
    (hdecT : Model.decodeTermTable decLevels tRecs = some decTerms)
    (hcall : parse.artifact.arena.read_terms s rd imported arows declBlocks declArities =
      .ok (.Ok needs, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
    bytesOfU8List rd'.remaining.val = rest ∧
    List.Forall₂ (fun h st => DenotesTerm s' h (st.inst ν deps))
      arows'.terms.val decTerms.toList ∧
    ∀ h ∈ arows'.terms.val, h.val < termLen s'.t.scope := by
  sorry

/-- Reader helper R6 (`links_valid`, `decls.validate_inductive_links`, `artifact/decls.rs:767-884`):
on duplicate-free block declarations, read-only verification that every member is an inductive
former, constructor, or recursor, every constructor matches a former in `decls` with the same
`params` and appears in its `ctors`, and every recursor targets a former in `decls` or visible via
`parse.views.Input.get_dependency` (supporting nested inductives). -/
theorem import_validate_inductive_links_sim {s : parse.Input} {decls : Slice env.Decl}
    (hnodup : (decls.val.map (·.«name»)).Nodup)
    (hcall : parse.artifact.decls.validate_inductive_links s decls = .ok (.Ok ())) :
    ∀ d ∈ decls.val,
      match d.kind with
      | .Inductive _ _ _ _ _ _ _ _ _ => True
      | .Constructor ind params _ =>
          ∃ f ∈ decls.val, f.«name» = ind ∧
            ∃ ni ctors rec refl nst all r i,
              f.kind = .Inductive params ni ctors rec refl nst all r i ∧
              d.«name» ∈ ctors.val
      | .Recursor _ _ _ _ _ _ ind =>
          (∃ f ∈ decls.val, f.«name» = ind ∧
            ∃ np ni ctors rec refl nst all r i,
              f.kind = .Inductive np ni ctors rec refl nst all r i) ∨
          (∃ f, parse.views.Input.get_dependency s ind = .ok (.Ok f) ∧
            ∃ np ni ctors rec refl nst all r i,
              f.kind = .Inductive np ni ctors rec refl nst all r i)
      | _ => False := by
  sorry

/-- Reader helper R7a (`BlockReader.declaration`, `artifact/decls.rs:435-555`): over a writer-shaped
payload (`decodeRow decNames decLevels decTerms dm pl = some sr`) with denoted and in-bounds rows
and imported declarations (`hdeps`), consumes `pl` from `rd` without mutating `s`, producing `d`
with `DeclHandlesIn s.t d` whose denotation matches `sr.inst ν deps idx.val`. -/
theorem import_block_reader_declaration_sim {br : parse.artifact.decls.BlockReader}
    {s : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {idx : Usize} {d : env.Decl}
    {decNames : Array Model.Name} {decLevels : Array Model.ULevel} {decTerms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {dm : ModuleWire.DirMember} {pl : ModuleWire.PayloadRec} {rest : List UInt8}
    {sr : Model.SRow}
    (hp : RepPacked s rows)
    (hnames : List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList)
    (hlevels : List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList)
    (hterms : List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
      br.rows.terms.val decTerms.toList)
    (hdecls : ∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (hbounds : (∀ h ∈ br.rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ br.rows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hwire : ModuleWire.readPayload (bytesOfU8List rd.remaining.val) = some (pl, rest))
    (hdec : Model.decodeRow decNames decLevels decTerms dm pl = some sr)
    (hcall : parse.artifact.decls.BlockReader.declaration br s rd grp idx = .ok (.Ok d, rd')) :
    bytesOfU8List rd'.remaining.val = rest ∧
    DeclHandlesIn s.t d ∧
    DenotesRow s d (sr.inst ν deps idx.val) := by
  sorry

/-- Reader helper R7 (`BlockReader.read_block`, `artifact/decls.rs:640-760`): with in-bounds handle
tables (`hbounds`), consumes `size.val` `ModuleWire.readPayload` records from `rd`, runs
`mutual_definitions` recheck on `Group.Partial` when `has_partial_axioms`,
`validate_inductive_links` on `Group.Inductive`, and `quotient::check_replayed` on `Group.Single`
`.Quot`, installs those `size.val` rows into `rows'` (leaving existing rows unchanged), and
registers them in `s'.views`. -/
theorem import_read_block_sim {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ br.rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ br.rows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hcall : parse.artifact.decls.BlockReader.read_block br s rd grp size start =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ ∃ j < size.val, br.rows.declarations.val[start.val + j]? = some h) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany size.val ModuleWire.readPayload (bytesOfU8List rd.remaining.val) =
            some (pls, bytesOfU8List rd'.remaining.val) ∧
          (∀ j < size.val, ∃ h d,
            br.rows.declarations.val[start.val + j]? = some h ∧ rows' h = some d) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              br.rows.terms.val decTerms.toList →
            (∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              br.imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (j : Nat) dm pl sr, j < size.val → pls[j]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, br.rows.declarations.val[start.val + j]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps (start.val + j)))) := by
  sorry

/-- Reader helper R8 (`blocks_read`, `decls.read_blocks`, `artifact/decls.rs:610-638`): with
in-bounds handle tables (`hbounds`) and directory group/size alignment (`hdirLen`), chains
`import_read_block_sim` over every block in `dir`, preserving `RepPacked` on both `Ok` and `Err`,
and on `Ok` consuming all `(dir.sizes.val.map (·.val)).sum` `ModuleWire.readPayload` records from
`rd` and installing every declaration of `arows.declarations` with its decoded `DenotesRow`. -/
theorem import_read_blocks_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ arows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ arows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hdirLen : dir.groups.val.length = dir.sizes.val.length ∧
      (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length)
    (hcall : parse.artifact.decls.read_blocks s rd imported arows dir needs =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany ((dir.sizes.val.map (·.val)).sum) ModuleWire.readPayload
            (bytesOfU8List rd.remaining.val) =
            some (pls, bytesOfU8List rd'.remaining.val) ∧
          (∀ h ∈ arows.declarations.val, (rows' h).isSome) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) arows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              arows.terms.val decTerms.toList →
            (∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (i : Nat) dm pl sr, i < arows.declarations.val.length → pls[i]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, arows.declarations.val[i]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps i))) := by
  sorry

/-! ### Top-level artifact import chain (R9, R9a, R9b, R, full `import_module_artifact_sim`) -/

/-- Reader helper R9 (`parse.artifact.replay`, `artifact/mod.rs:503-537`): semantic decoder on `.Ok`
for the post-manifest wire suffix of a writer-shaped section `σ` inside an open module view for `M`
(taking `OpenImportInv k₀ k M` established by `import_open_module_artifact_sim`, valid on both
session and root importers): establishes `RefsInstalled`, `Realized`, non-copy of `fixedNames`,
exact row denotations (`DenotesRow`) and converse row-origin frame for every installed row of `new`,
and declaration/address alignment for `register_installed`. -/
theorem import_replay_sim {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {arows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {σ : Model.ASection} {manifestPrefix : List UInt8}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (henc : Model.Encodes σ (manifestPrefix ++ bytesOfU8List rd.remaining.val))
    (hpre : ∃ hd,
      ModuleWire.readManifestPrefix (manifestPrefix ++ bytesOfU8List rd.remaining.val) =
        some (hd, bytesOfU8List rd.remaining.val) ∧
      hd.name = M.name ∧ hd.toolchain = M.toolchain ∧
      List.Forall₂
        (fun imp pair =>
          ∃ art, k.artifactOf imp.1 = some art ∧
            art.name = pair.1 ∧ art.hash = pair.2 ∧ art.hash = imp.2 ∧
            art.toolchain = M.toolchain)
        M.imports hd.direct)
    (hprov : provenanceOfRaw prov = σ.provenance)
    (hcall : parse.artifact.replay s rd rawMod prov = .ok (.Ok (arows, addrs), s')) :
    ArenasExtend s s' ∧
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (rows' : U32 → Option env.Decl),
      RepPacked s' rows' ∧
      (∀ h raw, g.rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw → g.rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      Model.RefsInstalled k M σ ∧ Model.Realized k M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      (∀ e ∈ new, ∀ r ∈ e.rows,
        ∃ h d, DenotesName s' h r.name ∧ rows' h = some d ∧ DenotesRow s' d r) ∧
      arows.declarations.val.length = (new.flatMap (·.wireRows)).length ∧
      (∃ recs, ModuleWire.decodeSection (manifestPrefix ++ bytesOfU8List rd.remaining.val) = some recs ∧
        ∀ b blk, recs.directory[b]? = some blk →
          BlockAddressesAt addrs.val ((recs.directory.take b).map (·.members.length)).sum blk) ∧
      addrs.val.length = arows.declarations.val.length ∧
      (∀ i h, arows.declarations.val[i]? = some h →
        DenotesName s' h (ν i) ∧ (rows' h).isSome) := by
  sorry

/-- Wire-independent failure frame for `parse.artifact.replay` (arbitrary bytes, no `Encodes`
premise): on `.Err`, preserves `ArenasExtend`, the open checkpoint transaction, the untouched
native-module registry (`native_modules`, `native_indices`), physical `RepPacked`, saved
checkpoint marks (`RepMarksM`), and `RepCachesFailed`, without requiring full `RepM` on
uncertified partially installed rows. -/
theorem import_replay_err_frame {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {err : error_ast.Error error.Diagnostic}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (hname : strToUTF8? rawMod.«name» = some M.name)
    (htool : digestOfArray rawMod.toolchain = M.toolchain)
    (hcall : parse.artifact.replay s rd rawMod prov = .ok (.Err err, s')) :
    ArenasExtend s s' ∧
    s'.transaction = s.transaction ∧
    s'.views.native_modules = s.views.native_modules ∧
    s'.views.native_indices = s.views.native_indices ∧
    ∃ rows',
      RepPacked s' rows' ∧
      RepMarksM s' k { g with rows := rows' } ctr ∧
      RepCachesFailed s' := by
  sorry

/-- Wire-independent open → failed replay → rollback recovery (`artifact/mod.rs:344-354`, arbitrary
bytes, both session and root importers): anchored directly to a represented pre-open state
`RepM s₀ k₀ g₀ ctr` with `Model.KM.Inv k₀`, opening the paired `(publication, module)` checkpoints
via `openModuleArtifactDraw`, failing in `parse.artifact.replay` on arbitrary wire bytes, and
invoking `rollback_module_artifact` always succeeds (`r = .Ok ()`), preserves all arenas of `s₀`
(`ArenasExtend s₀ s'`), and restores unpoisoned `RepM s' k₀.flushed g₀ ctr'` (with `ctr ≤ ctr'`). -/
theorem import_open_replay_err_rollback_sim {draw₁ draw₂ : Option U64}
    {s₀ sOpen sErr s' : parse.Input} {k₀ : Model.KM} {g₀ : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rd : parse.artifact.wire.Reader} {prov : parse.artifact.manifest.Provenance}
    {err : error_ast.Error error.Diagnostic}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s₀ k₀ g₀ ctr) (hinv : Model.KM.Inv k₀)
    (hwork : FlushWorkerContracts s₀ k₀.toK g₀)
    (hmod : DenotesModuleArg s₀ rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k₀.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hopen : openModuleArtifactDraw draw₁ draw₂ s₀ rawMod imports = .ok (.Ok mcp, sOpen))
    (hreplay : parse.artifact.replay sOpen rd rawMod prov = .ok (.Err err, sErr))
    (hrb : parse.artifact.Input.rollback_module_artifact sErr mcp = .ok (r, s')) :
    ∃ ctr',
      ctr ≤ ctr' ∧
      draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
      ctr' = mcp.module.owner.val ∧
      k₀.toK.FlushOK ∧
      r = .Ok () ∧
      ArenasExtend s₀ s' ∧
      RepM s' k₀.flushed g₀ ctr' := by
  sorry

/-- Reader helper R9a (`openModuleArtifactDraw`): flushes pending jobs (via `hwork`), verifies
`k.nativeNameOf M.index = some M.name` and `k.artifactOf M.index = none`, opens the paired
`(publication, module)` checkpoints at `(draw₁, draw₂)`, and enters `M`'s module view
inside `importHashedArtifactDraw` (for both session and root importers), preserving `ArenasExtend`
and establishing `OpenImportInv k k' M` and `RepM` on `.Ok mcp` or `RepM`/`RepMFailed` on `.Err`. -/
theorem import_open_module_artifact_sim {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : openModuleArtifactDraw draw₁ draw₂ s rawMod imports = .ok (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        draw₁ = some mcp.publication.owner ∧ draw₂ = some mcp.module.owner ∧
        ctr' = mcp.module.owner.val ∧
        OpenImportInv k k' M ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ smOut.rowsC = g.rows) ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  sorry

/-- Reader helper R9b (`importHashedArtifactDraw`): verifies the section hash via `hasher`, reads
the manifest, calls `openModuleArtifactDraw` (using `hwork` and fresh `(draw₁, draw₂)`), `replay`,
and `commit_artifact_checkpoint` (rolling back cleanly via `rollback_module_artifact` on error),
establishing `RefsInstalled`, `Realized`, and `RepM` at the post-import state. -/
theorem import_hashed_artifact_sim {H : Type} {inst : parse.artifact.SectionHasher H}
    {blake3 : List UInt8 → Model.Digest}
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize} {hasher : H}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hhashFn : ∀ bs h, inst.hash hasher bs = .ok h →
      digestOfArray h = blake3 (bytesOfU8List bs.val))
    (hhash : blake3 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : importHashedArtifactDraw inst draw₁ draw₂ s rawMod rawBytes rawHash hasher =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧ k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧ Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      RepM s'
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
        g' ctr := by
  sorry

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2): instantiates
`import_hashed_artifact_sim` with the extracted BLAKE3 section hasher `blake3M6`. -/
theorem import_realizes
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hwork : FlushWorkerContracts s k.toK g)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash =
      .ok (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧
      k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧
      Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      RepM s'
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts }
        g' ctr := by
  sorry

/-- Full `importModuleArtifactDraw` simulation combining `import_realizes` (R) with the DAG writer's
certified `SectionOf kW MW σ` and `Model.Module.ImportSound` (`deps_correspond` +
`renaming_of_partial` + `import_entries_valid`) to step `KM.Step.importModule` on `.Ok` (producing
the renaming `φ` and preserving `QuotEqNameM6`), while covering `.Err` on arbitrary inputs
(including poisoned `k.failed = true`, bad bytes, hash mismatches, or uncertified sections) with
no writer-certification premise. -/
theorem import_module_artifact_sim
    {draw₁ draw₂ : Option U64}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    {secOfHash : Model.Digest → Option Model.ASection}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hwork : k.failed = false → FlushWorkerContracts s k.toK g)
    (hcertR : Model.ArtifactsCertified secOfHash k)
    (hmod : DenotesModuleArg s rawMod M)
    (hdraws : (∀ o₁, draw₁ = some o₁ → ctr < o₁.val) ∧
      (∀ o₁ o₂, draw₁ = some o₁ → draw₂ = some o₂ → o₁.val < o₂.val))
    (hcall : importModuleArtifactDraw draw₁ draw₂ s rawMod rawBytes rawHash = .ok (r, s')) :
    (∀ prov (kW : Model.KM) (MW : Model.ModuleArg) (σ : Model.ASection),
      r = .Ok prov →
      Model.KM.Inv kW → kW.isRoot = false → QuotEqNameM6 kW → Model.ArtifactsCertified secOfHash kW →
      (∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true) →
      (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) →
      Model.SectionOf kW MW σ →
      blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash →
      Model.Encodes σ (bytesOfU8List rawBytes.val) →
      secOfHash (digestOfArray rawHash) = some σ →
      ∃ (φ : Model.Renaming) (k' : Model.KM) (g' : RepGhost),
        let new := (kW.entries.filter (·.owner == some MW.index)).map
          (Model.MEntry.renameForImport φ M.index)
        k' = { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .ok k' ∧
        RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ (k' : Model.KM) (g' : RepGhost),
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .err k' ∧
        if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  sorry

end Layered.Stateful
