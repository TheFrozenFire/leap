import Layered.Stateful.Module
import Layered.Check.ModuleTableDecode
import Layered.Check.ModuleDirectory
import Layered.Check.ModulePayloadReads
import Layered.Check.Unwind
import Layered.Terms.Hints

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

namespace ImportManifestRefsProof
set_option maxRecDepth 8000
open Leap.Refinement.Fixpoint
open Layered.Check.ModuleCodec
open Leap.EndStatement (arenaLen lookupDeclInMap)
open Leap.Refinement.Models (vec_push_val vec_index_val slice_index_val usize_wrapping_succ_val)
attribute [local instance] Classical.propDecidable

/-! ### Generic list helpers -/

/-- Pointwise relation on two images of one list. -/
theorem forall2_map_map {α β γ : Type} {R : β → γ → Prop} {l : List α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ l, R (f x) (g x)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    refine List.Forall₂.cons (h a (by simp)) (ih ?_)
    intro x hx
    exact h x (by simp [hx])

/-- In a list whose second components are pairwise distinct, the second component determines the
entry. -/
theorem nodup_snd_inj {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.snd).Nodup →
      ∀ {p q : α × β}, p ∈ l → q ∈ l → p.2 = q.2 → p = q
  | [], _, _, _, hp, _, _ => absurd hp (by simp)
  | a :: t, h, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hnot, htail⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (he.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.snd) hq') hnot
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd (he.symm.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.snd) hp') hnot
      · exact nodup_snd_inj htail hp' hq' he

/-- In a list whose first components are pairwise distinct, the first component determines the
entry. -/
theorem nodup_fst_inj {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ {p q : α × β}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => absurd hp (by simp)
  | a :: t, h, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hnot, htail⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (he.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.fst) hq') hnot
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd (he.symm.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.fst) hp') hnot
      · exact nodup_fst_inj htail hp' hq' he

/-! ### Model accessor shapes -/

theorem artifactOf_eq_some {k : Model.KM} {i : Model.ModIdx} {inst : Model.Installed}
    (h : k.artifactOf i = some inst) : ∃ p ∈ k.artifacts, p.1 = i ∧ p.2.2 = inst := by
  unfold Model.KM.artifactOf at h
  obtain ⟨p, hp, hpa⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p, List.mem_of_find?_eq_some hp, ?_, hpa⟩
  have hbeq : (fun q : Model.ModIdx × Nat × Model.Installed => q.1 == i) p = true :=
    List.find?_some (l := k.artifacts) (p := fun q => q.1 == i) (a := p) hp
  exact beq_iff_eq.mp hbeq

theorem nativeNameOf_eq_some {k : Model.KM} {i : Model.ModIdx} {n : String}
    (h : k.nativeNameOf i = some n) : ∃ p ∈ k.natives, p.1 = i ∧ p.2 = n := by
  unfold Model.KM.nativeNameOf at h
  obtain ⟨p, hp, hpn⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p, List.mem_of_find?_eq_some hp, ?_, hpn⟩
  have hbeq : (fun q : Model.ModIdx × String => q.1 == i) p = true :=
    List.find?_some (l := k.natives) (p := fun q => q.1 == i) (a := p) hp
  exact beq_iff_eq.mp hbeq

theorem nativeIdxOf_eq_some {k : Model.KM} {n : String} {i : Model.ModIdx}
    (h : k.nativeIdxOf n = some i) : ∃ p ∈ k.natives, p.2 = n ∧ p.1 = i := by
  unfold Model.KM.nativeIdxOf at h
  obtain ⟨p, hp, hpn⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p, List.mem_of_find?_eq_some hp, ?_, hpn⟩
  have hbeq : (fun q : Model.ModIdx × String => q.2 == n) p = true :=
    List.find?_some (l := k.natives) (p := fun q => q.2 == n) (a := p) hp
  exact beq_iff_eq.mp hbeq

theorem artifactOf_congr {k k' : Model.KM} (h : k.artifacts = k'.artifacts) :
    k.artifactOf = k'.artifactOf := by
  funext i
  simp only [Model.KM.artifactOf, h]

theorem nativeNameOf_congr {k k' : Model.KM} (h : k.natives = k'.natives) :
    k.nativeNameOf = k'.nativeNameOf := by
  funext i
  simp only [Model.KM.nativeNameOf, h]

theorem nativeIdxOf_congr {k k' : Model.KM} (h : k.natives = k'.natives) :
    k.nativeIdxOf = k'.nativeIdxOf := by
  funext i
  simp only [Model.KM.nativeIdxOf, h]

theorem closureOf'_congr {k k' : Model.KM} (h : k.artifacts = k'.artifacts) :
    Model.closureOf' k = Model.closureOf' k' := by
  funext i
  simp only [Model.closureOf', Model.closureReach, h]
end ImportManifestRefsProof

section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
open ImportManifestRefsProof
open Leap.Refinement.Fixpoint
open Layered.Check.ModuleCodec
open Leap.EndStatement (arenaLen lookupDeclInMap)
open Leap.Refinement.Models (vec_push_val vec_index_val slice_index_val usize_wrapping_succ_val)
attribute [local instance] Classical.propDecidable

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
  obtain ⟨refsL, hreads, hout, hdistinct, hrefAt⟩ := read_references_fields hcall
  obtain ⟨hinv₀, hfailed₀, hviewNone₀, hnoun₀, hnat₀, hart₀, hflush₀, hk⟩ := hinv
  -- reduction facts for the open view state `k`
  have hartsK : k.artifacts = k₀.artifacts := by rw [hk]; rfl
  have hnatsK : k.natives = k₀.natives := by rw [hk]; rfl
  have hviewK : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by rw [hk]
  have hartM : k.artifactOf M.index = none := by
    rw [artifactOf_congr hartsK]
    exact hart₀
  have hclosK : Model.closureOf' k (M.imports.map Prod.fst) =
      Model.closureOf' k₀ (M.imports.map Prod.fst) := by
    rw [closureOf'_congr hartsK]
  refine ⟨refsL.map Prod.fst, hreads, ?_, ?_⟩
  · -- distinctness of the wire names
    have key : ∀ p ∈ refsL, ∀ q ∈ refsL, p.1.1 = q.1.1 → p.2.1 = q.2.1 := by
      intro p hp q hq he
      obtain ⟨sp, hsp, hidxp, -, -, -, -⟩ := hrefAt p hp
      obtain ⟨sq, hsq, hidxq, -, -, -, -⟩ := hrefAt q hq
      have hsq' : strToUTF8? sq = some p.1.1 := by rw [hsq, he]
      have hspell : sp = sq := strToUTF8?_inj hsp hsq'
      have e : (Result.ok (some p.2.1) : Result (Option U32)) = Result.ok (some q.2.1) := by
        rw [← hidxp, ← hidxq, hspell]
      exact Option.some.inj (Result.ok_injective e)
    have hnames := nodup_names_of hdistinct key
    have hshape : (List.map Prod.fst (List.map Prod.fst refsL))
        = List.map (fun r : SparseRef => r.1.1) refsL := by
      rw [List.map_map]
      rfl
    rw [hshape]
    exact hnames
  · rw [hout]
    refine forall2_map_map ?_
    intro ref hmem
    -- wire decoding facts
    obtain ⟨spelling, hspell, hidxOf, himport, hart, htoolArt, hhash⟩ := hrefAt ref hmem
    -- native registration of the referenced name
    obtain ⟨oname, hnameCall, hnameMap⟩ := hrep.views.nativesByName spelling ref.1.1 hspell
    have honame : oname = some ref.2.1 := by
      have : (Result.ok oname) = (Result.ok (some ref.2.1)) := by rw [← hnameCall, hidxOf]
      exact Result.ok_injective this
    have hnatIdx : k.nativeIdxOf ref.1.1 = some (UInt32.ofNat ref.2.1.val) := by
      rw [honame] at hnameMap
      exact hnameMap.symm
    rw [nativeIdxOf_congr hnatsK] at hnatIdx
    -- installed artifact of the referenced index
    obtain ⟨oart, hartLookup, hisSome, hmatches⟩ := hrep.views.artifactsMatch ref.2.1
    have e1 : moduleMapGet s.views.artifacts ref.2.1 = Result.ok oart := hartLookup
    have e2 : Result.ok oart = Result.ok (some ref.2.2) := by rw [← e1, hart]
    have hoart : oart = some ref.2.2 := Result.ok_injective e2
    have hsome : (k.artifactOf (UInt32.ofNat ref.2.1.val)).isSome = true := by
      have htrue : oart.isSome = true := by rw [hoart]; rfl
      exact hisSome.mp htrue
    obtain ⟨mArt, hmArt⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hiamName, hiamHash, hiamTool, -, -, -⟩ := hmatches ref.2.2 mArt hoart hmArt
    -- the model artifact carries the wire name
    have hnatArt : k.nativeNameOf (UInt32.ofNat ref.2.1.val) = some mArt.name := by
      obtain ⟨p, hp, hpIdx, hpArt⟩ := artifactOf_eq_some hmArt
      have hrow := hinv₀.artifactsNodup.2.2 p (by rw [← hartsK]; exact hp)
      rw [← nativeNameOf_congr hnatsK, hpIdx, hpArt] at hrow
      exact hrow
    have hnameEq : mArt.name = ref.1.1 := by
      obtain ⟨p, hp, hpIdx, hpName⟩ := nativeNameOf_eq_some hnatArt
      obtain ⟨q, hq, hqName, hqIdx⟩ := nativeIdxOf_eq_some hnatIdx
      have hp' : p ∈ k₀.natives := by rw [hnatsK] at hp; exact hp
      have hpq : p = q := nodup_fst_inj hinv₀.nativesNodup.1 hp' hq (by rw [hpIdx, hqIdx])
      rw [← hpName, hpq, hqName]
    -- closure membership of the referenced index
    obtain ⟨src, dst, hsrc, hdst, hne, hincl⟩ := artifact_imports_fields himport
    obtain ⟨rg1, rg2, rg3, rg4, rg5, rg6, rg7, rg8⟩ := hrep.views.registryMatch
    have hsrc' : lookupModU32 s.views.modules rawMod.index = Result.ok (some src) := hsrc
    have hdst' : lookupModU32 s.views.modules ref.2.1 = Result.ok (some dst) := hdst
    have hinClosure : UInt32.ofNat ref.2.1.val ∈
        Model.closureOfAt k (UInt32.ofNat rawMod.index.val) :=
      ((rg7 rawMod.index ref.2.1 src dst hsrc' hdst').2).mp hincl
    rw [hidx] at hinClosure
    rw [Model.closureOfAt_of_view_some hviewK M.index] at hinClosure
    rw [ite_eq_left rfl] at hinClosure
    have hnotIdx : UInt32.ofNat ref.2.1.val ≠ M.index := by
      intro same
      rw [same, hartM] at hmArt
      cases hmArt
    rw [show Model.closureOf k₀ M = M.index :: Model.closureOf' k₀ (M.imports.map Prod.fst)
      from rfl] at hinClosure
    have htail : UInt32.ofNat ref.2.1.val ∈
        Model.closureOf' k₀ (M.imports.map Prod.fst) := by
      rcases List.mem_cons.mp hinClosure with same | rest
      · exact absurd same hnotIdx
      · exact rest
    have heqv : digestOfArray ref.2.2.hash = ref.1.2 := by
      have harr : (digestOfArray ref.2.2.hash).toArray = ref.1.2.toArray := hhash.symm
      exact (Vector.toArray_inj (xs := digestOfArray ref.2.2.hash) (ys := ref.1.2)).mp harr
    refine ⟨ref.2.1, UInt32.ofNat ref.2.1.val, mArt, rfl, hart, ?_, hmArt, ?_, heqv, hnameEq,
      hiamHash.symm.trans heqv, ?_⟩
    · rw [hclosK]
      exact htail
    · rw [hiamName, hnameEq]
    · have htc : ref.2.2.toolchain = rawMod.toolchain := htoolArt
      rw [← hiamTool, htc, htool]
end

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
    (call : verified_level_store.intern a m n = .ok (some key, a', m')) :
    m'.base.flat = m.base.flat ∧
    FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m'.base false (fun _ => True) := by
  have same (eq : m'.base = m.base) : m'.base.flat = m.base.flat ∧
      FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m'.base false (fun _ => True) :=
    ⟨congrArg storage.Map.flat eq, eq.symm ▸ prior⟩
  rcases levelInternWrites call with rfl | ⟨found, eq, insert⟩
  · exact same rfl
  cases Option.some.inj eq
  rcases internerInsertBase insert with eq | put
  · exact same eq
  · exact ⟨map_insert_flat put, prior.insert lawfulEq_universe lawfulEq_universe (fun _ => rfl) put⟩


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
  obtain ⟨mapFlat, mapPost⟩ :=
    levelInternFlat prior.levelMapFlat call
  obtain ⟨_, levelGrowth, _⟩ := Leap.Refinement.Levels.intern_spec prior.terms.phys.levels call
  have grow := levelArenaStep prior.terms.phys.levels phys.levels levelGrowth
  have levelsLe := arenaLen_le_of_extends prior.terms.phys.levels.mem phys.levels.mem levelGrowth
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  exact { prior with
    bounded := { prior.bounded with levels := phys.levels.mem.bounded }
    terms := ⟨phys, prior.terms.strsUtf8⟩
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
    viewsBases := views.symm ▸ h.viewsBases
    localFlatNone := by rw [views]; exact h.localFlatNone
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

section
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem RepPacked.store_congr {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (env : s'.env = s.env) (terms : s'.t = s.t)
    (owners : s'.views.owners = s.views.owners) : RepPacked s' rows := by
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  have grow : ArenasExtend s s' := by
    simpa only [ArenasExtend, env, terms] using ArenasExtend.refl s
  refine {
    envRows := by simpa only [env] using prior.envRows
    keys := by simpa only [env] using prior.keys
    bounded := ?_
    terms := by simpa only [terms] using prior.terms
    termNames := by simpa only [terms, env] using prior.termNames
    envNames := by simpa only [env] using prior.envNames
    envHandles := by simpa only [terms] using prior.envHandles
    quotValid := prior.quotValid
    unleased := by simpa only [Unleased, env, terms] using prior.unleased
    compactNone := by simpa only [env] using prior.compactNone
    packedNodesBase := by simpa only [terms] using prior.packedNodesBase
    extraBase := by simpa only [terms] using prior.extraBase
    levelArgsBase := by simpa only [terms] using prior.levelArgsBase
    wideMasksBase := by simpa only [terms] using prior.wideMasksBase
    natsBase := by simpa only [terms] using prior.natsBase
    strsBase := by simpa only [terms] using prior.strsBase
    freeBoundsBase := by simpa only [terms] using prior.freeBoundsBase
    levelsBase := by simpa only [terms] using prior.levelsBase
    namesBase := by simpa only [env] using prior.namesBase
    nameKeysBase := by simpa only [env] using prior.nameKeysBase
    levelMapFlat := by simpa only [terms] using prior.levelMapFlat
    nameMapFlat := by simpa only [env] using prior.nameMapFlat
    nameInternFlat := by simpa only [env] using prior.nameInternFlat
    declsFlat := by simpa only [env] using prior.declsFlat
    baseCoherence := ⟨img, tableBaseCoherence paired base (by rw [terms]) (by rw [env])
      (by rw [env]) (by rw [env]) (by rw [terms]) (by rw [env]) (by rw [env]) (by rw [terms])
      grow (by rw [env]) (by rw [terms])⟩
    ownerMapOK := by simpa only [owners] using prior.ownerMapOK
    hintsOK := by simpa only [terms, env] using prior.hintsOK
    hintChains := by simpa only [terms] using prior.hintChains
    hintBasesUnpacked := by simpa only [terms] using prior.hintBasesUnpacked
  }
  exact ⟨by rw [terms]; exact prior.bounded.packed, by rw [terms]; exact prior.bounded.extra,
    by rw [terms]; exact prior.bounded.levelArgs, by rw [terms]; exact prior.bounded.wideMasks,
    by rw [terms]; exact prior.bounded.nats, by rw [terms]; exact prior.bounded.strs,
    by rw [terms]; exact prior.bounded.freeBounds, by rw [terms]; exact prior.bounded.levels,
    by rw [env]; exact prior.bounded.names, by rw [env]; exact prior.bounded.nameKeys⟩

private def LocalNameRoute (s : parse.Input) : Prop :=
  ∀ n h, lookupModU32 s.views.«local» n = .ok (some h) →
    n.val < arenaLen s.env.names ∧ h.val < arenaLen s.env.names ∧
    ∀ dn, DenotesName s n dn → ∃ hn, DenotesName s h hn ∧ ViewNamePlacement dn hn

private theorem tableStrNameDenotes {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {base : Model.Name} {part : Str} {suffix : String}
    (prior : RepPacked s rows) (parent : DenotesName s pre base) (utf : strToUTF8? part = some suffix)
    (call : s.env.str_name pre part = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepPacked { s with env := ev } rows ∧
      DenotesName { s with env := ev } key (.str base suffix) := by
  obtain ⟨keys, names, structural, cell, _, _⟩ :=
    str_name_keys prior.keys.keys prior.compactNone (denotedNameIn prior.keys.keys parent) ⟨_, utf⟩ call
  obtain ⟨_, _, intern⟩ := str_name_intern_local prior.compactNone call
  have grow := namesArenaStep prior.keys.keys keys names structural
  exact ⟨grow, (tableNamePacked prior keys grow (by intro eq; cases eq) intern).2, .str cell utf (parent.mono grow)⟩

private theorem tableNumNameDenotes {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {base : Model.Name} {part : num_bigint.biguint.BigUint}
    (prior : RepPacked s rows) (parent : DenotesName s pre base)
    (call : s.env.num_name pre part = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepPacked { s with env := ev } rows ∧
      DenotesName { s with env := ev } key (.num base part.val) := by
  obtain ⟨keys, names, structural, cell, _, _⟩ :=
    num_name_keys prior.keys.keys prior.compactNone (denotedNameIn prior.keys.keys parent) call
  obtain ⟨_, _, intern⟩ := numNameInternForTable prior.compactNone call
  have grow := namesArenaStep prior.keys.keys keys names structural
  exact ⟨grow, (tableNamePacked prior keys grow (by intro eq; cases eq) intern).2, .num cell (parent.mono grow)⟩

private def PrefixPlacement (s : parse.Input) (rows : U32 → Option env.Decl)
    (source : Model.Name) (out : Option U32 × parse.Input) : Prop :=
  out.2 = { s with env := out.2.env } ∧ ArenasExtend s out.2 ∧ RepPacked out.2 rows ∧
  ∀ h, out.1 = some h → ∃ actual, DenotesName out.2 h actual ∧ ViewNamePlacement source actual

private theorem relocatePrefixPlacement {s : parse.Input} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (routes : LocalNameRoute s) :
    ∀ n (out : Option U32 × parse.Input) (source : Model.Name), DenotesName s n source →
      parse.views.Input.relocate_minted_prefix s n = .ok out →
        PrefixPlacement s rows source out := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih n out source den call
  dsimp only at call
  obtain ⟨raw, atName, call⟩ := bind_eq_ok call
  rw [nameKey_clone raw, bind_ok] at call
  have cell : arenaCell s.env.name_keys n.val = some raw := by
    rw [← cast_usize_val n]
    apply index_cell_iff.mp
    change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys (UScalar.cast .Usize n) = .ok raw
    simpa only [env.Environment.name_key, lift, bind_ok] using atName
  cases raw with
  | Root =>
    cases Result.ok_injective call
    exact ⟨rfl, .refl _, prior, fun _ h => by cases h⟩
  | Str pre text =>
    obtain ⟨base, suffix, utf, pDen, rfl⟩ :
        ∃ base suffix, strToUTF8? text = some suffix ∧ DenotesName s pre base ∧ source = .str base suffix := by
      cases den with
      | root h => rw [cell] at h; cases Option.some.inj h
      | str h utf pDen => rw [cell] at h; cases Option.some.inj h; exact ⟨_, _, utf, pDen, rfl⟩
      | num h _ => rw [cell] at h; cases Option.some.inj h
    obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
    obtain ⟨selected, test, call⟩ := bind_eq_ok call
    cases selected with
    | inr out' =>
      cases Result.ok_injective call
      cases hit with
      | none => cases Result.ok_injective test
      | some found =>
        obtain ⟨current, _, test⟩ := bind_eq_ok test
        cases current with
        | false => cases Result.ok_injective test
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at test
          obtain ⟨⟨_, _⟩, builder, test⟩ := bind_eq_ok test
          cases Sum.inr.inj (Result.ok_injective test)
          obtain ⟨actual, denActual, place⟩ := (routes pre found lookup).2.2 base pDen
          obtain ⟨grow, rep, named⟩ := tableStrNameDenotes prior denActual utf builder
          exact ⟨rfl, grow, rep, fun _ eq => by cases Option.some.inj eq; exact ⟨_, named, .str place suffix⟩⟩
    | inl idle =>
      obtain ⟨⟨candidate, moved⟩, step, call⟩ := bind_eq_ok call
      obtain ⟨shape, grow, movedRep, placed⟩ := ih pre (candidate, moved) base pDen step
      cases candidate with
      | none =>
        cases Result.ok_injective call
        exact ⟨shape, grow, movedRep, fun _ h => by cases h⟩
      | some found =>
        simp only [lift, bind_ok] at call
        obtain ⟨⟨_, _⟩, builder, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨actual, denActual, place⟩ := placed _ rfl
        obtain ⟨grow', rep, named⟩ := tableStrNameDenotes movedRep denActual utf builder
        exact ⟨by
          change { moved with env := _ } = { s with env := _ }
          rw [show moved = { s with env := moved.env } from shape], grow.trans grow', rep, fun _ eq => by
          cases Option.some.inj eq
          exact ⟨_, named, .str place suffix⟩⟩
  | Num pre number =>
    obtain ⟨base, pDen, rfl⟩ : ∃ base, DenotesName s pre base ∧ source = .num base number.val := by
      cases den with
      | root h => rw [cell] at h; cases Option.some.inj h
      | str h _ _ => rw [cell] at h; cases Option.some.inj h
      | num h pDen => rw [cell] at h; cases Option.some.inj h; exact ⟨_, pDen, rfl⟩
    obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
    obtain ⟨selected, test, call⟩ := bind_eq_ok call
    cases selected with
    | inr out' =>
      cases Result.ok_injective call
      cases hit with
      | none => cases Result.ok_injective test
      | some found =>
        obtain ⟨current, _, test⟩ := bind_eq_ok test
        cases current with
        | false => cases Result.ok_injective test
        | true =>
          simp only [↓reduceIte] at test
          obtain ⟨⟨_, _⟩, builder, test⟩ := bind_eq_ok test
          cases Sum.inr.inj (Result.ok_injective test)
          obtain ⟨actual, denActual, place⟩ := (routes pre found lookup).2.2 base pDen
          obtain ⟨grow, rep, named⟩ := tableNumNameDenotes prior denActual builder
          exact ⟨rfl, grow, rep, fun _ eq => by cases Option.some.inj eq; exact ⟨_, named, .num place number.val⟩⟩
    | inl idle =>
      obtain ⟨⟨candidate, moved⟩, step, call⟩ := bind_eq_ok call
      obtain ⟨shape, grow, movedRep, placed⟩ := ih pre (candidate, moved) base pDen step
      cases candidate with
      | none =>
        cases Result.ok_injective call
        exact ⟨shape, grow, movedRep, fun _ h => by cases h⟩
      | some found =>
        obtain ⟨⟨_, _⟩, builder, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨actual, denActual, place⟩ := placed _ rfl
        obtain ⟨grow', rep, named⟩ := tableNumNameDenotes movedRep denActual builder
        exact ⟨by
          change { moved with env := _ } = { s with env := _ }
          rw [show moved = { s with env := moved.env } from shape], grow.trans grow', rep, fun _ eq => by
          cases Option.some.inj eq
          exact ⟨_, named, .num place number.val⟩⟩


private def MintedNameRoute (s : parse.Input) : Prop :=
  ∀ c disp, lookupModU32 s.views.minted c = .ok (some disp) →
    c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
    ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn

private theorem LocalNameRoute.transport {s s' : parse.Input}
    (keys : NameKeysOK s.env) (prior : LocalNameRoute s) (grow : ArenasExtend s s')
    (length : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (localEq : s'.views.«local» = s.views.«local») : LocalNameRoute s' := by
  intro n h get
  rw [localEq] at get
  obtain ⟨nb, hb, place⟩ := prior n h get
  refine ⟨nb.trans_le length, hb.trans_le length, fun dn hd => ?_⟩
  have old : DenotesName s n dn := by
    obtain ⟨oldName, old⟩ := denotesName_total_of_wf (s := s) keys (n := n)
      (by rw [← keys.tables.2.2.1]; exact nb)
    rw [← DenotesName.functional (old.mono grow) hd]
    exact old
  obtain ⟨hn, den, placement⟩ := place dn old
  exact ⟨hn, den.mono grow, placement⟩

private theorem MintedNameRoute.transport {s s' : parse.Input}
    (prior : MintedNameRoute s) (grow : ArenasExtend s s')
    (length : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (mintedEq : s'.views.minted = s.views.minted) : MintedNameRoute s' := by
  intro c d get
  rw [mintedEq] at get
  obtain ⟨cb, db, cn, dn, denC, denD, p⟩ := prior c d get
  exact ⟨cb.trans_le length, db.trans_le length, cn, dn, denC.mono grow, denD.mono grow, p⟩

private theorem nameArena_le {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) (hp' : RepPacked s' rows) (grow : ArenasExtend s s') :
    arenaLen s.env.names ≤ arenaLen s'.env.names :=
  arenaLen_le_of_extends hp.keys.keys.tables.1 hp'.keys.keys.tables.1 grow.2.2.2.2.1

private theorem mintedPrefixPlacement {s : parse.Input} {rows : U32 → Option env.Decl}
    {key : U32} {source : Model.Name} {out : Option U32 × parse.Input}
    (hp : RepPacked s rows) (route : LocalNameRoute s) (den : DenotesName s key source)
    (call : parse.views.Input.minted_prefix s key = .ok out) :
    PrefixPlacement s rows source out := by
  unfold parse.views.Input.minted_prefix at call
  obtain ⟨len, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact ⟨rfl, .refl _, hp, fun _ h => by cases h⟩
  · exact relocatePrefixPlacement hp route key out source den call

private theorem viewCopyNumPlacement {rows : U32 → Option env.Decl} {marker : U32} {base : Model.Name} :
    ∀ (s : parse.Input) (k : U32) (out : parse.Input × U32),
      RepPacked s rows → DenotesName s marker (.str base "_leap_copy") →
      parse.views.Input.view_declaration_name_loop s marker k = .ok out →
        out.1 = { s with env := out.1.env } ∧ ArenasExtend s out.1 ∧ RepPacked out.1 rows ∧
        ∃ n, DenotesName out.1 out.2 (.num (.str base "_leap_copy") n) := by
  partial_induct parse.views.Input.view_declaration_name_loop
  intro loop ih s k out prior den call
  dsimp only at call
  obtain ⟨number, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨copy, ev⟩, builder, call⟩ := bind_eq_ok call
  obtain ⟨grow, packed, mem⟩ := tableNumNameDenotes prior den builder
  obtain ⟨taken, _, call⟩ := bind_eq_ok call
  obtain ⟨choice, selected, call⟩ := bind_eq_ok call
  cases choice with
  | inl views =>
    have same : views = s.views := by
      cases taken with
      | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
      | false =>
        obtain ⟨minted, _, selected⟩ := bind_eq_ok selected
        cases minted with
        | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
        | false => cases Result.ok_injective selected
    subst views
    simp only [lift, bind_ok] at call
    obtain ⟨shape, grew, result, named⟩ :=
      ih { s with env := ev } _ out packed (den.mono grow) call
    exact ⟨by
      change out.1 = { s with env := out.1.env }
      exact shape, grow.trans grew, result, named⟩
  | inr pair =>
    cases Result.ok_injective call
    cases taken with
    | true => cases Result.ok_injective selected
    | false =>
      obtain ⟨minted, _, selected⟩ := bind_eq_ok selected
      cases minted with
      | true => cases Result.ok_injective selected
      | false =>
        cases Sum.inr.inj (Result.ok_injective selected)
        exact ⟨rfl, grow, packed, _, mem⟩


private theorem copyMarkerSpelling : strToUTF8? parse.views.COPY = some "_leap_copy" := by
  apply strToUTF8_of_bytes
  have checked : "_leap_copy".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have ascii c (member : c ∈ "_leap_copy".toList) : c.toNat < 128 :=
    of_decide_eq_true (List.all_eq_true.mp checked c member)
  rw [parse.views.COPY, bv, toStr_ascii (lit_fits _ (by decide)) ascii, sbv_ascii ascii]

private def ReplayNamePlacement (s s' : parse.Input) (rows : U32 → Option env.Decl)
    (source : Model.Name) (key : U32) : Prop :=
  ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
  ∃ actual, DenotesName s' key actual ∧ ViewNamePlacement source actual

private theorem updateNameRoutes {s s' : parse.Input} {source target : U32}
    {d a : Model.Name} (priorLocal : LocalNameRoute s) (priorMinted : MintedNameRoute s)
    (boundSource : source.val < arenaLen s.env.names) (boundTarget : target.val < arenaLen s.env.names)
    (denSource : DenotesName s' source d) (denTarget : DenotesName s' target a)
    (place : ViewNamePlacement d a) (length : arenaLen s'.env.names = arenaLen s.env.names)
    (keys : s'.env.name_keys = s.env.name_keys)
    (localGet : ∀ q, lookupModU32 s'.views.«local» q =
      if q = source then .ok (some target) else lookupModU32 s.views.«local» q)
    (mintedGet : ∀ q, lookupModU32 s'.views.minted q =
      if q = target then .ok (some source) else lookupModU32 s.views.minted q) :
    LocalNameRoute s' ∧ MintedNameRoute s' := by
  constructor
  · intro n h get
    rw [localGet] at get
    by_cases same : n = source
    · subst n
      simp only [↓reduceIte] at get
      cases Option.some.inj (Result.ok_injective get)
      refine ⟨by rwa [length], by rwa [length], fun nm den => ?_⟩
      cases DenotesName.functional den denSource
      exact ⟨a, denTarget, place⟩
    · simp only [same, ↓reduceIte] at get
      obtain ⟨nb, hb, old⟩ := priorLocal n h get
      refine ⟨by rwa [length], by rwa [length], fun nm den => ?_⟩
      have denOld : DenotesName s n nm := by
        change NameKeyDenotes (arenaCell s.env.name_keys) n nm
        rw [← keys]
        exact den
      obtain ⟨nm', dn, p⟩ := old nm denOld
      refine ⟨nm', ?_, p⟩
      change NameKeyDenotes (arenaCell s'.env.name_keys) h nm'
      rw [keys]
      exact dn
  · intro c disp get
    rw [mintedGet] at get
    by_cases same : c = target
    · subst c
      simp only [↓reduceIte] at get
      cases Option.some.inj (Result.ok_injective get)
      exact ⟨by rwa [length], by rwa [length], a, d, denTarget, denSource, place⟩
    · simp only [same, ↓reduceIte] at get
      obtain ⟨cb, db, cn, dn, denC, denD, p⟩ := priorMinted c disp get
      refine ⟨by rwa [length], by rwa [length], cn, dn, ?_, ?_, p⟩
      · change NameKeyDenotes (arenaCell s'.env.name_keys) c cn
        rw [keys]
        exact denC
      · change NameKeyDenotes (arenaCell s'.env.name_keys) disp dn
        rw [keys]
        exact denD

private theorem recordNamePlacement {s out : parse.Input} {rows : U32 → Option env.Decl}
    {display copy : U32} {d a : Model.Name} {localMap mintedMap : storage.Map U32 U32}
    {generation : U64} (prior : RepPacked s rows) (localRoute : LocalNameRoute s)
    (mintedRoute : MintedNameRoute s) (displayDen : DenotesName s display d)
    (copyDen : DenotesName s copy a) (placement : ViewNamePlacement d a)
    (mintedAt : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.views.minted copy display = .ok mintedMap)
    (localAt : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.views.«local» display copy = .ok localMap)
    (refresh : parse.views.Input.refresh_context
      { s with views := { s.views with «local» := localMap, minted := mintedMap, generation } } false =
      .ok out) :
    ReplayNamePlacement s out rows d copy := by
  obtain ⟨shape, _⟩ := refresh_context_progress refresh
  have envEq : out.env = s.env := congrArg (·.env) shape
  have termsEq : out.t = s.t := congrArg (·.t) shape
  have ownersEq : out.views.owners = s.views.owners := congrArg (·.views.owners) shape
  have packed := prior.store_congr envEq termsEq ownersEq
  have grow : ArenasExtend s out := by
    simpa only [ArenasExtend, envEq, termsEq] using (ArenasExtend.refl s)
  have localMapEq : out.views.«local» = localMap := congrArg (·.views.«local») shape
  have mintedMapEq : out.views.minted = mintedMap := congrArg (·.views.minted) shape
  obtain ⟨local', minted'⟩ := updateNameRoutes localRoute mintedRoute
    (denotedNameIn prior.keys.keys displayDen) (denotedNameIn prior.keys.keys copyDen)
    (displayDen.mono grow) (copyDen.mono grow) placement
    (congrArg (fun e => arenaLen e.names) envEq) (congrArg (·.name_keys) envEq)
    (by
      intro q
      rw [localMapEq]
      simpa only [id_eq, lookupModU32] using
        (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
          (f := id) (fun _ => rfl) lawfulEq_u32 localAt q))
    (by
      intro q
      rw [mintedMapEq]
      simpa only [id_eq, lookupModU32] using
        (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
          (f := id) (fun _ => rfl) lawfulEq_u32 mintedAt q))
  exact ⟨grow, packed, local', minted', _, copyDen.mono grow, placement⟩

private theorem ReplayNamePlacement.prepend {s middle out : parse.Input} {rows : U32 → Option env.Decl}
    {d : Model.Name} {copy : U32} (grow : ArenasExtend s middle)
    (result : ReplayNamePlacement middle out rows d copy) :
    ReplayNamePlacement s out rows d copy :=
  ⟨grow.trans result.1, result.2⟩

private theorem replayNamePlacement {s out : parse.Input} {rows : U32 → Option env.Decl}
    {display key : U32} {d : Model.Name} (hp : RepPacked s rows)
    (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (den : DenotesName s display d)
    (call : parse.views.Input.replay_declaration_name s display = .ok (key, out)) :
    ReplayNamePlacement s out rows d key := by
  unfold parse.views.Input.replay_declaration_name parse.views.Input.view_declaration_name at call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact ⟨.refl _, hp, localRoute, mintedRoute, d, den, .same _⟩
  · obtain ⟨registered, get, call⟩ := bind_eq_ok call
    cases registered with
    | some found =>
      cases Result.ok_injective call
      exact ⟨.refl _, hp, localRoute, mintedRoute, (localRoute _ _ get).2.2 _ den⟩
    | none =>
      obtain ⟨taken, _, call⟩ := bind_eq_ok call
      obtain ⟨choice, selected, call⟩ := bind_eq_ok call
      cases choice with
      | inr found =>
        have same : found = (display, s) := by
          cases taken with
          | false => cases Result.ok_injective selected
          | true =>
            obtain ⟨visible, _, selected⟩ := bind_eq_ok selected
            cases visible with
            | false => cases Result.ok_injective selected
            | true => exact (Sum.inr.inj (Result.ok_injective selected)).symm
        rw [same] at call
        cases Result.ok_injective call
        exact ⟨.refl _, hp, localRoute, mintedRoute, d, den, .same _⟩
      | inl idle =>
        obtain ⟨hasCopy, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨named, relocated⟩, relocatedAt, call⟩ := bind_eq_ok call
        obtain ⟨shape, grew, namedRep, replaced⟩ : PrefixPlacement s rows d (relocated, named) := by
          cases hasCopy with
          | true =>
            cases Result.ok_injective relocatedAt
            exact ⟨rfl, .refl _, hp, fun _ h => by cases h⟩
          | false =>
            obtain ⟨⟨_, next⟩, moved, returned⟩ := bind_eq_ok relocatedAt
            cases Result.ok_injective returned
            exact mintedPrefixPlacement hp localRoute den moved
        have keepViews : named.views = s.views := by
          have same := congrArg (fun x : parse.Input => x.views) shape
          exact same
        have length := nameArena_le hp namedRep grew
        have den' := den.mono grew
        have local' := localRoute.transport hp.keys.keys grew length
          (congrArg (·.«local») keepViews)
        have minted' := mintedRoute.transport grew length (congrArg (·.minted) keepViews)
        obtain ⟨⟨receiver, useExact⟩, receiverAt, call⟩ := bind_eq_ok call
        have receiverEq : receiver = named := by
          split at receiverAt
          · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
            split at receiverAt
            · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
            · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
              exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
        subst receiver
        cases useExact with
        | true =>
          cases Result.ok_injective call
          exact ⟨grew, namedRep, local', minted', d, den', .same _⟩
        | false =>
          obtain ⟨branch, selected, call⟩ := bind_eq_ok call
          have selectedPlacement : match branch with
              | .inl (next, option) =>
                  next = named ∧ option = relocated
              | .inr (key', next) =>
                  ReplayNamePlacement named next rows d key' := by
            cases relocated with
            | none => cases Result.ok_injective selected; exact ⟨rfl, rfl⟩
            | some candidate =>
              obtain ⟨taken, _, selected⟩ := bind_eq_ok selected
              obtain ⟨found, foundAt, selected⟩ := bind_eq_ok selected
              cases found with
              | inl views =>
                have same : views = named.views := by
                  cases taken with
                  | true => exact (Sum.inl.inj (Result.ok_injective foundAt)).symm
                  | false =>
                    obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                    split at foundAt
                    · exact (Sum.inl.inj (Result.ok_injective foundAt)).symm
                    · iterate 5 obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                      exact nomatch Result.ok_injective foundAt
                cases Result.ok_injective selected
                subst views
                exact ⟨rfl, rfl⟩
              | inr value =>
                cases Result.ok_injective selected
                cases taken with
                | true => exact nomatch Result.ok_injective foundAt
                | false =>
                  obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                  split at foundAt
                  · exact nomatch Result.ok_injective foundAt
                  · obtain ⟨_, addedMinted, foundAt⟩ := bind_eq_ok foundAt
                    obtain ⟨_, addedLocal, foundAt⟩ := bind_eq_ok foundAt
                    simp only [lift, bind_ok] at foundAt
                    obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                    obtain ⟨_, refreshed, foundAt⟩ := bind_eq_ok foundAt
                    cases Sum.inr.inj (Result.ok_injective foundAt)
                    obtain ⟨actual, denActual, place⟩ := replaced candidate rfl
                    exact recordNamePlacement namedRep local' minted' den' denActual place
                      addedMinted addedLocal refreshed
          cases branch with
          | inr found =>
            obtain ⟨_, _⟩ := found
            cases Result.ok_injective call
            exact selectedPlacement.prepend grew
          | inl found =>
            obtain ⟨next, opt⟩ := found
            obtain ⟨sameNext, sameOpt⟩ := selectedPlacement
            rw [sameNext, sameOpt] at call
            simp only [lift, bind_ok, core.option.Option.unwrap_or] at call
            obtain ⟨⟨marker, interned⟩, markerAt, call⟩ := bind_eq_ok call
            have basePlaced : ∃ base, DenotesName named (relocated.getD display) base ∧
                ViewNamePlacement d base := by
              cases relocated with
              | none => exact ⟨d, den', .same _⟩
              | some candidate => exact replaced candidate rfl
            have markerAt' : named.env.str_name (relocated.getD display) parse.views.COPY =
                .ok (marker, interned) := by
              cases relocated <;> exact markerAt
            obtain ⟨base, baseDen, originalPlacement⟩ := basePlaced
            obtain ⟨growMarker, markerRep, markerDen⟩ :=
              tableStrNameDenotes namedRep baseDen copyMarkerSpelling markerAt'
            obtain ⟨⟨minted, copy⟩, mintAt, call⟩ := bind_eq_ok call
            obtain ⟨mintShape, mintGrow, mintRep, number, actual⟩ :=
              viewCopyNumPlacement _ _ _ markerRep markerDen mintAt
            obtain ⟨_, addedMinted, call⟩ := bind_eq_ok call
            obtain ⟨_, addedLocal, call⟩ := bind_eq_ok call
            try simp only [lift, bind_ok] at call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨_, refreshed, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have moved := growMarker.trans mintGrow
            have mintLen := nameArena_le namedRep mintRep moved
            have mintViews : minted.views = named.views := by
              have same := congrArg (fun x : parse.Input => x.views) mintShape
              exact same
            have localMint := local'.transport namedRep.keys.keys moved mintLen
              (congrArg (·.«local») mintViews)
            have mintedMint := minted'.transport moved mintLen (congrArg (·.minted) mintViews)
            exact (recordNamePlacement mintRep localMint mintedMint (den'.mono moved) actual
              (.copy originalPlacement number) addedMinted addedLocal refreshed).prepend (grew.trans moved)


private def NoCopyComponent : Model.Name → Prop
  | .anonymous => True
  | .str pre suffix => NoCopyComponent pre ∧ suffix ≠ "_leap_copy"
  | .num pre _ => NoCopyComponent pre

private theorem nameKey_of_cell {s : parse.Input} {key : U32} {node : env.NameKey}
    (cell : arenaCell s.env.name_keys key.val = some node) :
    s.env.name_key key = .ok node := by
  unfold env.Environment.name_key
  simp only [lift, bind_ok]
  apply index_cell_iff.mpr
  rw [cast_usize_val]
  exact cell

private theorem noCopyComponent_of_read {s : parse.Input} {key : U32} {nm : Model.Name}
    (den : DenotesName s key nm)
    (call : parse.views.Input.artifact_has_copy_component s key = .ok false) :
    NoCopyComponent nm := by
  unfold parse.views.Input.artifact_has_copy_component parse.views.has_copy_component at call
  induction den with
  | root => trivial
  | @str key parent part suffix baseName cell text den ih =>
    rw [parse.views.has_copy_component_loop] at call
    rw [nameKey_of_cell cell] at call
    simp only [bind_ok, lift, alloc.sync.Arc.as_ref] at call
    have eqTest := lawfulEq_str part parse.views.COPY
    change Str.Insts.CoreCmpPartialEqStr.eq part parse.views.COPY = _ at eqTest
    rw [eqTest, bind_ok] at call
    by_cases same : part = parse.views.COPY
    · simp [same] at call
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at call
      refine ⟨ih call, ?_⟩
      intro copy
      subst suffix
      exact same (strToUTF8_inj text copyMarkerSpelling)
  | num cell _ ih =>
    rw [parse.views.has_copy_component_loop, nameKey_of_cell cell] at call
    simp only [bind_ok] at call
    exact ih call

private theorem fixedNames_noCopy : ∀ n ∈ Model.fixedNames, NoCopyComponent n := by
  intro n mem
  simp only [Model.fixedNames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  all_goals simp [NoCopyComponent]

private theorem ViewNamePlacement.eq_of_noCopy {d a : Model.Name} (placement : ViewNamePlacement d a)
    (clean : NoCopyComponent a) : d = a := by
  induction placement with
  | same => rfl
  | copy _ _ _ => exact (clean.2 rfl).elim
  | str _ _ ih => rw [ih clean.1]
  | num _ _ ih => rw [ih clean]

private theorem ViewNamePlacement.display_of_copy {d a fn : Model.Name}
    (placement : ViewNamePlacement d a) (clean : NoCopyComponent d)
    (base : NoCopyComponent fn) (copy : Model.IsCopyOf fn a) :
    d = fn := by
  obtain ⟨n, rfl⟩ := copy
  cases placement with
  | same => exact (clean.2 rfl).elim
  | copy pos _ => exact pos.eq_of_noCopy base
  | num predecessor _ =>
    cases predecessor with
    | same => exact (clean.2 rfl).elim
    | str _ _ => exact (clean.2 rfl).elim

private theorem nameKeyCell_of_read {s : parse.Input} {h : U32} {key : env.NameKey}
    (read : s.env.name_key h = .ok key) : arenaCell s.env.name_keys h.val = some key := by
  rw [← cast_usize_val h]
  apply index_cell_iff.mp
  change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys (UScalar.cast .Usize h) = .ok key
  simpa only [env.Environment.name_key, lift, bind_ok] using read

private theorem DirectoryDisplayDenotes {s : parse.Input} {rows : U32 → Option env.Decl} {h : U32}
    (rep : RepPacked s rows) (parsed : parse.views.Input.artifact_has_copy_component s h = .ok false) :
    ∃ display, DenotesName s h display ∧ NoCopyComponent display := by
  have keyRead := parsed
  unfold parse.views.Input.artifact_has_copy_component parse.views.has_copy_component at keyRead
  rw [parse.views.has_copy_component_loop] at keyRead
  obtain ⟨_, read, _⟩ := bind_eq_ok keyRead
  have cell := nameKeyCell_of_read read
  obtain ⟨nm, den⟩ := denotesName_total_of_wf rep.keys.keys (rep.keys.keys.tables.2.1.some_lt cell)
  exact ⟨nm, den, noCopyComponent_of_read den parsed⟩

private def EarlierNamePlacement (s : parse.Input) (displays keys : List U32) (off pos : Nat) : Prop :=
  ∀ p < pos, ∃ dh ah d a, displays[off + p]? = some dh ∧ keys[off + p]? = some ah ∧
    DenotesName s dh d ∧ DenotesName s ah a ∧ ViewNamePlacement d a

private theorem keepGetAfterAppend {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (read : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]

private theorem EarlierNamePlacement.push {s s' : parse.Input} {displays keys : List U32} {off pos : Nat}
    {dh ah : U32} {d a : Model.Name}
    (previous : EarlierNamePlacement s displays keys off pos)
    (lenD : displays.length = off + pos) (lenK : keys.length = off + pos)
    (grow : ArenasExtend s s') (denD : DenotesName s' dh d) (denA : DenotesName s' ah a)
    (place : ViewNamePlacement d a) :
    EarlierNamePlacement s' (displays ++ [dh]) (keys ++ [ah]) off (pos + 1) := by
  intro p valid
  by_cases earlier : p < pos
  · obtain ⟨pd, pa, dp, ap, rd, ra, dd, da, pp⟩ := previous p earlier
    exact ⟨pd, pa, dp, ap, keepGetAfterAppend rd, keepGetAfterAppend ra,
      dd.mono grow, da.mono grow, pp⟩
  · have eq : p = pos := by omega
    subst p
    refine ⟨dh, ah, d, a, ?_, ?_, denD, denA, place⟩
    · rw [← lenD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [← lenK, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl

private theorem wrapDirectoryIndex {start : Usize} {pos : Nat} {row : U32}
    (earlier : row.val < pos) (fits : start.val + pos ≤ Usize.max) :
    (start.wrapping_add (UScalar.cast .Usize row)).val = start.val + row.val := by
  have cast : (UScalar.cast .Usize row).val = row.val := cast_usize_val _
  have within : start.val + row.val ≤ Usize.max := by omega
  rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rwa [cast]), cast]

private def DirectoryNamePlacement (s : parse.Input) (displays keys : List U32)
    (off pos : Nat) (member : DirectoryMemberRead) : Prop :=
  ∃ d a, DenotesName s member.display d ∧ DenotesName s member.key a ∧ ViewNamePlacement d a ∧
    (∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn a) ∧
    ((d ∈ Model.fixedNames → a = d) ∧ (d ∉ Model.fixedNames → a ∉ Model.fixedNames)) ∧
    ∀ p, member.wire.parent = some p → p < pos ∧
      ∃ dh ah pd pa suffix, displays[off + p]? = some dh ∧ keys[off + p]? = some ah ∧
        DenotesName s dh pd ∧ DenotesName s ah pa ∧ d = .str pd suffix ∧ a = .str pa suffix

private theorem DirectoryNamePlacement.extend {s s' : parse.Input} {displays keys ds ks : List U32}
    {off pos : Nat} {member : DirectoryMemberRead} (p : DirectoryNamePlacement s displays keys off pos member)
    (grow : ArenasExtend s s') :
    DirectoryNamePlacement s' (displays ++ ds) (keys ++ ks) off pos member := by
  obtain ⟨d, a, dd, da, place, noCopy, fixed, parents⟩ := p
  refine ⟨d, a, dd.mono grow, da.mono grow, place, noCopy, fixed, fun i h => ?_⟩
  obtain ⟨earlier, dh, ah, pd, pa, suffix, dAt, aAt, pdDen, paDen, dEq, aEq⟩ := parents i h
  exact ⟨earlier, dh, ah, pd, pa, suffix, keepGetAfterAppend dAt, keepGetAfterAppend aAt,
    pdDen.mono grow, paDen.mono grow, dEq, aEq⟩

private theorem DenotesName.of_str_key {s : parse.Input} {h p : U32} {display : Model.Name}
    {part : alloc.sync.Arc Str} (den : DenotesName s h display)
    (read : s.env.name_key h = .ok (.Str p part)) :
    ∃ previous suffix, strToUTF8? part = some suffix ∧ DenotesName s p previous ∧
      display = .str previous suffix := by
  have cell := nameKeyCell_of_read read
  cases den with
  | root atRoot => rw [cell] at atRoot; cases Option.some.inj atRoot
  | str atStr utf parent => rw [cell] at atStr; cases Option.some.inj atStr; exact ⟨_, _, utf, parent, rfl⟩
  | num atNum _ => rw [cell] at atNum; cases Option.some.inj atNum

private theorem directoryPlacementNext {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {displays keys : List U32} {start : Usize} {pos : Nat} {member : DirectoryMemberRead}
    (nameAt : DirectoryNameRead s displays keys start pos member.display member.key member.wire.parent s')
    (relocated : parse.artifact.decls.check_relocation s' member.display member.key = .ok (.Ok ()))
    (checked : parse.views.Input.artifact_has_copy_component s member.display = .ok false)
    (hp : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (prior : EarlierNamePlacement s displays keys start.val pos)
    (fits : start.val + pos ≤ Usize.max) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
    DirectoryNamePlacement s' displays keys start.val pos member := by
  obtain ⟨d, denD, clean⟩ := DirectoryDisplayDenotes hp checked
  have assembled : ∃ a, ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧
      MintedNameRoute s' ∧ DenotesName s' member.key a ∧ ViewNamePlacement d a ∧
      (∀ p, member.wire.parent = some p → p < pos ∧
        ∃ dh ah pd pa suffix, displays[start.val + p]? = some dh ∧ keys[start.val + p]? = some ah ∧
          DenotesName s' dh pd ∧ DenotesName s' ah pa ∧ d = .str pd suffix ∧ a = .str pa suffix) := by
    generalize hg : member.wire.parent = parent at nameAt
    cases nameAt with
    | replay call =>
      obtain ⟨grow, phys, local', minted', a, nm, place⟩ :=
        replayNamePlacement hp localRoute mintedRoute denD call
      exact ⟨a, grow, phys, local', minted', nm, place, fun _ someEq => by cases someEq⟩
    | generated earlier rd ra read builder =>
      rw [wrapDirectoryIndex earlier fits] at rd ra
      obtain ⟨dh, ah, pd, pa, readD, readA, parentD, parentA, pp⟩ := prior _ earlier
      rw [rd] at readD
      rw [ra] at readA
      cases Option.some.inj readD
      cases Option.some.inj readA
      obtain ⟨pd', suffix, utf, parentD', shape⟩ := DenotesName.of_str_key denD read
      have parentEq := DenotesName.functional parentD' parentD
      subst pd'
      obtain ⟨grow, packed, actualName⟩ := tableStrNameDenotes hp parentA utf builder
      have length := nameArena_le hp packed grow
      refine ⟨.str pa suffix, grow, packed,
        localRoute.transport hp.keys.keys grow length rfl, mintedRoute.transport grow length rfl,
        actualName, by rw [shape]; exact .str pp suffix, ?_⟩
      intro p hit
      cases Option.some.inj hit
      exact ⟨earlier, _, _, pd, pa, suffix, rd, ra, parentD.mono grow, parentA.mono grow, shape, rfl⟩
  obtain ⟨a, grow, phys, local', minted', denA, placed, parents⟩ := assembled
  have denD' := denD.mono grow
  have fix : d ∈ Model.fixedNames → a = d := fun mem => by
    have same := import_check_relocation_sim phys denD' relocated mem
    exact DenotesName.functional (same ▸ denA) denD'
  have noFixedCopy : ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn a := by
    intro fn mem copy
    have same := placed.display_of_copy clean (fixedNames_noCopy _ mem) copy
    have fixed := fix (same.symm ▸ mem)
    subst a
    obtain ⟨n, rfl⟩ := copy
    exact clean.2 rfl
  have fixedBack : d ∉ Model.fixedNames → a ∉ Model.fixedNames := by
    intro nonfixed mem
    exact nonfixed ((placed.eq_of_noCopy (fixedNames_noCopy _ mem)).symm ▸ mem)
  exact ⟨grow, phys, local', minted', d, a, denD', denA, placed, noFixedCopy, ⟨fix, fixedBack⟩, parents⟩

private theorem directoryPlacementStepsSound {start : Usize} {s s' : parse.Input}
    {displays keys : List U32} {pos : Nat} {placed : List DirectoryMemberRead}
    {rows : U32 → Option env.Decl}
    (run : DirectoryPlacementSteps start s displays keys pos placed s')
    (hp : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (lenD : displays.length = start.val + pos) (lenK : keys.length = start.val + pos)
    (keyBound : start.val + pos + placed.length ≤ Usize.max)
    (prior : EarlierNamePlacement s displays keys start.val pos) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
    ∀ j m, placed[j]? = some m →
      DirectoryNamePlacement s' (displays ++ placed.map (·.display)) (keys ++ placed.map (·.key))
        start.val (pos + j) m := by
  induction run with
  | nil =>
    exact ⟨.refl _, hp, localRoute, mintedRoute, fun j m hit => by simp at hit⟩
  | @cons s out final displays keys pos member tail checked nameAt relocated rest ih =>
    obtain ⟨grow, hPhys, hLoc, hMint, head⟩ :=
      directoryPlacementNext nameAt relocated checked hp localRoute mintedRoute prior (by omega)
    have headAt := head
    obtain ⟨d, a, denD, denA, placed, _⟩ := headAt
    have next := prior.push lenD lenK grow denD denA placed
    obtain ⟨grow', phys', loc', mint', following⟩ :=
      ih hPhys hLoc hMint (by simp [lenD, Nat.add_assoc]) (by simp [lenK, Nat.add_assoc])
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using keyBound) next
    refine ⟨grow.trans grow', phys', loc', mint', ?_⟩
    intro j m read
    cases j with
    | zero =>
      cases Option.some.inj read
      simpa only [Nat.add_zero] using head.extend grow'
    | succ j =>
      have hit : tail[j]? = some m := read
      simpa only [List.map_cons, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]
        using following j m hit


set_option maxHeartbeats 1500000 in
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
  obtain ⟨blk, parsed, ordinal, size, indices, hashes, decls, displays, flags, arities, ordinals,
    addresses, groups, sizes, wire, fresh, fields, names, frame, exactKeys, steps⟩ :=
    directory_block_placement_exact hcall
  have length : blk.placed.length = blk.members.length := by simpa using congrArg List.length wire
  have startEq : (alloc.vec.Vec.len arows.declarations).val = arows.declarations.val.length := rfl
  have fit : (alloc.vec.Vec.len arows.declarations).val + 0 + blk.placed.length ≤ Usize.max := by
    have bound := arows'.declarations.property
    rw [decls, List.length_append, List.length_map] at bound
    simpa only [startEq, Nat.add_zero] using bound
  obtain ⟨grow, phys, local', minted', placed⟩ := directoryPlacementStepsSound steps hp hlocal hminted
    (by simpa only [startEq, Nat.add_zero] using hdirAlign.1)
    (by simp only [startEq, Nat.add_zero]) fit (fun i hi => by omega)
  simp only [startEq, Nat.zero_add, ← decls, ← displays] at placed
  have read : ModuleWire.readDirBlock (wireProvenanceOfRaw prov) (bytesOfU8List rd.remaining.val) =
      some (blk.record, bytesOfU8List rd'.remaining.val) := by
    have same : provenanceView prov = wireProvenanceOfRaw prov := by cases prov <;> rfl
    simpa only [ModuleWire.reads, same, remainingBytes, bytesOfU8List] using parsed
  have byWire {j : Nat} {dm : ModuleWire.DirMember} (member : blk.members[j]? = some dm) :
      ∃ item, blk.placed[j]? = some item ∧ item.wire = dm := by
    rw [← wire, List.getElem?_map] at member
    cases hit : blk.placed[j]? with
    | none => simp [hit] at member
    | some item => exact ⟨item, rfl, Option.some.inj (by simpa only [hit, Option.map_some] using member)⟩
  have atMember {j : Nat} {item : DirectoryMemberRead} (hit : blk.placed[j]? = some item) :
      item.member.val = j := by
    have atIdx := congrArg (fun l : List Nat => l[j]?) indices
    have inside : j < blk.size.val := by simpa only [length, size] using (List.getElem?_eq_some_iff.mp hit).1
    rw [List.getElem?_map, hit, Option.map_some, List.getElem?_range'] at atIdx
    · simpa using atIdx
    · exact inside
  have atDeclaration {j : Nat} {item : DirectoryMemberRead} (hit : blk.placed[j]? = some item) :
      arows'.declarations.val[arows.declarations.val.length + j]? = some item.key := by
    simp [decls, List.getElem?_append_right (by omega : arows.declarations.val.length ≤
      arows.declarations.val.length + j), hit]
  have atDisplay {j : Nat} {item : DirectoryMemberRead} (hit : blk.placed[j]? = some item) :
      dir'.display.val[arows.declarations.val.length + j]? = some item.display := by
    rw [← hdirAlign.1]
    simp [displays, List.getElem?_append_right (by omega : dir.display.val.length ≤ dir.display.val.length + j), hit]
  have location : DirectoryBlockAt dir' dir.groups.val.length arows.declarations.val.length blkIdx.val arows imported blk.record := by
    refine ⟨?_, ?_, ?_⟩
    · have formatted : blk.group = directoryGroup blk.record.group := by
        change blk.group = directoryGroup (groupView blk.group)
        cases blk.group <;> rfl
      rw [groups, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact congrArg some formatted
    · intro j inside
      have j' : j < blk.placed.length := by simpa only [DirectoryBlockRead.record, length] using inside
      let item := blk.placed[j]
      have hit : blk.placed[j]? = some item := List.getElem?_eq_some_iff.mpr ⟨j', rfl⟩
      refine ⟨item.digest, item.member, ?_, ?_, atMember hit⟩
      · rw [← hdirAlign.2.2.2.2, addresses]
        simp [List.getElem?_append_right (by omega : dir.addresses.val.length ≤ dir.addresses.val.length + j), hit]
      · apply Vector.toArray_inj.mp
        simpa only [digestOfArray, DirectoryBlockRead.record, Array.toArray_toList] using
          congrArg List.toArray (hashes item (List.mem_of_getElem? hit))
    · intro j dm member
      obtain ⟨item, hit, same⟩ := byWire member
      obtain ⟨generated, arity, ref, refEq, resolve⟩ := fields item (List.mem_of_getElem? hit)
      have slot : (wireRow ref).slot.toNat = ref.slot.val :=
        Nat.mod_eq_of_lt (by scalar_tac)
      have idx : (wireRow ref).index.toNat = ref.index.val :=
        Nat.mod_eq_of_lt (by scalar_tac)
      rw [same] at generated arity
      refine ⟨ref, item.display, blkIdx, item.arity, ?_, ?_, resolve, atDisplay hit, ?_, ?_, rfl, ?_, arity.symm⟩
      · rw [← same, refEq, slot]
      · rw [← same, refEq, idx]
      · rw [← hdirAlign.2.1, flags, List.getElem?_append_right (by omega)]
        simp [hit, ← generated]
      · rw [← hdirAlign.2.2.1, ordinals, List.getElem?_append_right (by omega)]
        simp [show j < blk.placed.length from (List.getElem?_eq_some_iff.mp hit).1]
      · rw [← hdirAlign.2.2.2.1, arities, List.getElem?_append_right (by omega)]
        simp [hit]

  have declarationTail : arows'.declarations.val.drop arows.declarations.val.length = blk.placed.map (·.key) := by
    rw [decls, List.drop_left]
  refine ⟨grow, phys, blk.record, read, location, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, local', minted', ?_, ?_, ?_⟩
  · simp [groups]
  · simp [groups]
  · simp [sizes]
  · simp [sizes]
  · exact ⟨blk.size, by simp [sizes], size.symm⟩
  · simp [addresses]
  · simp [addresses, length, DirectoryBlockRead.record]
  · simp [displays]
  · simp [displays, length, DirectoryBlockRead.record]
  · simp [flags]
  · simp [flags, length, DirectoryBlockRead.record]
  · simp [ordinals]
  · simp [ordinals, length, DirectoryBlockRead.record]
  · simp [arities]
  · simp [arities, length, DirectoryBlockRead.record]
  · simp [decls]
  · simp [decls, length, DirectoryBlockRead.record]
  · rw [declarationTail]; exact fresh.1.1
  · rw [declarationTail]
    intro h mem
    obtain ⟨item, inBlock, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp inBlock
    have physical := placed j item hit
    obtain ⟨_, a, _, dn, _⟩ := physical
    have empty := frame.1.2 item.key (List.mem_map_of_mem inBlock)
    rw [hp.envRows.map] at empty
    exact ⟨denotedNameIn phys.keys.keys dn, Result.ok_injective empty⟩
  · exact names
  · exact frame.2.2.1
  · exact frame.2.2.2.1
  · exact frame.2.2.2.2.2
  · rw [declarationTail]; exact exactKeys
  · rw [declarationTail]
    intro h mem reserve
    have hfalse := fresh.1.2 h mem
    unfold Layered.Check.setMem Layered.Check.fmLook at hfalse
    have absent : res.map.contents.entries.find? (fun p => decide (p.1 = h)) = none := by
      cases eq : res.map.contents.entries.find? (fun p => decide (p.1 = h)) with
      | none => rfl
      | some found => simp [eq] at hfalse
    obtain ⟨entry, inSet, same⟩ := List.mem_map.mp reserve
    exact (List.find?_eq_none.mp absent entry inSet) (by simp [same])
  · intro decNames denNames allSelf
    dsimp only
    intro j dm disp atWire hDisp
    obtain ⟨item, hit, rfl⟩ := byWire atWire
    have denNames' := denNames.imp (fun _ _ h => h.mono grow)
    have denFor {item : DirectoryMemberRead} (mem : item ∈ blk.placed) {nm : Model.Name}
        (get : Model.lookupSelf decNames item.wire.display = some nm) : DenotesName s' item.display nm := by
      obtain ⟨_, _, ref, wireRef, resolve⟩ := fields item mem
      rw [wireRef] at get
      exact localNameDenotes denNames' resolve get
    obtain ⟨d, a, dd, da, placement, noCopy, fixed, parents⟩ := placed j item hit
    have dEq := DenotesName.functional dd (denFor (List.mem_of_getElem? hit) hDisp)
    subst d
    refine ⟨item.key, a, atDeclaration hit, da, placement, noCopy, fixed, ?_⟩
    intro p parentAt
    obtain ⟨earlier, dh, ah, pd, pa, suffix, atPD, atPA, pdDen, paDen, pdShape, paShape⟩ :=
      parents p parentAt
    have bound : p < blk.placed.length := Nat.lt_trans earlier (List.getElem?_eq_some_iff.mp hit).1
    have found : blk.placed[p]? = some blk.placed[p] := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
    let pm := blk.placed[p]
    have pmWire : blk.members[p]? = some pm.wire := by
      rw [← wire, List.getElem?_map, found]
      rfl
    have pmMem : pm.wire ∈ blk.record.members := List.mem_of_getElem? pmWire
    obtain ⟨pdisp, decoded⟩ := Option.isSome_iff_exists.mp (allSelf pm.wire pmMem)
    have pden := denFor (List.mem_of_getElem? found) decoded
    have physDisp := Option.some.inj ((atDisplay found).symm.trans atPD)
    have physActual := Option.some.inj ((atDeclaration found).symm.trans atPA)
    change pm.display = dh at physDisp
    change pm.key = ah at physActual
    subst dh
    subst ah
    have pEq := DenotesName.functional pdDen pden
    exact ⟨earlier, pm.wire, pdisp, pa, pm.key, suffix, pmWire, decoded, atDeclaration found, paDen,
      pEq ▸ pdShape, paShape⟩

end

section
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private def declarationKeys (blocks : List DirectoryBlockRead) : List U32 :=
  blocks.flatMap (fun b => b.placed.map (·.key))

private def displayKeys (blocks : List DirectoryBlockRead) : List U32 :=
  blocks.flatMap (fun b => b.placed.map (·.display))

private theorem declarationKeys_length (blocks : List DirectoryBlockRead) :
    (declarationKeys blocks).length = (blocks.map fun b => b.placed.length).sum := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    simp only [declarationKeys, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem displayKeys_length (blocks : List DirectoryBlockRead) :
    (displayKeys blocks).length = (declarationKeys blocks).length := by
  simp [displayKeys, declarationKeys, List.length_flatMap, List.map_map]

private def blockOffset (blocks : List DirectoryBlockRead) (index : Nat) : Nat :=
  (declarationKeys (blocks.take index)).length

private theorem DirectoryBlockSteps.sound {s out : parse.Input} {displays keys : List U32}
    {blocks : List DirectoryBlockRead} {rows : U32 → Option env.Decl}
    (steps : DirectoryBlockSteps s displays keys blocks out) (rep : RepPacked s rows)
    (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (align : displays.length = keys.length) (bounded : (keys ++ declarationKeys blocks).length ≤ Usize.max) :
    ArenasExtend s out ∧ RepPacked out rows ∧ LocalNameRoute out ∧ MintedNameRoute out ∧
    ∀ b block j item, blocks[b]? = some block → block.placed[j]? = some item →
      DirectoryNamePlacement out (displays ++ displayKeys blocks) (keys ++ declarationKeys blocks)
        (keys.length + blockOffset blocks b) j item := by
  induction steps with
  | nil =>
    exact ⟨.refl _, rep, localRoute, mintedRoute, fun b _ _ _ hit _ => by simp at hit⟩
  | @cons s middle out displays keys block tail start startAt placement rest ih =>
    have fits : start.val + 0 + block.placed.length ≤ Usize.max := by
      simp only [declarationKeys, List.flatMap_cons, List.length_append, List.length_map] at bounded
      omega
    obtain ⟨grow, phys, local', minted', here⟩ := directoryPlacementStepsSound placement rep localRoute mintedRoute
      (by simp [align, startAt]) (by simp [startAt]) fits (fun p prior => by omega)
    obtain ⟨grow', phys', local'', minted'', later⟩ :=
      ih phys local' minted' (by simp [align]) (by simpa [declarationKeys, List.append_assoc] using bounded)
    refine ⟨grow.trans grow', phys', local'', minted'', ?_⟩
    intro b selected j item hit memberAt
    cases b with
    | zero =>
      cases Option.some.inj hit
      have head := here j item memberAt
      have head' := head.extend (ds := displayKeys tail) (ks := declarationKeys tail) grow'
      simpa only [declarationKeys, displayKeys, List.flatMap_cons, List.append_assoc,
        blockOffset, List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero, Nat.zero_add, startAt] using head'
    | succ b =>
      have laterAt : tail[b]? = some selected := hit
      have result := later b selected j item laterAt memberAt
      simpa only [declarationKeys, displayKeys, List.flatMap_cons, List.append_assoc,
        List.length_append, List.length_map, blockOffset, List.take_succ_cons, Nat.add_assoc] using result

private theorem RepViews.localNameRoute {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (views : RepViews s k rows) : LocalNameRoute s := by
  intro n h get
  obtain ⟨bounded, route, _⟩ := views.displayRouting.2.1 n h get
  rcases route with rfl | copy | minted
  · exact ⟨bounded, bounded, fun d den => ⟨d, den, .same d⟩⟩
  · obtain ⟨hBound, nBound, a, d, denA, denD, p⟩ := views.displayRouting.1 h n copy
    exact ⟨nBound, hBound, fun nm den => ⟨a, denA, DenotesName.functional denD den ▸ p⟩⟩
  · obtain ⟨hBound, nBound, a, d, denA, denD, p⟩ := views.displayRouting.2.2.1 h n minted
    exact ⟨nBound, hBound, fun nm den => ⟨a, denA, DenotesName.functional denD den ▸ p⟩⟩

private theorem DirectoryMembersAligned.offset_record {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks) (i : Nat) :
    blockOffset blocks i = (((blocks.map DirectoryBlockRead.record).take i).map (·.members.length)).sum := by
  unfold blockOffset
  rw [declarationKeys_length, ← List.map_take, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b mem
  simpa only [List.length_map, DirectoryBlockRead.record, Function.comp_apply] using
    congrArg List.length (aligned b (List.mem_of_mem_take mem)).2.2.2

set_option maxHeartbeats 1500000 in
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
  obtain ⟨blocks, parsed, ordering, aligned, columns, nodup, fields, frame, trace⟩ :=
    directory_placement_steps hcall
  obtain ⟨groups, sizes, decls, displays, flags, arities, ordinals, digests⟩ := columns
  have decls' : arows'.declarations.val = declarationKeys blocks := by
    simpa only [declarationKeys, hempty, List.nil_append] using decls
  have displays' : dir.display.val = displayKeys blocks := displays
  have lengths : (declarationKeys blocks).length = ((blocks.map DirectoryBlockRead.record).map (·.members.length)).sum := by
    rw [declarationKeys_length, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b mem
    simpa only [List.length_map, DirectoryBlockRead.record, Function.comp_apply] using congrArg List.length (aligned b mem).2.2.2
  have bounded : (arows.declarations.val ++ declarationKeys blocks).length ≤ Usize.max := by
    rw [hempty, List.nil_append, ← decls']
    exact arows'.declarations.property
  have alignedStart : emptyDirectory.display.val.length = arows.declarations.val.length := by
    rw [hempty]
    rfl
  obtain ⟨grow, phys, _, _, place⟩ := DirectoryBlockSteps.sound trace hp hviews.localNameRoute
    hviews.displayRouting.2.2.1 alignedStart bounded
  simp only [hempty, List.nil_append, List.length_nil, Nat.zero_add, ← decls', ← displays'] at place
  let records := blocks.map DirectoryBlockRead.record
  have read : ModuleWire.readVec 37 (ModuleWire.readDirBlock (wireProvenanceOfRaw prov))
      (bytesOfU8List rd.remaining.val) = some (records, bytesOfU8List rd'.remaining.val) := by
    have same : provenanceView prov = wireProvenanceOfRaw prov := by cases prov <;> rfl
    simpa only [ModuleWire.reads, same, remainingBytes, bytesOfU8List, records] using parsed
  have blockAt {b : Nat} {bl : ModuleWire.DirBlock} (hit : records[b]? = some bl) :
      ∃ raw, blocks[b]? = some raw ∧ raw.record = bl := by
    simp only [records, List.getElem?_map] at hit
    cases found : blocks[b]? with
    | none => simp [found] at hit
    | some raw => exact ⟨raw, rfl, Option.some.inj (by simpa only [found, Option.map_some] using hit)⟩
  have memberAt {blk : DirectoryBlockRead} (inBlocks : blk ∈ blocks) {j : Nat} {dm : ModuleWire.DirMember}
      (hit : blk.members[j]? = some dm) : ∃ item, blk.placed[j]? = some item ∧ item.wire = dm := by
    have wire := (aligned blk inBlocks).2.2.2
    rw [← wire, List.getElem?_map] at hit
    cases found : blk.placed[j]? with
    | none => simp [found] at hit
    | some item => exact ⟨item, rfl, Option.some.inj (by simpa only [found, Option.map_some] using hit)⟩
  have columnAt {α : Type} (collect : DirectoryBlockRead → DirectoryMemberRead → α)
      {b j : Nat} {blk : DirectoryBlockRead} {item : DirectoryMemberRead}
      (atBlock : blocks[b]? = some blk) (atRow : blk.placed[j]? = some item) :
      (blocks.flatMap (fun x => x.placed.map (collect x)))[blockOffset blocks b + j]? = some (collect blk item) := by
    clear * - atBlock atRow
    induction b generalizing blocks with
    | zero =>
      cases blocks with
      | nil => cases atBlock
      | cons head tail =>
        cases Option.some.inj atBlock
        simp only [blockOffset, List.take_zero, declarationKeys, List.flatMap_nil, List.length_nil,
          Nat.zero_add, List.flatMap_cons]
        exact keepGetAfterAppend (by simpa only [List.getElem?_map, atRow, Option.map_some])
    | succ b ih =>
      cases blocks with
      | nil => cases atBlock
      | cons head tail =>
        have tailAt : tail[b]? = some blk := atBlock
        simp only [blockOffset, List.take_succ_cons, declarationKeys, List.flatMap_cons,
          List.length_append, List.length_map, Nat.add_assoc]
        rw [List.getElem?_append_right (by simp)]
        simpa [blockOffset, declarationKeys] using ih (blocks := tail) tailAt
  have keyAt {b j : Nat} {blk : DirectoryBlockRead} {item : DirectoryMemberRead}
      (bAt : blocks[b]? = some blk) (mAt : blk.placed[j]? = some item) :
      arows'.declarations.val[blockOffset blocks b + j]? = some item.key := by
    rw [decls']
    exact columnAt (fun _ x => x.key) bAt mAt
  have dispAt {b j : Nat} {blk : DirectoryBlockRead} {item : DirectoryMemberRead}
      (bAt : blocks[b]? = some blk) (mAt : blk.placed[j]? = some item) :
      dir.display.val[blockOffset blocks b + j]? = some item.display := by
    rw [displays']
    exact columnAt (fun _ x => x.display) bAt mAt
  have denFor {blk : DirectoryBlockRead} (inBlocks : blk ∈ blocks) {item : DirectoryMemberRead}
      (inBlock : item ∈ blk.placed) {nm : Model.Name}
      (get : Model.lookupSelf decNames item.wire.display = some nm) : DenotesName s' item.display nm := by
    obtain ⟨_, _, ref, wire, resolved⟩ := fields blk inBlocks item inBlock
    rw [wire] at get
    exact localNameDenotes (hnames.imp (fun _ _ h => h.mono grow)) resolved get
  have eachKey {key : U32} (mem : key ∈ arows'.declarations.val) :
      ∃ (b j : Nat) (blk : DirectoryBlockRead) (item : DirectoryMemberRead), blocks[b]? = some blk ∧ blk.placed[j]? = some item ∧ item.key = key := by
    rw [decls', declarationKeys] at mem
    obtain ⟨blk, inBlocks, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨item, inBlock, eq⟩ := List.mem_map.mp mem
    obtain ⟨b, bAt⟩ := List.mem_iff_getElem?.mp inBlocks
    obtain ⟨j, jAt⟩ := List.mem_iff_getElem?.mp inBlock
    exact ⟨b, j, blk, item, bAt, jAt, eq⟩
  have getNames (i : Nat) : ∃ n, ∀ h, arows'.declarations.val[i]? = some h →
      DenotesName s' h n ∧ ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn n := by
    cases hit : arows'.declarations.val[i]? with
    | none => exact ⟨.anonymous, fun _ invalid => by cases invalid⟩
    | some key =>
      obtain ⟨b, j, blk, item, bAt, mAt, rfl⟩ := eachKey (List.mem_of_getElem? hit)
      obtain ⟨d, a, dd, da, placed, noCopy, fixed, parents⟩ := place b blk j item bAt mAt
      exact ⟨a, fun _ atKey => by cases Option.some.inj atKey; exact ⟨da, noCopy⟩⟩
  choose ν νAt using getNames
  have unique : arows'.declarations.val.Nodup := by rw [decls']; exact nodup
  have offset (j : Nat) := DirectoryMembersAligned.offset_record aligned j
  refine ⟨grow, phys, frame.2.2.2.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2.2,
    records, read, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, unique, ?_, ν, ?_, ?_, ?_, ?_⟩
  · intro b bl lookup
    obtain ⟨blk, bAt, rfl⟩ := blockAt lookup
    have inBlocks := List.mem_of_getElem? bAt
    have orderedAt : blk.ordinal.val = b + 1 := by
      have atIdx := congrArg (fun l : List Nat => l[b]?) ordering
      rw [List.getElem?_map, bAt, Option.map_some, List.getElem?_range'] at atIdx
      · simpa [Nat.add_comm] using atIdx
      · exact (List.getElem?_eq_some_iff.mp bAt).1
    rw [← offset, ← orderedAt]
    refine ⟨?_, ?_, ?_⟩
    · have formatted : blk.group = directoryGroup blk.record.group := by
        change blk.group = directoryGroup (groupView blk.group)
        cases blk.group <;> rfl
      rw [groups]
      change (blocks.map (·.group))[b]? = _
      simp only [List.getElem?_map, bAt, Option.map_some, formatted]
    · intro j bound
      have inBlock : j < blk.placed.length := by
        have len := congrArg List.length (aligned blk inBlocks).2.2.2
        simp only [DirectoryBlockRead.record, List.length_map] at len bound
        omega
      let item := blk.placed[j]
      have mAt : blk.placed[j]? = some item := List.getElem?_eq_some_iff.mpr ⟨inBlock, rfl⟩
      have idx := congrArg (fun l : List Nat => l[j]?) (aligned blk inBlocks).2.1
      have length : j < blk.size.val := by
        have lengths := congrArg List.length (aligned blk inBlocks).2.1
        simp only [List.length_map, List.length_range'] at lengths
        omega
      refine ⟨item.digest, item.member, ?_, ?_, ?_⟩
      · rw [digests]
        exact columnAt (fun _ x => (x.digest, x.member)) bAt mAt
      · apply Vector.toArray_inj.mp
        simpa only [digestOfArray, DirectoryBlockRead.record, Array.toArray_toList] using
          congrArg List.toArray ((aligned blk inBlocks).2.2.1 item (List.mem_of_getElem? mAt))
      · rw [List.getElem?_map, mAt, Option.map_some, List.getElem?_range'] at idx
        · simpa using idx
        · exact length
    · intro j dm jAt
      obtain ⟨item, mAt, eq⟩ := memberAt inBlocks jAt
      obtain ⟨generated, arity, ref, same, resolved⟩ := fields blk inBlocks item (List.mem_of_getElem? mAt)
      rw [eq] at generated arity same
      refine ⟨ref, item.display, blk.ordinal, item.arity, ?_, ?_, resolved, dispAt bAt mAt, ?_, ?_, rfl, ?_, arity.symm⟩
      · rw [same]
        exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
      · rw [same]
        exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
      · rw [generated, flags]
        exact columnAt (fun _ x => x.generated) bAt mAt
      · rw [ordinals]
        exact columnAt (fun b _ => b.ordinal) bAt mAt
      · rw [arities]
        exact columnAt (fun _ x => x.arity) bAt mAt
  · rw [displays', decls', displayKeys_length]
  · simp [flags, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · simp [ordinals, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · simp [arities, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · simp [groups, records, emptyDirectory]
  · simp [sizes, records, emptyDirectory]
  · rw [sizes]
    have sizesOf : ∀ blocks : List DirectoryBlockRead, DirectoryMembersAligned blocks →
        List.Forall₂ (fun sz (blk : ModuleWire.DirBlock) => sz.val = blk.members.length)
          (blocks.map (·.size)) (blocks.map DirectoryBlockRead.record)
      := by
        intro blocks h
        induction blocks with
        | nil => exact .nil
        | cons b rest ih =>
          exact .cons (h b List.mem_cons_self).1.symm
            (ih (fun raw mem => h raw (List.mem_cons_of_mem _ mem)))
    exact sizesOf blocks aligned
  · simp [digests, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · rw [decls', lengths]
  · intro h mem
    obtain ⟨b, j, blk, item, bAt, jAt, rfl⟩ := eachKey mem
    obtain ⟨d, a, dd, da, placed, fixed⟩ := place b blk j item bAt jAt
    rw [decls', declarationKeys] at mem
    have vacant := frame.1.2 item.key mem
    rw [hp.envRows.map] at vacant
    exact ⟨denotedNameIn phys.keys.keys da, Result.ok_injective vacant⟩
  · intro i h hit
    exact (νAt i h hit).1
  · intro i j ib jb same
    have hI : arows'.declarations.val[i]? = some arows'.declarations.val[i] := List.getElem?_eq_some_iff.mpr ⟨ib, rfl⟩
    have hJ : arows'.declarations.val[j]? = some arows'.declarations.val[j] := List.getElem?_eq_some_iff.mpr ⟨jb, rfl⟩
    have keyEq := DenotesName.inj phys.keys.keys ((νAt i _ hI).1) (same.symm ▸ (νAt j _ hJ).1)
    exact List.nodup_iff_eq_of_getElem_eq.mp unique _ _ ib jb keyEq
  · intro i ib
    have hI : arows'.declarations.val[i]? = some arows'.declarations.val[i] := List.getElem?_eq_some_iff.mpr ⟨ib, rfl⟩
    exact (νAt i _ hI).2
  · intro allSelf b bl lookup
    dsimp only
    intro j dm d jAt named
    obtain ⟨blk, bAt, rfl⟩ := blockAt lookup
    have inBlocks := List.mem_of_getElem? bAt
    obtain ⟨item, mAt, rfl⟩ := memberAt inBlocks jAt
    rw [← offset]
    obtain ⟨rawName, actual, rawDen, actDen, placed, _, fixed, parents⟩ := place b blk j item bAt mAt
    have dEq := DenotesName.functional rawDen (denFor inBlocks (List.mem_of_getElem? mAt) named)
    have aEq := DenotesName.functional actDen (νAt _ _ (keyAt bAt mAt)).1
    subst rawName
    subst actual
    refine ⟨fixed, ?_⟩
    intro p parentAt
    obtain ⟨earlier, dh, ah, pd, pa, suffix, dAt, aAt, pdd, pda, dShape, aShape⟩ := parents p parentAt
    have pi : p < blk.placed.length := earlier.trans (List.getElem?_eq_some_iff.mp mAt).1
    let pm := blk.placed[p]
    have pmAt : blk.placed[p]? = some pm := List.getElem?_eq_some_iff.mpr ⟨pi, rfl⟩
    have pmWire : blk.members[p]? = some pm.wire := by
      rw [← (aligned blk inBlocks).2.2.2, List.getElem?_map, pmAt]
      rfl
    have rawWire : blk.record ∈ records := List.mem_map_of_mem inBlocks
    obtain ⟨disp, decoded⟩ := Option.isSome_iff_exists.mp (allSelf blk.record rawWire pm.wire (List.mem_of_getElem? pmWire))
    have sameD : pm.display = dh := Option.some.inj ((dispAt bAt pmAt).symm.trans dAt)
    have sameA : pm.key = ah := Option.some.inj ((keyAt bAt pmAt).symm.trans aAt)
    subst dh
    subst ah
    have pEq := DenotesName.functional pdd (denFor inBlocks (List.mem_of_getElem? pmAt) decoded)
    have paEq := DenotesName.functional pda (νAt _ _ (keyAt bAt pmAt)).1
    exact ⟨earlier, pm.wire, disp, suffix, pmWire, decoded, pEq ▸ dShape, paEq ▸ aShape⟩

end

section
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem wireRow_slots (r : parse.artifact.wire.Row) :
    (wireRow r).slot.toNat = r.slot.val ∧ (wireRow r).index.toNat = r.index.val :=
  ⟨Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)⟩

private theorem wireRow_self (r : parse.artifact.wire.Row) :
    (wireRow r).slot = Model.selfSlot ↔ r.slot = parse.artifact.wire.SELF_SLOT := by
  constructor
  · intro eq
    apply UScalar.eq_of_val_eq
    have same := congrArg UInt32.toNat eq
    rw [(wireRow_slots r).1] at same
    simpa [Model.selfSlot, parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax] using same
  · intro eq
    apply UInt32.toNat_inj.mp
    rw [(wireRow_slots r).1, eq]
    simp [Model.selfSlot, parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax]

private theorem termDeclarationOperand {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {h : U32}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hdecls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (operand : TermRowOperand arows imported .Declarations ref h) :
    DenotesName s h (Model.DRef.inst ν deps (Model.decodeDRef ref)) := by
  obtain ⟨physical, rfl, read⟩ := operand
  obtain ⟨slot, idx⟩ := wireRow_slots physical
  rcases resolve_fields read with ⟨self, localRows, table, atKey⟩ | ⟨other, ir, installed, atKey⟩
  · have isSelf := (wireRow_self physical).mpr self
    unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    simp only [Model.decodeDRef, isSelf, beq_self_eq_true, ↓reduceIte, Model.DRef.inst, idx]
    exact hdecls _ _ (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey)
  · have nonSelf := (wireRow_self physical).not.mpr other
    simp only [Model.decodeDRef, beq_eq_false_iff_ne.mpr nonSelf, Bool.false_eq_true, ↓reduceIte,
      Model.DRef.inst, slot, idx]
    have named := hdeps _ _ (UScalar.cast .Usize physical.index) _ installed (by simpa only [parse.artifact.InstalledRows.get] using atKey)
    rwa [cast_usize_val] at named

private theorem termChildOperand {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {h : U32}
    {terms : Array Model.STerm} {tm : Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (prior : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) arows.terms.val terms.toList)
    (operand : TermRowOperand arows imported .Terms ref h)
    (decode : Model.lookupSelf terms ref = some tm) : DenotesTerm s h (tm.inst ν deps) := by
  obtain ⟨ref, rfl, read⟩ := operand
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decode
  rcases resolve_fields read with ⟨_, localRows, table, atKey⟩ | ⟨other, _⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    exact tableDenotes prior (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey) atModel
  · exact (other self).elim


private theorem recordFree_hints {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.hints = s.hints := by
  unfold scope_backend.Storage.record_free_bound at call
  unwind call
  all_goals first
    | (cases Result.ok_injective call; rfl)
    | (unfold scope_backend.Storage.record_free_bound_grow at call
       unwind call
       all_goals (cases Result.ok_injective call; rfl))

set_option maxHeartbeats 4000000 in
private theorem binaryInline_hints {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {r : Option (Option U32) × scope_backend.Storage}
    (call : s.push_binary_inline kind binder a b = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.push_binary_inline at call
  wind_using call [recordFree_hints]
  all_goals (cases Result.ok_injective call; first | rfl | assumption)

set_option maxHeartbeats 5000000 in
private theorem tryPushInline_hints {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (call : s.try_push_inline node leaf = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.try_push_inline at call
  wind_using call [recordFree_hints, binaryInline_hints]
  all_goals (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

set_option maxHeartbeats 5000000 in
private theorem packPush_hints {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (call : s.pack_and_push node mt = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.pack_and_push at call
  wind_using call [recordFree_hints]
  all_goals (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

private theorem freeVariable_hints {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [recordFree_hints]
  all_goals (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

private theorem pushSlow_fresh_hints {s st : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {id : U32} (wf : TermStoreWF s)
    (call : s.push_node_slow node poly = .ok (some id, st)) :
    id.val = termLen s ∧ st.hints = s.hints := by
  unfold scope_backend.Storage.push_node_slow at call
  obtain ⟨metadata, _, call⟩ := bind_eq_ok call
  cases metadata with
  | none => cases Result.ok_injective call
  | some => exact ⟨(pack_and_push_spec wf call).2.2.2.2.1, packPush_hints call⟩

private theorem newHint {st output : scope_backend.Storage} {hash : U64} {key id : U32}
    (call : (do
      let tag ← lift (UScalar.cast .U32 hash)
      let hints ← st.hints.insert tag id
      .ok (some id, { st with hints := hints })) = Result.ok (some key, output)) :
    key = id ∧ ∃ tag, st.hints.insert tag key = .ok output.hints := by
  simp only [lift, bind_ok] at call
  obtain ⟨hints, written, call⟩ := bind_eq_ok call
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  cases Option.some.inj same
  exact ⟨rfl, _, written⟩

private theorem constructArtifact_hints {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (wf : TermStoreWF s)
    (call : s.construct_artifact node poly = .ok (some key, s')) :
    s'.hints = s.hints ∨ (key.val = termLen s ∧ ∃ tag, s.hints.insert tag key = .ok s'.hints) := by
  unfold scope_backend.Storage.construct_artifact scope_backend.Storage.node at call
  split at call
  · exact .inl (freeVariable_hints call)
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
        obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
        cases hit with
        | none => cases Result.ok_injective foundAt
        | some =>
          cases Sum.inr.inj (Result.ok_injective foundAt)
          cases Result.ok_injective call
          exact .inl rfl
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        cases inlineResult with
        | none =>
          cases (try_push_inline_spec wf inlineAt : inline = s)
          obtain ⟨⟨slowResult, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
          cases slowResult with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            obtain ⟨position, start⟩ := pushSlow_fresh_hints wf slowAt
            obtain ⟨rfl, tag, written⟩ := newHint call
            exact .inr ⟨position, tag, by rwa [start] at written⟩
        | some inlineKey =>
          cases inlineKey with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            obtain ⟨rfl, tag, written⟩ := newHint call
            have position := (try_push_inline_spec wf inlineAt).2.2.2.2.1
            have start := tryPushInline_hints inlineAt
            exact .inr ⟨position, tag, by rwa [start] at written⟩
    · simp only [Bool.eq_false_iff.mpr okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call


private abbrev HintTable := verified_interner.Interner U32 U32

private noncomputable def hintBaseGet (m : storage.Map U32 U32) (key : U32) : Result (Option U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key

private theorem hintGet_tail (m : HintTable) (key : U32) :
    Layered.Check.hintGet m key = match fmLook m.tail.contents key with
      | none => hintBaseGet m.base key
      | some found => .ok (some found) := by
  unfold Layered.Check.hintGet verified_interner.Interner.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32, bind_ok]
  simp only [fmLook, id_eq, lift, bind_ok, alloc.sync.Arc.deref, hintBaseGet]
  cases (m.tail.contents.entries.find? (fun p => decide (p.1 = key))) <;> rfl

private theorem hintPutGet {before after : HintTable} {key value : U32}
    (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord before key value = .ok after)
    (q : U32) :
    Layered.Check.hintGet after q = if q = key then .ok (some value) else Layered.Check.hintGet before q := by
  have tailCase (after : HintTable) (baseEq : after.base = before.base)
      (contents : after.tail.contents = before.tail.contents.put key value) :
      Layered.Check.hintGet after q = if q = key then .ok (some value) else Layered.Check.hintGet before q := by
    rw [hintGet_tail after, hintGet_tail before, baseEq, contents, fmLook_put]
    by_cases same : q = key
    · simp [same]
    · simp [same, Function.update_of_ne]
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)
  · obtain ⟨empty, measured, call⟩ := bind_eq_ok call
    split at call
    · rename_i isEmpty
      split at call
      · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)
      · obtain ⟨⟨base, back⟩, opened, call⟩ := bind_eq_ok call
        obtain ⟨rfl, related⟩ := arc_exclusive_mut_eq opened
        obtain ⟨newBase, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have noTail : before.tail.contents.entries = [] := by
          apply List.isEmpty_iff.mp
          exact (Result.ok_injective measured).trans isEmpty
        rw [hintGet_tail, hintGet_tail before]
        simp only [fmLook, noTail, List.find?_nil, Option.map_none, related]
        simpa only [hintBaseGet, id_eq] using
          (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
            (f := id) (fun _ => rfl) lawfulEq_u32 put q)
    · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)

private theorem hintInsertLookup {before after : scope_backend.TermHints} {tag key : U32}
    (call : before.insert tag key = .ok after) :
    ∃ oldHead,
      Layered.Check.hintGet before.heads tag = .ok oldHead ∧
      (∀ q, Layered.Check.hintGet after.heads q =
        if q = tag then .ok (some key) else Layered.Check.hintGet before.heads q) ∧
      (∀ q, Layered.Check.hintGet after.previous q =
        if q = key ∧ oldHead.isSome then .ok oldHead else Layered.Check.hintGet before.previous q) ∧
      after.packed = before.packed ∧
      after.heads.leases = before.heads.leases ∧ after.previous.leases = before.previous.leases := by
  have leases {before after : HintTable} {k v : U32}
      (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord before k v = .ok after) :
      after.leases = before.leases := by
    unfold verified_interner.Interner.insert at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
  unfold scope_backend.TermHints.insert at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨head, read, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨heads, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨none, read, hintPutGet put, fun _ => by simp, rfl, leases put, rfl⟩
  | some old =>
    obtain ⟨previous, putPrev, call⟩ := bind_eq_ok call
    obtain ⟨heads, putHeads, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨some old, read, hintPutGet putHeads, ?_, rfl, leases putHeads, leases putPrev⟩
    intro q
    simpa only [Option.isSome_some, and_true] using hintPutGet putPrev q


private theorem hintChains_after_insert {before after : scope_backend.Storage} {tag key : U32}
    {oldHead : Option U32} (prior : Layered.Check.HintChainsOK before)
    (fresh : termLen before = key.val) (inserted : key.val < termLen after)
    (grow : termLen before ≤ termLen after)
    (headAt : Layered.Check.hintGet before.hints.heads tag = .ok oldHead)
    (heads : ∀ q, Layered.Check.hintGet after.hints.heads q =
      if q = tag then .ok (some key) else Layered.Check.hintGet before.hints.heads q)
    (previous : ∀ q, Layered.Check.hintGet after.hints.previous q =
      if q = key ∧ oldHead.isSome then .ok oldHead else Layered.Check.hintGet before.hints.previous q)
    (listed : ∀ v, verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord after.hints.heads = Result.ok v →
      (v.val.map (·.1)).Nodup ∧ ∀ e ∈ v.val, Layered.Check.hintGet after.hints.heads e.1 = Result.ok (some e.2)) :
    Layered.Check.HintChainsOK after := by
  have headCases : ∀ q n, Layered.Check.hintGet after.hints.heads q = .ok (some n) →
      (q = tag ∧ n = key) ∨ (q ≠ tag ∧ Layered.Check.hintGet before.hints.heads q = .ok (some n)) := by
    intro q n read
    rw [heads] at read
    by_cases same : q = tag
    · simp only [same, ↓reduceIte] at read
      exact .inl ⟨same, (Option.some.inj (Result.ok_injective read)).symm⟩
    · exact .inr ⟨same, by simpa only [same, ↓reduceIte] using read⟩
  have previousCases : ∀ q n, Layered.Check.hintGet after.hints.previous q = .ok (some n) →
      (q = key ∧ oldHead = some n) ∨ Layered.Check.hintGet before.hints.previous q = .ok (some n) := by
    intro q n read
    rw [previous] at read
    split at read
    · rename_i wrote
      exact .inl ⟨wrote.1, Result.ok_injective read⟩
    · exact .inr read
  have oldHeadSmall {n : U32} (found : oldHead = some n) : n.val < key.val := by
    rw [← fresh]
    exact prior.headsIn tag n (headAt.trans (congrArg Result.ok found))
  have oldPreviousSmall {q n : U32} (found : Layered.Check.hintGet before.hints.previous q = .ok (some n)) :
      n.val < key.val :=
    (prior.prevDown q n found).trans (fresh ▸ prior.prevKeysIn q n found)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, listed⟩
  · intro q n read
    rcases headCases q n read with ⟨_, rfl⟩ | ⟨_, old⟩
    · exact inserted
    · exact (prior.headsIn q n old).trans_le grow
  · intro q n read
    rcases previousCases q n read with ⟨rfl, written⟩ | old
    · exact oldHeadSmall written
    · exact prior.prevDown q n old
  · intro q n read
    rcases previousCases q n read with ⟨rfl, _⟩ | old
    · exact inserted
    · exact (prior.prevKeysIn q n old).trans_le grow
  · intro q q' n read read'
    rcases previousCases q n read with ⟨rfl, wrote⟩ | old <;>
      rcases previousCases q' n read' with ⟨rfl, wrote'⟩ | old'
    · rfl
    · exact (prior.headNotPrev tag n q' (headAt.trans (congrArg Result.ok wrote)) old').elim
    · exact (prior.headNotPrev tag n q (headAt.trans (congrArg Result.ok wrote')) old).elim
    · exact prior.prevInj q q' n old old'
  · intro q h n newHead newPrev
    rcases headCases q h newHead with ⟨rfl, rfl⟩ | ⟨other, oldHeadAt⟩ <;>
      rcases previousCases n h newPrev with ⟨rfl, wrote⟩ | oldPrev
    · exact (Nat.lt_irrefl _ (oldHeadSmall wrote))
    · exact (Nat.lt_irrefl _ (oldPreviousSmall oldPrev))
    · exact other (prior.headsInj q tag h oldHeadAt (headAt.trans (congrArg Result.ok wrote)))
    · exact prior.headNotPrev q h n oldHeadAt oldPrev
  · intro q q' n read read'
    rcases headCases q n read with ⟨rfl, rfl⟩ | ⟨_, old⟩ <;>
      rcases headCases q' n read' with ⟨rfl, same⟩ | ⟨_, old'⟩
    · rfl
    · have bound := prior.headsIn q' _ old'
      omega
    · subst n
      exact (Nat.lt_irrefl _ (fresh ▸ prior.headsIn q key old)).elim
    · exact prior.headsInj q q' n old old'


private theorem hintInterner_flat {before after : HintTable} {k v : U32}
    (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord before k v = .ok after) :
    after.base.flat = before.base.flat := by
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
      · obtain ⟨⟨base, back⟩, opened, call⟩ := bind_eq_ok call
        obtain ⟨rfl, related⟩ := arc_exclusive_mut_eq opened
        obtain ⟨_, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        simp only [related]
        exact map_insert_flat put
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl

private theorem hintInsert_flats {before after : scope_backend.TermHints} {tag key : U32}
    (call : before.insert tag key = .ok after) :
    after.heads.base.flat = before.heads.base.flat ∧ after.previous.base.flat = before.previous.base.flat := by
  unfold scope_backend.TermHints.insert at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨head, _, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨_, inserted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨hintInterner_flat inserted, rfl⟩
  | some old =>
    obtain ⟨_, insertedPrev, call⟩ := bind_eq_ok call
    obtain ⟨_, insertedHead, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨hintInterner_flat insertedHead, hintInterner_flat insertedPrev⟩

private theorem constructArtifact_hintChains {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32}
    (wf : TermStoreWF s) (prior : Layered.Check.HintChainsOK s)
    (headsFlat : s.hints.heads.base.flat = none) (prevFlat : s.hints.previous.base.flat = none)
    (call : s.construct_artifact node poly = .ok (some key, sc)) :
    Layered.Check.HintChainsOK sc ∧ sc.hints.heads.base.flat = none ∧ sc.hints.previous.base.flat = none := by
  have nodeSpec := storage_node_spec wf (show s.node node poly true = _ from call)
  have wf' := nodeSpec.1
  have grow := arenaLen_le_of_extends wf.packed wf'.packed nodeSpec.2.1.packed
  rcases constructArtifact_hints wf call with same | ⟨fresh, tag, inserted⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, same.symm ▸ headsFlat, same.symm ▸ prevFlat⟩
    · intro k n read
      exact Nat.lt_of_lt_of_le (prior.headsIn k n (by rwa [same] at read)) grow
    · simpa only [same] using prior.prevDown
    · intro n p read
      exact Nat.lt_of_lt_of_le (prior.prevKeysIn n p (by rwa [same] at read)) grow
    · simpa only [same] using prior.prevInj
    · simpa only [same] using prior.headNotPrev
    · simpa only [same] using prior.headsInj
    · simpa only [same] using prior.headsListed
  · obtain ⟨head, atHead, heads, prev, _⟩ := hintInsertLookup inserted
    obtain ⟨headsBase, prevBase⟩ := hintInsert_flats inserted
    have headsNone := headsBase.trans headsFlat
    have prevNone := prevBase.trans prevFlat
    obtain ⟨stored, atKey, _⟩ := nodeSpec.2.2.1
    have bound := termCell_some_lt wf'.packed atKey
    exact ⟨hintChains_after_insert prior fresh.symm bound grow atHead heads prev
      (fun _ listed => Layered.Terms.interner_entries_spec headsNone listed), headsNone, prevNone⟩


private theorem arenaCell_before_extension {α : Type} [ArenaRecord α]
    {a b : verified_arena.Arena α} (hw : ArenaWF a) (grow : ArenaExtends a b)
    {i : Nat} {x : α} (inside : i < arenaLen a) (read : arenaCell b i = some x) :
    arenaCell a i = some x := by
  obtain ⟨y, original⟩ := hw.cells i inside
  have same := Option.some.inj ((grow i y original).symm.trans read)
  exact same ▸ original

private theorem artifactBaseCoherence {s : parse.Input} {sc : scope_backend.Storage}
    {img : Option (alloc.sync.Arc flat.Image)}
    (prior : SingleBaseImage s img) (witness : ∀ i, img = some i → ExtendingBaseOK s i)
    (hw : TermStoreWF s.t.scope) (hw' : TermStoreWF sc) (grow : TermArenasExtend s.t.scope sc)
    (packed : sc.packed.base = s.t.scope.packed.base) (extra : sc.extra.base = s.t.scope.extra.base)
    (levelArgs : sc.level_args.base = s.t.scope.level_args.base)
    (wideMasks : sc.wide_masks.base = s.t.scope.wide_masks.base)
    (nats : sc.nats.base = s.t.scope.nats.base) (strs : sc.strs.base = s.t.scope.strs.base)
    (freeBounds : sc.free_bounds.base = s.t.scope.free_bounds.base)
    (hints : sc.hints.packed = s.t.scope.hints.packed) :
    let s' := { s with t := { s.t with scope := sc } }
    SingleBaseImage s' img ∧ ∀ i, img = some i → ExtendingBaseOK s' i := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [SingleBaseImage, packed, extra, levelArgs, wideMasks, nats, strs, freeBounds, hints] using prior
  · intro img' eq
    obtain ⟨old⟩ := witness img' eq
    refine ⟨{
      all := old.all
      baseFmt := old.baseFmt
      baseDir := old.baseDir
      baseV := old.baseV
      loaded := old.loaded
      decoded := old.decoded
      derived := old.derived
      tables := old.tables
      packedLe := old.packedLe.trans (arenaLen_le_of_extends hw.packed hw'.packed grow.packed)
      extraLe := old.extraLe.trans (arenaLen_le_of_extends hw.extra hw'.extra grow.extra)
      levelArgsLe := old.levelArgsLe.trans (arenaLen_le_of_extends hw.level_args hw'.level_args grow.level_args)
      wideMasksLe := old.wideMasksLe.trans (arenaLen_le_of_extends hw.wide_masks hw'.wide_masks grow.wide_masks)
      natsLe := old.natsLe.trans (arenaLen_le_of_extends hw.nats hw'.nats grow.nats)
      strsLe := old.strsLe.trans (arenaLen_le_of_extends hw.strs hw'.strs grow.strs)
      levelsLe := old.levelsLe
      namesLe := old.namesLe
      prefixKeys := old.prefixKeys
      prefixDisplay := old.prefixDisplay
      prefixLevels := old.prefixLevels
      prefixNodes := ?_
      prefixPacked := ?_
      prefixExtra := ?_
      prefixLevelArgs := ?_
      prefixWideMasks := ?_
      prefixNats := ?_
      prefixStrs := ?_
      declsFlat := old.declsFlat }⟩
    · intro i inImage
      obtain ⟨nd, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixNodes i inImage)
      change (termCell sc i).bind Leap.Image.nodeView = _
      rw [grow.cells i nd read]
      exact equal
    · intro i bound p raw read bits
      exact old.prefixPacked i bound p raw
        (arenaCell_before_extension hw.packed grow.packed (bound.trans_le old.packedLe) read) bits
    · intro i bound p read
      exact old.prefixExtra i bound p
        (arenaCell_before_extension hw.extra grow.extra (bound.trans_le old.extraLe) read)
    · intro i bound p read
      exact old.prefixLevelArgs i bound p
        (arenaCell_before_extension hw.level_args grow.level_args (bound.trans_le old.levelArgsLe) read)
    · intro i bound p read
      exact old.prefixWideMasks i bound p
        (arenaCell_before_extension hw.wide_masks grow.wide_masks (bound.trans_le old.wideMasksLe) read)
    · intro i bound p read
      exact old.prefixNats i bound p
        (arenaCell_before_extension hw.nats grow.nats (bound.trans_le old.natsLe) read)
    · intro i bound p read
      exact old.prefixStrs i bound p
        (arenaCell_before_extension hw.strs grow.strs (bound.trans_le old.strsLe) read)

private theorem artifactPackedFrame {s : parse.Input} {sc : scope_backend.Storage} {rows : U32 → Option env.Decl}
    {nd : expr_ast.Node} {poly : Bool} {key : U32} (prior : RepPacked s rows)
    (names : NodeNamesIn (arenaLen s.env.names) nd)
    (live : NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) nd)
    (closed : poly = false → NodeLevelsOK (LevelClosedA (arenaCell s.t.u.levels)) nd)
    (call : scope_backend.Storage.construct_artifact s.t.scope nd poly = .ok (some key, sc))
    (backing : TermsBackingKept s.t { s.t with scope := sc })
    (packed : sc.packed.base = s.t.scope.packed.base) (extra : sc.extra.base = s.t.scope.extra.base)
    (levelArgs : sc.level_args.base = s.t.scope.level_args.base)
    (wideMasks : sc.wide_masks.base = s.t.scope.wide_masks.base)
    (nats : sc.nats.base = s.t.scope.nats.base) (strs : sc.strs.base = s.t.scope.strs.base)
    (freeBounds : sc.free_bounds.base = s.t.scope.free_bounds.base)
    (strsUtf8 : ∀ i (str : alloc.sync.Arc String), arenaCell sc.strs i = some str →
      ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
        alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
        alloc.string.String.from_utf8 v = .ok (.Ok str))
    (hintChains : Layered.Check.HintChainsOK sc)
    (hintBases : sc.hints.heads.base.flat = none ∧ sc.hints.previous.base.flat = none) :
    let s' := { s with t := { s.t with scope := sc } }
    ArenasExtend s s' ∧ RepPacked s' rows := by
  dsimp only
  have hw := prior.terms.phys.store.terms.store
  have hLevels := prior.terms.phys.levels
  obtain ⟨afterStore, termGrow⟩ := storage_node_store_ok prior.terms.phys.store closed live call
  have nodeSpec := storage_node_spec hw (show s.t.scope.node nd poly true = _ from call)
  have nextWF := afterStore.terms.store
  have pfx : TermsPrefix s.t { s.t with scope := sc } := by
    refine ⟨arenaVals_prefix_of_extends hw.packed nextWF.packed termGrow.packed,
      arenaVals_prefix_of_extends hw.extra nextWF.extra termGrow.extra,
      arenaVals_prefix_of_extends hw.level_args nextWF.level_args termGrow.level_args,
      arenaVals_prefix_of_extends hw.wide_masks nextWF.wide_masks termGrow.wide_masks,
      arenaVals_prefix_of_extends hw.nats nextWF.nats termGrow.nats,
      arenaVals_prefix_of_extends hw.strs nextWF.strs termGrow.strs, List.prefix_refl _⟩
  have shape : ScopeOnly s.t { s.t with scope := sc } := by
    repeat' constructor
  have inst := prior.terms.phys.inst.scope_grow shape termGrow
  have phys : TermsPhysOK { s.t with scope := sc } := ⟨afterStore, hLevels, inst⟩
  have termNames : TermNamesIn { s.t with scope := sc } s.env.names :=
    ⟨prior.termNames.levels, node_push_names_ph prior.terms.phys.store nodeSpec prior.termNames.nodes names⟩
  have arenas : ArenasExtend s { s with t := { s.t with scope := sc } } :=
    ⟨pfx, (ArenasExtend.refl s).2.1, termGrow, .refl _, .refl _, .refl _⟩
  have hintsAt := backing
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hints, _⟩ := hintsAt
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  refine ⟨arenas, { prior with
    terms := { prior.terms with phys := phys, strsUtf8 := strsUtf8 }
    bounded := { prior.bounded with
      packed := nextWF.packed.bounded
      extra := nextWF.extra.bounded
      levelArgs := nextWF.level_args.bounded
      wideMasks := nextWF.wide_masks.bounded
      nats := nextWF.nats.bounded
      strs := nextWF.strs.bounded
      freeBounds := nextWF.free_bounds.bounded }
    termNames := termNames
    envHandles := envHandlesIn_mono_terms hw nextWF hLevels.mem hLevels.mem prior.envHandles pfx
    unleased := prior.unleased.of_backing (by unfold EnvBackingKept; repeat' constructor) backing
    packedNodesBase := packed.symm ▸ prior.packedNodesBase
    extraBase := extra.symm ▸ prior.extraBase
    levelArgsBase := levelArgs.symm ▸ prior.levelArgsBase
    wideMasksBase := wideMasks.symm ▸ prior.wideMasksBase
    natsBase := nats.symm ▸ prior.natsBase
    strsBase := strs.symm ▸ prior.strsBase
    freeBoundsBase := freeBounds.symm ▸ prior.freeBoundsBase
    baseCoherence := ⟨img, artifactBaseCoherence paired base hw nextWF termGrow
      packed extra levelArgs wideMasks nats strs freeBounds hints⟩
    hintsOK := ?_
    hintChains := hintChains
    hintBasesUnpacked := hintBases }⟩
  intro hi linked
  obtain ⟨bound, names, count⟩ := prior.hintsOK hi (hints.symm.trans linked)
  exact ⟨Nat.le_trans bound (arenaLen_le_of_extends hw.packed nextWF.packed termGrow.packed), names, count⟩

private theorem artifactImportFrame {s : parse.Input} {sc : scope_backend.Storage}
    {a : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {rows : U32 → Option env.Decl} {rec : ModuleWire.TermRec} {node : expr_ast.Node}
    {poly : Bool} {key : U32}
    (prior : RepPacked s rows) (operand : TermNodeAt a imports rec node)
    (names : NodeNamesIn (arenaLen s.env.names) node)
    (live : NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) node)
    (closed : poly = false → NodeLevelsOK (LevelClosedA (arenaCell s.t.u.levels)) node)
    (call : s.t.scope.construct_artifact node poly = .ok (some key, sc)) :
    ArenasExtend s { s with t := { s.t with scope := sc } } ∧
      RepPacked { s with t := { s.t with scope := sc } } rows := by
  have wf := prior.terms.phys.store.terms.store
  obtain ⟨chains, heads, prev⟩ :=
    constructArtifact_hintChains wf prior.hintChains prior.hintBasesUnpacked.1 prior.hintBasesUnpacked.2 call
  obtain ⟨backing, packed, extra, levelArgs, wideMasks, nats, strs, freeBounds⟩ :=
    construct_artifact_backing call
  obtain ⟨grows, after⟩ := artifactPackedFrame prior names live closed call backing
    packed extra levelArgs wideMasks nats strs freeBounds
    (operand.construct_strs_utf8 wf prior.terms.strsUtf8 call) chains ⟨heads, prev⟩
  exact ⟨grows, after⟩

private def decodeTermRecord (levels : Array Model.ULevel) (terms : Array Model.STerm) :
    ModuleWire.TermRec → Option Model.STerm
  | .bound i => some (.bound i)
  | .sort l => return .sort (← Model.lookupSelf levels l)
  | .const d ls => return .const (Model.decodeDRef d) (← ls.mapM (Model.lookupSelf levels))
  | .app f a => return .app (← Model.lookupSelf terms f) (← Model.lookupSelf terms a)
  | .lam t b => return .lam (← Model.lookupSelf terms t) (← Model.lookupSelf terms b)
  | .pi t b => return .pi (← Model.lookupSelf terms t) (← Model.lookupSelf terms b)
  | .letE t v b => return .letE (← Model.lookupSelf terms t) (← Model.lookupSelf terms v) (← Model.lookupSelf terms b)
  | .proj o f a => return .proj (Model.decodeDRef o) f (← Model.lookupSelf terms a)
  | .natLit words => some (.natLit (Model.bigUintVal words))
  | .strLit text => some (.strLit text)

private def decodeTermsFrom (levels : Array Model.ULevel) (terms : Array Model.STerm)
    (recs : List ModuleWire.TermRec) : Option (Array Model.STerm) :=
  recs.foldlM (init := terms) fun acc rec => do
    let tm ← decodeTermRecord levels acc rec
    some (acc.push tm)

private theorem decodeTermsFrom_empty (levels : Array Model.ULevel) (recs : List ModuleWire.TermRec) :
    decodeTermsFrom levels #[] recs = Model.decodeTermTable levels recs := by
  unfold decodeTermsFrom Model.decodeTermTable
  congr 1
  funext acc rec
  cases rec <;> simp [decodeTermRecord, Bind.bind, Option.bind_assoc]

private theorem termLevelOperands {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {levels : Array Model.ULevel}
    (prior : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (operands : List LevelOperand) (us : List Model.ULevel)
    (reads : ∀ op ∈ operands, LevelRowAt arows imported op.1 op.2.1 op.2.2)
    (decode : (operands.map (wireRow ∘ Prod.fst)).mapM (Model.lookupSelf levels) = some us) :
    List.Forall₂ (DenotesLevel s) (operands.map (·.2.1)) us ∧
    ∀ op ∈ operands, UniverseRowOK s.t.u.levels op.2.1 op.2.2 := by
  induction operands generalizing us with
  | nil =>
    cases Option.some.inj decode
    exact ⟨.nil, by simp⟩
  | cons op rest ih =>
    simp only [List.map_cons, List.mapM_cons, Function.comp_apply] at decode
    obtain ⟨u, model, after⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨tail, tailAt, equal⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj equal
    obtain ⟨den, flag⟩ := localLevelDenotes prior flags (reads op List.mem_cons_self) model
    obtain ⟨tailDen, allFlags⟩ := ih tail (fun p mem => reads p (List.mem_cons_of_mem _ mem)) tailAt
    refine ⟨.cons den tailDen, ?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact flag
    · exact allFlags p mem

private theorem termRecordLevels {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {levels : Array Model.ULevel} {terms : Array Model.STerm}
    {poly : Bool} {rec : ModuleWire.TermRec} {node : expr_ast.Node} {tm : Model.STerm}
    (prior : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (leaf : TermLeafOnWire arows imported poly rec node) (operands : TermNodeAt arows imported rec node)
    (decode : decodeTermRecord levels terms rec = some tm) :
    NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) node ∧
      (poly = false → NodeLevelsOK (LevelClosedA (arenaCell s.t.u.levels)) node) := by
  cases rec <;> cases node
  all_goals try (first | exact operands.elim | exact ⟨True.intro, fun _ => True.intro⟩)
  case sort.Sort =>
    obtain ⟨ref, rfl, read⟩ := leaf
    obtain ⟨u, found, _⟩ := Option.bind_eq_some_iff.mp decode
    exact (localLevelDenotes prior flags read found).2
  case const.Const =>
    obtain ⟨levels, ops, rfl, handles, reads, packed, flag⟩ := leaf
    obtain ⟨us, found, _⟩ := Option.bind_eq_some_iff.mp decode
    have checks := (termLevelOperands prior flags ops us reads found).2
    have contents := universe_args_toList packed
    rw [Layered.Check.vec_deref_val, handles] at contents
    refine ⟨?_, ?_⟩
    · intro l mem
      rw [contents] at mem
      obtain ⟨op, selected, rfl⟩ := List.mem_map.mp mem
      exact (checks op selected).1
    · intro noParams l mem
      rw [contents] at mem
      obtain ⟨op, selected, rfl⟩ := List.mem_map.mp mem
      exact (checks op selected).2
        (Bool.eq_false_iff.mpr (List.any_eq_false.mp (flag.symm.trans noParams) op selected))

private theorem termRecordNames {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {rec : ModuleWire.TermRec} {node : expr_ast.Node}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (names : NameKeysOK s.env)
    (decls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (imports : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val))
    (operand : TermNodeAt arows imported rec node) :
    NodeNamesIn (arenaLen s.env.names) node := by
  cases rec <;> cases node
  all_goals try (first | exact operand.elim | exact True.intro)
  all_goals exact denotedNameIn names (termDeclarationOperand decls imports operand.1)

private theorem bigUintVal_words (words : List U32) :
    Model.bigUintVal (words.map UScalar.val) = num_bigint.biguint.BigUint.digitsValue words := by
  induction words with
  | nil => rfl
  | cons word tail ih =>
    simp only [Model.bigUintVal, List.map_cons, List.foldr_cons,
      num_bigint.biguint.BigUint.digitsValue_cons] at ih ⊢
    rw [ih]
    rfl

private theorem termRecordDenotes {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {levels : Array Model.ULevel} {terms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {rec : ModuleWire.TermRec} {node stored : expr_ast.Node} {key : U32} {tm : Model.STerm}
    (levelPrefix : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (termPrefix : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) arows.terms.val terms.toList)
    (decls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (imports : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val))
    (operand : TermNodeAt arows imported rec node)
    (decode : decodeTermRecord levels terms rec = some tm)
    (cell : termCell s.t.scope key.val = some stored) (same : NodeSame stored node) :
    DenotesTerm s key (tm.inst ν deps) := by
  cases rec <;> cases node <;> try exact operand.elim
  all_goals cases stored <;> try exact same.elim
  case bound.Bound.Bound =>
    cases Option.some.inj decode
    simp only [NodeSame] at same
    simp only [TermNodeAt] at operand
    rw [Model.STerm.inst, operand, ← same]
    exact .bound cell
  case sort.Sort.Sort =>
    obtain ⟨ref, poly, rfl, read⟩ := operand
    obtain ⟨u, found, sameTm⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj sameTm
    simp only [NodeSame] at same
    cases same
    exact .sort cell (localLevelDenotes levelPrefix flags read found).1
  case const.Const.Const =>
    obtain ⟨head, limbs, ops, rfl, handles, reads, packed⟩ := operand
    obtain ⟨us, selected, sameTm⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj sameTm
    obtain ⟨nameEq, argsEq⟩ := same
    cases nameEq
    exact .const cell (termDeclarationOperand decls imports head)
      (by rw [argsEq, universe_args_toList packed, Layered.Check.vec_deref_val, handles]
          exact (termLevelOperands levelPrefix flags ops us reads selected).1)
  case app.App.App | lam.Lam.Lam | pi.Pi.Pi =>
    obtain ⟨a, readA, rest⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨b, readB, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    obtain ⟨eqA, eqB⟩ := same
    cases eqA
    cases eqB
    first
    | exact .app cell (termChildOperand termPrefix operand.1 readA) (termChildOperand termPrefix operand.2 readB)
    | exact .lam cell (termChildOperand termPrefix operand.1 readA) (termChildOperand termPrefix operand.2 readB)
    | exact .pi cell (termChildOperand termPrefix operand.1 readA) (termChildOperand termPrefix operand.2 readB)
  case letE.Let.Let =>
    obtain ⟨a, readA, rest⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨b, readB, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c, readC, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    obtain ⟨eqA, eqB, eqC⟩ := same
    cases eqA
    cases eqB
    cases eqC
    exact .letE cell (termChildOperand termPrefix operand.1 readA)
      (termChildOperand termPrefix operand.2.1 readB) (termChildOperand termPrefix operand.2.2 readC)
  case proj.Proj.Proj =>
    obtain ⟨a, found, equal⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj equal
    obtain ⟨eqName, eqField, eqSubject⟩ := same
    cases eqName
    cases eqField
    cases eqSubject
    obtain ⟨head, field, child⟩ := operand
    simpa only [Model.STerm.inst, field] using
      DenotesTerm.proj cell (termDeclarationOperand decls imports head) (termChildOperand termPrefix child found)
  case natLit.Nat.Nat =>
    cases Option.some.inj decode
    obtain ⟨limbs, rfl, made⟩ := operand
    rw [num_bigint.biguint.BigUint.new_spec] at made
    simp only [NodeSame] at same
    have value := congrArg num_bigint.biguint.BigUint.val (Result.ok_injective made)
    change num_bigint.biguint.BigUint.digitsValue limbs.val = _ at value
    simp only [alloc.sync.Arc.deref] at value
    rw [Model.STerm.inst, bigUintVal_words, value, ← same]
    exact .natLit cell
  case strLit.Str.Str =>
    cases Option.some.inj decode
    obtain ⟨field, read, made⟩ := operand
    have utf8 := strToUTF8_of_bytes (bv_stringOfStr made)
    have value := Option.some.inj (utf8.symm.trans read)
    simp only [NodeSame] at same
    rw [Model.STerm.inst, ← value, ← same]
    exact .strLit cell

private theorem termRowsImport {imports : Slice parse.artifact.InstalledRows}
    {s rd arows needs literals records s' rd' arows' needs' literals'}
    {rows : U32 → Option env.Decl} {levels : Array Model.ULevel}
    {terms terms' : Array Model.STerm} {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (trace : TermRowsRead imports s rd arows needs literals records s' rd' arows' needs' literals')
    (hp : RepPacked s rows)
    (levelsAt : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (termsAt : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) arows.terms.val terms.toList)
    (bounds : ∀ id ∈ arows.terms.val, id.val < termLen s.t.scope)
    (declAt : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (depAt : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imports.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val))
    (decode : decodeTermsFrom levels terms (records.map Prod.fst) = some terms') :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
    List.Forall₂ (fun id st => DenotesTerm s' id (st.inst ν deps)) arows'.terms.val terms'.toList ∧
    ∀ id ∈ arows'.terms.val, id.val < termLen s'.t.scope := by
  induction trace generalizing terms with
  | nil =>
    cases Option.some.inj decode
    exact ⟨ArenasExtend.refl _, hp, rfl, rfl, rfl, rfl, termsAt, bounds⟩
  | @cons s rd arows needs literals nextLits after need poly node rec scope key
      termRows nextNeeds rest s' rd' arows' needs' literals' wire operands leaf call assign needPush restTrace ih =>
    simp only [decodeTermsFrom, List.map_cons, List.foldlM_cons, Bind.bind, Option.bind_assoc] at decode
    obtain ⟨tm, decodedTerm, decodedTail⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨live, closed⟩ := termRecordLevels levelsAt flags leaf operands decodedTerm
    have names := termRecordNames hp.keys.keys declAt depAt operands
    obtain ⟨grow, packed⟩ := artifactImportFrame hp operands names live closed call
    let mid : parse.Input := { s with t := { s.t with scope := scope } }
    have wf := hp.terms.phys.store.terms.store
    have wf' := packed.terms.phys.store.terms.store
    have fact := storage_node_spec wf (show s.t.scope.node node poly true = _ from call)
    obtain ⟨stored, atKey, same⟩ := fact.2.2.1
    have midLevels : List.Forall₂ (DenotesLevel mid) arows.levels.val levels.toList :=
      levelsAt.imp fun _ _ den => DenotesLevel.mono grow den
    have midTerms : List.Forall₂ (fun i st => DenotesTerm mid i (st.inst ν deps)) arows.terms.val terms.toList :=
      termsAt.imp fun _ _ den => DenotesTerm.mono grow den
    have dn : ∀ i h, arows.declarations.val[i]? = some h → DenotesName mid h (ν i) :=
      fun i h found => DenotesName.mono grow (declAt i h found)
    have de : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
        imports.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName mid h (deps slot i.val) :=
      fun slot ir i h installed found => DenotesName.mono grow (depAt slot ir i h installed found)
    have sound := termRecordDenotes midLevels flags midTerms dn de operands decodedTerm atKey same
    have termRowsVal := Leap.Refinement.Models.vec_push_val assign
    have termRowsDen : List.Forall₂ (fun i st => DenotesTerm mid i (st.inst ν deps)) termRows.val
        (terms.push tm).toList := by
      rw [termRowsVal, Array.toList_push]
      exact Layered.Check.forall₂_snoc_intro (R := fun i st => DenotesTerm mid i (Model.STerm.inst ν deps st)) sound midTerms
    have termRowsBounds : ∀ i ∈ termRows.val, i.val < termLen mid.t.scope := by
      intro i mem
      rw [termRowsVal, List.mem_append] at mem
      rcases mem with mem | added
      · exact Nat.lt_of_lt_of_le (bounds i mem) (arenaLen_le_of_extends wf.packed wf'.packed grow.2.2.1.packed)
      · obtain rfl := List.mem_singleton.mp added
        exact termCell_some_lt wf'.packed atKey
    obtain ⟨further, output, names, levelsKept, flagsKept, declKept, termsDen, termsBound⟩ :=
      ih packed midLevels flags termRowsDen termRowsBounds dn de decodedTail
    exact ⟨grow.trans further, output, names, levelsKept, flagsKept, declKept, termsDen, termsBound⟩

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
  obtain ⟨records, _, _, readWire, _, trace⟩ := read_terms_decoded hcall
  change ModuleWire.readVec 1 ModuleWire.readTerm (bytesOfU8List rd.remaining.val) =
    some (records.map Prod.fst, bytesOfU8List rd'.remaining.val) at readWire
  obtain ⟨wire, remaining⟩ := Prod.mk.inj (Option.some.inj (readWire.symm.trans hwire))
  have decode : decodeTermsFrom decLevels #[] (records.map Prod.fst) = some decTerms := by
    rwa [decodeTermsFrom_empty, wire]
  have noTerms : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps))
      arows.terms.val (#[] : _root_.Array Model.STerm).toList := by
    rw [hempty]
    exact .nil
  have within : ∀ i ∈ arows.terms.val, i.val < termLen s.t.scope := by simp [hempty]
  obtain ⟨grow, phys, names, levels, flags, decls, denotes, bounds⟩ :=
    termRowsImport trace hp hlevels hlocU noTerms within hdecls hdeps decode
  exact ⟨grow, phys, names, levels, flags, decls, remaining, denotes, bounds⟩

end

section
open Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val)
open Layered.Terms
open parse.artifact.decls

private abbrev MemberMap :=
  std.collections.hash.map.HashMap U32 InductiveMember rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev ConstructorSet :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem memberGet (localMap : MemberMap) (key : U32) :
    std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 localMap key =
    .ok (fmLook localMap.contents key) :=
  hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32 _ _

private theorem memberCopied (m : Option InductiveMember) :
    core.option.OptionShared0T.copied InductiveMember.Insts.CoreMarkerCopy m = .ok m := by
  cases m <;> rfl

private theorem listedContains {listed : ConstructorSet} {key : U32}
    (h : std.collections.hash.set.HashSet.contains core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 listed key = .ok true) :
    SetMem listed key := by
  rw [hashset_contains _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32] at h
  have some := Result.ok_injective h
  simpa [List.find?_isSome, SetMem] using some

private def LocalMembers (decls : Slice env.Decl) (localMap : MemberMap) : Prop :=
  ∀ key member, fmLook localMap.contents key = some member →
    ∃ d ∈ decls.val, d.name = key ∧ InductiveMember.from_kind d.kind = .ok member

private def ListedCtor (decls : Slice env.Decl) (key : U32) : Prop :=
  ∃ d ∈ decls.val, ∃ p i ctors rec refl n all res idx,
    d.kind = .Inductive p i ctors rec refl n all res idx ∧ key ∈ ctors.val

private theorem collectCtorList (ctors : Slice U32) (satisfies : U32 → Prop)
    (source : ∀ key ∈ ctors.val, satisfies key) :
    ∀ start listed after, add_constructors_loop ctors listed start = Result.ok after →
      (∀ key, SetMem listed key → satisfies key) →
      ∀ key, SetMem after key → satisfies key := by
  partial_induct add_constructors_loop
  intro loop ih start listed after call prior
  by_cases inside : start < Slice.len ctors
  · simp only [inside, ↓reduceIte, lift, bind_ok] at call
    obtain ⟨ctor, atKey, call⟩ := bind_eq_ok call
    obtain ⟨⟨b, newSet⟩, inserted, call⟩ := bind_eq_ok call
    have mem := List.mem_of_getElem? (slice_index_usize_val atKey)
    have added := (hashset_insert_mem _ _ _ lawfulEq_u32 inserted).2.2
    exact ih _ _ _ call (fun key hk => by
      rcases (added key).mp hk with rfl | old
      · exact source _ mem
      · exact prior key old)
  · simp only [inside, ↓reduceIte] at call
    cases Result.ok_injective call
    exact prior

private theorem collectMembers (decls : Slice env.Decl) :
    ∀ map listed count start out outListed outCount,
      validate_inductive_links_loop0 decls map listed count start =
        Result.ok (out, outListed, outCount) →
      LocalMembers decls map → (∀ key, SetMem listed key → ListedCtor decls key) →
      LocalMembers decls out ∧ ∀ key, SetMem outListed key → ListedCtor decls key := by
  partial_induct validate_inductive_links_loop0
  intro loop ih localMap listed count start output outListed outCount call members ctors
  by_cases inside : start < Slice.len decls
  · simp only [inside, ↓reduceIte, lift, bind_ok] at call
    obtain ⟨d, fetched, call⟩ := bind_eq_ok call
    obtain ⟨member, classified, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, newMap⟩, written, call⟩ := bind_eq_ok call
    obtain ⟨⟨newListed, newCount⟩, nextListed, call⟩ := bind_eq_ok call
    have dMem := List.mem_of_getElem? (slice_index_usize_val fetched)
    have inserted := hashmap_insert _ _ _ lawfulEq_u32 written
    have newMembers : LocalMembers decls newMap := by
      intro key found lookup
      rw [inserted, fmLook_put] at lookup
      by_cases thisRow : key = d.name
      · subst key
        simp only [Function.update_self] at lookup
        cases Option.some.inj lookup
        exact ⟨d, dMem, rfl, classified⟩
      · rw [Function.update_of_ne thisRow] at lookup
        exact members key found lookup
    have newCtors : ∀ key, SetMem newListed key → ListedCtor decls key := by
      cases hKind : d.kind <;> rw [hKind] at nextListed
      all_goals try (cases Result.ok_injective nextListed; exact ctors)
      case Inductive params indices ctrs recursive reflexive nested all res idx =>
        simp only [lift, bind_ok] at nextListed
        obtain ⟨extended, adding, nextListed⟩ := bind_eq_ok nextListed
        cases Result.ok_injective nextListed
        exact collectCtorList ctrs.deref _ (fun key hk => by
          refine ⟨d, dMem, params, indices, ctrs, recursive, reflexive, nested, all, res, idx, hKind, ?_⟩
          rwa [Layered.Check.vec_deref_val] at hk) _ _ _ adding ctors
    exact ih _ _ _ _ _ _ _ call newMembers newCtors
  · simp only [inside, ↓reduceIte] at call
    cases Result.ok_injective call
    exact ⟨members, ctors⟩

private theorem familyCtorLoop (localMap : MemberMap) (ctors : Slice U32) (parent : U32) (count : Usize) :
    ∀ start, validate_family_loop0_loop0 localMap ctors parent count start = Result.ok (.inr ()) →
      ∀ j k, start.val ≤ j → ctors.val[j]? = some k →
        fmLook localMap.contents k = some (.Constructor parent) := by
  partial_induct validate_family_loop0_loop0
  intro loop ih start run j key ge atKey
  have jBound := (List.getElem?_eq_some_iff.mp atKey).1
  have inside : start < Slice.len ctors := by simpa [Slice.len] using Nat.lt_of_le_of_lt ge jBound
  simp only [inside, ↓reduceIte, memberGet, memberCopied, bind_ok] at run
  obtain ⟨k, fetched, run⟩ := bind_eq_ok run
  cases localHit : fmLook localMap.contents k with
  | none =>
    rw [localHit] at run
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | some member =>
    rw [localHit] at run
    cases member <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    all_goals try (obtain ⟨_, _, run⟩ := bind_eq_ok run; cases Result.ok_injective run)
    case Constructor parent' =>
      by_cases matchParent : parent' = parent
      · subst parent'
        simp only [↓reduceIte, lift, bind_ok] at run
        by_cases hit : j = start.val
        · rw [hit, slice_index_usize_val fetched] at atKey
          cases Option.some.inj atKey
          exact localHit
        · have next := usize_wrapping_succ_val start (by simpa [Slice.len] using inside) (by scalar_tac)
          exact ih _ run j key (by omega) atKey
      · simp only [matchParent, ↓reduceIte, bind_ok, Bool.false_eq_true] at run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run

private theorem familyAllLoop (localMap : MemberMap) (all ctors : Slice U32) (parent : U32) (count : Usize) :
    ∀ start, validate_family_loop0 localMap all ctors parent count start = Result.ok (.inr ()) →
      ∀ key ∈ ctors.val, fmLook localMap.contents key = some (.Constructor parent) := by
  partial_induct validate_family_loop0
  intro loop ih start run
  by_cases inside : start < Slice.len all
  · simp only [inside, ↓reduceIte] at run
    wind run
    all_goals first | (cases Result.ok_injective run; done) | exact ih _ run
  · simp only [inside, ↓reduceIte, Aeneas.Std.bind_assoc] at run
    obtain ⟨exit, checked, run⟩ := bind_eq_ok run
    cases exit with
    | inl => simp only [bind_ok] at run; cases Result.ok_injective run
    | inr =>
      intro key mem
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp mem
      exact familyCtorLoop localMap ctors parent count 0#usize checked i _ (by scalar_tac)
        (List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩)

private theorem checkedFamilyCtor {localMap : MemberMap} {all ctors : Slice U32} {parent : U32} {count : Usize}
    (call : validate_family localMap all ctors parent count = .ok (.Ok ())) :
    ∀ key ∈ ctors.val, fmLook localMap.contents key = some (.Constructor parent) := by
  unfold validate_family at call
  wind call
  all_goals first
    | (cases Result.ok_injective call; done)
    | exact familyAllLoop localMap all ctors parent count 0#usize (by assumption)

private theorem resolvedFormer {decls : Slice env.Decl} {s : parse.Input} {localMap : MemberMap} {key : U32} {p : Usize}
    (members : LocalMembers decls localMap)
    (call : resolve_member s localMap key = .ok (.Former p)) :
    (∃ d ∈ decls.val, d.name = key ∧ ∃ i ctors rec refl n all res idx,
      d.kind = .Inductive p i ctors rec refl n all res idx) ∨
    (∃ d, parse.views.Input.get_dependency s key = .ok (.Ok d) ∧ ∃ i ctors rec refl n all res idx,
      d.kind = .Inductive p i ctors rec refl n all res idx) := by
  unfold resolve_member at call
  simp only [memberGet, memberCopied, bind_ok] at call
  cases lookup : fmLook localMap.contents key with
  | none =>
    rw [lookup] at call
    obtain ⟨decl, found, call⟩ := bind_eq_ok call
    cases decl with
    | Err => cases Result.ok_injective call
    | Ok d =>
      right
      refine ⟨d, found, ?_⟩
      change InductiveMember.from_kind d.kind = .ok (.Former p) at call
      cases kind : d.kind <;> rw [kind] at call <;> cases Result.ok_injective call
      exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | some member =>
    rw [lookup] at call
    cases Result.ok_injective call
    obtain ⟨d, mem, named, classified⟩ := members key _ lookup
    left
    refine ⟨d, mem, named, ?_⟩
    cases kind : d.kind <;> rw [kind] at classified <;> cases Result.ok_injective classified
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩

private theorem checkedRuleFormer {input : parse.Input} {localMap : MemberMap}
    {key : U32} {rules : Slice env.Rule}
    (call : validate_rules input localMap key rules = .ok (.Ok ())) :
    ∃ p, resolve_member input localMap key = .ok (.Former p) := by
  unfold validate_rules at call
  obtain ⟨member, found, call⟩ := bind_eq_ok call
  cases member <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at call
  all_goals try (obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call; done)
  exact ⟨_, found⟩

private def AcceptedMember (input : parse.Input) (members : MemberMap) (listed : ConstructorSet)
    (d : env.Decl) : Prop :=
  match d.kind with
  | .Inductive _ _ ctors _ _ _ _ _ _ =>
      ∀ key ∈ ctors.val, fmLook members.contents key = some (.Constructor d.name)
  | .Constructor ind params _ =>
      fmLook members.contents ind = some (.Former params) ∧ SetMem listed d.name
  | .Recursor _ _ _ _ _ _ ind => ∃ p, resolve_member input members ind = .ok (.Former p)
  | _ => False

private theorem acceptedFormerGuard {members : MemberMap} {key : U32} {p q : Usize}
    (member : fmLook members.contents key = some (.Former p))
    (guard : (if p = q then Result.ok true else Result.ok false) = .ok true) :
    fmLook members.contents key = some (.Former q) := by
  by_cases same : p = q
  · rwa [same] at member
  · rw [if_neg same] at guard
    cases Result.ok_injective guard

private theorem linksLoopAccepted (decls : Slice env.Decl) (input : parse.Input) (members : MemberMap)
    (listed : ConstructorSet) (count : Usize) :
    ∀ index, validate_inductive_links_loop1 decls input members listed count index = .ok (.Ok ()) →
      ∀ j d, index.val ≤ j → decls.val[j]? = some d → AcceptedMember input members listed d := by
  partial_induct validate_inductive_links_loop1
  intro loop ih index run j d fromHere dAt
  have within := (List.getElem?_eq_some_iff.mp dAt).1
  have inside : index < Slice.len decls :=
    Nat.lt_of_le_of_lt fromHere within
  simp only [inside, ↓reduceIte] at run
  obtain ⟨atIndex, current, run⟩ := bind_eq_ok run
  by_cases sameIndex : j = index.val
  · rw [sameIndex, slice_index_usize_val current] at dAt
    cases Option.some.inj dAt
    cases kind : d.kind <;> rw [kind] at run
    all_goals simp only [AcceptedMember, kind]
    all_goals
      try simp only [memberGet, memberCopied, bind_ok, lift] at run
      wind run
    all_goals try contradiction
    all_goals try (cases Result.ok_injective run; done)
    all_goals first
      | (have good := checkedFamilyCtor (by assumption)
         simpa only [Layered.Check.vec_deref_val] using good)
      | exact checkedRuleFormer (by assumption)
      | (subst_vars
         exact ⟨acceptedFormerGuard (by assumption) (by assumption), listedContains (by assumption)⟩)
  · have advance := usize_wrapping_succ_val index
      (show index.val < decls.val.length from inside) (by scalar_tac)
    simp only [lift, bind_ok] at run
    wind run
    all_goals first
      | (cases Result.ok_injective run; done)
      | exact ih _ run j d (by omega) dAt

private theorem getInductiveFormer {decls : Slice env.Decl} {members : MemberMap}
    {key : U32} {params : Usize} (map : LocalMembers decls members)
    (lookup : fmLook members.contents key = some (.Former params)) :
    ∃ d ∈ decls.val, d.name = key ∧ ∃ i ctors rec refl n all res idx,
      d.kind = .Inductive params i ctors rec refl n all res idx := by
  obtain ⟨d, included, nameAt, classAt⟩ := map _ _ lookup
  refine ⟨d, included, nameAt, ?_⟩
  cases shape : d.kind <;> rw [shape] at classAt <;> cases Result.ok_injective classAt
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

private theorem determinateDeclName {decls : List env.Decl}
    (nodup : (decls.map env.Decl.name).Nodup) {d e : env.Decl}
    (dIn : d ∈ decls) (eIn : e ∈ decls) (named : d.name = e.name) : d = e := by
  obtain ⟨i, di, rfl⟩ := List.mem_iff_getElem.mp dIn
  obtain ⟨j, ei, rfl⟩ := List.mem_iff_getElem.mp eIn
  have iMap : i < (decls.map env.Decl.name).length := by simpa using di
  have jMap : j < (decls.map env.Decl.name).length := by simpa using ei
  have eq := List.nodup_iff_eq_of_getElem_eq.mp nodup i j iMap jMap (by simpa using named)
  subst j
  rfl

private theorem listedCtorOwner {decls : Slice env.Decl} {members : MemberMap} {listed : ConstructorSet}
    {input : parse.Input} {d : env.Decl} {ind : U32} {params fields : Usize}
    (nodup : (decls.val.map env.Decl.name).Nodup) (seen : d ∈ decls.val)
    (dKind : d.kind = .Constructor ind params fields)
    (map : LocalMembers decls members) (ctorList : ListedCtor decls d.name)
    (validated : ∀ f ∈ decls.val, AcceptedMember input members listed f)
    (atFormer : fmLook members.contents ind = some (.Former params)) :
    ∃ f ∈ decls.val, f.name = ind ∧ ∃ ni ctors rec refl nst all r i,
      f.kind = .Inductive params ni ctors rec refl nst all r i ∧ d.name ∈ ctors.val := by
  obtain ⟨f, fIn, p, ni, ctors, rec, reflexive, nst, all, res, idx, fKind, listedIn⟩ := ctorList
  have checked := validated f fIn
  simp only [AcceptedMember, fKind] at checked
  obtain ⟨c, cIn, cName, cClass⟩ := map _ _ (checked d.name listedIn)
  have equal := determinateDeclName nodup cIn seen cName
  subst c
  rw [dKind] at cClass
  have named : f.name = ind := by cases Result.ok_injective cClass; rfl
  obtain ⟨g, gIn, gName, ni', ctors', rec', refl', nst', all', res', idx', gKind⟩ :=
    getInductiveFormer map atFormer
  have sameFormer := determinateDeclName nodup fIn gIn (named.trans gName.symm)
  subst g
  rw [fKind] at gKind
  cases gKind
  exact ⟨f, fIn, named, _, _, _, _, _, _, _, _, fKind, listedIn⟩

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
  unfold validate_inductive_links at hcall
  obtain ⟨initial, mAt, hcall⟩ := bind_eq_ok hcall
  obtain ⟨empty, lAt, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨members, listed, count⟩, collected, hcall⟩ := bind_eq_ok hcall
  have emptyMembers : LocalMembers decls initial := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at mAt
    obtain ⟨_, _, mAt⟩ := bind_eq_ok mAt
    cases Result.ok_injective mAt
    intro k member found
    simp [fmLook, KernelModel.FiniteMap.empty] at found
  have emptyCtors : ∀ k, SetMem empty k → ListedCtor decls k := by
    unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default at lAt
    obtain ⟨initial, mAt, lAt⟩ := bind_eq_ok lAt
    cases Result.ok_injective lAt
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at mAt
    obtain ⟨_, _, mAt⟩ := bind_eq_ok mAt
    cases Result.ok_injective mAt
    intro k found
    simp [SetMem, KernelModel.FiniteMap.empty] at found
  obtain ⟨map, ctors⟩ := collectMembers decls _ _ _ _ _ _ _ collected emptyMembers emptyCtors
  have checked : ∀ d ∈ decls.val, AcceptedMember s members listed d := by
    intro d mem
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp mem
    exact linksLoopAccepted decls s members listed count _ hcall i _ (by scalar_tac)
      (List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩)
  intro d mem
  have accepted := checked d mem
  cases shape : d.kind
  all_goals simp only [AcceptedMember, shape] at accepted
  all_goals try exact accepted.elim
  case Inductive => exact True.intro
  case Constructor =>
    exact listedCtorOwner hnodup mem shape map (ctors _ accepted.2) checked accepted.1
  case Recursor =>
    obtain ⟨p, read⟩ := accepted
    rcases resolvedFormer map read with ⟨f, present, key, h⟩ | ⟨f, found, h⟩
    · exact .inl ⟨f, present, key, p, h⟩
    · exact .inr ⟨f, found, p, h⟩


end

section
open Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Layered.Terms Layered.Check.ModuleCodec

private theorem payloadMapM {α β γ : Type} {R : α → β → Prop} {P : β → γ → Prop}
    {f : α → Option γ} {refs : List α} {handles : List β} {values : List γ}
    (pairs : List.Forall₂ R refs handles)
    (step : ∀ a b c, R a b → f a = some c → P b c)
    (decode : refs.mapM f = some values) : List.Forall₂ P handles values := by
  induction pairs generalizing values with
  | nil => cases Option.some.inj decode; exact .nil
  | cons routed rest ih =>
    simp only [List.mapM_cons] at decode
    obtain ⟨there, selected, following⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨tail, decoded, equal⟩ := Option.bind_eq_some_iff.mp following
    cases Option.some.inj equal
    exact .cons (step _ _ _ routed selected) (ih decoded)

private theorem payloadReferenceAsOperand {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {table : parse.artifact.arena.Table}
    {wire : ModuleWire.WireRow} {key : U32}
    (h : WireRefResolves arows imported table wire key) : TermRowOperand arows imported table wire key := by
  obtain ⟨ref, eq, selected⟩ := h
  exact ⟨ref, eq.symm, selected⟩

private structure PayloadDenotation (s : parse.Input) (rows : parse.artifact.arena.Rows)
    (imports : Slice parse.artifact.InstalledRows) (names : Array Model.Name)
    (levels : Array Model.ULevel) (terms : Array Model.STerm)
    (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name) : Prop where
  nameAt : List.Forall₂ (DenotesName s) rows.names.val names.toList
  levelAt : List.Forall₂ (DenotesLevel s) rows.levels.val levels.toList
  termAt : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) rows.terms.val terms.toList
  declAt : ∀ i h, rows.declarations.val[i]? = some h → DenotesName s h (ν i)
  importAt : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
    imports.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val)

section
variable {s : parse.Input} {arows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
variable {names : Array Model.Name} {levels : Array Model.ULevel} {terms : Array Model.STerm}
variable {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}

private theorem PayloadDenotation.nameOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32} {value : Model.Name}
    (read : WireRefResolves arows imports .Names wire key)
    (decode : Model.lookupSelf names wire = some value) : DenotesName s key value := by
  obtain ⟨ref, rfl, selected⟩ := read
  exact localNameDenotes ctx.nameAt selected decode

private theorem PayloadDenotation.levelOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32} {value : Model.ULevel}
    (operand : WireRefResolves arows imports .Levels wire key)
    (decode : Model.lookupSelf levels wire = some value) : DenotesLevel s key value := by
  obtain ⟨ref, rfl, read⟩ := operand
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decode
  rcases resolve_fields read with ⟨_, localRows, table, atKey⟩ | ⟨other, _⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    exact tableDenotes ctx.levelAt (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey) atModel
  · exact (other self).elim

private theorem PayloadDenotation.termOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32} {value : Model.STerm}
    (read : WireRefResolves arows imports .Terms wire key)
    (decode : Model.lookupSelf terms wire = some value) : DenotesTerm s key (value.inst ν deps) :=
  termChildOperand ctx.termAt (payloadReferenceAsOperand read) decode

private theorem PayloadDenotation.declOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32}
    (read : WireRefResolves arows imports .Declarations wire key) :
    DenotesName s key ((Model.decodeDRef wire).inst ν deps) :=
  termDeclarationOperand ctx.declAt ctx.importAt (payloadReferenceAsOperand read)

private def decodeRuleRow (terms : Array Model.STerm) (rule : ModuleWire.RuleRec) : Option Model.SRule := do
  let rhs ← Model.lookupSelf terms rule.rhs
  some ⟨Model.decodeDRef rule.ctor, rule.fields, rhs⟩

private theorem PayloadDenotation.rule (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.RuleRec} {raw : env.Rule} {sr : Model.SRule}
    (read : PayloadRuleRead arows imports wire raw) (decode : decodeRuleRow terms wire = some sr) :
    DenotesRule s raw (sr.inst ν deps) := by
  obtain ⟨rhs, found, result⟩ := Option.bind_eq_some_iff.mp decode
  cases Option.some.inj result
  exact ⟨ctx.declOperand read.1, read.2.1.symm, ctx.termOperand read.2.2 found⟩

private theorem PayloadDenotation.kind (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.KindRec} {raw : env.Kind} {sr : Model.SKind}
    (read : PayloadKindRead arows imports wire raw) (decode : Model.decodeKind levels terms wire = some sr) :
    DenotesKind s raw (sr.inst ν deps) := by
  cases wire <;> cases raw <;> try exact read.elim
  case axiom.Axiom | opaque.Opaque =>
    cases Option.some.inj decode
    exact trivial
  case definition.Definition _ hint _ native =>
    obtain ⟨body, found, made⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj made
    refine ⟨ctx.termOperand read.1 found, ?_⟩
    have hc := read.2
    cases hint <;> cases native
    all_goals first | exact hc.elim | rfl | exact congrArg Model.Hints.regular hc.symm
  case inductive.Inductive =>
    obtain ⟨result, resultAt, following⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨index, indexAt, made⟩ := Option.bind_eq_some_iff.mp following
    cases Option.some.inj made
    obtain ⟨params, indices, rec, reflexive, nest, ctors, all, resAt, idxAt⟩ := read
    refine ⟨params.symm, indices.symm, ?_, rec.symm, reflexive.symm, nest.symm, ?_,
      ctx.levelOperand resAt resultAt, ctx.levelOperand idxAt indexAt⟩
    · rw [List.map_map, List.forall₂_map_right_iff]
      exact ctors.flip.imp (fun _ _ h => ctx.declOperand h)
    · rw [List.map_map, List.forall₂_map_right_iff]
      exact all.flip.imp (fun _ _ h => ctx.declOperand h)
  case ctor.Constructor =>
    cases Option.some.inj decode
    exact ⟨ctx.declOperand read.1, read.2.1.symm, read.2.2.symm⟩
  case recursor.Recursor =>
    obtain ⟨rules, rulesAt, made⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj made
    obtain ⟨params, indices, motives, minors, k, owner, rawRules⟩ := read
    refine ⟨params.symm, indices.symm, motives.symm, minors.symm, ?_, k.symm, ctx.declOperand owner⟩
    have den := payloadMapM (P := fun actual (model : Model.SRule) => DenotesRule s actual (model.inst ν deps))
      rawRules (fun _ _ _ read decoded => ctx.rule read decoded) rulesAt
    exact List.forall₂_map_right_iff.mpr den
  case quotient.Quot q s =>
    cases Option.some.inj decode
    cases q <;> cases read <;> rfl

private theorem PayloadDenotation.row (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.PayloadRec} {member : ModuleWire.DirMember} {raw : env.Decl} {sr : Model.SRow}
    {index : Nat} (nameAt : arows.declarations.val[index]? = some raw.name)
    (read : PayloadFieldsRead arows imports wire raw) (decode : Model.decodeRow names levels terms member wire = some sr) :
    DenotesRow s raw (sr.inst ν deps index) := by
  obtain ⟨display, _, following⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨params, paramsAt, following⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨ty, tyAt, following⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨kind, kindAt, following⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨id, _, result⟩ := Option.bind_eq_some_iff.mp following
  cases Option.some.inj result
  obtain ⟨unsafeEq, partialEq, paramReads, typeRead, kindRead, _⟩ := read
  exact ⟨ctx.declAt _ _ nameAt,
    payloadMapM paramReads (fun _ _ _ found decoded => ctx.nameOperand found decoded) paramsAt,
    ctx.termOperand typeRead tyAt, ctx.kind kindRead kindAt, unsafeEq.symm, partialEq.symm⟩

end

private theorem denotedTerm_bound {s : parse.Input} {key : U32} {tm : Model.Term}
    (wf : TermStoreWF s.t.scope) (h : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
  cases h <;> exact termCell_some_lt wf.packed (by assumption)

private theorem denotedLevel_bound {s : parse.Input} {key : U32} {level : Model.ULevel}
    (wf : LevelArenaWF s.t.u.levels) (h : DenotesLevel s key level) :
    key.val < arenaLen s.t.u.levels := by
  cases h <;> exact wf.mem.some_lt (by assumption)

private theorem DeclHandlesIn.of_denotation {s : parse.Input} {raw : env.Decl} {row : Model.Row}
    (phys : TermsPhysOK s.t) (h : DenotesRow s raw row) : DeclHandlesIn s.t raw := by
  have kinds := h.kind
  unfold DeclHandlesIn
  refine ⟨denotedTerm_bound phys.store.terms.store h.type, ?_⟩
  cases rawKind : raw.kind <;> try rw [rawKind] at kinds
  all_goals try exact True.intro
  case Definition =>
    cases modelKind : row.kind <;> try rw [modelKind] at kinds
    all_goals try exact kinds.elim
    exact denotedTerm_bound phys.store.terms.store kinds.1
  case Inductive =>
    cases modelKind : row.kind <;> try rw [modelKind] at kinds
    all_goals try exact kinds.elim
    obtain ⟨_, _, _, _, _, _, _, res, ind⟩ := kinds
    exact ⟨denotedLevel_bound phys.levels res, denotedLevel_bound phys.levels ind⟩
  case Recursor =>
    cases modelKind : row.kind <;> try rw [modelKind] at kinds
    all_goals try exact kinds.elim
    obtain ⟨_, _, _, _, rules, _, _⟩ := kinds
    intro rawRule mem
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp mem
    have modelInside := rules.length_eq ▸ inside
    have den := (List.forall₂_iff_get.mp rules).2 i inside modelInside
    exact denotedTerm_bound phys.store.terms.store den.2.2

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
  obtain ⟨record, acquired, fields⟩ := declaration_payload_decoded hcall
  change ModuleWire.readPayload (bytesOfU8List rd.remaining.val) =
    some (record, bytesOfU8List rd'.remaining.val) at acquired
  obtain ⟨same, restAt⟩ := Prod.mk.inj (Option.some.inj (acquired.symm.trans hwire))
  subst record
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, named, _⟩ := declaration_payload_header hcall
  have lookup := vector_index_at named
  have ctx : PayloadDenotation s br.rows br.imported decNames decLevels decTerms ν deps :=
    ⟨hnames, hlevels, hterms, hdecls, hdeps⟩
  have den := ctx.row lookup fields hdec
  exact ⟨restAt, DeclHandlesIn.of_denotation hp.terms.phys den, den⟩

end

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
