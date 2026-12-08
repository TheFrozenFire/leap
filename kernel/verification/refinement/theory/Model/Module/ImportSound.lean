module

public import Model.Module.Rename
public import Model.Module.Corresp

/-!
# End-to-end module import soundness: assembling M1 + M2 + M3 + D + D′ (`stateful-layer-m6.md` §4.2)

Composes M6a's five pillars (`Cone`, `Rename`, `Corresp`, `Section`, `Step`) into the single
certified import theorem `importModule_sound`: given a certified writer `kW` with `KM.Inv kW` and
`SectionOf kW M_W σ`, and a receiver `kR` with `KM.Inv kR`, `RefsInstalled kR.flushed M_R σ`, and
`Realized kR.flushed M_R σ ν_R new_R`, constructs the renaming `φ : Renaming` and imported entries
`new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)` whose per-entry rows equal `new_R`'s
and proves that the resulting `KM` state preserves `KM.Inv` via `KM.inv_importModule`.
-/

@[expose] public section

namespace Model

/-- Rename one writer `MEntry` by `φ` for installation into receiver module `modIdx`. -/
def MEntry.renameForImport (φ : Renaming) (modIdx : ModIdx) (e : MEntry) : MEntry :=
  ⟨⟨e.decl.rename φ, e.rows.map (·.rename φ), true, e.spelled⟩, some modIdx, true⟩

/-! ### Proof helpers -/

theorem filter_index_canon {α : Type} (q : α → Bool) : ∀ (L : List α) (i : Nat)
    (hi : i < (L.filter q).length),
    ∃ (idx : Nat) (h : idx < L.length), L[idx]'h = (L.filter q)[i]'hi ∧
      (L.take idx).filter q = (L.filter q).take i
  | [], i, hi => by simp at hi
  | x :: L, i, hi => by
    by_cases hx : q x = true
    · have hf : (x :: L).filter q = x :: L.filter q := by simp [List.filter_cons, hx]
      cases i with
      | zero => exact ⟨0, by simp, by simp [hf], by simp⟩
      | succ i =>
        have hi' : i < (L.filter q).length := by rw [hf] at hi; simpa using hi
        obtain ⟨idx, h, h1, h2⟩ := filter_index_canon q L i hi'
        refine ⟨idx + 1, by simp; omega, ?_, ?_⟩
        · simp only [List.getElem_cons_succ, h1]
          simp [hf]
        · rw [List.take_succ_cons, List.filter_cons_of_pos hx, h2, hf, List.take_succ_cons]
    · have hf : (x :: L).filter q = L.filter q := by simp [List.filter_cons, hx]
      have hi' : i < (L.filter q).length := by rw [hf] at hi; exact hi
      obtain ⟨idx, h, h1, h2⟩ := filter_index_canon q L i hi'
      refine ⟨idx + 1, by simp; omega, ?_, ?_⟩
      · simp only [List.getElem_cons_succ, h1]
        simp [hf]
      · rw [List.take_succ_cons, List.filter_cons_of_neg hx, h2, hf]

theorem allRows_flushed (k : KM) : allRows k.flushed.toK.entries = allRows k.toK.entries := by
  simp [allRows, KM.toK, KM.flushed, List.flatMap_map]

theorem logical_flushed_append (k : KM) (X : List Entry) :
    logical (k.flushed.toK.entries ++ X) = logical (k.toK.entries ++ X) := by
  rw [logical_append, logical_append]
  congr 1
  simp [logical, KM.toK, KM.flushed, List.flatMap_map]

theorem Realized.of_flushed {k : KM} {M : ModuleArg} {σ : ASection} {ν : Nat → Name}
    {new : List MEntry} (h : Realized k.flushed M σ ν new) : Realized k M σ ν new := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, fun i hi => ?_, h4, h5, h6, h7, h8, fun i e he r hr qk fam eqName hk hne => ?_⟩
  · have := h3 i hi
    unfold FreshName at this ⊢
    rwa [allRows_flushed] at this
  · have := h9 i e he r hr qk fam eqName hk hne
    rwa [logical_flushed_append] at this

/-- `logical` of an entry list depends only on the rows. -/
theorem logical_map_toEntry_eq {L₁ L₂ : List MEntry} (h : L₁.map (·.rows) = L₂.map (·.rows)) :
    logical (L₁.map (·.toEntry)) = logical (L₂.map (·.toEntry)) := by
  have : L₁.flatMap (·.rows) = L₂.flatMap (·.rows) := by
    rw [List.flatMap_def, List.flatMap_def, h]
  simp only [logical, List.flatMap_map]
  exact congrArg _ this

/-! ### List-partitioning and `Realized` transfer helpers -/

/-- Two lists of lists with equal element lengths and equal flattenings are equal.
Proof idea: induction on `ls₁` generalizing `ls₂`; `List.append_inj` using equal head lengths. -/
theorem list_eq_of_flatten_eq_and_lengths_eq {α : Type} :
    ∀ {ls₁ ls₂ : List (List α)},
      ls₁.map List.length = ls₂.map List.length →
      ls₁.flatten = ls₂.flatten →
      ls₁ = ls₂ 
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, hl, hf => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [List.flatten_cons] at hf
    obtain ⟨h1, h2⟩ := List.append_inj hf hl.1
    rw [h1, list_eq_of_flatten_eq_and_lengths_eq hl.2 h2]

/-- Each renamed writer entry `new[i]` has the exact same row list as `new_R[i]`.
Proof idea: `SectionOf` gives `σ_M.blocks.map length = ownEntriesW.map (·.rows.length) = new.map (·.rows.length)`;
`Realized` gives `σ_M.blocks.map length = new_R.map (·.rows.length)`; apply
`list_eq_of_flatten_eq_and_lengths_eq` to `hflat : new.flatMap (·.rows) = new_R.flatMap (·.rows)`. -/
theorem import_entry_rows_eq {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection}
    {ν_R : Nat → Name} {new_R : List MEntry} {φ : Renaming}
    (hSec : SectionOf kW M_W σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hflat : ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.rows)).map (·.rename φ) =
      new_R.flatMap (·.rows)) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    new.map (·.rows) = new_R.map (·.rows) := by
  intro ownEntriesW new
  have hnew : new.map (·.rows) = ownEntriesW.map fun e => e.rows.map (·.rename φ) := by
    simp [new, MEntry.renameForImport, Function.comp_def]
  rw [hnew]
  refine list_eq_of_flatten_eq_and_lengths_eq ?_ ?_
  · rw [List.map_map, List.map_map]
    have h1 := hSec.2.2.2.1
    have h2 := hReal.2.2.2.2.2.2.1
    simp only [Function.comp_def, List.length_map]
    exact h1.symm.trans h2
  · rw [← List.flatMap_def, ← List.flatMap_def]
    rw [← hflat, List.map_flatMap]

/-- `Realized` transfers from `new_R` to `new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)`
because every entry of `new` has the same `rows` as `new_R` and satisfies
`checked = true ∧ owner = some M_R.index ∧ imported = true`.
Proof idea: use `import_entry_rows_eq`; every clause of `Realized` depends on `new` only via
`new.map (·.rows)` and the three metadata fields of `MEntry.renameForImport`. -/
theorem import_realized_transfer {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection}
    {ν_R : Nat → Name} {new_R : List MEntry} {φ : Renaming}
    (hSec : SectionOf kW M_W σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hflat : ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.rows)).map (·.rename φ) =
      new_R.flatMap (·.rows)) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    Realized kR.flushed M_R σ_M ν_R new := by
  intro ownEntriesW new
  have hrows : new.map (·.rows) = new_R.map (·.rows) := import_entry_rows_eq hSec hReal hflat
  have hflat' : new.flatMap (·.rows) = new_R.flatMap (·.rows) := by
    rw [List.flatMap_def, List.flatMap_def, hrows]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := hReal
  refine ⟨h1, h2, h3, h4, h5, hflat' ▸ h6, ?_, ?_, ?_⟩
  · rw [h7]
    have := congrArg (List.map List.length) hrows
    simpa [List.map_map, Function.comp_def] using this.symm
  · intro e he
    simp only [new, List.mem_map] at he
    obtain ⟨e₀, _, rfl⟩ := he
    exact ⟨rfl, rfl, rfl⟩
  · intro i e he r hr qk fam eqName hk hne
    have hi : i < new.length := (List.getElem?_eq_some_iff.mp he).1
    have hlen : new.length = new_R.length := by
      simpa using congrArg List.length hrows
    have hiR : i < new_R.length := hlen ▸ hi
    have heR : new_R[i]? = some new_R[i] := List.getElem?_eq_getElem hiR
    have hrowsI : new_R[i].rows = e.rows := by
      have := congrArg (fun l => l[i]?) hrows
      simp only [List.getElem?_map, he, heR, Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hlog : logical (kR.flushed.toK.entries ++ (new.take i).map (·.toEntry)) =
        logical (kR.flushed.toK.entries ++ (new_R.take i).map (·.toEntry)) := by
      rw [logical_append, logical_append, logical_map_toEntry_eq (L₁ := new.take i)
        (L₂ := new_R.take i) (by rw [List.map_take, List.map_take, hrows])]
    rw [hlog]
    exact h9 i new_R[i] heR r (hrowsI ▸ hr) qk fam eqName hk hne

/-- Non-copy of `fixedNames` transfers from `new_R` to `new`.
Proof idea: `import_entry_rows_eq` gives equal flat row sets `new.flatMap (·.rows) = new_R.flatMap (·.rows)`. -/
theorem import_noncopy_transfer {kW kR : KM} {M_W M_R : ModuleArg} {σ_M : ASection}
    {ν_R : Nat → Name} {new_R : List MEntry} {φ : Renaming}
    (hflat : ((kW.entries.filter (·.owner == some M_W.index)).flatMap (·.rows)).map (·.rename φ) =
      new_R.flatMap (·.rows))
    (hnoncopy : ∀ e ∈ new_R, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name := by
  intro ownEntriesW new e he r hr fn hfn
  have hmem : r ∈ new.flatMap (·.rows) := List.mem_flatMap.mpr ⟨e, he, hr⟩
  have hnf : new.flatMap (·.rows) = (ownEntriesW.flatMap (·.rows)).map (·.rename φ) := by
    simp [new, MEntry.renameForImport, List.flatMap_map, List.map_flatMap]
  rw [hnf, hflat] at hmem
  obtain ⟨e', he', hr'⟩ := List.mem_flatMap.mp hmem
  exact hnoncopy e' he' r hr' fn hfn

/-! ### Index embedding, visibility transport, cone transport, and quotient prerequisite -/

/-- Each own entry `ownEntriesW[i]` sits at an index `idxW < kW.entries.length` before which the own
entries are exactly `ownEntriesW.take i`. -/
theorem ownEntries_index_embed {kW : KM} {modIdx : ModIdx} :
    let ownEntriesW := kW.entries.filter (·.owner == some modIdx)
    ∀ i (hi : i < ownEntriesW.length),
      ∃ (idxW : Nat) (hidx : idxW < kW.entries.length),
        kW.entries[idxW]'hidx = ownEntriesW[i]'hi ∧
        (kW.entries.take idxW).filter (·.owner == some modIdx) = ownEntriesW.take i := by
  intro ownEntriesW i hi
  exact filter_index_canon (·.owner == some modIdx) kW.entries i hi

/-- Under `deps_correspond`, any writer row owned by a module `o` in `M_W`'s strict import closure
maps under `φ` to a row in `kR.flushed` that is visible in `M_R`'s closure in `kExt`, and lies in
`logical kR.flushed.toK.entries` whenever `r` is safe.
Proof idea: `deps_correspond` conjunct 2 aligns `o` with `mR ∈ closureOf' kR (M_R.imports.map Prod.fst)`
and pairs `aW.rows[j]` with `aR.rows[j]`, so `φ.f r.name ∈ aR.rows` (hence owned by `mR` in `kR.flushed`
by `hR.artifactRows`), and `deps_correspond` conjunct 3 puts `r.rename φ ∈ allRows kR.flushed.toK.entries`. -/
theorem import_strict_closure_visible {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    let kExt := { kR.flushed with entries := kR.flushed.entries ++ new }
    ∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
      ∀ r ∈ e.rows,
        r.rename φ ∈ allRows kR.flushed.toK.entries ∧
        (r.unsafeFlag = false → r.partialFlag = false →
          r.rename φ ∈ logical kR.flushed.toK.entries) ∧
        VisibleInClosure kExt M_R (φ.f r.name) := by
  intro ownEntriesW new kExt e he o ho hoc r hr
  have hRealK := Realized.of_flushed hReal
  have hRefsK : RefsInstalled kR M_R σ_M := hRefs
  have hφK : ∀ p ∈ correspPairs kW kR M_W σ_M ν_R, φ.f p.1 = p.2 := hφ
  obtain ⟨hA, _⟩ := deps_rename hW hR hCertW hCertR hSec hRefsK hRealK φ hφK
  have hAll : r.rename φ ∈ allRows kR.flushed.toK.entries := by
    rw [allRows_flushed]
    exact hA e he o ho hoc r hr
  refine ⟨hAll, fun hu hp => List.mem_filter.mpr ⟨hAll, by simp [Row.rename, hu, hp]⟩, ?_⟩
  obtain ⟨tsW, aW, mR, tsR, aR, hmemW, hmemR, hbyR, hmR, _, _, hl⟩ :=
    closure_match hW hR hCertW hCertR hSec.1 hRefsK o hoc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hit : i < tsW := by
    by_contra hge
    exact (hW.artifactRows _ hmemW).2 i e (show tsW ≤ i by omega) hi ho
  have hrn : r.name ∈ aW.rows := by
    rw [(hW.artifactRows _ hmemW).1]
    unfold rowNamesOf
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr
      ⟨List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hit]; exact hi⟩,
        by simp [ho]⟩, hr⟩)
  obtain ⟨j, hj, hjn⟩ := List.mem_iff_getElem.mp hrn
  have hjR : j < aR.rows.length := by omega
  have hφr : φ.f r.name = aR.rows[j] := by
    rw [← hjn]
    exact hφK _ (mem_correspPairs_dep hmemW hoc hbyR hj hjR)
  have hownR : kR.ownerOf (φ.f r.name) = some mR := by
    rw [hφr]
    exact KM.artifact_rows_ownerOf hR hmemR _ (List.getElem_mem _)
  have hmemNames : φ.f r.name ∈ (allRows kR.flushed.toK.entries).map (·.name) :=
    List.mem_map_of_mem (f := (·.name)) hAll
  unfold VisibleInClosure
  rw [KM.ownerOf_append_of_mem (k := kR.flushed) (k' := kExt) rfl hmemNames, KM.ownerOf_flushed,
    hownR]
  exact List.mem_cons_of_mem _ hmR

/-- Under `deps_correspond`, the writer's `cone` for own entry `i` maps under `φ` into the
receiver's `logical` prefix `kR.flushed.entries ++ new.take i`.
Proof idea: apply M1 (`cone_in_closure`) to locate each cone row's owner in
`closureOf kW M_W = M_W.index :: closureOf' kW (M_W.imports.map Prod.fst)`. Own rows before `idxW`
lie in `ownEntriesW.take i` (hence in `new.take i` by `ownEntries_index_embed`); strict-closure
rows land in `logical kR.flushed.toK.entries` by `import_strict_closure_visible`. -/
theorem import_cone_in_prefix {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR) (hviewR : kR.view = none)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ i (hi : i < ownEntriesW.length) (idxW : Nat) (hidx : idxW < kW.entries.length),
      kW.entries[idxW]'hidx = ownEntriesW[i]'hi →
      (kW.entries.take idxW).filter (·.owner == some M_W.index) = ownEntriesW.take i →
      let eW := ownEntriesW[i]'hi
      let preR := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      ∀ r ∈ cone eW.spelled (kW.toK.entries.take idxW) eW.decl eW.rows,
        r.rename φ ∈ logical preR := by
  intro ownEntriesW new i hi idxW hidx heq hpre eW preR r hr
  have he : kW.entries[idxW]? = some eW := by rw [List.getElem?_eq_getElem hidx, heq]
  have heW : eW ∈ ownEntriesW := List.getElem_mem _
  have hown : eW.owner = some M_W.index := by
    have := (List.mem_filter.mp heW).2
    simpa using this
  have hvis := cone_in_closure hW he hown r hr
  have hrL : r ∈ logical (kW.toK.entries.take idxW) := (cone_sublist _ _ _ _).subset hr
  obtain ⟨hrA, hsafe⟩ := List.mem_filter.mp hrL
  obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hrA
  obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
    (hW.ownedPrefix idxW eW he (by rw [hown]; rfl) j hji me hj)
  have hownR := KM.ownerOf_of_mem hW hme hre'
  rw [how] at hownR
  have hcl := VisibleAt_some_iff.mp hvis ow hownR
  rw [hclosW] at hcl
  have hu : r.unsafeFlag = false := by simp at hsafe; exact hsafe.1
  have hp : r.partialFlag = false := by simp at hsafe; exact hsafe.2
  change r.rename φ ∈ logical ((kR.flushed.entries ++ new.take i).map (·.toEntry))
  rw [List.map_append, logical_append]
  rcases List.mem_cons.mp hcl with rfl | hcl'
  · have hmeT : me ∈ (kW.entries.take idxW).filter (·.owner == some M_W.index) :=
      List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr
        ⟨j, by rw [List.getElem?_take_of_lt hji]; exact hj⟩, by simp [how]⟩
    rw [hpre] at hmeT
    have hnew : me.renameForImport φ M_R.index ∈ new.take i := by
      rw [show new.take i = (ownEntriesW.take i).map (MEntry.renameForImport φ M_R.index) by
        simp [new, List.map_take]]
      exact List.mem_map_of_mem hmeT
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp [Row.rename, hu, hp]⟩)
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hnew, List.mem_map_of_mem hre'⟩
  · obtain ⟨_, hlog, _⟩ := import_strict_closure_visible hW hR hCertW hCertR hSec hRefs hReal hφ
      me hme ow how hcl' r hre'
    exact List.mem_append_left _ (hlog hu hp)

/-- Spelled-name and dependency visibility transport from writer `kW` to receiver `kExt` for each
renamed own entry `new[i]`.
Proof idea: `hW.spelledVisible` and `hW.depsVisible` at `idxW` locate each referenced name in
`closureOfAt kW M_W.index ↔ closureOf kW M_W`. Own names before `idxW` map into `new.take i`
(owned by `M_R.index ∈ closureOf kExt M_R`); strict-closure names are handled by
`import_strict_closure_visible` (and spelled names are fixed by `φ.fixed`). -/
theorem import_spelled_and_deps_visible {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    let kExt := { kR.flushed with entries := kR.flushed.entries ++ new }
    ∀ i (hi : i < new.length),
      let e := new[i]'hi
      let pre := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∧
      (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∨ n ∈ e.rows.map (·.name)) := by
  sorry

/-- For any non-type quotient row in `new[i]`, its `.type` row appears in some earlier `new[j]`
(`j < i`).
Proof idea: invert `r = rW.rename φ` in `ownEntriesW[i]` (at `idxW`), apply `hW.quotUnique` to
locate the `.type` row `rQ` in some earlier own entry `kW.entries[idxQ]` (`idxQ < idxW`,
`owner = some M_W.index`), recover `j < i` via `ownEntries_index_embed`, and rename `rQ` by `φ`. -/
theorem import_quot_prereq {kW : KM} {M_W M_R : ModuleArg} {φ : Renaming}
    (hW : KM.Inv kW) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ i (hi : i < new.length),
      let e := new[i]'hi
      ∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
        ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
          ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName := by
  sorry

/-! ### Per-entry validity and end-to-end `importModule_sound` -/

/-- Each renamed writer entry `new[i]` satisfies all five per-entry obligations of
`KM.inv_importModule` (`RowsOf`, `Checks`, `spelled` visibility, `mentions + Row.refs` visibility,
and same-module `.type` prerequisite for non-type quotient rows).
Proof idea:
- `RowsOf`: M3 (`rowsOf_rename`) using `hW.base.rows idxW`, `import_cone_in_prefix`, `RecStable`
  from `deps_correspond` + `renaming_of_partial`, freshness and non-duplicate quotient from
  `import_realized_transfer`, and `inv_safe_reserved_prereqs hW.base`.
- `Checks`: M2 (`checks_rename`) using `hW.base.checks idxW`, `import_cone_in_prefix`, and `RecStable`.
- `spelled` and `mentions + Row.refs` visibility: `import_spelled_and_deps_visible`.
- Non-type quotient prerequisite: `import_quot_prereq`. -/
theorem import_entries_valid {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    {φ : Renaming}
    (hW : KM.Inv kW) (hR : KM.Inv kR) (hviewR : kR.view = none)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hWMod : ∀ e ∈ kW.entries, e.owner = some M_W.index → e.checked = true)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hφ : ∀ p ∈ correspPairs kW kR.flushed M_W σ_M ν_R, φ.f p.1 = p.2) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
    ∀ i (hi : i < new.length),
      let e := new[i]'hi
      let pre := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      let kExt := { kR.flushed with entries := kR.flushed.entries ++ new }
      RowsOf pre e.decl e.rows ∧
      Checks e.spelled pre e.decl e.rows ∧
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∧
      (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M_R n) ∨ n ∈ e.rows.map (·.name)) ∧
      (∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
        ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
          ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) := by
  sorry

/-- End-to-end certified module import theorem (`stateful-layer-m6.md` §4.2):
from a certified writer `kW` and receiver `kR` realizing the same `ASection`, produces the total
injective renaming `φ : Renaming` and imported entries `new` whose rows match `new_R` and whose
installation preserves `KM.Inv`.
Proof idea: obtain `φ` from `deps_correspond` + `renaming_of_partial`, apply `import_realized_transfer`,
`import_noncopy_transfer`, `import_entries_valid`, and `KM.inv_importModule`. -/
theorem importModule_sound {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {hhash : Digest} {σ_M : ASection} {ν_R : Nat → Name}
    {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR) (hviewR : kR.view = none) (hnoR : NoUnowned kR)
    (hfR : kR.toK.FlushOK)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hWMod : ∀ e ∈ kW.entries, e.owner = some M_W.index → e.checked = true)
    (hclosW : ∀ o, o ∈ closureOfAt kW M_W.index ↔ o ∈ closureOf kW M_W)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR.flushed M_R σ_M)
    (hReal : Realized kR.flushed M_R σ_M ν_R new_R)
    (hnoncopy : ∀ e ∈ new_R, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    ∃ φ : Renaming,
      let new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)
      new.flatMap (·.rows) = new_R.flatMap (·.rows) ∧
      KM.Inv { kR.flushed with
        entries := kR.flushed.entries ++ new
        artifacts := (M_R.index, kR.flushed.entries.length + new.length,
          ⟨M_R.name, hhash, M_R.toolchain, σ_M.provenance, M_R.imports.map Prod.fst,
            rowNamesOf new⟩) :: kR.artifacts } := by
  sorry

end Model
