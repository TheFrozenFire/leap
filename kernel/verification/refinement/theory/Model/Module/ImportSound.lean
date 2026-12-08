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

/-! ### List-partitioning and `Realized` transfer helpers -/

/-- Two lists of lists with equal element lengths and equal flattenings are equal.
Proof idea: induction on `ls₁` generalizing `ls₂`; `List.append_inj` using equal head lengths. -/
theorem list_eq_of_flatten_eq_and_lengths_eq {α : Type} :
    ∀ {ls₁ ls₂ : List (List α)},
      ls₁.map List.length = ls₂.map List.length →
      ls₁.flatten = ls₂.flatten →
      ls₁ = ls₂ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ### Index embedding, visibility transport, cone transport, and quotient prerequisite -/

/-- Each own entry `ownEntriesW[i]` comes from a unique index `idxW < kW.entries.length` such that
every earlier own entry `ownEntriesW[j]` (`j < i`) appears in `kW.entries.take idxW`.
Proof idea: standard `List.filter` index embedding. -/
theorem ownEntries_index_embed {kW : KM} {modIdx : ModIdx} :
    let ownEntriesW := kW.entries.filter (·.owner == some modIdx)
    ∀ i (hi : i < ownEntriesW.length),
      ∃ (idxW : Nat) (hidx : idxW < kW.entries.length),
        kW.entries[idxW]'hidx = ownEntriesW[i]'hi ∧
        ∀ j (hj : j < i), ownEntriesW[j]'(Nat.lt_trans hj hi) ∈ kW.entries.take idxW := by
  sorry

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
  sorry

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
      let eW := ownEntriesW[i]'hi
      let preR := (kR.flushed.entries ++ new.take i).map (·.toEntry)
      ∀ r ∈ cone eW.spelled (kW.toK.entries.take idxW) eW.decl eW.rows,
        r.rename φ ∈ logical preR := by
  sorry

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
