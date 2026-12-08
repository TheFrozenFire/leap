module

public import Model.Module.Rename
public import Model.Module.Corresp

/-!
# End-to-end module import soundness: assembling M1 + M2 + M3 + D + D′ (`stateful-layer-m6.md` §4.2)

Composes M6a's five pillars (`Cone`, `Rename`, `Corresp`, `Section`, `Step`) into the single
certified import theorem `importModule_sound`: given a certified writer `kW` with `KM.Inv kW` and
`SectionOf kW M_W σ`, and a receiver `kR` with `KM.Inv kR`, `RefsInstalled kR.flushed M_R σ`, and
`Realized kR.flushed M_R σ ν_R new_R`, constructs the renaming `φ : Renaming` and imported entries
`new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)` whose flat rows equal
`new_R.flatMap (·.rows)` and proves that the resulting `KM` state preserves `KM.Inv` via
`KM.inv_importModule`.
-/

@[expose] public section

namespace Model

/-- Rename one writer `MEntry` by `φ` for installation into receiver module `modIdx`. -/
def MEntry.renameForImport (φ : Renaming) (modIdx : ModIdx) (e : MEntry) : MEntry :=
  ⟨⟨e.decl.rename φ, e.rows.map (·.rename φ), true, e.spelled⟩, some modIdx, true⟩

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

/-- Under `deps_correspond` + `renaming_of_partial`, the writer's `cone` for own entry `i` maps
under `φ` into the receiver's `logical` prefix `kR.flushed.entries ++ new.take i`, and every name
in the strict closure maps to a row visible in `M_R`'s closure.
Proof idea: apply M1 (`cone_in_closure`) to locate each cone row's owner in
`closureOf kW M_W = M_W.index :: closureOf' kW (M_W.imports.map Prod.fst)`. Own rows before `idxW`
lie in `ownEntriesW.take i` (hence in `new.take i`); strict-closure rows map via `deps_correspond`
to rows owned by the matching `mR ∈ closureOf' kR (M_R.imports.map Prod.fst)` in `kR.flushed`. -/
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

/-- Each renamed writer entry `new[i]` satisfies all five per-entry obligations of
`KM.inv_importModule` (`RowsOf`, `Checks`, `spelled` visibility, `mentions + Row.refs` visibility,
and same-module `.type` prerequisite for non-type quotient rows).
Proof idea:
- `RowsOf`: M3 (`rowsOf_rename`) using `hW.base.rows idxW`, `import_cone_in_prefix`, `RecStable`
  from Lemma D′, freshness from `Realized`, `inv_safe_reserved_prereqs hW.base`, and `hW.quotUnique`.
- `Checks`: M2 (`checks_rename`) using `hW.base.checks idxW`, `import_cone_in_prefix`, and `RecStable`.
- `spelled` and `mentions + Row.refs` visibility: `hW.spelledVisible` + `hW.depsVisible` transported
  through `deps_correspond`.
- Non-type quotient prerequisite: `hW.quotUnique` locates the `.type` row in `ownEntriesW` at some
  `j < i`, which renames into `new[j]`. -/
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
Proof idea: obtain `φ` from `deps_correspond` + `renaming_of_partial`, check `Realized` transfers
to `new := ownEntriesW.map (MEntry.renameForImport φ M_R.index)` (same flat rows, same owner
`some M_R.index`, all `checked = true`, `imported = true`), and apply `KM.inv_importModule` with
`import_entries_valid`. -/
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
