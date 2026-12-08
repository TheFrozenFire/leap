module

public import Model.Module.Cone

/-!
# Artifact closure correspondence and partial-bijection extension: Lemmas D and D′ (milestone 6a §4.2)

- **Lemma D′ (`renaming_of_partial`):** Any finite partial bijection `pairs : List (Name × Name)`
  that fixes `dom ∩ fixedNames` and maps no non-fixed name into `fixedNames` extends constructively
  to a total injective `φ : Renaming` (in fact a finite-support permutation), preserving `RecStable`
  on any row list whose recursor rows and base types lie in `pairs` with matching suffixes.
- **Lemma D (`deps_correspond`):** Given writer `k_W`, receiver `k_R`, a deterministic section
  registry `secOfHash : Digest → Option ASection` (supplied under `¬ HasBlake3Collision` in M6d),
  `SectionOf k_W M_W σ_M`, `RefsInstalled k_R M_R σ_M`, and `Realized k_R M_R σ_M ν_R new_R`,
  constructs a single injective finite partial bijection `pairs` aligning every module in `M_W`'s
  import closure with its matching module in `M_R`'s closure (consistent across overlapping
  diamonds) plus `M_W`'s own rows with `ν_R`, so that every `φ : Renaming` extending `pairs`
  transports every row in the closure and every row of `M_W` on the nose with `RecStable`.
-/

@[expose] public section

namespace Model

/-! ### Finite partial bijections and Lemma D′ (`renaming_of_partial`) -/

/-- A finite partial bijection on `Name` that fixes `fixedNames` on its domain and maps no non-fixed
name into `fixedNames`. -/
structure PartialBij (pairs : List (Name × Name)) : Prop where
  domNodup : (pairs.map Prod.fst).Nodup
  ranNodup : (pairs.map Prod.snd).Nodup
  fixesFixed : ∀ p ∈ pairs, p.1 ∈ fixedNames → p.2 = p.1
  avoidsFixed : ∀ p ∈ pairs, p.1 ∉ fixedNames → p.2 ∉ fixedNames

/-- Look up the image of `n` in an association list `pairs`. -/
def assocLookup (pairs : List (Name × Name)) (n : Name) : Option Name :=
  (pairs.find? (fun p => p.1 == n)).map Prod.snd

/-- Constructive finite-support permutation extending `pairs`: maps `D` to `R` via `pairs`, maps
`R \ D` bijectively to `D \ R` via `rOnly.zip dOnly`, and fixes everything else. -/
def extendPartialFn (pairs : List (Name × Name)) (n : Name) : Name :=
  match assocLookup pairs n with
  | some y => y
  | none =>
      let dom := (pairs.map Prod.fst).filter (fun x => !fixedNames.contains x)
      let ran := (pairs.map Prod.snd).filter (fun y => !fixedNames.contains y)
      let dOnly := dom.filter (fun x => !ran.contains x)
      let rOnly := ran.filter (fun y => !dom.contains y)
      match assocLookup (rOnly.zip dOnly) n with
      | some y => y
      | none => n

theorem assocLookup_of_mem {pairs : List (Name × Name)} (hnd : (pairs.map Prod.fst).Nodup)
    {x y : Name} (hmem : (x, y) ∈ pairs) :
    assocLookup pairs x = some y := by
  sorry

theorem assocLookup_eq_some_iff {pairs : List (Name × Name)} (hnd : (pairs.map Prod.fst).Nodup)
    {x y : Name} :
    assocLookup pairs x = some y ↔ (x, y) ∈ pairs := by
  sorry

/-- `dOnly` and `rOnly` have equal length because `dom` and `ran` are `Nodup` lists of equal length.
Proof idea: both `|dom \ ran| + |dom ∩ ran| = |dom|` and `|ran \ dom| + |ran ∩ dom| = |ran|`, and
the intersection filters have equal length (same membership, both `Nodup`). -/
theorem filter_diff_length_eq {dom ran : List Name}
    (hd : dom.Nodup) (hr : ran.Nodup) (hlen : dom.length = ran.length) :
    (dom.filter fun x => !ran.contains x).length =
      (ran.filter fun y => !dom.contains y).length := by
  sorry

/-- `extendPartialFn pairs` is injective whenever `PartialBij pairs`.
Proof idea: case split on the three branches (`assocLookup pairs`, `assocLookup (rOnly.zip dOnly)`,
and identity). Their images are `ran ∪ (dom ∩ fixed)`, `dOnly = dom \ ran`, and the complement of
`dom ∪ ran`, which are pairwise disjoint, and each branch is injective (`ranNodup` on the first,
`dOnly.Nodup` on the second via `filter_diff_length_eq`, identity on the third). -/
theorem extendPartialFn_inj {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    Function.Injective (extendPartialFn pairs) := by
  sorry

/-- `extendPartialFn pairs` fixes every `n ∈ fixedNames`.
Proof idea: if `assocLookup pairs n = some y`, `hp.fixesFixed` gives `y = n`; otherwise `n ∉ rOnly`
because `ran` excludes `fixedNames`, so `extendPartialFn` returns `n`. -/
theorem extendPartialFn_fixed {pairs : List (Name × Name)} (hp : PartialBij pairs) :
    ∀ n ∈ fixedNames, extendPartialFn pairs n = n := by
  sorry

/-- **Lemma D′ (`renaming_of_partial`, §4.2).** Every finite partial bijection `pairs` preserving
`fixedNames` extends to a total injective `φ : Renaming`, and satisfies `RecStable φ rs` whenever
every recursor row of `rs` and its generating base name lie in `pairs` with matching suffix.
Proof idea: build `φ := ⟨extendPartialFn pairs, extendPartialFn_inj hp, extendPartialFn_fixed hp⟩`;
extension follows from `assocLookup_of_mem`, and `RecStable` follows immediately from `hrec`. -/
theorem renaming_of_partial {pairs : List (Name × Name)} (hp : PartialBij pairs)
    {rs : List Row}
    (hrec : ∀ r ∈ rs,
      (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
      ∀ base s, r.name = .str base s →
        ∃ r' base', (r.name, r') ∈ pairs ∧ (base, base') ∈ pairs ∧ r' = .str base' s) :
    ∃ φ : Renaming, (∀ p ∈ pairs, φ.f p.1 = p.2) ∧ RecStable φ rs := by
  sorry

/-! ### Certified installed-artifact registry and Lemma D (`deps_correspond`) -/

/-- Every installed artifact in `k` corresponds to its abstract section in `secOfHash`:
manifest metadata, direct/referenced imports, row instantiation, `FixedPreserving`, and
`RefsInBounds` all match `σ`. (Discharged by `CertReg` under `¬ HasBlake3Collision` in M6d.) -/
def ArtifactsCertified (secOfHash : Digest → Option ASection) (k : KM) : Prop :=
  ∀ idx ts art, (idx, ts, art) ∈ k.artifacts →
    ∃ σ : ASection,
      secOfHash art.hash = some σ ∧
      art.name = σ.name ∧
      List.Forall₂
        (fun (d : ModIdx) (dir : String × Digest) =>
          ∃ dart, k.artifactOf d = some dart ∧ dart.name = dir.1 ∧ dart.hash = dir.2)
        art.direct σ.direct ∧
      (σ.referenced.map Prod.fst).Nodup ∧
      (∀ p ∈ σ.referenced,
        ∃ ridx rart, ridx ∈ closureReach k.artifacts art.direct ∧
          k.artifactOf ridx = some rart ∧ rart.name = p.1 ∧ rart.hash = p.2) ∧
      RefsInBounds k σ ∧
      let ownEntries := (k.entries.take ts).filter (·.owner == some idx)
      let ownRows := ownEntries.flatMap (·.rows)
      let ownFn : Nat → Name := fun i => (art.rows[i]?).getD .anonymous
      ownRows = σ.inst ownFn (depRowOf k σ) ∧
      art.rows.length = σ.rowCount ∧
      FixedPreserving σ ownFn

/-- For a matched module `(idxW, artW)` in `k_W` and `(idxR, artR)` in `k_R` with the same hash,
every module in `artW`'s transitive closure matches a unique module in `artR`'s transitive closure
with the same `(name, hash)` and equal row counts.
Proof idea: structural induction on the topological suffix of `k_W.artifacts` (`hW.artifactsClosed`).
Equal hashes give equal `ASection` via `secOfHash`, so `σ.direct` aligns direct imports pairwise by
`List.Forall₂`, and `hR.artifactsNodup` makes the matched `idxR` unique by module name. -/
theorem closure_modules_correspond {secOfHash : Digest → Option ASection} {kW kR : KM}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    {idxW idxR : ModIdx} {artW artR : Installed}
    (hArtW : kW.artifactOf idxW = some artW) (hArtR : kR.artifactOf idxR = some artR)
    (hHash : artW.hash = artR.hash) :
    ∀ mW ∈ closureReach kW.artifacts ([idxW]),
      ∃ mR aW aR,
        mR ∈ closureReach kR.artifacts ([idxR]) ∧
        kW.artifactOf mW = some aW ∧
        kR.artifactOf mR = some aR ∧
        aW.name = aR.name ∧
        aW.hash = aR.hash ∧
        aW.rows.length = aR.rows.length := by
  sorry

/-- For any two matched closures (e.g., from `RefsInstalled` on `σ_M`'s direct imports), matching
modules by logical name yields a canonical list of matched artifact pairs with distinct indices on
both sides.
Proof idea: filter `kW.artifacts` to modules in `closureOf' kW (M_W.imports.map Prod.fst)` and pair
each with its unique name-matched artifact in `kR.artifacts` (guaranteed in `closureOf' kR ...` by
`closure_modules_correspond` applied to each direct import pair in `M_W.imports` / `M_R.imports`). -/
def matchedClosurePairs (kW kR : KM) (importsW : List ModIdx) : List (Installed × Installed) :=
  (kW.artifacts.filter fun p => (closureOf' kW importsW).contains p.1).filterMap fun p =>
    (kR.artifactByName p.2.2.name).map fun (_, aR) => (p.2.2, aR)

/-- Concrete partial-map pair list built by Lemma D: all zipped row-name pairs across matched
artifacts in the import closure, followed by `M_W`'s own row names zipped with `ν_R`. -/
def correspPairs (kW kR : KM) (M_W : ModuleArg) (σ_M : ASection) (ν_R : Nat → Name) :
    List (Name × Name) :=
  let depPairs := (matchedClosurePairs kW kR (M_W.imports.map Prod.fst)).flatMap fun (aW, aR) =>
    aW.rows.zip aR.rows
  let ownRowsW := (kW.entries.filter (·.owner == some M_W.index)).flatMap (·.rows)
  let ownNamesW := ownRowsW.map (·.name)
  let ownNamesR := (List.finRange σ_M.rowCount).map fun i => ν_R i.val
  depPairs ++ ownNamesW.zip ownNamesR

/-- **Lemma D (`deps_correspond`, §4.2).** Under `KM.Inv` on writer `kW` and receiver `kR`,
certified installed artifacts via `secOfHash`, `SectionOf kW M_W σ_M`, `RefsInstalled kR M_R σ_M`,
and `Realized kR M_R σ_M ν_R new_R`, the concrete list `pairs := correspPairs kW kR M_W σ_M ν_R`:
1. is a valid `PartialBij pairs` (injective, fixes `fixedNames`, maps no non-fixed name into
   `fixedNames`),
2. maps every row of every module in `M_W`'s strict import closure to the corresponding row in
   `M_R`'s strict import closure, so any `φ : Renaming` extending `pairs` sends every writer row in
   `M_W`'s strict closure to an installed row of `kR` (with `r.rename φ ∈ logical kR.toK.entries`
   whenever `r` is safe),
3. maps every own row `j < σ_M.rowCount` of `M_W` to `ν_R j`, so any `φ : Renaming` extending
   `pairs` sends `M_W`'s writer rows to `new_R.flatMap (·.rows)` (via `ASection.inst_rename`),
4. satisfies the `RecStable` premise of Lemma D′ for every recursor row of `M_W`.

Proof idea:
- `closure_modules_correspond` across each direct import in `σ_M.direct` matches every module in
  `closureOf' kW (M_W.imports.map Prod.fst)` to a unique module in `closureOf' kR (M_R.imports.map Prod.fst)`
  with equal `(name, hash)` and equal `ASection`.
- Distinct modules have pairwise disjoint row names on both sides (`KM.allRows_names_nodup` +
  `h.artifactRows`), and `ν_R` is fresh in `kR` and injective (`Realized`), giving `domNodup` and
  `ranNodup`.
- `FixedPreserving` on every certified module and on `SectionOf`/`Realized` gives `fixesFixed` and
  `avoidsFixed`.
- For any `φ` extending `pairs`, `ASection.inst_rename` + `ASection.inst_congr` shows each matched
  artifact's rows (and `M_W`'s own rows) rename to the receiver's rows.
- `RecParentsRecorded` (from `SectionOf`) + `RecSuffixPreserving` (from `Realized`) gives the
  recursor-parent premise of `renaming_of_partial`. -/
theorem deps_correspond {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR M_R σ_M)
    (hReal : Realized kR M_R σ_M ν_R new_R) :
    let pairs := correspPairs kW kR M_W σ_M ν_R
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let ownRowsW := ownEntriesW.flatMap (·.rows)
    PartialBij pairs ∧
    (∀ mW ∈ closureOf' kW (M_W.imports.map Prod.fst),
      ∃ mR aW aR,
        mR ∈ closureOf' kR (M_R.imports.map Prod.fst) ∧
        kW.artifactOf mW = some aW ∧ kR.artifactOf mR = some aR ∧
        aW.name = aR.name ∧ aW.hash = aR.hash ∧
        ∃ hlen : aW.rows.length = aR.rows.length,
          ∀ j (hj : j < aW.rows.length),
            (aW.rows[j]'hj, aR.rows[j]'(hlen ▸ hj)) ∈ pairs) ∧
    (∀ (φ : Renaming), (∀ p ∈ pairs, φ.f p.1 = p.2) →
      (∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
        ∀ r ∈ e.rows, r.rename φ ∈ allRows kR.toK.entries) ∧
      ownRowsW.map (·.rename φ) = new_R.flatMap (·.rows)) ∧
    (∀ r ∈ ownRowsW,
      (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
      ∀ base s, r.name = .str base s →
        ∃ r' base', (r.name, r') ∈ pairs ∧ (base, base') ∈ pairs ∧ r' = .str base' s) := by
  sorry

/-- Combined corollary of Lemma D and Lemma D′: obtains the total injective `φ : Renaming` used
at `importModule` (`importRen ⟨k, i⟩ := φ` in §4.2).
Proof idea: compose `deps_correspond` with `renaming_of_partial`. -/
theorem import_renaming_exists {secOfHash : Digest → Option ASection} {kW kR : KM}
    {M_W M_R : ModuleArg} {σ_M : ASection} {ν_R : Nat → Name} {new_R : List MEntry}
    (hW : KM.Inv kW) (hR : KM.Inv kR)
    (hCertW : ArtifactsCertified secOfHash kW) (hCertR : ArtifactsCertified secOfHash kR)
    (hSec : SectionOf kW M_W σ_M)
    (hRefs : RefsInstalled kR M_R σ_M)
    (hReal : Realized kR M_R σ_M ν_R new_R) :
    let ownEntriesW := kW.entries.filter (·.owner == some M_W.index)
    let ownRowsW := ownEntriesW.flatMap (·.rows)
    ∃ φ : Renaming,
      (∀ e ∈ kW.entries, ∀ o, e.owner = some o → o ∈ closureOf' kW (M_W.imports.map Prod.fst) →
        ∀ r ∈ e.rows, r.rename φ ∈ allRows kR.toK.entries) ∧
      ownRowsW.map (·.rename φ) = new_R.flatMap (·.rows) ∧
      (∀ e ∈ ownEntriesW, RecStable φ e.rows) := by
  sorry

end Model
