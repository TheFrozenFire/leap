module

public import Model.Module.ImportSound

/-!
# Pure multi-process DAG soundness over `KM` (`stateful-layer-m6.md` §4.2)

Formalizes the zero-external-root multi-process DAG induction at the pure `KM` model level:
- `NoHashCollision`: injectivity of `blake3` on the finite set of sections emitted by a DAG;
- `CertSection`, `CertSnapshot`, `CertFrozen`: certified cross-process / cross-input products;
- `secOfHashFrom`: deterministic hash-to-`ASection` registry built from a collision-free list of
  emitted sections, discharging `ArtifactsCertified` across all `KM.Step` transitions;
- `DagSite`, `DagModelWiring`, `dag_model_inv`: strong induction over an acyclic family of `KM`
  runs showing that either the family witnesses an explicit BLAKE3 collision or every state in
  every run satisfies `KM.Inv` (and hence `Model.Sound k.toK`).
-/

@[expose] public section

namespace Model

/-! ### Collision-free section registry (`secOfHashFrom`) -/

/-- No two distinct byte vectors in `emitted` share the same `blake3` digest. -/
def NoHashCollision (blake3 : List UInt8 → Digest) (emitted : List (List UInt8)) : Prop :=
  ∀ s₁ ∈ emitted, ∀ s₂ ∈ emitted, blake3 s₁ = blake3 s₂ → s₁ = s₂

/-- Certified emitted module section: a writer state satisfying `KM.Inv` whose flushed module
`M_W` encodes `σ` into `bytes`. -/
structure CertSection (blake3 : List UInt8 → Digest) (bytes : List UInt8) (hash : Digest) : Type where
  kW : KM
  M_W : ModuleArg
  σ : ASection
  invW : KM.Inv kW
  checkedW : ∀ e ∈ kW.entries, e.owner = some M_W.index → e.checked = true
  secW : SectionOf kW M_W σ
  enc : Encodes σ bytes
  hashEq : blake3 bytes = hash

/-- Certified bootstrap snapshot: a quiescent writer state with `KM.Inv` and no unowned entries. -/
structure CertSnapshot (kW : KM) : Prop where
  invW : KM.Inv kW
  quiescent : kW.Quiescent
  noUnowned : NoUnowned kW

/-- Certified frozen state: a quiescent `FrozenK` with `KM.Inv`. -/
structure CertFrozen (fr : FrozenK) : Prop where
  invF : KM.Inv fr
  quiescent : fr.Quiescent

/-- Deterministic hash-to-`ASection` lookup over a finite list of emitted byte vectors. -/
def secOfHashFrom (blake3 : List UInt8 → Digest) (emitted : List (List UInt8))
    (h : Digest) : Option ASection :=
  (emitted.find? (fun bs => blake3 bs == h)).bind fun bs =>
    (Leap.EndStatement.ModuleWire.decodeSection bs).bind decodeASection

/-- Under `NoHashCollision`, any `bytes ∈ emitted` with `Encodes σ bytes` and `blake3 bytes = h`
resolves via `secOfHashFrom` to `some σ`.
Proof idea: `List.find?_eq_some` gives some `bs ∈ emitted` with `blake3 bs = h`; `NoHashCollision`
forces `bs = bytes`, and `henc` yields `some σ`. -/
theorem secOfHashFrom_of_mem {blake3 : List UInt8 → Digest} {emitted : List (List UInt8)}
    (hnc : NoHashCollision blake3 emitted) {bytes : List UInt8} {σ : ASection} {h : Digest}
    (hmem : bytes ∈ emitted) (henc : Encodes σ bytes) (hhash : blake3 bytes = h) :
    secOfHashFrom blake3 emitted h = some σ := by
  sorry

/-- Extending `emitted` preserves `secOfHashFrom` on every hash already resolved, under
`NoHashCollision` on the larger list.
Proof idea: `List.find?` on the larger list returns a byte vector with the same digest, forced
equal to the original by `NoHashCollision`. -/
theorem secOfHashFrom_mono {blake3 : List UInt8 → Digest} {em₁ em₂ : List (List UInt8)}
    (hsub : ∀ bs ∈ em₁, bs ∈ em₂) (hnc : NoHashCollision blake3 em₂)
    {h : Digest} {σ : ASection} (hres : secOfHashFrom blake3 em₁ h = some σ) :
    secOfHashFrom blake3 em₂ h = some σ := by
  sorry

/-! ### Preservation of `ArtifactsCertified` across `KM` transitions -/

/-- `ArtifactsCertified` is monotone under extending `secOfHash` on all already-resolved hashes.
Proof idea: every `secOfHash art.hash = some σ` lifts by `hmono`. -/
theorem ArtifactsCertified.mono {sec₁ sec₂ : Digest → Option ASection} {k : KM}
    (hmono : ∀ h σ, sec₁ h = some σ → sec₂ h = some σ)
    (hcert : ArtifactsCertified sec₁ k) : ArtifactsCertified sec₂ k := by
  sorry

/-- `ArtifactsCertified` is preserved by `k.flushed` and by appending entries (`declareNow`/
`declareDeferred`).
Proof idea: neither changes `k.artifacts`, and `k.entries.take ts` for `ts ≤ k.entries.length`
only flips `checked` or is unaffected by trailing entries. -/
theorem ArtifactsCertified.of_flushed {secOfHash : Digest → Option ASection} {k : KM}
    (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash k.flushed := by
  sorry

theorem ArtifactsCertified.of_append_entry {secOfHash : Digest → Option ASection} {k : KM}
    {e : MEntry} (hinv : KM.Inv k) (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash { k with entries := k.entries ++ [e] } := by
  sorry

/-- `ArtifactsCertified` is preserved by truncating artifacts (`rollback`, `rollbackModule`,
`commitModuleRefused`).
Proof idea: `k.artifacts.filter _` is a sublist of `k.artifacts`, `hinv.artifactsClosed` keeps
every retained artifact's direct/transitive dependencies retained, and earlier entries are unchanged. -/
theorem ArtifactsCertified.of_truncate {secOfHash : Digest → Option ASection} {k : KM}
    {mk : Mark} {ms : List Mark}
    (hinv : KM.Inv k) (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash { k with
      entries := k.entries.take mk.len
      marks := ms
      artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mk.len)
      view := mk.view
      masked := mk.masked
      failed := false } := by
  sorry

/-- `ArtifactsCertified` is preserved by `commitModule` when `secOfHash hhash = some σ`.
Proof idea: existing artifacts keep their entries unchanged (`k.flushed` only sets `checked = true`),
and the newly committed artifact `M` satisfies `SectionOf` at `σ`. -/
theorem ArtifactsCertified.of_commitModule {secOfHash : Digest → Option ASection}
    {k : KM} {M : ModuleArg} {hhash : Digest} {prov : Provenance} {σ : ASection}
    {ms' : List Mark} {v' : Option View} {msk' : List MaskedDef}
    (hinv : KM.Inv k) (hcert : ArtifactsCertified secOfHash k) (hsec : SectionOf k.flushed M σ)
    (hreg : secOfHash hhash = some σ) :
    ArtifactsCertified secOfHash { k.flushed with
      marks := ms'
      view := v'
      masked := msk'
      artifacts := (M.index, k.entries.length,
        ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst,
          rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } := by
  sorry

/-- `ArtifactsCertified` is preserved by `importModule` when `secOfHash hhash = some σ` and `new`
realizes `σ`.
Proof idea: existing artifacts' entry prefixes are unchanged by appending `new`; the newly
imported artifact `M` satisfies `SectionOf` from `RefsInstalled` + `Realized`. -/
theorem ArtifactsCertified.of_importModule {secOfHash : Digest → Option ASection}
    {k : KM} {M : ModuleArg} {hhash : Digest} {σ : ASection} {ν : Nat → Name} {new : List MEntry}
    (hinv : KM.Inv k) (hcert : ArtifactsCertified secOfHash k)
    (hrefs : RefsInstalled k.flushed M σ) (hreal : Realized k.flushed M σ ν new)
    (hreg : secOfHash hhash = some σ) :
    ArtifactsCertified secOfHash { k.flushed with
      entries := k.flushed.entries ++ new
      artifacts := (M.index, k.flushed.entries.length + new.length,
        ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) ::
        k.artifacts } := by
  sorry

/-- `ArtifactsCertified` is preserved by `loadBootstrap` and `thaw`.
Proof idea: neither changes `entries` or `artifacts`. -/
theorem ArtifactsCertified.of_loadBootstrap {secOfHash : Digest → Option ASection}
    {k : KM} (isRoot : Bool) (hcert : ArtifactsCertified secOfHash k) :
    ArtifactsCertified secOfHash (k.loadBootstrap isRoot) := by
  sorry

theorem ArtifactsCertified.of_thaw {secOfHash : Digest → Option ASection}
    {fr : FrozenK} (hcert : ArtifactsCertified secOfHash fr) :
    ArtifactsCertified secOfHash fr.thaw := by
  sorry

/-! ### Acyclic multi-process DAG soundness theorem -/

/-- A site `(run, step)` in a finite family of `KM` runs. -/
structure DagSite where
  run : Nat
  step : Nat
  deriving DecidableEq, Repr

/-- Lexicographic order on `DagSite`: `(r₁, s₁) < (r₂, s₂)` iff `r₁ < r₂ ∨ (r₁ = r₂ ∧ s₁ < s₂)`. -/
def DagSite.lt (a b : DagSite) : Prop :=
  a.run < b.run ∨ (a.run = b.run ∧ a.step < b.step)

/-- `DagSite.lt` is well-founded (enabling strong induction over acyclic families).
Proof idea: inverse image of `Prod.Lex Nat.lt Nat.lt` under `fun s => (s.run, s.step)`. -/
theorem DagSite.lt_wf : WellFounded DagSite.lt := by
  sorry

/-- One transition in a multi-process `KM` DAG: either a local `KM.Step` (non-import), a certified
module import referencing an earlier site's emitted bytes, a bootstrap load referencing an earlier
site's quiescent snapshot, or a thaw referencing an earlier site's frozen state. -/
inductive DagTransition (blake3 : List UInt8 → Digest)
    (emitted : List (List UInt8))
    (stateAt : DagSite → KM)
    (cur : DagSite) : KM → KM → Prop where
  | localStep {k k' : KM} {c : MCall} {o : MOutcome} :
      KM.Step blake3 k c o k' →
      (∀ M bytes h, c ≠ .importModule M bytes h) →
      (∀ M prov bytes h, c = .commitModule M prov → o = .section bytes h → bytes ∈ emitted) →
      DagTransition blake3 emitted stateAt cur k k'
  | importFrom {src : DagSite} {k k' : KM}
      {M_W M_R : ModuleArg} {bytes : List UInt8} {hhash : Digest}
      {σ : ASection} {ν_R : Nat → Name} {new_R : List MEntry} :
      src.lt cur →
      bytes ∈ emitted →
      (∀ e ∈ (stateAt src).entries, e.owner = some M_W.index → e.checked = true) →
      (∀ o, o ∈ closureOfAt (stateAt src) M_W.index ↔ o ∈ closureOf (stateAt src) M_W) →
      SectionOf (stateAt src) M_W σ →
      Encodes σ bytes →
      blake3 bytes = hhash →
      k.view = none →
      NoUnowned k →
      k.toK.FlushOK →
      RefsInstalled k.flushed M_R σ →
      Realized k.flushed M_R σ ν_R new_R →
      (∀ e ∈ new_R, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) →
      (∃ φ : Renaming,
        (∀ p ∈ correspPairs (stateAt src) k.flushed M_W σ ν_R, φ.f p.1 = p.2) ∧
        let new := ((stateAt src).entries.filter (·.owner == some M_W.index)).map
          (MEntry.renameForImport φ M_R.index)
        k' = { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M_R.index, k.flushed.entries.length + new.length,
            ⟨M_R.name, hhash, M_R.toolchain, σ.provenance, M_R.imports.map Prod.fst,
              rowNamesOf new⟩) :: k.artifacts }) →
      DagTransition blake3 emitted stateAt cur k k'
  | loadBootstrapFrom {src : DagSite} {k : KM} (isRoot : Bool) :
      src.lt cur →
      (stateAt src).Quiescent →
      NoUnowned (stateAt src) →
      DagTransition blake3 emitted stateAt cur k ((stateAt src).loadBootstrap isRoot)
  | thawFrom {src : DagSite} {k : KM} :
      src.lt cur →
      (stateAt src).Quiescent →
      DagTransition blake3 emitted stateAt cur k (stateAt src).thaw

/-- Unconditional pure-model multi-process DAG soundness (`stateful-layer-m6.md` §4.2):
for any family of `KM` traces starting from `KM.init` and evolving by `DagTransition`, either
`emitted` contains an explicit BLAKE3 collision, or every state at every site satisfies `KM.Inv`
(and hence `Model.Sound (stateAt s).toK`) and `ArtifactsCertified (secOfHashFrom blake3 emitted)`.
Proof idea: excluded middle on `NoHashCollision blake3 emitted`; in the collision-free branch,
well-founded induction on `DagSite.lt_wf` using `KM.inv_init`, `KM.inv_step`, `importModule_sound`,
`KM.inv_loadBootstrap`, `KM.inv_thaw`, and `ArtifactsCertified.of_*`. -/
theorem dag_model_sound {blake3 : List UInt8 → Digest} {emitted : List (List UInt8)}
    {stateAt : DagSite → KM}
    (hinit : ∀ r, ∃ isRoot, stateAt ⟨r, 0⟩ = KM.init isRoot)
    (hstep : ∀ r s, DagTransition blake3 emitted stateAt ⟨r, s + 1⟩
      (stateAt ⟨r, s⟩) (stateAt ⟨r, s + 1⟩)) :
    (∃ s₁ ∈ emitted, ∃ s₂ ∈ emitted, s₁ ≠ s₂ ∧ blake3 s₁ = blake3 s₂) ∨
    (∀ site : DagSite,
      KM.Inv (stateAt site) ∧
      ArtifactsCertified (secOfHashFrom blake3 emitted) (stateAt site) ∧
      Sound (stateAt site).toK) := by
  sorry

end Model
