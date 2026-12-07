# Stateful layer: milestone 6, modules and the multi-process theorem (Fable's derivation)

This file is one reviewer's independent derivation of milestone 6 of the [stateful layer plan](stateful-layer-plan.md): the module calls, the artifact writer and reader, the model's extension, and the companion theorem of the end statement ([kernel-end-statement-leap.md](kernel-end-statement-leap.md), section 1.6). It is written without reading the other reviewer's derivation and is to be reconciled with it.

Rust references are to `kernel/src` at main's head `a66372658a`. Lean references are to the proof trunk `4a07cef17c` (`M/`, `T/`, `L/` as in the other plan files; `ModuleTheory/` is `kernel/verification/refinement/theory/ModuleTheory/`; `Image/` is `kernel/verification/refinement/src/LeapRefinement/Image/`). *read* marks code I read in full; section 9 lists what I did not read. The Lean text has not been compiled.

## 0. What is settled and what is not

### 0.1 What importing is

An import does not check the declarations it installs. `import_module_artifact` (`artifact/mod.rs:281-321`, `artifact/io.rs:31-40`; *read*) compares the BLAKE3 hash of the bytes with the caller's `expected_hash`, reads the manifest against the importing module's identity and its installed imports, decodes the tables, and inserts each decoded declaration into the environment (`artifact/decls.rs:714-725`; *read*). The reader's checks are structural: block and kind agree, references point backwards, terms are closed, universe parameters are the declaration's own, names are fresh, reserved names are not relocated, an inductive block's members link up (`decls.rs:300-353, 420-581, 744-783`). The two exceptions are a block of partial definitions under a mask, which is declared again (`decls.rs:684-698`), and a quotient member, which is compared with its canonical form (`quotient::check_replayed`).

So every guarantee about imported declarations comes from the run that wrote the section. The reader's part is to reconstruct, in the importing input, the declarations the writer had, over the same dependencies. The theorem to prove is therefore about a family of runs, and its single-run part is a simulation lemma for `import` that takes one hypothesis about the bytes, which the family theorem discharges from the writer's run.

### 0.2 Three points that are not routine, stated first

**P1. Dependencies are bound by hash, so the theorem needs the family's sections to be free of hash collisions.** A section's manifest names its direct and referenced imports by module name and BLAKE3 hash (`manifest.rs:21-49`), and the reader accepts the import when the importing input has artifacts installed under those names with those hashes (`manifest.rs:52-84, 89-118`; `mod.rs:157-167`). It never compares dependency bytes. That the importer's dependency is the writer's dependency follows from equal hashes only if no two different byte strings in the family have the same hash. This is not a fact about the kernel and no kernel check can supply it. It has to be stated: either as a condition on the family in the companion theorem ("the sections of the family that have equal hashes are equal"), next to the existing condition that what a run reads an earlier run wrote, or as an item of the assumed base. I state it as a condition on the family, `NoCollision`, because it is checkable on any given family and names exactly what is used. This changes the wording of section 1.6 of the end statement and is for Gregor to see.

**P2. The writer's environment is not the importer's, and the transfer needs the checks to be stated for every host.** The writer checked a module's declarations in its own input; the importer has the module's import closure installed, possibly under other internal names (copies), in another order, among other modules. A judgment in the writer's environment has to become a judgment in the importer's. I see two ways.
- (a) State what a check establishes for every environment that hosts the declaration's dependency cone, up to an injective renaming of names that fixes the reserved and spelled names. This is the form already chosen for the per-part consistency clause (clause 4 of the end statement, route (a)), with a renaming added. The transfer is then one line: compose the renamings. The cost is in the engine's soundness proofs of milestones 3 and 4, which are not written and would be stated in this form from the start.
- (b) Keep the checks as judgments in the writer's environment and transport them along an environment homomorphism that need not preserve order. The trunk has this (`EnvMap`, `T/SigsEmb.lean:352`; `defeq_mapHead`, `:1638`; the reading and head transports of `ModuleTheory/`). It needs more: when two runs commit the same bytes independently, their two environments for the same section have to be compared, which is the coherence part of the trunk's module theory (`PresentationTransport`, `ReadingCoherence`).
I plan (a). It needs a change to the definition of `Checks` in milestone 1a, which both reviewers have to approve.

**P3. A bootstrap image is read with no check of its contents.** `load_bootstrap_mapped` (`snapshot.rs:208-221`) maps a flat image of a whole input and checks only its registry against the expected sections and toolchain (`artifact/io/bootstrap.rs:96-168`; *read* to line 200). Its correctness is the round trip of the image codec, which the trunk's image track proves in part (`Image/`, 13,038 lines), together with the condition that the image's bytes are the bytes an earlier run wrote.

### 0.3 What is settled

- The names in the declarations leap submits stay the kernel's internal structural names, copies included. A view restricts what a declaration may mention, routes display names for the caller, and gates the spelled names; it does not enter the meaning of a term (section 2). So the single-run statement is unchanged by modules.
- The writer encodes names, levels and terms in the section itself and refers to other sections only for declarations (`artifact/arena.rs:92-126, 127-246`; *read*). The reader accepts more than the writer produces: `resolve` and `read_level` take a name, level or term reference into any referenced section (`arena.rs:384-417`). Because every byte string the theorem speaks of was produced by the writer, the reader's lemma is stated for writer-shaped sections only, and W2's findings A and C do not arise (section 7).
- A section does not contain a theorem's proof (`decls.rs:205-208`), so the declarations an importing run is said to have accepted are the writer's, renamed, and not something decoded from the bytes.

## 1. The calls

What leap calls (grep of `elab/src/kernel.rs`, `elab/src/kernel/worker.rs` at main; the call sites were not read beyond the grep):

| Call | Rust | Effect |
|---|---|---|
| `nameNative i s` | `name_native_module`, `parse/views.rs:531-547` (*read*) | registers a module's name under the caller's index; refused inside a checkpoint or when taken |
| `beginModule M` | `begin_module_artifact`, `artifact/mod.rs:170-208` (*read*) | resolves `M`'s direct imports against the installed artifacts (name, hash, toolchain), takes two checkpoints, enters the module's view |
| `commitModule cp M prov` | `commit_module_artifact`, `mod.rs:221-268` (*read*) | commits the module's checkpoint (which flushes), encodes the section from the declarations installed in the module, hashes it, records it as installed, commits the outer checkpoint; returns the bytes and the hash |
| `importModule M bytes h` | `import_module_artifact`, `mod.rs:281-321` (*read*) | as in 0.1; on any refusal both checkpoints are rolled back |
| `rollbackModule cp` | `rollback_module_artifact`, `mod.rs:210-213` | rolls back both checkpoints |
| `enterRootView i s imports axioms` | `enter_root_view`, `views.rs:627-637` (*read*) | in an import root's input only: enters a view of a module that publishes nothing |
| `declarationName n`, `displayName n`, `visibleConstant n`, `declared n` | `views.rs:684-866` (*read* in part) | naming: the name to declare a display name under (may mint a copy), the display name of a name, the visible declaration of a display name |
| `freeze`, `thaw` | `snapshot/thaw.rs:43-150` (*read* to line 150) | in one process: a quiescent input outside a module becomes a shared base; `thaw` gives an independent input over it |
| `writeBootstrap path sections`, `loadBootstrap bytes sections`, `loadBootstrapRoot` | `snapshot.rs:194-232` (*read*) | writes, and reads back, the image of an input that imported `sections` in order |

`snapshot::create` and `snapshot::load_mapped` (the base made by the trusted reader from a stock export) are called by the benchmark gate only and are outside the theorem, as the end statement says.

## 2. The model's extension

### 2.1 State

```lean
abbrev ModIdx := Nat
abbrev Digest := Vector UInt8 32

structure Installed where
  name : String
  hash : Digest
  direct : List ModIdx
  rows : List Name            -- the section's declaration rows, in section order, by internal name

structure View where
  module : ModIdx
  closure : List ModIdx       -- the module's import closure, itself included
  root : Bool

structure KM extends K where
  natives : List (ModIdx × String)
  owner : Name → Option ModIdx          -- the module of each installed row, flagged rows included
  artifacts : ModIdx → Option Installed
  view : Option View
  isRoot : Bool
```

An `Entry` gains `imported : Bool`. The rows of an entry are keyed by internal names as before. `K.init` has no module, no artifact and no view.

```lean
/-- A row a declaration of the current view may mention. -/
def Visible (k : KM) (n : Name) : Prop :=
  match k.view with
  | none => True
  | some v => match k.owner n with | none => True | some o => o ∈ v.closure
```

### 2.2 What a declaration installs in a view

`RowsOf` gains one conjunct when a view is open: every name the declaration mentions is `Visible`, and the spelled names its literals need are declared under their exact names and `Visible`. Rust: `check_dependencies` calls `get_dependency` on every constant and projection owner of the type and the value, which refuses an invisible name (`parse.rs:1578-1622`, `views.rs:1000-1010`; *read*); a literal's support is resolved by `spelling`, which requires the exact name to be declared and visible (`views.rs:806-809`, `parse.rs:1739-1748`; *read*). The new rows get `owner := the view's module`.

**Lemma M1 (`cone_in_closure`).** In a reachable state, if a row is owned by module `o` then every row of its dependency cone is owned by a module of `o`'s closure or by none. *Proof.* By induction on the entries: a declaration's mentions are visible when it is installed, so their owners are in the closure of its module; closures are transitive (`views.rs:180-194`: a module's closure is the union of its imports' closures and itself); a definition unfolds only to what its own declaration mentioned. ∎

Inside an artifact module no row is unowned (`open_module_artifact` refuses an input with unowned declarations, `mod.rs:187-189`), so there the cone lies in the closure.

### 2.3 Steps

The steps of milestone 1a stay. New ones, each with its refused forms as in 1a (a refusal either leaves the state or sets `failed`; the two module rollbacks restore the outer mark):

```lean
| nameNative : k.marks = [] → fresh i s k → Step k (.nameNative i s) .ok { k with natives := (i, s) :: k.natives }
| beginModule : k.failed = false → k.view = none → ImportsInstalled k M →
    Step k (.beginModule M) .ok
      { k.flushed with marks := k.entries.length :: k.entries.length :: k.marks,
                       view := some ⟨M.index, closureOf k M, false⟩ }
| commitModule : k.view = some v → v.module = M.index → k.FlushOK → SectionOf k M σ →
    Encodes σ bytes → blake3 bytes = h →
    Step k (.commitModule M prov) (.section bytes h)
      { k.flushed with marks := k.marks.drop 2, view := none,
                       artifacts := k.artifacts.update M.index (some ⟨M.name, h, M.imports, σ.rowNames⟩) }
| importModule : k.failed = false → k.view = none → blake3 bytes = h → Encodes σ bytes →
    RefsInstalled k M σ → Realized k M σ ν new →
    (∀ i, Checks (k.entries ++ new.take i) (new[i]).decl (new[i]).rows) →
    Step k (.importModule M bytes h) .ok
      { k.flushed with entries := k.entries ++ new,
                       owner := ownerAfter k M new,
                       artifacts := k.artifacts.update M.index (some ⟨M.name, h, M.imports, rowNamesOf new⟩) }
| rollbackModule : k.marks = m₁ :: m₂ :: ms → Step k (.rollbackModule) .ok { k with entries := k.entries.take m₂, marks := ms, failed := false, view := none }
| enterRootView : k.isRoot = true → k.view = none → Step k (.enterRootView i s imports) .ok { k with view := some ⟨i, closureOf' k imports, true⟩ }
```

The premise of `importModule` that is not a check of the kernel is the last one: the imported entries pass their checks. The step is stated with it so that `inv_step` stays a theorem about the model alone. The simulation lemma for the import call (section 5) takes it as a hypothesis about the bytes, and the family theorem (section 6) supplies it.

`Inv` gains: `owner` is defined exactly on the installed row names; every installed artifact's `rows` are installed rows owned by its module; the imports named by an installed artifact are installed (`ArtifactsClosed`).

### 2.4 `Checks` for every host

The definition of milestone 1a,

```lean
def Checks (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ P : Pred, P.rows = logical before → Nonempty (CheckEv P d rs)
```

becomes

```lean
/-- The rows `d` depends on: the closure of its mentions and of the spelled names, in `before`. -/
def cone (before : List Entry) (d : Decl) : List Row

/-- `ν` renames names injectively and fixes the reserved names and the kernel's spelled names. -/
structure Renaming where
  f : Name → Name
  inj : Function.Injective f
  fixed : ∀ n, n ∈ fixedNames → f n = n

/-- `P` hosts the rows `C` under `ν`. -/
def Hosts (P : Pred) (ν : Renaming) (C : List Row) : Prop := ∀ r ∈ C, r.rename ν ∈ P.rows

def Checks (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ (P : Pred) (ν : Renaming), Hosts P ν (cone before d) →
    Nonempty (CheckEv P (d.rename ν) (rs.map (·.rename ν)))
```

`fixedNames` is the kernel's list of names an artifact may not relocate (`builtins::fixed_artifact_name`, `builtins.rs:55-60`: the reserved names, the quotient names, the literal support names, the named reductions). The old definition is the instance `ν = id` at a `P` whose rows are all of `logical before`; the per-part form of clause 4 is the instance `ν = id` at the `P` of a dependency-closed part.

**Lemma M2 (`checks_rename`).** If `Checks before d rs`, `φ : Renaming`, and `cone before' (d.rename φ) = (cone before d).map (·.rename φ)` as sets, then `Checks before' (d.rename φ) (rs.map (·.rename φ))`. *Proof.* Given `P` and `ν` hosting the cone in `before'`, `ν ∘ φ` hosts `cone before d` in `P`; apply the hypothesis at `ν ∘ φ`. ∎

**Lemma M3 (`rowsOf_rename`).** `RowsOf before d rs` passes to `before'`, `d.rename φ`, `rs.map (·.rename φ)` under the same cone condition, when the renamed row names are fresh in `before'`. *Proof.* Per declaration kind. The positive conditions (`ReservedOK`'s prerequisites, the stored constructors a block's layout reads, `HasCanonicalEq`) read rows of the cone, which correspond; the negative ones are freshness in `before'`, which is the hypothesis; the syntactic relations between a declaration and its rows (`BlockLayout`, the canonical quotient types) are stable under an injective renaming that fixes the reserved names. ∎ This is the restriction lemma of the per-part clause with a renaming.

What (a) asks of milestones 3 and 4, and why I think it is available. The engine's soundness has to be proved for every host, and the engine keeps caches across declarations, so the statement cannot be per check; it has to be per judgment:

- *The cone of a term* is the least set of rows that contains the rows of the names the term mentions and of the spelled names, and with a row the rows its type, value and rules mention and the other rows of its inductive block. `cone before d` is the cone of `d`'s types and values.
- *The store invariant.* Every entry the engine keeps (a weak head normal form, an inferred type, a positive conversion, a native verdict) is a judgment about terms, and it holds in every host of the cone of those terms, under the host's renaming. A negative conversion result is never used to derive anything.
- *Each rule keeps it.* A rule concludes about a term from entries about its subterms, about the unfolding of a constant it mentions, or about that constant's type or rules. Each of those terms' cones is inside the conclusion's cone, because the cone is closed under exactly these steps. So a host of the conclusion's cone hosts every premise's cone, and the rule's judgment follows in that host. The names the engine introduces without a mention (the numerals of a literal, `String.ofList`, the heads its special reductions know) are spelled names, which the cone contains and the renaming fixes.
- *Reuse across declarations.* An entry made while checking an earlier declaration is used in a later check only for terms that occur there, so their cone is inside the later declaration's cone.

This is the invariant the per-part consistency clause already needs (hosts that are parts of the same input); the renaming adds nothing to the argument, because no rule looks at a name except to fetch its row. I have not checked it against `Layered/Nbe`; it is the assumption on which this plan rests and the first thing to compare with the other derivation.

## 3. Sections, abstractly

A section's content, as the writer produces it (`artifact/mod.rs:353-418`, `decls.rs:39-246`, `arena.rs:92-246`; *read*):

```lean
/-- A reference to a declaration row: of this section, or of a referenced section. -/
inductive DRef | self (row : Nat) | dep (slot : Nat) (row : Nat)

/-- A term of a section: a tree whose constants are declaration references. -/
inductive STerm  -- `Term` with `const (r : DRef) (us : List ULevel)` and `proj (owner : DRef) …`

structure SRow where
  display : Name                 -- the display name; a generated recursor name hangs off its parent row
  parent : Option Nat
  params : List Name
  type : STerm
  kind : SKind                   -- `Kind` over `STerm` and `DRef`
  unsafeFlag partialFlag : Bool
  identity : SIdentity

structure ASection where
  name : String
  provenance : Provenance
  direct : List (String × Digest)
  referenced : List (String × Digest)
  blocks : List (List SRow)

/-- `bytes` is the wire form of `σ`. -/
def Encodes (σ : ASection) (bytes : List UInt8) : Prop := ModuleWire.decodeSection bytes = some (σ.records)
```

`ModuleWire.decodeSection` is the trunk's pure decoder of the section format (`E/ModuleWire.lean`, 384 lines); `σ.records` lays the trees of `σ` out as its tables in first-use order, as the encoder does. Because `Encodes` is defined through a function of the bytes, a byte string has at most one abstract section that is writer-shaped, and no separate injectivity lemma is needed.

```lean
/-- The rows of `σ` under a naming of its own rows and of the rows of the sections it references. -/
def ASection.inst (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name) : List Row

/-- The module `M` of `k` is `σ`: its installed rows, in installation order, are `σ.inst` under their
own names, with each reference to an imported declaration naming that declaration's section and row. -/
def SectionOf (k : KM) (M : Module) (σ : ASection) : Prop

/-- The entries `new`, appended to `k`, are `σ` under the naming `ν` the reader chose. -/
def Realized (k : KM) (M : Module) (σ : ASection) (ν : Nat → Name) (new : List Entry) : Prop
```

`RefsInstalled k M σ`: each `(name, hash)` of `σ.direct` is `M`'s direct import in order, installed with that hash; each of `σ.referenced` is registered, in `M`'s closure, not repeated, installed with that hash (`manifest.rs:52-118`).

## 4. The family of runs and the companion theorem

```lean
/-- A family of runs of one build, in an order in which each run reads only what earlier runs wrote. -/
structure Family (b : BuildIdentity) where
  runs : List Transcript
  runs_ok : ∀ tr ∈ runs, Runs b tr
  /-- Every imported section and every loaded image was emitted, byte for byte, by a commit or an image
  write of an earlier run of the family. -/
  reads : ∀ k ev, ev ∈ runs[k] → ev.readsBytes = some B → ∃ j < k, ∃ ev' ∈ runs[j], ev'.emitsBytes = some B ∧ ev'.sameKind ev
  /-- No two different sections of the family have the same hash. -/
  noCollision : ∀ B B', B ∈ emittedSections runs → B' ∈ emittedSections runs → blake3 B = blake3 B' → B = B'
```

**Companion theorem.** For a family, every run satisfies the four clauses of `kernel_sound`, with `accepted` extended: an `Ok` import appends, as settled, the declarations of the module in the run that emitted the bytes, renamed by an injective renaming that fixes the reserved and spelled names; an input created by `loadBootstrap` or `thaw` starts with the accepted declarations and the handle meanings of the input that was written or frozen. The renaming is existentially quantified in the theorem, like the handle meanings: leap learns the imported names through `visibleConstant` and inspection, and `Readable` and clause 3 tie them to the environment.

A `thaw` reads no bytes; its base comes from a `freeze` earlier in the same transcript.

## 5. The lemmas about the Rust

Each is a simulation lemma of the shape of the plan's 3.4, at the relation `Rep` extended by the views and artifacts (5.4).

**W (`commit_encodes`).** If `commitModule` returns `Ok (bytes, h)` from `Rep s k`, then the model step `commitModule` applies with some `σ`: `SectionOf k M σ`, `Encodes σ bytes`, `blake3 bytes = h`, and `σ` is writer-shaped (name, level and term references are local; each declaration reference outside the section names an installed import of the module's closure and a row of it, `arena.rs:92-126` with `imported_declaration`, `mod.rs:137-156`). This is the statement the trunk calls `WriterDecodes` (`L/Check/WriterDecodes.lean:42`, stated and not proved). *Named parts:* `encoder_tables` (the tables are the first-use order of the reached names, levels and terms), `write_decl_records` (one payload record per row, by kind), `block_order` (the directory lists `installed_blocks` in order), `manifest_written`.

**R (`import_realizes`).** If `importModule M bytes h` returns `Ok` from `Rep s k` and `Encodes σ bytes` with `σ` writer-shaped, then `RefsInstalled k M σ`, and the entries the call installed are `Realized k M σ ν new` for the naming `ν` given by `replay_declaration_name` and, for a generated name, the parent's name (`decls.rs:314-339`); `ν` is injective, fresh in `k`, and fixes `fixedNames` (`check_relocation`, `decls.rs:355-365`). On `Err` the state is that before the call. *Named parts:* `manifest_read` (`manifest.rs:52-118`), `tables_read`, `directory_read`, `terms_read`, `blocks_read` (each decoded record is the record of `σ`), `links_valid`, `replay_rollback`. The reader's lemma says nothing about bytes that are not the wire form of a writer-shaped section.

**I (`image_round_trip`).** If `writeBootstrap` returns `Ok` from `Rep s k` writing `bytes`, and `loadBootstrap bytes sections` returns an input `s'`, then `Rep s' k'` where `k'` is `k` with no marks and no view, the same entries, owners and artifacts, and the handles of `s'` mean what those of `s` meant. *Named parts:* the trunk's `Image/Decode`, `DecodeAgrees`, `FreshProof` for the stores; `registry_round_trip` for `encode_bootstrap_registry` and `decode_bootstrap_registry`.

**F (`thaw_of_freeze`).** If `freeze` returns a base from `Rep s k` and `thaw` gives `s'`, then `Rep s' k'` with `k'` as in I, and the base's native verdicts are valid in `s'` (`freeze` records them, `snapshot/thaw.rs:60-67`). The trunk has `Image/FreezeThaw.lean`.

**V (views).** The naming calls and the module entry and exit keep `Rep`. `declarationName` returns its argument outside a view, and inside one returns the visible declaration's name, the name itself when it is free and no prefix is a copy, or a fresh copy (`views.rs:698-758`); in the model these are `other` steps that add handle meanings and no row.

### 5.4 The relation's extension

`ViewsIdle` (rep file, section 2) is replaced by `RepViews s k`: the registry (`modules`, `ordinals_by_name`, `names`, `parents`, `closures`, `identities`, `native_modules`, `native_indices`) is that of `k.natives` and the entered modules; `owners` is `k.owner`; `artifacts` is `k.artifacts` with each `InstalledRows` table listing the names, levels and terms of its section; `current`, `direct_imports`, `installed_blocks` are the open view's; `copies`, `copy_of`, `repeated`, `local`, `minted` are the display routing, which the model does not read and which is constrained only by what the naming calls return; `partial_definitions` holds the masked rows. A mask replaces a partial definition's row by an unsafe axiom of its type for the view's duration (`views.rs:217-257`); both are flagged rows, so `logical` is unchanged and the mask enters `Rep` only as "the flagged rows of the environment are the model's up to the open view's mask".

`InputUnpacked` no longer holds of an input over an image or a base: its arenas and maps read mapped pages. The storage laws this needs (the frame file's F2: `PagesTrimLaw`, the mapped-base read laws) come from the image track.

## 6. The family theorem's proof

By induction on the run index, and within a run along the transcript, carrying for every run and every point the model state with `Inv`, as in the final-step plan's `trace_sim`. The new cases:

- *Commit.* By W, with `σ`. Nothing else: the module's entries were checked in this run.
- *Import of `bytes` in run `k`.* By `reads`, an event of a run `j < k` emitted `bytes`; it is a commit of some module, and by induction run `j` has a model state `k_w` at it with `Inv`, and by W an abstract section `σ` with `SectionOf k_w M_w σ` and `Encodes σ bytes`. By R, in run `k` the installed entries are `Realized … σ ν new`. **Lemma D (`deps_correspond`):** for each section `σ` references, the importer's installed artifact and the writer's have the same hash (R's `RefsInstalled`, W's manifest), so by `noCollision` the same bytes, so by `Encodes` the same abstract section; by induction on the depth of the reference graph their rows correspond under a renaming, and the renamings agree where closures overlap because each is determined by the two inputs' namings of the same abstract rows. So there is one `φ : Renaming` with the importer's closure rows the `φ`-images of the writer's, extended by `ν ∘ ν_w⁻¹` on the section's own rows. Set the importer's entries to the writer's entries of the module, renamed by `φ`. Their rows are `new`'s rows, by `SectionOf` and `Realized` at the same `σ`. By M1 the cone of each lies in the closure, so the cone condition of M2 and M3 holds; `Checks` and `RowsOf` follow from the writer's `Inv`. The model step `importModule` applies.
- *Image load, thaw.* By I and F the new input's model state is the written or frozen one, whose `Inv` is the induction hypothesis.

The assembly to the four clauses is the final-step plan's, with `accepted` as in section 4 and `realizes_step` gaining the case of an imported entry, which is the case of its declaration's kind.

## 7. W2's findings A to C in these terms

| Finding | In the old statement | Here |
|---|---|---|
| A: imported name, level and term references unconstrained | the statement quantified over an abstract source for arbitrary external bytes, and its conditions did not bind those references | no external source exists. R is stated for the wire form of a writer-shaped section, in which such references do not occur (`arena.rs:127-246` writes them locally). The reader's acceptance of other bytes is not used |
| B: the dependency realization lacked the invariant at intermediate prefixes, well-formed cuts, and freshness | the importer's dependencies were a premise | the importer's dependencies are entries of its own model state, which satisfies `Inv` at every prefix; freshness of the imported names is R's conclusion (`decls.rs:341-343`) |
| C: the source's slot map not required injective | needed so that references factor through one relocation | `ν` is injective by R, the writer's naming by `Inv` (row names are distinct), and Lemma D builds the one relocation from them |

## 8. What carries over

| Existing | Use here |
|---|---|
| `E/ModuleWire.lean` (384 lines): the pure decoder | the definition of `Encodes`; kept, moved out of `EndStatement/` |
| `L/Check/WriterDecodes.lean` | its statement is W; the proof is owed |
| W2's branch `kernel-module-theorem` (`b886f5659c`): `ModuleReplayEngine`, `ModuleImportHelpers`, `ModuleImportChain`, `ModuleReceiverFacts`, `ModuleReplayEq` (about 9,000 lines) | the Rust-side facts about `replay`, `read_tables`, `read_blocks` that R needs; their conclusions are in the old vocabulary (placements, cells) and have to be restated to `Realized`. I have not read them and cannot say what fraction survives |
| `Image/` (13,038 lines), `Image/FreezeThaw.lean` | I and F |
| `T/SigsEmb.lean` (`EnvMap`, `defeq_mapHead`), `ModuleTheory/HeadTransport`, `ReadingTransport` | not used under (a); the basis of (b) |
| the rest of `ModuleTheory/` (15,419 lines: cuts, world diagrams, origins, `module_arms`) | superseded with the signed statement |

## 9. What I read and what I did not; flags

Read in full at main: `artifact/mod.rs`, `manifest.rs`, `io.rs`, `wire.rs`, `decls.rs`, `arena.rs` (to the end of `read_terms`' node cases), `io/bootstrap.rs:1-200`, `snapshot.rs:176-232`, `snapshot/thaw.rs:1-150`, and of `parse/views.rs` the structure, `visible`, the mask functions, `name_native_module`, `enter_root_view`, `enter_module_view`, `declaration_name`, `display_name`, `register_installed`, `get_dependency`. Not read: `views.rs`'s `select` (which of several visible copies a display name resolves to) and `add_module`, `storage/packed.rs`, `flat.rs`, `snapshot/encode.rs` and `decode.rs`, the rest of `thaw.rs`, and leap's call sites. R, I and V rest on those.

Flags for the moving kernel:
- **The trusted reader's deletion** would remove `read_trusted`, `snapshot::create`, `snapshot::load_mapped` and `from_export_image` (`snapshot.rs:84-190`), and with them the reason for `Provenance::StockBootstrap`, the block group `BootstrapInductive` (unsafe inductive packages kept as axioms, `decls.rs:17, 34, 48-51, 545-549, 706-710`) and the refusal of unowned base declarations (`mod.rs:187-189`). If they go, the section format loses a group and the model loses the unowned case of `Visible`.
- **S2** (eager spelling context) changed `ModuleViews::register` and the view generation's role; `RepViews` has to be written against it. **S3** removed the package store from the input; `freeze` still records native verdicts in the base. **S5** moved the reserved-name check to install; the reader's direct insertion (`decls.rs:722`) does not run it, which is sound only because the writer did and R forbids relocating a reserved name.
- The reader inserts imported declarations with `input.env.insert` and does not go through `Input::install`; any check added to `install` by the kernel rework is not made on import and has to be one the writer's run made.

## 10. Size

| Part | Lines | Basis |
|---|---|---|
| Model: `KM`, the steps, `Inv`'s new clauses, M1 | 600–1,000 | section 2 |
| Host-parametric `Checks`, M2, M3 | 500–900 | M3 is per declaration kind, and `BlockLayout` is large |
| Abstract sections, `inst`, `SectionOf`, `Realized`, Lemma D | 600–1,000 | section 3; the decoder exists |
| The family theorem's assembly | 800–1,500 | on top of the final-step plan |
| W: the encoder | 2,500–4,500 | about 900 lines of Rust (`mod.rs:353-459`, `decls.rs:39-246`, `arena.rs:1-320`) |
| R: the reader | 3,500–6,000 | about 1,300 lines of Rust; W2's branch as quarry |
| V and the module entry and exit, `RepViews` | 2,500–4,500 | `views.rs` is 1,047 lines with 23 fields |
| I and F | 1,500–3,000 new, on the 13,038 existing | re-basing the image track onto `Rep` |
| Mapped storage laws | 1,000–2,000 | the frame file's F2 |
| **Total** | **13,500–24,400** | |

The estimate does not include what (a) adds to milestones 3 and 4.
